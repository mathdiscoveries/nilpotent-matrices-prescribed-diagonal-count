"""Check both four-entry examples by independent graph and character sums."""

# Standard Library
from itertools import combinations, product

# First Party
from ouropen_emit import Emitter


def graph_count(diagonal):
    edges = list(combinations(range(4), 2))
    partitions = set()
    count = 0
    for bits in product(range(2), repeat=len(edges)):
        labels = list(range(4))
        for (i, j), bit in zip(edges, bits):
            if bit:
                a, b = labels[i], labels[j]
                labels = [a if x == b else x for x in labels]
        blocks = frozenset(frozenset(i for i, x in enumerate(labels) if x == v)
                           for v in set(labels))
        if all(sum(diagonal[i] for i in block) % 3 == 0 for block in blocks):
            partitions.add(blocks)
            count += 3**(2 + len(blocks)) * 2**sum(bits)
    return count, partitions


def fourier_count(diagonal):
    # Twice the real part of a cubic root of unity is integral.
    total = 0
    for t in product(range(3), repeat=4):
        diff = sum(a != b for a, b in combinations(t, 2))
        phase = sum(x * y for x, y in zip(t, diagonal)) % 3
        total += (2 if phase == 0 else -1) * 3**(12 - diff)
    count, rem = divmod(total, 2 * 3**4)
    assert rem == 0
    return count


out = Emitter()
sets = []
for key, diagonal, size in [('pairs', (1, 2, 2, 1), 3),
                            ('triple', (0, 1, 1, 1), 2)]:
    count, blocks = graph_count(diagonal)
    out.check(key + ' Fourier agreement', count == fourier_count(diagonal))
    out.check(key + ' partitions', len(blocks) == size)
    sets.append(blocks)
    out.emit(key, count)
out.check('incomparable', bool(sets[0] - sets[1]) and bool(sets[1] - sets[0]))
out.check('binary obstruction', all(sum(d) % 2 or 0 in d
                                    for d in product(range(2), repeat=3)))
out.save()
