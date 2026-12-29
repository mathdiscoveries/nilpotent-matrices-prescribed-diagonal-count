# Nilpotent matrices over F_q with a prescribed diagonal: a zero-sum set-partition formula (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Fix a finite field with q elements, an integer n at least 1 and a vector d of length n over the field. This package counts the nilpotent n by n matrices with diagonal d. The count is a sum over the set partitions of {1, ..., n} whose blocks all have zero diagonal sum:

    N(d) = q^binom(n-1,2) * sum over sigma of q^(|sigma|-1) * product over blocks C of c_|C|(q)

Here c_m(X) is the generating polynomial of connected graphs on m labelled vertices in the variable X-1.

## Status

`Challenge.lean` states 49 theorems and all 49 are proved. They cover the counting formula for every finite field, every n at least 1 and every d, its consequences for the counting polynomial, and the geometry of the scheme of such matrices.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. They contain no `sorry` and no `native_decide`, and they assume no external result.

## Theorems

All names are in the namespace `NilpotentMatricesPrescribedDiagonalCount`. A generic diagonal has sum zero and no nonempty proper zero-sum subset. The lower bound need not be attained. For example, every triple of sum zero over the field with two elements contains a zero.

1. `fine_herstein_count`: There are q^(m^2-m) nilpotent m by m matrices over a field with q elements.
2. `parabolic_fourier_nilpotent`: For any nontrivial additive character, the Fourier transform of the nilpotent cone at a diagonal matrix D is q^(n^2-n-e(D)), where e(D) counts the pairs i < j whose diagonal entries in D differ.
3. `prescribed_diag_zero_of_trace_ne_zero`: If the diagonal sum is nonzero, the count is zero.
4. `prescribed_diag_spanning_subgraph_formula`: For n at least 1, the count as a sum over spanning subgraphs whose components all have zero diagonal sum.
5. `prescribed_diag_set_partition_formula`: For n at least 1, the count as a sum over zero-sum set partitions, with prefactor q^binom(n-1,2) and weight q^(|sigma|-1).
6. `prescribed_diag_extension_poly`: For n at least 1, one integer polynomial gives the count for d over every finite extension field.
7. `connGraphPoly_recurrence`: For m at least 1 the connected-graph polynomials satisfy the component recurrence.
8. `connGraphPoly_eq_treeInversionPoly`: For m at least 1, c_m(X) = (X-1)^(m-1) J_m(X), with J_m the tree inversion enumerator.
9. `connGraphPoly_one`: c_1(X) = 1.
10. `connGraphPoly_two`: c_2(X) = X-1.
11. `connGraphPoly_three`: c_3(X) = (X-1)^2 (X+2).
12. `zeroDiag_potts_formula`: For n at least 1, the zero-diagonal count, multiplied by q^n, as a sum over functions from the index set to the field.
13. `zeroDiagNilpotentCount_eq_eval`: For n at least 1 the zero-diagonal count is the value at q of a polynomial Z_n independent of the field.
14. `zeroDiagPoly_one`: Z_1(X) = 1.
15. `zeroDiagPoly_two`: Z_2(X) = 2X-1.
16. `zeroDiagPoly_three`: Z_3(X) = X^4+4X^3-6X^2+2X.
17. `zeroDiagPoly_four`: Z_4(X) = X^9+4X^7+6X^6-27X^5+23X^4-6X^3.
18. `prescribedDiagPoly_degree_and_monic`: For n at least 3 and zero diagonal sum the counting polynomial is monic of degree (n-1)^2.
19. `zeroDiagPoly_degree_and_monic`: For n at least 3 the zero-diagonal polynomial Z_n is monic of degree (n-1)^2.
20. `prescribedDiagPoly_lowest_coeff`: For n at least 1 and zero diagonal sum X^binom(n-1,2) divides the counting polynomial, and the coefficient of that power is (-1)^(n-1) (n-1)!.
21. `prescribedDiagPoly_spectral_gap`: For n at least 4 and zero diagonal sum the n-3 coefficients below the leading one vanish, and the next one is the number of zero entries of d.
22. `prescribedDiagPoly_eval_one`: For n at least 1 and zero diagonal sum the counting polynomial at X = 1 is 1 if d = 0 and 0 otherwise.
23. `generic_diag_formula`: For n at least 1 and generic d (zero sum, and no proper nonempty subset of zero sum) the count is q^binom(n-1,2) (q-1)^(n-1) J_n(q).
24. `prescribed_diag_subset_invariance`: For n at least 1 the count depends only on q and the zero-sum index sets of d.
25. `prescribed_diag_le_zeroDiag`: For n at least 2 the zero diagonal, and only it, has the largest count.
26. `prescribed_diag_sum_total`: The counts over all diagonals add up to q^(n^2-n).
27. `exists_regular_nilpotent_prescribed_diag`: Over every field, if n is at least 1 and the diagonal sum is zero, a nilpotent matrix with diagonal d and nonzero (n-1)st power exists.
28. `nilpotent_2x2_iff`: Over every field, a 2 by 2 matrix with diagonal (a,-a) and off-diagonal entries b and c is nilpotent exactly when bc = -a^2.
29. `prescribed_diag_literal_formula`: For n at least 1 the count is q^((n^2-3n)/2) times the sum over zero-sum partitions of the products of q c_|C|(q).
30. `no_zeroSumPartition_of_trace_ne_zero`: If the diagonal sum is nonzero, there is no zero-sum set partition.
31. `treeInversionPoly_values`: J_1 = 1, J_2 = 1 and J_3 = X+2.
32. `prescribedDiagPoly_natDegree_leadingCoeff`: For zero diagonal sum the degree is (n-1)^2 for every n at least 1. The leading coefficient is 1, except 2 at n = 2 and d = 0.
33. `prescribedDiagPoly_next_coeff`: For n at least 5 and zero diagonal sum the coefficient of X^((n-1)^2-(n-1)) is -n.
34. `prescribedDiagPoly_order_at_one`: For n at least 1 and zero diagonal sum the counting polynomial vanishes at X = 1 to order exactly n-r, where r is the largest number of blocks of a zero-sum partition, and its leading coefficient there is positive.
35. `generic_diag_formula_connGraph`: For n at least 1 and generic d the count is q^binom(n-1,2) c_n(q).
36. `torusConj_preserves`: Diagonal conjugation preserves the matrices counted.
37. `generic_diag_torus_free`: For generic d only scalars fix a nilpotent matrix with diagonal d, so the projective torus acts freely.
38. `generic_diag_torus_orbit_count`: For n at least 1 and generic d the torus has q^binom(n-1,2) J_n(q) orbits.
39. `prescribed_diag_partition_invariance`: For n at least 1 the count depends only on q and the zero-sum partitions of d.
40. `prescribed_diag_perm_invariance`: Permuting the diagonal does not change the count.
41. `prescribed_diag_smul_invariance`: Scaling the diagonal by a nonzero scalar does not change the count.
42. `prescribed_diag_strict_mono`: For n at least 1, if every zero-sum partition of d is one of d' and d' has at least one more, then the count for d' is strictly larger.
43. `prescribed_diag_ge_generic`: For n at least 1 and zero diagonal sum the count is at least q^binom(n-1,2) (q-1)^(n-1) J_n(q), with equality exactly when d is generic.
44. `nilpotentIdeal_zeros`: For zero diagonal sum, over every extension field, the zeros of (e_2, ..., e_n) are the nilpotent matrices with diagonal d.
45. `nilpotentCoordRing_geometrically_integral`: For n at least 3 and zero diagonal sum the coordinate ring stays a domain after every field extension.
46. `nilpotentCoordRing_dimension`: For n at least 1 and zero diagonal sum the coordinate ring has dimension (n-1)^2 and codimension n-1.
47. `nilpotentCoordRing_smoothLocus`: For n at least 3 and zero diagonal sum the smooth locus is the nonempty locus where the (n-1)st power is nonzero.
48. `two_by_two_zero_diag_two_lines`: For n = 2 and d = 0 the scheme bc = 0 is the union of two lines.
49. `two_by_two_nonzero_diag`: For n = 2 and d = (a,-a) with a nonzero the scheme bc = -a^2 is a smooth, geometrically integral curve isomorphic to the multiplicative group.

## Files

- `Challenge.lean` states the 49 theorems and imports only Mathlib.
- `Solution.lean` imports the proofs.
- `comparator.json` lists 49 theorems in `theorem_names` and no definitions in `definition_names`. The 22 local definition checks are separate from the submitted comparison.
- `NilpotentMatricesPrescribedDiagonalCount/Verify.lean` prints the axioms of the 49 theorems and of the supporting theorems.
- `NilpotentMatricesPrescribedDiagonalCount/Sanity.lean` tests each definition of `Challenge.lean` and gives a witness for the hypotheses of each theorem.
- `NilpotentMatricesPrescribedDiagonalCount/DefinitionTests.lean` tests 9 of the definitions that only the proofs use.

The package uses Lean `v4.35.0` and Mathlib `v4.35.0`.

## Earlier work

The count of all nilpotent matrices is the Fine–Herstein theorem. Hausel, Wong and Wyss ([arXiv:1807.04057](https://arxiv.org/abs/1807.04057)) and Letellier ([arXiv:1408.1433](https://arxiv.org/abs/1408.1433)) give the Fourier transform of the nilpotent cone, whose diagonal case Lemma L2 re-derives. Scott and Sokal ([arXiv:0803.1477](https://arxiv.org/abs/0803.1477)) record the tree-inversion identity, which Lemma L3 reproves, with historical attribution there, and the Potts expansion adapted in M1. Letellier and Rodriguez-Villegas ([arXiv:2611.31602](https://arxiv.org/abs/2611.31602)) give the multiplicative expansion on which M1 is modelled. Fillmore's theorem ([doi:10.1080/00029890.1969.12000162](https://doi.org/10.1080/00029890.1969.12000162)) gives a regular nilpotent matrix with any trace-zero diagonal for n at least two. The Lean proofs do not assume any of these results.

## Prior Work and Antecedents

- **Tamás Hausel, Michael Lennox Wong, and Dimitri Wyss**, *"Arithmetic and metric aspects of open de Rham spaces"* (`https://arxiv.org/abs/1807.04057`) — The proof of Lemma 5.2.1 records the Fourier transform of the nilpotent cone (via Letellier, Theorem 3.6), whose diagonal specialization Lemma L2 uses in M1; L2 re-derives it by block-unitriangular conjugation, proved in Lean as parabolic_fourier_nilpotent.
- **Emmanuel Letellier**, *"DT-invariants of quivers and the Steinberg character of GL_n"* (`https://arxiv.org/abs/1408.1433`) — Theorem 3.6 is the source of the Fourier transform of the nilpotent cone; its diagonal specialization is re-derived by parabolic averaging in Lemma L2 (parabolic_fourier_nilpotent) and used in M1.
- **P. A. Fillmore**, *"On similarity and the diagonal of a matrix"* (`https://doi.org/10.1080/00029890.1969.12000162`) — Fillmore's theorem, as stated on p. 1 of Borobia (arXiv:1704.08037) and of Stasinski (arXiv:2502.11636); the original was not read: a non-scalar matrix over a field is similar to a matrix with any prescribed diagonal of the same trace. Applied to a regular nilpotent Jordan block it gives the existence in exists_regular_nilpotent_prescribed_diag for n at least two, which this package proves by an explicit Hessenberg construction.
- **Alexander D. Scott and Alan D. Sokal**, *"Some variants of the exponential formula, with application to the multivariate Tutte polynomial (alias Potts model)"* (`https://arxiv.org/abs/0803.1477`) — Equation (4.16) gives the identity between connected graphs and tree inversions. The proof of this identity in Section 3.4 of sources/proof.md uses a largest-neighbour depth-first search bijection. In Lean, connGraphPoly_eq_treeInversionPoly proves the identity by strong induction, comparing the two recurrences for m ≥ 2. M1 adapts Scott and Sokal’s Potts expansion over set partitions to the prescribed-diagonal count.
- **Samrith Ram**, *Enumerating matrices with prescribed entries in an adjoint orbit* (https://arxiv.org/abs/2606.27497) treats prescribed columns inside a class.
- **Emmanuel Letellier and Fernando Rodriguez-Villegas**, *"Tensor powers of the Steinberg character of GL_n(F_q), zonotopal algebras, and quiver varieties"* (`https://arxiv.org/abs/2611.31602`) — The spanning-subgraph expansion on pages 21-22 (multiplicative setting, generic torus characters) is the model for M1, its additive transcription at m = 2 extended to arbitrary diagonals, where disconnected spanning subgraphs with zero-sum components survive. It does not count matrices with a prescribed diagonal.
- **William Crawley-Boevey**, *Geometry of the Moment Map for Representations of Quivers* (2001), https://doi.org/10.1023/A:1017558904030 — The companion applies Theorem 1.2 with Setiabrata’s Lemma B.2 in an alternative flag-lift argument for the irreducibility part of A2 (n at least three, trace zero). Lean proves integrality by charts and associated primes and uses no quiver theorem.
- **Linus Setiabrata**, *"Hikita surjectivity for N///T"* (`https://arxiv.org/abs/2410.16217`) — Studies the torus reduction of the zero-diagonal nilpotent matrices over the complex numbers. Its Lemma B.2, with Crawley-Boevey’s Theorem 1.2, gives the companion’s alternative flag-lift argument for the irreducibility part of A2 (n at least three, trace zero); Lean uses the chart argument.
- **Tom Leinster**, *"The probability that an operator is nilpotent"* (`https://arxiv.org/abs/1912.12562`) — Theorem 5 gives a bijective proof of the Fine–Herstein count (Lemma L1); this package proves the count directly by Fitting decomposition (fine_herstein_count).
- **Ting Xue**, *"Nilpotent orbits in the dual of classical Lie algebras in characteristic 2 and the Springer correspondence"* (`https://arxiv.org/abs/0808.2998`) — Counts nilpotent orbits in the dual of classical Lie algebras. It does not fix a diagonal.
- **Pramod N. Achar, Anthony Henderson, and Eric Sommers**, *"Pieces of nilpotent cones for classical groups"* (`https://arxiv.org/abs/1001.4283`) — Compares pieces of the nilpotent cones of classical groups. It does not fix a diagonal.
- **Federico Ardila, Federico Castillo, and Michael Henley**, *"The arithmetic Tutte polynomials of the classical root systems"* (`https://arxiv.org/abs/1305.6621`) — Tutte polynomials of the classical root systems, related to the graph sums used here.
- **Jason Fulman and Robert Guralnick**, *"Enumeration of commuting pairs in Lie algebras over finite fields"* (`https://arxiv.org/abs/1611.05499`) — Counts commuting pairs in Lie algebras over finite fields. It does not fix a diagonal.
- **Federico Ardila**, *"Tutte polynomials of hyperplane arrangements and the finite field method"* (`https://arxiv.org/abs/1710.01424`) — The finite field method for Tutte polynomials.
- **Andrew Dancer, Amihay Hanany, and Frances Kirwan**, *"Symplectic duality and implosions"* (`https://arxiv.org/abs/2004.09620`) — Hyperkähler implosion for the complex nilpotent cone. It has no count over a finite field.
- **Gwyn Bellamy and Tom Gannon**, *"Crepant partial resolutions of the nilpotent cone via Hamiltonian reduction"* (`https://arxiv.org/abs/2608.25994`) — Obtains partial resolutions of the nilpotent cone as Hamiltonian reductions. It does not count matrices with a fixed diagonal.
- **Ofir Gorodetsky**, *"Statistics of entries of matrices from the general linear group over a finite field"* (`https://arxiv.org/abs/2610.29305`) — Counts invertible matrices with prescribed diagonal entries. The matrices are not nilpotent.
- **Keivan Mallahi-Karai, Samrith Ram, and Hadi Salmasian**, *"Counting matrices of prescribed Jordan type in incidence algebras"* (`https://arxiv.org/abs/2611.21451`) — Fourier duality for coordinate subspaces when one of the two consists of nilpotent matrices.
- **Federico Ardila**, *"Computing the Tutte polynomial of a hyperplane arrangement"* (`https://arxiv.org/abs/math/0409211`) — The finite field method for Tutte polynomials.
- **Alan D. Sokal**, *"The multivariate Tutte polynomial (alias Potts model) for graphs and matroids"* (`https://arxiv.org/abs/math/0503607`) — The subgraph expansion of the Potts partition function (Theorem 2.3, equation (2.10)) is the step of the proof of M1 (sources/proof.md, section 3.3) that turns the equal-entry factors into a sum over edges; in Lean prescribed_diag_spanning_subgraph_formula.
- **Tamás Hausel**, *"Betti numbers of holomorphic symplectic quotients via arithmetic Fourier transform"* (`https://arxiv.org/abs/math/0511163`) — Point counts by Fourier transform over finite fields.
- **Kent E. Morrison**, *"Integer sequences and matrices over finite fields"* (`https://arxiv.org/abs/math/0606056`) — Records the count of all nilpotent matrices, without a condition on the diagonal.
- Tanguy Vernet, "Positivity for toric Kac polynomials in higher depth" ([doi:10.1016/j.aim.2026.111355](https://doi.org/10.1016/j.aim.2026.111355)).
- Stefano Giannini, Masoud Kamgarpour, GyeongHyeon Nam, Bailey Whitbread, "Counting points on generic character varieties" ([doi:10.4310/mrl.260612170802](https://doi.org/10.4310/mrl.260612170802)).

## License

Apache 2.0. See `LICENSE`.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
