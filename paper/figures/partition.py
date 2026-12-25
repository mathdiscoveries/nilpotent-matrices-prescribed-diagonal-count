"""Draw the three allowed block patterns for (1, 2, 2, 1) modulo three."""
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont

im = Image.new('RGB', (2400, 620), 'white')
draw = ImageDraw.Draw(im)
font = ImageFont.truetype('/System/Library/Fonts/Supplemental/Arial Bold.ttf',
                          62)
ink = '#17334a'
teal = '#006e68'
ochre = '#a74716'
for k, (edges, label) in enumerate([
        ([(0, 1), (1, 3), (3, 2)], 'One block'),
        ([(0, 1), (2, 3)], 'Rows'),
        ([(0, 2), (1, 3)], 'Columns')]):
    cx = 400 + 800 * k
    draw.rounded_rectangle((cx-388, 10, cx+388, 610), 40, fill='#eff5f7')
    points = [(cx+x, y) for y in (118, 376) for x in (-185, 185)]
    colors = {}
    for j, (a, b) in enumerate(edges):
        color = ochre if k and j else teal
        draw.line([points[a], points[b]], fill=color, width=22)
        colors[a] = colors[b] = color
    for i, (x, y) in enumerate(points):
        draw.ellipse((x-71, y-71, x+71, y+71), fill=colors[i])
        draw.text((x, y-2), '1221'[i], font=font, anchor='mm', fill='white')
    draw.text((cx, 525), label, font=font, anchor='mm', fill=ink)
im.save(Path(__file__).with_name('hero.png'))
