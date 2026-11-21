import re
blocks = {}
cur = None
for line in open('gen908.out'):
    if re.match(r'^[A-Z0-9]+(\s|$)', line) and not line.startswith('CE'):
        cur = line.split()[0]; blocks[cur] = []
    else:
        blocks[cur].append(line.rstrip('\n'))
B = {k: '\n'.join(v) for k, v in blocks.items()}
src = open('CxSpecWt.tmpl').read()
for k, v in B.items():
    src = src.replace('@' + k + '@', '(' + v + ')')
open('/shared/repos/theory/lean/TDLean/Constructive/CxSpecWt.lean', 'w').write(src)
