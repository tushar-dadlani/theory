"""conv_xicert.py K H W [OUTDIR]: TDLean/Constructive/CxXiCert{K}.lean -> OUTDIR/CXiCert{K}.lean
(OUTDIR defaults to TDLean/PureReal, the place the module was installed; the file must not exist yet)."""
import sys, re, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib'))
from paths import TDLEAN
K, H, W = sys.argv[1:4]
L = TDLEAN
OUTDIR = sys.argv[4] if len(sys.argv) > 4 else f'{L}/PureReal'
s = open(f'{L}/Constructive/CxXiCert{K}.lean').read()
body = s[s.index('-/\n') + 3:]
cen = {'0': '15', '1': '45'}[K]
m = re.search(r'\(`(\d+)` tiles, `(\d+)` hole cells\)', s)
hdr = f'''/-
  TDLean.PureReal.CXiCert{K} -- **H{H}: the certificate of centre {K} (`w₀ = 1/4 + i·{cen}/8`), with no axioms at all**
  (the data of `TDLean.Constructive.CxXiCert{K}`, generated there by `scripts/gen_xicert.py`, with the denominators
  `2^100` written out): the coefficient table of the polynomial model with its kernel check (`C.tabC{K}_ok`), the model
  error bound (`C.EbC{K}_ok`), and the quadtree of {m.group(1)} tiles and {m.group(2)} hole cells covering `|Re u| ≤ 1/4`,
  `|Im u| ≤ 2`, so that every such `u` has `‖ξ(2(w₀ + u))‖ ≥ m > 0` or lies within `hR + η` of the zero
  (**`C.cover{K}`**).

  Guards: `TDLean/Audit/PureRealWave{W}.lean` (every headline: "does not depend on any axioms").
-/
'''
body = body.replace('import TDLean.Constructive.CxXiCover\n', 'import TDLean.PureReal.CXiCover\n')
body = body.replace('namespace TDLean.Constructive', 'namespace TDLean.PureReal').replace('end TDLean.Constructive', 'end TDLean.PureReal')
body = body.replace('open Q\n', 'open Q (invSucc)\nopen R (qn)\n', 1)
body = body.replace('namespace Cx\n', 'namespace C\n').replace('end Cx\n', 'end C\n')
body = body.replace('2 ^ 100', str(2 ** 100))
body = re.sub(r'\{u : Cx\}', '{u : C}', body)
body = re.sub(r'\bnorm \(', 'n1 (', body)
assert '^' not in body.replace('2 ^ 100', ''), [l for l in body.split('\n') if '^' in l][:3]
out = f'{OUTDIR}/CXiCert{K}.lean'
assert not os.path.exists(out)
open(out, 'w').write(hdr + body)
print('ok', out)
