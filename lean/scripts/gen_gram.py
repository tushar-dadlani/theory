"""Gram-point certificate generator (W594): gen_gram.py N NAME OUTDIR — the Gram point g_N (theta(g) = N pi) near its
Newton solution, a phase datum at the rational g, and the module with `GramNear N g eps`."""
import sys, math
from fractions import Fraction as F
from decimal import Decimal, getcontext
getcontext().prec = 60
PI = Decimal('3.14159265358979323846264338327950288419716939937510582097494459')
P = 80; D2 = 2**P
def rdn(x): return F(math.floor(x * D2), D2)
def rup(x): return F(-math.floor(-x * D2), D2)
def dec2frac(d): return F(str(d))
def qlit(fr):
    fr = F(fr)
    if fr.denominator == D2: return f"dy ({fr.numerator})" if fr.numerator < 0 else f"dy {fr.numerator}"
    return f"⟨{fr.numerator}, {fr.denominator}, by decide⟩"
def atan_dec(x):
    if abs(x) > 1: return PI/2 - atan_dec(1/x)
    s = Decimal(0); term = x; k = 0
    while abs(term) > Decimal(10)**-55:
        s += term/(2*k+1); k += 1; term = -term*x*x
    return s
def theta0(tD):
    return -(tD/2)*PI.ln() + (Decimal('0.25')-Decimal('0.5'))*atan_dec(2*tD) + (tD/2)*Decimal('0.5')*(Decimal(1)/16 + tD*tD/4).ln() - tD/2
N = int(sys.argv[1]); name = sys.argv[2]; out = sys.argv[3]
target = N*PI
# Newton for theta0(g) = N pi, start from the inverse of the leading term
tD = Decimal(2*math.pi) * Decimal(math.exp(1 + (N*math.pi + math.pi/8) / (N*math.pi) * 0)) # placeholder start
tD = Decimal(1000)
for _ in range(60):
    f = theta0(tD) - target
    df = (theta0(tD + Decimal('0.001')) - theta0(tD - Decimal('0.001'))) / Decimal('0.002')
    tD = tD - f/df
g = F(str(tD.quantize(Decimal('0.0000001'))))
T = g; tD = Decimal(T.numerator)/Decimal(T.denominator)
resid = theta0(tD) - target
# phase datum at g (as rsgen)
eps = F(1, 10**15)
lpi = dec2frac(PI.ln()); ap = rdn(lpi - eps); bp = rup(lpi + eps)
v = F(1,16) + T*T/4
lv = dec2frac(Decimal(v.numerator).ln() - Decimal(v.denominator).ln()); al = rdn(lv - eps); bl = rup(lv + eps)
u = 1/(2*T)
ud = Decimal(u.numerator)/Decimal(u.denominator)
gs = Decimal(0); term = ud; k = 0
while abs(term) > Decimal(10)**-50:
    gs += term/(2*k+1); k += 1; term = -term*ud*ud
gam = rdn(dec2frac(gs))
Yp = math.floor(T/2) - 1
rhoBd = (1/12)*((Yp+2)/Yp**2 + 1/Yp)
epsG = F(math.ceil((rhoBd + abs(float(resid)) + 1e-9) * 1.05 * 10**7), 10**7)
def cq(fr): fr = F(fr); return f"⟨{fr.numerator}, {fr.denominator}, by decide⟩"
L = [f"""/-
  TDLean.Constructive.{name} -- **the Gram point `g_{N}` near height `{float(g):.2f}`** (W594 instance): `θ(g) = {N}π` to within
  `ε = {float(epsG):.2e}` at the rational `g = {g}` (`Cx.GramNear`), from a phase datum at `g` (`Cx.gram_near_of`; the width is the
  Stirling remainder bound `rhoBd` of the phase box, the Newton residual of `θ₀(g) − {N}π` is `{float(resid):.1e}`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThetaRS

namespace TDLean.Constructive

open Q

namespace Cx

set_option Elab.async false
set_option maxRecDepth 100000

/-- The rational Gram abscissa. -/
abbrev g{name} : Q := {cq(g)}
/-- `ε`. -/
abbrev eps{name} : Q := {cq(epsG)}

/-- The phase datum at `g`. -/
def ph{name} : PhaseD := ⟨{qlit(ap)}, {qlit(bp)}, {qlit(v)}, {qlit(al)}, {qlit(bl)}, {qlit(u)}, {qlit(gam)}, {Yp}⟩

theorem ph{name}_ok : phOK g{name} ph{name} = true := by decide +kernel

/-- **`|θ(g) − {N}π| ≤ ε`**: `g ≈ {float(g):.4f}` is the Gram point `g_{N}` to within the Stirling remainder. -/
theorem gram{name} : GramNear {N} g{name} eps{name} :=
  gram_near_of ph{name} ph{name}_ok (by decide +kernel) (by decide +kernel)

end Cx

end TDLean.Constructive
"""]
open(f"{out}/{name}.lean", 'w').write("".join(L))
print(f"N={N} g={g} ({float(g):.7f}) resid={float(resid):.3e} Yp={Yp} rhoBd={rhoBd:.3e} eps={float(epsG):.3e}")
