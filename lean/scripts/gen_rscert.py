"""Riemann-Siegel certificate generator (W592): gen_rscert.py T NAME OUTDIR [phi] [--cps F1] [--boxes F2]
Pass 1 (no files) writes OUTDIR/NAME_eval1.lean: the datum without checkpoints + #eval of the checkpoint disks (CPS lines).
Pass 2 (--cps NAME_eval1.out) writes OUTDIR/NAME_eval2.lean: the datum with checkpoints + #eval of the boxes, tail, rsI.
Pass 3 (--cps ... --boxes NAME_eval2.out) writes the module OUTDIR/NAME.lean (one kernel call per term and per segment).
"""
import sys, math, os, subprocess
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
def cq(fr):
    fr = F(fr); return f"⟨{fr.numerator}, {fr.denominator}, by decide⟩"

T = F(sys.argv[1]); name = sys.argv[2]; out = sys.argv[3]
phi = F(sys.argv[4]) if len(sys.argv) > 4 and not sys.argv[4].startswith('--') else None
boxes_file = None; cps_file = None
if '--boxes' in sys.argv: boxes_file = sys.argv[sys.argv.index('--boxes') + 1]
if '--cps' in sys.argv: cps_file = sys.argv[sys.argv.index('--cps') + 1]
SEG = 100  # steps per kernel call
tf = float(T)
# ---- the angle: phi = pi/2 - c/t with c = pi (cos phi ~ pi/t), rounded to 1e-6
if phi is None:
    phi = F(round(math.pi/2 - math.pi/tf, 6)).limit_denominator(10**6)
phif = float(phi)
cosphi = math.cos(phif); sinphi = math.sin(phif)
# ---- phase datum (as genph.py)
eps = F(1, 10**15)
lpi = dec2frac(PI.ln()); ap = rdn(lpi - eps); bp = rup(lpi + eps)
v = F(1,16) + T*T/4
lv = dec2frac(Decimal(v.numerator).ln() - Decimal(v.denominator).ln()); al = rdn(lv - eps); bl = rup(lv + eps)
u = 1/(2*T)
ud = Decimal(u.numerator)/Decimal(u.denominator)
g = Decimal(0); term = ud; k = 0
while abs(term) > Decimal(10)**-50:
    g += term/(2*k+1); k += 1; term = -term*ud*ud
gam = rdn(dec2frac(g))
Yp = math.floor(T/2) - 1
# B(t) reference (without Im rho), high precision
tD = Decimal(T.numerator)/Decimal(T.denominator)
def atan_dec(x):
    # arctan via series for |x| small, else arctan x = pi/2 - arctan(1/x)
    if abs(x) > 1:
        return PI/2 - atan_dec(1/x)
    s = Decimal(0); term = x; k = 0
    while abs(term) > Decimal(10)**-55:
        s += term/(2*k+1); k += 1; term = -term*x*x
    return s
B = -(tD/2)*PI.ln() + (Decimal('0.25')-Decimal('0.5'))*atan_dec(2*tD) + (tD/2)*Decimal('0.5')*(Decimal(1)/16 + tD*tD/4).ln() - tD/2
Bf = float(B)
# ---- terms
a = math.sqrt(tf/(2*math.pi))
N = 1
while True:
    rho = float(F(3141592653589793238, 10**18)) * (cosphi - 1e-9)
    if 2304*4*math.exp(-rho*(N+2)**2) < 1e-8 and rho*(N+2)**2 >= 1: break
    N += 1
jtail = 1
while 1/(jtail+1) > 2*rho*(N+2): jtail += 1
absw = math.hypot(0.25, tf/2)
MT = 7.0
def period_count(arg):
    """k with arg - 2 pi k in [0.4, 6.6]; arg >= 0."""
    k = math.floor(arg/(2*math.pi))
    r = arg - 2*math.pi*k
    if r < 0.4: k -= 1
    return max(k, 0)
terms = []
def kum_K(lam):
    prod = 48.0; K = 0
    while prod >= 1e-9:
        prod *= lam/math.hypot(0.25+K, tf/2); K += 1
        if K > 8000: return None
    return max(K, 1)
def asy_K(lam, relam):
    prod = 48.0*math.exp(-relam); K = 0
    while prod >= 1e-9:
        r = math.hypot(0.25-(K+1), tf/2)/lam
        if r >= 0.999: return None
        prod *= r; K += 1
    return max(K, 2)
for n in range(N+1):
    lam = math.pi*(n+1)**2
    KA = asy_K(lam, lam*cosphi)
    KK = kum_K(lam)
    kum = KA is None
    if kum and KK is None: raise SystemExit(f"term {n}: no method")
    kE = period_count(lam*sinphi)
    l_n = Decimal(n+1).ln()
    l1 = F(str(l_n - Decimal(10)**-10)).limit_denominator(10**12); l2 = F(str(l_n + Decimal(10)**-10)).limit_denominator(10**12)
    if n == 0: l1 = F(0)  # log 1 = 0 exactly; expOK needs a nonnegative argument
    if kum:
        K = KK
        iw = []
        for k in range(K):
            wr = F(1,4) + k; wi = T/2; d = wr*wr + wi*wi
            iw.append((wr/d, -wi/d))
        imexp = Bf - phif/4 - tf*math.log(n+1)
        negM = imexp < 0
        kM = period_count(abs(imexp))
        terms.append(dict(kum=True, K=K, kE=kE, kM=kM, negM=negM, l1=l1, l2=l2, iw=iw))
    else:
        terms.append(dict(kum=False, K=KA, kE=kE, kM=0, negM=False, l1=l1, l2=l2, iw=[]))
for d in terms:
    d['L'] = SEG; d['J'] = -(-d['K'] // SEG); d['cps'] = []
# ---- the arc parameters (cosLow_of / boxLow_of): m, K_arc, b, Kk
gap_arc = math.pi/2 - phif                      # the room between phi and pi/2
m_arc = max(3999, 2 * math.ceil(16 / gap_arc / 1000) * 1000 - 1)   # 4/(m+1) <= gap/4 roughly
Karc = math.ceil(phi * (4*m_arc + 4)) - 1          # phi <= yK m (Karc+1) = (Karc+1)/(4m+4)
yK = F(Karc + 1, 4*m_arc + 4)
b_arc = F(math.ceil(float(yK + F(4, m_arc + 1)) * 10**6), 10**6)
Kk = math.ceil(1 / (math.exp(-1) * math.cos(float(b_arc)) * 0.995))
# ---- checkpoints from pass 1
cps = {}
if cps_file is not None:
    for raw in open(cps_file):
      for line in raw.strip().strip('"').split("\\n"):
        line = line.strip()
        if line.startswith("CPS "):
            p = line.split(); n = int(p[1]); j = int(p[2]); nums = list(map(int, p[3:]))
            if j == 0:  # the initial disk must contain itself under dkSub: widen the radius by 2^-40
                r = F(nums[4], nums[5]) + F(1, 2**40); nums = nums[:4] + [r.numerator, r.denominator]
            cps.setdefault(n, {})[j] = nums
    for n, d in enumerate(terms):
        d['cps'] = [cps[n][j] for j in range(d['J'] + 1)]
nm = name
def _theta(t):
    return t/2*math.log(t/(2*math.pi)) - t/2 - math.pi/8 + 1/(48*t) + 7/(5760*t**3)
def _Z(t):
    a_ = math.sqrt(t/(2*math.pi)); N_ = int(a_); p_ = a_-N_
    s_ = sum(math.cos(_theta(t)-t*math.log(n))/math.sqrt(n) for n in range(1,N_+1))
    C0 = math.cos(2*math.pi*(p_*p_-p_-1/16))/math.cos(2*math.pi*p_)
    return 2*s_ + (-1)**(N_-1)*a_**(-0.5)*C0
ZREF = f"{_Z(tf):+.3f}"
def dsk_lit(nums):
    a1,b1,a2,b2,r1,r2 = nums
    return f"(({qlit(F(a1,b1))}, {qlit(F(a2,b2))}), {qlit(F(r1,r2))})"
def rst_lit(d, box):
    iwl = "[" + ", ".join(f"({cq(x)}, {cq(y)})" for (x,y) in d['iw']) + "]"
    cpl = "[" + ", ".join(dsk_lit(c) for c in d['cps']) + "]"
    return f"⟨{'true' if d['kum'] else 'false'}, {d['K']}, {d['kE']}, {d['kM']}, {'true' if d['negM'] else 'false'}, {cq(d['l1'])}, {cq(d['l2'])}, {iwl}, {d['L']}, {cpl}, {box}⟩"
hdr = (f"import TDLean.Constructive.CxRSAngle\nimport TDLean.Constructive.CxStirConst1000\n\nnamespace TDLean.Constructive\n\nopen Q\n\nnamespace Cx\n\n"
       "set_option Elab.async false\nset_option linter.style.longLine false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n"
       f"abbrev t{nm} : Q := {cq(T)}\nabbrev φ{nm} : Q := {cq(phi)}\n\n/-- The phase datum at `t`. -/\ndef ph{nm} : PhaseD := ⟨{qlit(ap)}, {qlit(bp)}, {qlit(v)}, {qlit(al)}, {qlit(bl)}, {qlit(u)}, {qlit(gam)}, {Yp}⟩\n"
       f"abbrev cI{nm} : Q × Q := (⟨25064, 10000, by decide⟩, ⟨25073, 10000, by decide⟩)\n")
if cps_file is None:
    # pass 1: checkpoints
    L = [hdr.replace("import TDLean.Constructive.CxRSAngle\n", "import TDLean.Constructive.CxRSCert\n")]
    for n, d in enumerate(terms):
        L.append(f"def rsd{nm}_{n} : RST := {rst_lit(d, 'zb0')}")
    L.append("")
    L.append("def cpsStr (n : Nat) (l : List Dsk) : String := String.intercalate \"\\n\" ((List.range l.length).map fun j => " +
             "let d := l.getD j dk0; s!\"CPS {n} {j} {d.1.1.num} {d.1.1.den} {d.1.2.num} {d.1.2.den} {d.2.num} {d.2.den}\")")
    for n, d in enumerate(terms):
        L.append(f"#eval cpsStr {n} (dkCps (rsStep t{nm} φ{nm} {n} rsd{nm}_{n}) {d['K']} {d['L']} (rsInit φ{nm} {n} rsd{nm}_{n}) {d['J']})")
    L.append("\nend Cx\n\nend TDLean.Constructive")
    open(f"{out}/{nm}_eval1.lean", 'w').write("\n".join(L) + "\n")
    print(f"t={T} phi={phi} ({phif:.6f}, cos={cosphi:.6e}) a={a:.3f} N={N} j={jtail} B={Bf:.9f} terms: " +
          " ".join(f"{n}:{'K' if d['kum'] else 'A'}{d['K']}/{d['J']}" for n, d in enumerate(terms)))
    print(f"arc: m={m_arc} K={Karc} yK={float(yK):.7f} b={b_arc} ({float(b_arc):.6f}) Kk={Kk}; segments total {sum(d['J'] for d in terms)}")
elif boxes_file is None:
    # pass 2: boxes, tail, rsI
    L = [hdr.replace("import TDLean.Constructive.CxRSAngle\n", "import TDLean.Constructive.CxRSCert\n")]
    for n, d in enumerate(terms):
        L.append(f"def rsd{nm}_{n} : RST := {rst_lit(d, 'zb0')}")
    L.append("")
    for n, d in enumerate(terms):
        L.append(f"#eval (fun b : ZBox => s!\"BOX {n} {{b.1.1.num}} {{b.1.1.den}} {{b.1.2.num}} {{b.1.2.den}} {{b.2.1.num}} {{b.2.1.den}} {{b.2.2.num}} {{b.2.2.den}}\") (rsTermBox t{nm} φ{nm} ph{nm} cI{nm} {n} rsd{nm}_{n})")
    L.append(f"#eval s!\"TAIL {{(tailE φ{nm} {N} {jtail}).num}} {{(tailE φ{nm} {N} {jtail}).den}}\"")
    L.append(f"#eval (fun b : Q × Q => s!\"CPHI {{b.1.num}} {{b.1.den}} {{b.2.num}} {{b.2.den}}\") (cφI φ{nm})")
    L.append("\nend Cx\n\nend TDLean.Constructive")
    open(f"{out}/{nm}_eval2.lean", 'w').write("\n".join(L) + "\n")
    print("eval2 written")
else:
    boxes = {}
    tail = None; cphi = None
    for line in open(boxes_file):
        line = line.strip().strip('"')
        if line.startswith("BOX "):
            p = line.split(); n = int(p[1]); nums = list(map(int, p[2:]))
            boxes[n] = nums
        elif line.startswith("TAIL "):
            p = line.split(); tail = (int(p[1]), int(p[2]))
        elif line.startswith("CPHI "):
            p = line.split(); cphi = p[1:]
    def boxlit(nums):
        a1,b1,a2,b2,c1,d1,c2,d2 = nums
        return f"((⟨{a1}, {b1}, by decide⟩, ⟨{a2}, {b2}, by decide⟩), (⟨{c1}, {d1}, by decide⟩, ⟨{c2}, {d2}, by decide⟩))"
    # the sign from the boxes (float): rsB = -p 2 Re(e^{i phi/4} S) + Re(w e^{-i phi/4} - (w-1/2) e^{i phi/4})
    Sre = sum((F(boxes[n][0],boxes[n][1]) + F(boxes[n][2],boxes[n][3]))/2 for n in boxes)
    Sim = sum((F(boxes[n][4],boxes[n][5]) + F(boxes[n][6],boxes[n][7]))/2 for n in boxes)
    q = phif/4; p_t = 1/8 + tf*tf/2
    rsB = -p_t*2*(math.cos(q)*float(Sre) - math.sin(q)*float(Sim)) + (0.25*math.cos(q) + tf/2*math.sin(q)) - (-0.25*math.cos(q) - tf/2*math.sin(q))
    neg = rsB < 0
    nseg = sum(d['J'] for d in terms)
    L = [f"/-\n  TDLean.Constructive.{nm} -- **the Riemann–Siegel certificate at `t = {T}`** (W592 instance): `Ξ({float(T)}) {'≤' if neg else '≥'} 0`\n"
         f"  (`Z({float(T)}) {'>' if neg else '<'} 0`, as `Ξ(t) = −½(¼ + t²) π^{{−1/4}} |Γ(¼ + it/2)| Z(t)`) from `{N+1}` ray integrals (`Cx.rs_xi_sign`),\n"
         f"  `φ = {float(phi)}`, Kummer's chain for the `{sum(1 for d in terms if d['kum'])}` terms below `√(t/2π) ≈ {a:.2f}` and the asymptotic chain\n"
         f"  above, in Euclidean disks with checkpoints every `{SEG}` steps: `{N+1}` term checks and `{nseg}` segment checks, one kernel\n"
         f"  call each; the arc hypotheses `CosLow`/`BoxLow` from `cosLow_of`/`boxLow_of` (`m = {m_arc}`, `b = {b_arc}`, `Kk = {Kk}`).\n\n  Nothing here uses `Classical.choice`.\n-/", hdr]
    L.append(f"abbrev b{nm} : Q := {cq(b_arc)}\n")
    for n, d in enumerate(terms):
        L.append(f"def rsd{nm}_{n} : RST := {rst_lit(d, boxlit(boxes[n]))}")
    L.append(f"\ndef rs{nm} : RSD := ⟨t{nm}, φ{nm}, ph{nm}, {N}, [{', '.join(f'rsd{nm}_{n}' for n in range(N+1))}], {jtail}⟩\n")
    for n in range(N+1):
        L.append(f"theorem rsT{nm}_{n} : rsTermOK t{nm} φ{nm} ph{nm} cI{nm} {n} ((rs{nm}).terms.getD {n} rst0) = true := by decide +kernel")
    L.append("")
    for n, d in enumerate(terms):
        for j in range(d['J']):
            L.append(f"theorem rsS{nm}_{n}_{j} : rsSegOK t{nm} φ{nm} {n} ((rs{nm}).terms.getD {n} rst0) {j} = true := by decide +kernel")
    L.append(f"\ntheorem rsTerms{nm} : RSDTerms rs{nm} cI{nm}")
    for n in range(N+1):
        L.append(f"  | {n}, _ => rsT{nm}_{n}")
    L.append(f"  | n + {N+1}, h => absurd h (by show ¬ (n + {N+1} ≤ {N}); omega)\n")
    L.append(f"theorem rsSegs{nm} : RSDSegs rs{nm}")
    for n, d in enumerate(terms):
        for j in range(d['J']):
            L.append(f"  | {n}, _, {j}, _ => rsS{nm}_{n}_{j}")
        L.append(f"  | {n}, _, j + {d['J']}, h => absurd h (Nat.not_lt.mpr (Nat.le_trans (by decide : segCount ((rs{nm}).terms.getD {n} rst0) ≤ {d['J']}) (Nat.le_add_left {d['J']} j)))")
    L.append(f"  | n + {N+1}, h, _, _ => absurd h (by show ¬ (n + {N+1} ≤ {N}); omega)\n")
    L.append(f"theorem rsOK{nm} : rsOK rs{nm} = true := by decide +kernel\n")
    sign_stmt = f"R.Le (RXi (R.ofQ t{nm})) (R.ofQ 0)" if neg else f"R.Le (R.ofQ 0) (RXi (R.ofQ t{nm}))"
    L.append(f"/-- **`Ξ({float(T)}) {'≤' if neg else '≥'} 0`** (reference `Z({float(T)}) ≈ {ZREF}`). -/")
    L.append(f"theorem rsSign{nm} : {sign_stmt} :=")
    L.append(f"  (rs_xi_sign rs{nm} (cI := cI{nm}) stir_bracket rsOK{nm} rsTerms{nm} rsSegs{nm}")
    L.append(f"    (cosLow_of (Kk := {Kk}) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel)")
    L.append(f"    (boxLow_of (b := b{nm}) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)")
    L.append(f"      (by decide +kernel) (by decide +kernel))")
    L.append(f"    (by decide +kernel) (Bb := 2) (by decide +kernel) (m := {m_arc}) (by decide +kernel) (K := {Karc}) (by decide +kernel)")
    L.append(f"    (by decide +kernel) (by decide +kernel) (by decide +kernel)).{'2' if neg else '1'} (by decide +kernel)\n")
    L.append("end Cx\n\nend TDLean.Constructive")
    open(f"{out}/{nm}.lean", 'w').write("\n".join(L) + "\n")
    print(f"module written; tail = {tail and float(F(*tail)):.3e}; rsB (float, centres) = {rsB:.4e} -> Xi {'<=' if neg else '>='} 0; segments {nseg}")
