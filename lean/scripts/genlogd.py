#!/usr/bin/env python3
"""W780: certificates of the logarithmic derivative of xi on the right and top edges of the rectangle r515
(the conditions RQ515, TQ515 of CxRolle515), on top of TDLean.Constructive.CxXiLogdBox.

Roots: one expansion `Cx.ZT` of (s-1) zeta(s) about a centre, valid on a rectangle (`Cx.XRoot`).
Leaves: segments of w = s/2 checked against a root by one kernel call (`Cx.xlReOK` / `Cx.xlImOK`).
Lean `#eval` (untrusted) finds the data; the kernel checks are separate modules.

usage:
  genlogd.py [--out OUT] list                 the planned roots
  genlogd.py [--out OUT] plan [NAME ...]      evaluate the roots (untrusted), choose the error bound and the leaves, write modules
  genlogd.py [--out OUT] check [NAME ...]     kernel-check the modules one at a time into the scratch root OUT/.chk
Output: OUT (default $GENLOGD_OUT, else lean/.lake/gen/logd; NOT the source tree):
  CxZExpDL_<R>.lean  data of the expansion of root R (no theorem)
  CxZExpL_<R>.lean   its term checks, one `decide +kernel` per term
  CxXiLd_<R>.lean    the root (`Cx.XRoot`), its leaves, and the bound of xi'/xi on the segment of the root
Nothing here proves RH."""
import sys, math, os, json, time
from fractions import Fraction as F
from decimal import Decimal, getcontext
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gentile import rdn, rup, dec2frac, qlit, PI, FTR
from genband import run_lean
from genband4 import Exp, HDR4, HDRD
import paths   # lib/paths.py, put on sys.path by gentile
getcontext().prec = 60
sys.set_int_max_str_digits(0)
OUT = os.environ.get('GENLOGD_OUT') or paths.scratch('logd')
CHK = os.path.join(OUT, '.chk')

def set_out(d):
    """Set the output directory OUT (and the scratch root OUT/.chk)."""
    global OUT, CHK
    OUT = d; CHK = os.path.join(OUT, '.chk')
M = 31
HDRL = ("import TDLean.Constructive.CxXiLogdBox\n\nnamespace TDLean.Constructive\n\nopen Q\n\nnamespace Cx\n\n"
        "set_option Elab.async false\nset_option linter.style.longLine false\nset_option maxRecDepth 20000\n")
YTOP = "⟨103, 4, by decide⟩"

def dbR(m): return F(4, m + 1) + F(2, 32 * m + 32)
RHO = dbR(M)
def P(q): return "(%s)" % qlit(F(q))
def g12(n): return "(⟨%d, 4096, by decide⟩ : Q)" % n if n else "(0 : Q)"

class Root(Exp):
    """An expansion about (c1, c2), checked on [s1, s2] x [t1, t2] (t1 = 0 = c2 for a real centre)."""
    def __init__(self, nm, s1, s2, t1, t2, c1, c2, N0, K):
        self.nm, self.s1, self.s2, self.t1, self.t2 = nm, F(s1), F(s2), F(t1), F(t2)
        s1, s2, t1, t2 = self.s1, self.s2, self.t1, self.t2
        self.c1 = c1 = F(c1); self.c2 = c2 = F(c2)
        assert 0 <= s1 < s2 and 0 <= t1 < t2 and c1 >= 0 and c2 >= 0
        self.S = S = max(1, math.ceil(s2 + t2)); self.N0 = N0; assert N0 >= S
        qpiU2 = F(1570796326794896620, 10**18); qpiL2 = F(1570796326794896619, 10**18)
        tpU = 4 * qpiU2; tpL = 4 * qpiL2
        eps = F(1, 10**15); epsp = F(1, 10**14)
        rows = []
        for n in range(N0 + 2):
            if n == 0: l = Decimal(0); l1 = F(0); l2 = rup(eps)
            else:
                l = Decimal(n + 1).ln(); lf = dec2frac(l); l1 = rdn(lf - eps); l2 = rup(lf + eps)
            k = math.floor(c2 * dec2frac(l) / dec2frac(2 * PI))
            if c2 * l1 - k * tpU < 0: k -= 1
            k = max(k, 0)
            y1 = c2 * l1 - k * tpU; y2 = c2 * l2 - k * tpL
            assert 0 <= y1 <= y2 <= 7, (n, float(y1), float(y2))
            pw = dec2frac((-l * Decimal(c1.numerator) / Decimal(c1.denominator)).exp())
            rows.append((l1, l2, k, rdn(pw * (1 - epsp)), rup(pw * (1 + epsp))))
        self.rows = rows
        l2top = rows[N0 + 1][1]
        self.dd = dd = max(c1 - s1, s2 - c1) + max(c2 - t1, t2 - c2)
        x = dd * l2top
        m = max(0, -math.floor(math.log2(float(x)))) + 8
        self.xm = F(-math.floor(-x * 2**m), 2**m)
        self.K = K; self.P = None; self.R = None; self.bs = None; self.hl = None

def kfor(xm, H, tol):
    K = 1
    while H * xm ** (K + 1) / math.factorial(K + 1) * math.exp(xm) > tol and K < 60: K += 1
    return K

def plan():
    ps = [dict(nm='R0', kind='sym', lo=F(0), hi=F(3, 4))]
    i = 1; lo = F(3, 4)
    while lo < F(103, 2):
        hi = min(lo + F(3, 2), F(103, 2))
        ps.append(dict(nm=f"R{i}", kind='re', lo=lo, hi=hi)); lo = hi; i += 1
    ps.append(dict(nm='TL', kind='top', lo=F(1, 2), hi=F(5, 4)))
    ps.append(dict(nm='TR', kind='top', lo=F(5, 4), hi=F(2)))
    return ps

def n0guess(p):
    if p['kind'] == 'top': return 448 if p['nm'] == 'TL' else 160
    hi = float(p['hi'])
    return max(math.ceil(2 + 2 * float(RHO) + hi), math.ceil(1.25 * hi) + 18)

def mkroot(p, N0):
    nm, lo, hi = p['nm'], p['lo'], p['hi']
    if p['kind'] == 'sym':
        g = (2 - RHO, 2 + RHO, F(0), hi + RHO, F(2), F(0)); t1x = -(hi + RHO)
    elif p['kind'] == 're':
        g = (2 - RHO, 2 + RHO, lo - RHO, hi + RHO, F(2), (lo + hi) / 2); t1x = lo - RHO
    else:
        tt = F(103, 2)
        g = (lo - RHO, hi + RHO, tt - RHO, tt + RHO, (lo + hi) / 2, tt); t1x = tt - RHO
    r = Root(nm, *g, N0, 1)
    H = (float(r.t2) + 3) * sum(2 * (n + 1) ** (-float(r.c1)) for n in range(N0 + 2))
    tol = 2e-5 if p['kind'] == 'top' else 2e-9 * (1 + float(r.t2)) ** 2
    r.K = kfor(float(r.xm), H, tol)
    r.kind = p['kind']; r.t1x = t1x; r.lo = lo; r.hi = hi
    return r

def sigL(r): return F(1, 4) if r.kind == 'top' else F(1)
def y0(r): return r.c2
def rect(r): nm = r.nm; return f"sa{nm} sb{nm} {P(r.t1x) if r.kind == 'sym' else 'ta' + nm} tb{nm}"
def xrs(r, A):
    return (f"xrSymOK 1 {P(0)} zt{r.nm} {A} {rect(r)}" if r.kind == 'sym'
            else f"xrOK {P(sigL(r))} {P(y0(r))} zt{r.nm} {A} {rect(r)}")

SEL = """
def mk12 (n : Int) : Q := ⟨n, 4096, by decide⟩
def cLogS : Q := ⟨5707, 1000, by decide⟩
def yTop : Q := ⟨103, 4, by decide⟩
#eval show IO Unit from do
  let T := zt{nm}
  let e := ztErr4 {args}
  let mut a := 22
  while a > 1 && !(decide (Q.Le e (invSucc (2 ^ a - 1)))) do a := a - 1
  let A := 2 ^ a - 1
  IO.println s!"ASEL {nm} {{a}} {{{xr}}}"
  let mut y : Int := {ya}
  let mut h : Int := {yb} - {ya}
  let mut fuel := 4000
  let showq := (fun q : Q => s!"{{q.num}} {{q.den}}")
  while fuel > 0 && y < {yb} do
    fuel := fuel - 1
    let b := if y + h < {yb} then y + h else {yb}
"""
SELRE = """    let wb : ZBox := (((1 : Q), (1 : Q)), (mk12 y, mk12 b))
    let pl := rdn 20 (psiReLow 40 1 1 (mk12 y) cLogS 300 295 0 435)
    if xlReOK T 31 A 1 54 1 63 wb {rect} 1 1 (mk12 y) pl then
      let G := xlG T A (zbAdd wb wb)
      let v := (xlB wb G (xlD T 31 A (zbAdd wb wb))).1.1 + (pl + -lpiS)
      IO.println ("LEAF {nm} " ++ toString y ++ " " ++ toString b ++ " " ++ showq pl ++ " " ++ showq v ++ " " ++ showq (boxLow G))
      y := b; h := h * 2
    else
      if h ≤ 1 then
        IO.println ("FAIL {nm} " ++ toString y)
        fuel := 0
      else h := h / 2
"""
SELIM = """    let wb : ZBox := ((mk12 y, mk12 b), (yTop, yTop))
    if xlImOK T 31 A 1 54 0 63 wb {rect} (invSucc 3) 1 yTop yTop 1 then
      let G := xlG T A (zbAdd wb wb)
      let v := (xlB wb G (xlD T 31 A (zbAdd wb wb))).2.1 + (1 + -0)
      IO.println ("LEAF {nm} " ++ toString y ++ " " ++ toString b ++ " 1 1 " ++ showq v ++ " " ++ showq (boxLow G))
      y := b; h := h * 2
    else
      if h ≤ 1 then
        IO.println ("FAIL {nm} " ++ toString y)
        fuel := 0
      else h := h / 2
"""

def evaluate(r):
    """Untrusted: the data of the expansion, the error exponent a (A = 2^a - 1), the root test, the leaves."""
    nm = r.nm
    ya = int(r.lo / 2 * 4096); yb = int(r.hi / 2 * 4096)
    assert F(ya, 4096) == r.lo / 2 and F(yb, 4096) == r.hi / 2
    sel = (SEL.format(nm=nm, args=r.args, xr=xrs(r, 'A'), ya=ya, yb=yb)
           + (SELIM if r.kind == 'top' else SELRE).format(nm=nm, rect=rect(r)))
    p = os.path.join(OUT, f"_ev_{nm}.lean")
    open(p, 'w').write(HDRL + r.eval_text() + sel + FTR)
    o, dt, rss, rc = run_lean(p)
    lines = [l.split() for l in o.split('\n')]
    ok = r.absorb([w for w in lines if len(w) >= 3 and w[0] in Exp.TAGS and w[1] == nm])
    a = None; xr = False; leaves = []; fail = False
    for w in lines:
        if len(w) >= 2 and w[1] == nm:
            if w[0] == 'ASEL': a = int(w[2]); xr = (w[3] == 'true')
            elif w[0] == 'LEAF':
                leaves.append(dict(a=int(w[2]), b=int(w[3]), pl=F(int(w[4]), int(w[5])), v=float(F(int(w[6]), int(w[7]))),
                                   glow=float(F(int(w[8]), int(w[9])))))
            elif w[0] == 'FAIL': fail = True
    if not ok or a is None:
        print(o[-3000:]); raise SystemExit(f"evaluation of {nm} unparsed (rc {rc})")
    if leaves and leaves[-1]['b'] != yb: fail = True
    return a, xr, leaves, fail, dt, rss

def leaf_module(r, a, leaves):
    nm = r.nm; A = 2 ** a - 1; top = r.kind == 'top'
    Sy = max(1, math.ceil(y0(r))); j = 3 if top else 0
    xt = (f"XRoot (σL := {P(sigL(r))}) (y0 := {P(0) if r.kind == 'sym' else P(y0(r))}) (j := {j}) (Sy := {Sy}) (by decide +kernel) (by decide +kernel) "
          f"(by decide +kernel) (by decide +kernel) zt{nm} {A} {rect(r)}")
    if r.kind == 'sym':
        pf = f"xroot_sym _ _ _ _ zt{nm} tcs{nm} gc{nm} rfl (by decide +kernel) (k := 1) (by decide +kernel)"
    elif r.kind == 're':
        pf = f"xroot_re _ _ _ _ zt{nm} tcs{nm} gc{nm} (by decide +kernel) (k := 1) (by decide +kernel)"
    else:
        pf = f"xroot_im _ _ _ _ zt{nm} tcs{nm} gc{nm} (by decide +kernel) (k := 0) (by decide +kernel)"
    L = [f"/-- The root `{nm}`: the expansion about `{r.c1} + {r.c2} i` approximates `(s − 1) ζ(s)` within `1/{A + 1}` on its rectangle. -/",
         f"theorem xr{nm} : {xt} :=\n  {pf}\n"]
    if top:
        L.append(f"theorem ps{nm} : PsiIm (invSucc 3) 1 {YTOP} {YTOP} 1 :=\n  psiIm_of (P := 40) (m := 0) psiImOK_q psiImLow_q\n")
    segs = []
    for i, lf in enumerate(leaves):
        ya, yb = g12(lf['a']), g12(lf['b'])
        if top:
            L.append(f"theorem lf{nm}_{i} : xlImOK zt{nm} 31 {A} 1 54 0 63 (({ya}, {yb}), ({YTOP}, {YTOP})) {rect(r)} "
                     f"(invSucc 3) 1 {YTOP} {YTOP} 1 = true := by decide +kernel\n")
            segs.append(f"(ldIm_leaf xr{nm} ps{nm} lf{nm}_{i})")
        else:
            pl = P(lf['pl'])
            L.append(f"theorem ps{nm}_{i} : PsiRe 1 1 {ya} {pl} :=\n"
                     f"  psiRe_y (P := 40) (m := 0) psiReOK_one (by decide +kernel) (by decide +kernel)\n")
            L.append(f"theorem lf{nm}_{i} : xlReOK zt{nm} 31 {A} 1 54 1 63 (((1 : Q), (1 : Q)), ({ya}, {yb})) {rect(r)} "
                     f"1 1 {ya} {pl} = true := by decide +kernel\n")
            segs.append(f"(ldRe_leaf xr{nm} ps{nm}_{i} lf{nm}_{i})")
    st = 'ldIm_stable' if top else 'ldRe_stable'
    Pp = f"LdIm {YTOP} 63" if top else "LdRe 1 63"
    body = segs[-1]
    for s in reversed(segs[:-1]): body = f"(seg_merge (P := {Pp}) {st} {s}\n    {body})"
    v = 'x' if top else 'y'
    a0, bN = g12(leaves[0]['a']), g12(leaves[-1]['b'])
    what = (f"`Im ξ′/ξ(x + (103/4) i) ≥ 1/64` for `{F(leaves[0]['a'], 4096)} ≤ x ≤ {F(leaves[-1]['b'], 4096)}`" if top else
            f"`Re ξ′/ξ(1 + i y) ≥ 1/64` for `{F(leaves[0]['a'], 4096)} ≤ y ≤ {F(leaves[-1]['b'], 4096)}`")
    L.append(f"/-- **{what}** (wherever `ξ` is apart from `0`). -/\n"
             f"theorem sg{nm} : ∀ {v} : R, R.Le (R.ofQ {a0}) {v} → R.Le {v} (R.ofQ {bN}) → {Pp} {v} :=\n  {body}\n")
    ncall = 1 + (1 if top else 0) + (1 if top else 3) * len(leaves) + 4
    doc = (f"/-\n  TDLean.Constructive.CxXiLd_{nm} -- **{what}** (W780, generated by `scripts/genlogd.py`).\n\n"
           f"  One expansion of `(s − 1) ζ(s)` about `{r.c1} + {r.c2} i` (`N₀ = {r.N0}`, `K = {r.K}`, error `≤ 1/{A + 1}`, checked in\n"
           f"  `CxZExpL_{nm}`), and {len(leaves)} leaves, each one kernel call on a box of `ξ′/ξ(w) = 1/w + 1/(w − 1/2) − log π + ψ(w) +\n"
           f"  2 ζ′/ζ(2w)` (`Cx.xi_leaf_re` / `Cx.xi_leaf_im`, W779). About {ncall} kernel calls here.\n\n"
           f"  Scope: one segment of an edge of the rectangle of W775. Nothing here is progress on RH.\n\n"
           f"  Nothing here uses `Classical.choice`.\n-/\n")
    return (doc + f"import TDLean.Constructive.CxXiLogdBox\nimport TDLean.Constructive.CxZExpL_{nm}\n\n"
            "namespace TDLean.Constructive\n\nopen Q\n\nnamespace Cx\n\n-- One kernel call per check; synchronous elaboration.\n"
            "set_option Elab.async false\nset_option linter.style.longLine false\nset_option maxRecDepth 20000\n\n"
            + "\n".join(L) + FTR)

def write_modules(r, a, leaves):
    nm = r.nm
    open(os.path.join(OUT, f"CxZExpDL_{nm}.lean"), 'w').write(
        f"/-\n  TDLean.Constructive.CxZExpDL_{nm} -- data of one expansion of `(s − 1) ζ(s)` (W780, generated by\n"
        f"  `scripts/genlogd.py`): centre `{r.c1} + {r.c2} i`. No theorem here; the term checks are in `CxZExpL_{nm}`.\n-/\n"
        + HDRD + "\n" + r.data_text() + FTR)
    open(os.path.join(OUT, f"CxZExpL_{nm}.lean"), 'w').write(
        f"/-\n  TDLean.Constructive.CxZExpL_{nm} -- term checks of one expansion of `(s − 1) ζ(s)` (W780, generated by\n"
        f"  `scripts/genlogd.py`): {r.N0 + 3} kernel calls, one per term (`Cx.tchk3`) and one for the coefficient row (`Cx.gsChk`),\n"
        f"  giving `Cx.ZTTerms` and `Cx.ZTCoef` for the expansion of `CxZExpDL_{nm}`.\n\n  Nothing here uses `Classical.choice`.\n-/\n"
        + f"import TDLean.Constructive.CxZExpDL_{nm}\nimport TDLean.Constructive.CxZetaTile4\n\nnamespace TDLean.Constructive\n\nopen Q\n\nnamespace Cx\n\n"
        "-- One kernel call per term; synchronous elaboration.\nset_option Elab.async false\n"
        "set_option linter.style.longLine false\nset_option maxRecDepth 20000\n\n" + r.terms_text() + FTR)
    open(os.path.join(OUT, f"CxXiLd_{nm}.lean"), 'w').write(leaf_module(r, a, leaves))

def load(fn):
    try: return json.load(open(os.path.join(OUT, fn)))
    except Exception: return {}

def do_plan(names):
    roots = load('_roots.json')
    for p in plan():
        if names and p['nm'] not in names: continue
        N0 = n0guess(p)
        for att in range(6):
            r = mkroot(p, N0)
            a, xr, leaves, fail, dt, rss = evaluate(r)
            E = float(r.P['ERR']); per = float(r.P['PER'])
            good = (xr and not fail and 1 <= len(leaves) <= 64 and r.P['TERMS'] and r.P['COEF'] and per < E / 4)
            print(f"{r.nm} att {att}: N0 {N0} K {r.K} xm {float(r.xm):.2f} a {a} ERR {E:.3e} PER {per:.2e} TAIL {float(r.P['PTAIL']):.2e} "
                  f"xr {xr} leaves {len(leaves)} fail {fail} minv {min([l['v'] for l in leaves] or [0]):.4f} "
                  f"minG {min([l['glow'] for l in leaves] or [0]):.2f} eval {dt:.0f} s {rss:.2f} GB {'GOOD' if good else 'retry'}", flush=True)
            if good: break
            N0 = math.ceil(N0 * 1.25)
        else: raise SystemExit(f"{p['nm']}: no good parameters")
        write_modules(r, a, leaves)
        roots[r.nm] = dict(kind=r.kind, lo=str(r.lo), hi=str(r.hi), N0=r.N0, K=r.K, a=a, err=E,
                           leaves=[[l['a'], l['b']] for l in leaves], calls=r.N0 + 3 + 5 + 3 * len(leaves))
        json.dump(roots, open(os.path.join(OUT, '_roots.json'), 'w'), indent=1)

def do_check(names):
    os.makedirs(os.path.join(CHK, 'LdChk'), exist_ok=True)
    cost = load('_cost.json')
    for p in plan():
        nm = p['nm']
        if names and nm not in names: continue
        for m in (f"CxZExpDL_{nm}", f"CxZExpL_{nm}", f"CxXiLd_{nm}"):
            s = open(os.path.join(OUT, m + '.lean')).read().replace("import TDLean.Constructive.CxZExp", "import LdChk.CxZExp")
            if m.startswith('CxXiLd_'): s += f"#print axioms TDLean.Constructive.Cx.sg{nm}\n"
            src = os.path.join(CHK, 'LdChk', m + '.lean'); ol = os.path.join(CHK, 'LdChk', m + '.olean')
            c = cost.get(m)
            if c and c['exit'] == 0 and c['errors'] == 0 and os.path.exists(ol) and os.path.exists(src) and open(src).read() == s:
                print(f"  CHECK {m}: unchanged, checked before ({c['seconds']} s, {c['rss_gb']} GB)", flush=True); continue
            if os.path.exists(ol): os.remove(ol)
            open(src, 'w').write(s)
            o, dt, rss, rc = run_lean(src, olean=ol, chk=CHK, timeout=9000)
            errs = [l for l in o.split('\n') if 'error' in l]
            axl = [l for l in o.split('\n') if 'depends on axioms' in l or 'does not depend' in l]
            cost[m] = dict(seconds=round(dt, 1), rss_gb=round(rss, 2), exit=rc, errors=len(errs), axioms=axl)
            json.dump(cost, open(os.path.join(OUT, '_cost.json'), 'w'), indent=1)
            print(f"  CHECK {m}: exit {rc} errors {len(errs)} {dt:.0f} s peakRSS {rss:.2f} GB", flush=True)
            for l in errs[:12]: print("    ", l[:400])
            for l in axl: print("    ", l)
            if rc != 0 or errs: raise SystemExit(f"{m} failed")

if __name__ == '__main__':
    argv = sys.argv[1:]
    if argv[:1] == ['--out']: set_out(argv[1]); argv = argv[2:]
    os.makedirs(OUT, exist_ok=True)
    mode = argv[0]; names = argv[1:]
    if mode == 'list':
        for p in plan(): print(p['nm'], p['kind'], float(p['lo']), float(p['hi']), 'N0', n0guess(p))
    elif mode == 'plan': do_plan(names)
    elif mode == 'check': do_check(names)
