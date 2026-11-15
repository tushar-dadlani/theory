#!/usr/bin/env python3
"""W757: kernel certificate of zeta(s) uniformly over a two-dimensional tile (TDLean.Constructive.CxZetaTile).

usage: gentile.py S1 S2 T1 T2 NAME [--N0 n] [--K k] [--rtol r] [--out DIR] [--noG] [--noZ] [--check]

  S1 S2 T1 T2 : the tile sigma in [S1, S2], tau in [T1, T2], exact rationals "p/q" (dyadic for a quadtree),
                0 <= S1 < S2, 0 <= T1 < T2 (T1 = 0 and S1 < 1 < S2 are allowed; s = 1 itself must be outside
                for the zeta box, i.e. the box of s - 1 must exclude 0)
  NAME        : the module is written to DIR/NAME.lean (default DIR = lean/.lake/gen/tile, NOT the source tree);
                the declarations are suffixed by NAME
  --N0 n      : cut of the Euler-Maclaurin sum (default: max(S, 3*ceil(T2) + 3, 4), S = ceil(S2 + T2));
                the tail error does not shrink with the tile, only with N0
  --K k       : order of the Taylor form in delta = s - centre (default: least K whose remainder estimate is
                <= rtol * dd * (1 + |centre - 1|), dd = half width + half height)
  --rtol r    : see --K (default 0.02)
  --noG       : do not emit the lower bound for (s - 1) zeta(s)
  --noZ       : do not emit the box / lower bound for zeta(s)
  --check     : compile the module (kernel check) and report wall time and peak memory

The module contains: the point data at the centre of the tile (rows of `Cx.TD`, boxes), the prefix sums of the
Taylor coefficients of the head, one `decide +kernel` theorem per term (`Cx.tchk3`: the point check at the centre
and the prefix step), the certificate `Cx.ZT`, the assembly checks `Cx.ztLow` / `Cx.zgLow` by one `decide +kernel`
each, and the theorems
  tile_box<NAME>   : zeta(s) in zdBox3            for every s of the tile
  tile_low<NAME>   : q <= |zeta(s)|                (1-norm)
  tile_Glow<NAME>  : qG <= |(s-1) zeta(s)|         (zeta1)
Lean is run twice: once to evaluate the data (#eval, not kernel), once for the kernel check (--check). Every run
goes through lib/leanrun.py (compile lock, optional FULLBUILD wait and memory watchdog, see lib/paths.py), or through
the script named by the environment variable GENTILE_PC (same interface: FILE argument, summary line last).
The script prints `RESULT ...` with N0, K, the boxes, the error terms and the lower bounds."""
import sys, math, os, subprocess, argparse, re
from fractions import Fraction as F
from decimal import Decimal, getcontext
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib'))
from paths import scratch
getcontext().prec = 60
PI = Decimal('3.14159265358979323846264338327950288419716939937510582097494459')
P = 80; D2 = 2**P
PC = os.environ.get('GENTILE_PC')
LEANRUN = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib', 'leanrun.py')

def rdn(x): return F(math.floor(x * D2), D2)
def rup(x): return F(-math.floor(-x * D2), D2)
def dec2frac(d): return F(str(d))
def qlit(fr):
    fr = F(fr)
    if fr.denominator == 1: return f"({fr.numerator} : Q)" if fr.numerator >= 0 else f"⟨{fr.numerator}, 1, by decide⟩"
    if D2 % fr.denominator == 0:   # dyadic of at most 80 bits: the unnormalised literal `dy n` (no proof to elaborate)
        n = fr.numerator * (D2 // fr.denominator)
        return f"dy ({n})" if n < 0 else f"dy {n}"
    return f"⟨{fr.numerator}, {fr.denominator}, by decide⟩"

def run_lean(path):
    """Compile `path` through lib/leanrun.py (or $GENTILE_PC); return (output of Lean, its summary line)."""
    path = os.path.abspath(path)
    r = subprocess.run([PC, path] if PC else [sys.executable, LEANRUN, path], capture_output=True, text=True)
    return open(path + '.log').read(), r.stdout.strip().split('\n')[-1]

HDR = ("import TDLean.Constructive.CxZetaTile\n\nnamespace TDLean.Constructive\n\nopen Q\n\nnamespace Cx\n\n"
       "-- One kernel call per term; synchronous elaboration.\nset_option Elab.async false\n"
       "set_option linter.style.longLine false\nset_option maxRecDepth 20000\n")
FTR = "\nend Cx\n\nend TDLean.Constructive\n"

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('s1'); ap.add_argument('s2'); ap.add_argument('t1'); ap.add_argument('t2'); ap.add_argument('name')
    ap.add_argument('--N0', type=int, default=None); ap.add_argument('--K', type=int, default=None)
    ap.add_argument('--out', default=scratch('tile')); ap.add_argument('--rtol', type=float, default=0.02)
    ap.add_argument('--noG', action='store_true'); ap.add_argument('--noZ', action='store_true')
    ap.add_argument('--check', action='store_true')
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    s1, s2, t1, t2 = F(a.s1), F(a.s2), F(a.t1), F(a.t2); nm = a.name
    assert 0 <= s1 < s2 and 0 <= t1 < t2
    c1 = (s1 + s2) / 2; c2 = (t1 + t2) / 2
    S = max(1, math.ceil(s2 + t2))
    N0 = a.N0 if a.N0 is not None else max(S, 3 * math.ceil(t2) + 3, 4)
    assert N0 >= S, "N0 >= ceil(S2 + T2) is required"
    # --- the rows at the centre ---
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
    l2top = rows[N0 + 1][1]
    dd = (s2 - s1) / 2 + (t2 - t1) / 2
    x = dd * l2top
    m = max(0, -math.floor(math.log2(float(x)))) + 8
    xm = F(-math.floor(-x * 2**m), 2**m)
    # --- the order of the Taylor form ---
    hs = sum(2 * (n + 1) ** (-float(c1)) for n in range(N0 + 2)) * (abs(float(s2) - 1) + float(t2) + 1) + (N0 + 2)
    if a.K is not None: K = a.K
    else:
        tol = a.rtol * float(dd) * (1 + abs(float(c1) - 1) + float(c2))
        K = 1
        while hs * float(xm) ** (K + 1) / math.factorial(K + 1) * math.exp(float(xm)) > tol and K < 40: K += 1
    pre = (f"abbrev sa{nm} : Q := {qlit(s1)}\nabbrev sb{nm} : Q := {qlit(s2)}\nabbrev ta{nm} : Q := {qlit(t1)}\n"
           f"abbrev tb{nm} : Q := {qlit(t2)}\nabbrev ca{nm} : Q := {qlit(c1)}\nabbrev cb{nm} : Q := {qlit(c2)}\n\n")
    dsdef = (f"/-- The term data at the centre `{c1} + {c2}i`: `log(n+1)` brackets, periods, `(n+1)^{{-σ}}` brackets. -/\n"
             f"def ds{nm} : List TD := [\n"
             + ",\n".join(f"  ⟨{qlit(l1)}, {qlit(l2)}, {k}, {qlit(p1)}, {qlit(p2)}⟩" for (l1, l2, k, p1, p2) in rows) + "]\n")
    args = f"sa{nm} sb{nm} ta{nm} tb{nm} zt{nm}"
    show = "(fun b : ZBox => s!\"{b.1.1.num} {b.1.1.den} {b.1.2.num} {b.1.2.den} {b.2.1.num} {b.2.1.den} {b.2.2.num} {b.2.2.den}\")"
    showq = "(fun q : Q => s!\"{q.num} {q.den}\")"
    # --- one evaluation pass (compiled #eval, not the kernel): the boxes, the prefix sums, the assembled boxes ---
    p1 = os.path.join(a.out, f"{nm}_pass1.lean")
    open(p1, 'w').write(HDR + pre + dsdef
        + f"def bs{nm} : List ZBox := (List.range {N0+2}).map fun n => tdBox cb{nm} (ds{nm}.getD n td0)\n"
        + f"def zd{nm} : ZD := ⟨{N0}, {S}, 1, ((0 : Q), (0 : Q)), ds{nm}, bs{nm}⟩\n"
        + f"def rndB{nm} (b : ZBox) : ZBox := ((rdn PRC b.1.1, rup PRC b.1.2), (rdn PRC b.2.1, rup PRC b.2.2))\n"
        + f"def tkRow{nm} (n : Nat) : List ZBox := (List.range {K+1}).map fun k => tkB zd{nm} n k\n"
        + f"def hs{nm} : List (List ZBox) := ((List.range {N0+1}).foldl (fun (acc : List (List ZBox) × List ZBox) n =>\n"
        + f"  let r := if n = 0 then (tkRow{nm} 0).map rndB{nm} else List.zipWith zbAdd acc.2 (tkRow{nm} n); (acc.1 ++ [r], r)) ([], [])).1\n"
        + f"def zt{nm} : ZT := ⟨zd{nm}, (ca{nm}, cb{nm}), {K}, {qlit(xm)}, hs{nm}⟩\n"
        + f"#eval bs{nm}.forM fun b => IO.println (\"B \" ++ {show} b)\n"
        + f"#eval hs{nm}.forM fun r => r.forM fun b => IO.println (\"H \" ++ {show} b)\n"
        + f"#eval IO.println s!\"OKG {{zgOK3 {args}}}\"\n"
        + f"#eval IO.println s!\"OKI {{zbInvOKX (sm1Box3 sa{nm} sb{nm} ta{nm} tb{nm})}}\"\n"
        + f"#eval IO.println s!\"TERMS {{(List.range {N0+2}).all (fun n => tchk3 zt{nm} n)}}\"\n"
        + f"#eval IO.println (\"GBOX \" ++ {show} (zgBox3 {args}))\n"
        + f"#eval IO.println (\"ZBOX \" ++ {show} (zdBox3 {args}))\n"
        + f"#eval IO.println (\"ERR \" ++ {showq} (ztErr {args}))\n"
        + f"#eval IO.println (\"TAIL \" ++ {showq} (ztTail {args}))\n"
        + f"#eval IO.println (\"GLOW \" ++ {showq} (boxLow (zgBox3 {args})))\n"
        + f"#eval IO.println (\"ZLOW \" ++ {showq} (boxLow (zdBox3 {args})))\n" + FTR)
    o, _ = run_lean(p1)
    def boxes(tag):
        r = [[int(v) for v in l.split()[1:]] for l in o.split('\n') if l.startswith(tag + ' ')]
        return [tuple(F(x[2 * i], x[2 * i + 1]) for i in range(4)) for x in r]
    bs = boxes('B'); hl = boxes('H')
    assert len(bs) == N0 + 2 and len(hl) == (N0 + 1) * (K + 1), o[:1500]
    blit = lambda b: f"(({qlit(b[0])}, {qlit(b[1])}), ({qlit(b[2])}, {qlit(b[3])}))"
    bsdef = (f"/-- The term boxes `(n+1)^{{-c}} ∈ bs[n]`, `n ≤ N₀ + 1`, at the centre. -/\ndef bs{nm} : List ZBox := [\n"
             + ",\n".join("  " + blit(b) for b in bs) + "]\n")
    # one definition per row: a single nested literal overflows the elaborator's stack beyond ~700 boxes
    hsdef = ("\n".join(f"def hs{nm}_{n} : List ZBox := [" + ", ".join(blit(hl[n * (K + 1) + k]) for k in range(K + 1)) + "]"
                       for n in range(N0 + 1))
             + f"\n\n/-- The prefix sums: `hs[n][k]` encloses the `k`-th Taylor coefficient of `Σ_{{m ≤ n}} (m+1)^{{-s}}` at the centre. -/\n"
             f"def hs{nm} : List (List ZBox) := [" + ", ".join(f"hs{nm}_{n}" for n in range(N0 + 1)) + "]\n")
    zddef = (f"/-- The point certificate at the centre: `N₀ = {N0}`, `S = {S}`. -/\n"
             f"def zd{nm} : ZD := ⟨{N0}, {S}, 1, ((0 : Q), (0 : Q)), ds{nm}, bs{nm}⟩\n\n"
             f"/-- The tile certificate: centre, order `K = {K}`, `xm = {xm}`. -/\n"
             f"def zt{nm} : ZT := ⟨zd{nm}, (ca{nm}, cb{nm}), {K}, {qlit(xm)}, hs{nm}⟩\n")
    R = {}
    for l in o.split('\n'):
        w = l.split()
        if w and w[0] in ('OKG', 'OKI', 'TERMS'): R[w[0]] = (w[1] == 'true')
        elif w and w[0] in ('GBOX', 'ZBOX'): R[w[0]] = [F(int(w[1 + 2*i]), int(w[2 + 2*i])) for i in range(4)]
        elif w and w[0] in ('ERR', 'TAIL', 'GLOW', 'ZLOW'): R[w[0]] = F(int(w[1]), int(w[2]))
    assert R.get('OKG') and R.get('TERMS'), o[:3000]
    def low(q):
        """A dyadic rational with 8 significant bits just below q (0 if q <= 0)."""
        if q <= 0: return F(0)
        e = math.floor(math.log2(float(q))) - 8
        return F(math.floor(q * F(2) ** (-e))) * F(2) ** e
    qG = low(R['GLOW']); qZ = low(R['ZLOW']) if R['OKI'] else F(0)
    gb, zb = R['GBOX'], R['ZBOX']
    wd = lambda b: (float(b[1] - b[0]), float(b[3] - b[2]))
    fb = lambda b: f"[{float(b[0]):.6g}, {float(b[1]):.6g}] + [{float(b[2]):.6g}, {float(b[3]):.6g}]i"
    print(f"RESULT {nm}: tile [{s1}, {s2}] x [{t1}, {t2}] N0={N0} S={S} K={K} xm={float(xm):.3g} terms={N0+2}\n"
          f"  G box {fb(gb)} width {wd(gb)[0]:.3g} x {wd(gb)[1]:.3g}; err {float(R['ERR']):.3g} (tail/|s-1| {float(R['TAIL']):.3g})\n"
          f"  zeta box {fb(zb)} width {wd(zb)[0]:.3g} x {wd(zb)[1]:.3g} (inverse ok: {R['OKI']})\n"
          f"  lower bounds: |G| >= {float(qG):.6g}, |zeta| >= {float(qZ):.6g}")
    doZ = R['OKI'] and qZ > 0 and not a.noZ; doG = (not a.noG) and qG > 0
    calls = N0 + 2 + int(doZ) + int(doG)
    L = [f"/-\n  {nm} -- **a kernel certificate of `ζ(s)` on the tile `{s1} ≤ Re s ≤ {s2}`, `{t1} ≤ Im s ≤ {t2}`** (W757\n"
         f"  instance, generated by `scripts/gentile.py`): `{N0+2}` point data at the centre `{c1} + {c2}i`, one kernel call\n"
         f"  per term (`Cx.tchk3`), Taylor order `K = {K}`, and one kernel call per assembly check.\n"
         f"  `(s − 1)ζ(s) ∈ {fb(gb)}`,\n  `ζ(s) ∈ {fb(zb)}`.\n\n  Nothing here uses `Classical.choice`.\n-/",
         HDR, pre + dsdef, bsdef, hsdef, zddef]
    L.append("\n".join(f"theorem tc{nm}_{n} : tchk3 zt{nm} {n} = true := by decide +kernel" for n in range(N0 + 2)) + "\n")
    arms = "\n".join(f"  | {n}, _ => tc{nm}_{n}" for n in range(N0 + 2))
    L.append(f"theorem tcs{nm} : ZTTerms zt{nm}\n{arms}\n  | n + {N0+2}, h => absurd (show n + {N0+2} ≤ {N0} + 1 from h) (by omega)\n")
    hyp = (f"{{s : Cx}} (hx1 : R.Le (R.ofQ sa{nm}) s.re) (hx2 : R.Le s.re (R.ofQ sb{nm}))\n"
           f"    (ht1 : R.Le (R.ofQ ta{nm}) s.im) (ht2 : R.Le s.im (R.ofQ tb{nm})) {{j S : Nat}} (hs : ZStrip j s)\n"
           f"    (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1)))")
    if doZ:
        L.append(f"abbrev q{nm} : Q := {qlit(qZ)}\n\ntheorem zl{nm} : ztLow {args} q{nm} = true := by decide +kernel\n")
        L.append(f"/-- **`ζ(s) ∈ zdBox3`** on the tile `[{s1}, {s2}] × [{t1}, {t2}]`. -/\ntheorem tile_box{nm} {hyp} :\n"
                 f"    InZB (zetaC j S s hs hS a) (zdBox3 {args}) :=\n"
                 f"  ztile_box zt{nm} ((Bool.and_eq_true _ _).mp zl{nm}).1 tcs{nm} hx1 hx2 ht1 ht2 hs hS a\n")
        L.append(f"/-- **`{qZ} ≤ ‖ζ(s)‖`** on the tile `[{s1}, {s2}] × [{t1}, {t2}]`. -/\ntheorem tile_low{nm} {hyp} :\n"
                 f"    R.Le (R.ofQ q{nm}) (norm (zetaC j S s hs hS a)) :=\n"
                 f"  ztile_low zt{nm} zl{nm} tcs{nm} hx1 hx2 ht1 ht2 hs hS a\n")
    if doG:
        L.append(f"abbrev qG{nm} : Q := {qlit(qG)}\n\ntheorem gl{nm} : zgLow {args} qG{nm} = true := by decide +kernel\n")
        L.append(f"/-- **`{qG} ≤ ‖(s − 1)ζ(s)‖`** on the tile `[{s1}, {s2}] × [{t1}, {t2}]`. -/\ntheorem tile_Glow{nm} {hyp} :\n"
                 f"    R.Le (R.ofQ qG{nm}) (norm (zeta1 j S s hs hS)) :=\n"
                 f"  ztile_G_low zt{nm} gl{nm} tcs{nm} hx1 hx2 ht1 ht2 hs hS a\n")
    ax = []
    if doZ: ax += [f"#print axioms tile_box{nm}", f"#print axioms tile_low{nm}"]
    if doG: ax += [f"#print axioms tile_Glow{nm}"]
    L.append(FTR)
    L.append("\n".join("open TDLean.Constructive.Cx in\n" + x for x in ax) + "\n")
    path = os.path.join(a.out, nm + '.lean')
    open(path, 'w').write("\n".join(L))
    print(f"  written {path} ({calls} kernel calls)")
    if a.check:
        o, summ = run_lean(path)
        print("  CHECK", summ)
        for l in o.split('\n'):
            if 'axioms' in l or 'error' in l: print("   ", l)

if __name__ == '__main__':
    main()
