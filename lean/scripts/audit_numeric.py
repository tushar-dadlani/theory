#!/usr/bin/env python3
"""Numerical cross-checks of certified values against mpmath (audit 2026-11, stage B part 2, section 7).

Usage (from anywhere; paths are computed from this file):
    python3 -I lean/scripts/audit_numeric.py [--skip-slow]

Requires mpmath (checked with 1.3.0). Reads only the .lean sources of the repository; runs no Lean.
The certified literals are parsed straight from the sources: `abbrev NAME : Q := ⟨a, b, by decide⟩` (= a/b) in
Constructive, `Q.frac (Z.ofNat a) b` (= a/(b+1)) in PureReal. Comparisons are exact: each mpmath value (40-50 digits)
is converted to a Fraction and compared with the certified rational bounds.

Checks (each disagreement is printed and counted):
  1. the axiom-free boxes of zeta(1/2 + i tau)        PureReal/PZH*.lean, theorem zeta_half
  2. the constructive boxes of zeta(1/2 + i t)        Constructive/CxZetaHalf*.lean, theorem zeta_half*
  3. every certified sign of Xi(t)                    theorems `R.Le (RXi (R.ofQ c)) (R.ofQ 0)` and the converse
  4. the phase boxes Im E(t) = theta(t)               Constructive/CxPhaseHalf*.lean, theorem phase_half*
  5. the 143 zero windows at height 308               Constructive/CxRH308A.lean, azW / bzW
  6. the zero counts claimed in the docs              15, 22.5, 29.25, 51.5, 100, 200, 308 -> 1, 2, 3, 10, 29, 79, 143
  7. the first zero (rho15_loc) and |Xid(rho1/2)|_1 >= 1/96000 (rho15_simple)
  8. (slow) sign changes of Xi' in (0, 51.5] on a 1/20 grid (expected 10, as used for N' = 21 at 51.5), the zero in
     [999.5, 1000.5] and the sign of Xi(10000.5)
The script ends with `TOTAL disagreements: N` and exits with status 1 if N > 0. Nothing here proves anything about
RH; it checks that the certified numbers are the classical ones.
"""
import re, glob, os, sys
from fractions import Fraction as F
import mpmath

LEAN = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PURE = os.path.join(LEAN, 'TDLean', 'PureReal')
CONS = os.path.join(LEAN, 'TDLean', 'Constructive')
QLIT = r"⟨(-?\d+), (\d+), by decide⟩"
TOTAL = 0


def fr(x, dig=40):
    """An mpmath real as an exact Fraction (dig significant digits)."""
    return F(mpmath.nstr(x, dig))


def mpq(x):
    return mpmath.mpf(x.numerator) / x.denominator


def Xi(t):
    s = mpmath.mpc(0.5, t)
    return (s * (s - 1) / 2 * mpmath.pi ** (-s / 2) * mpmath.gamma(s / 2) * mpmath.zeta(s)).real


def xi(s):
    return s * (s - 1) / 2 * mpmath.pi ** (-s / 2) * mpmath.gamma(s / 2) * mpmath.zeta(s)


def report(name, n, bad, extra=''):
    global TOTAL
    TOTAL += bad
    print(f"[{name}] checked {n}, disagreements {bad}{(' ' + extra) if extra else ''}", flush=True)


def check_pzh():
    """1. PureReal PZH boxes."""
    mpmath.mp.dps = 40
    def q(sign, a, b):
        v = F(int(a), int(b) + 1); return -v if sign else v
    n = bad = 0; widths = []; margins = []
    for f in sorted(glob.glob(PURE + '/PZH*.lean')):
        s = open(f).read()
        m = re.search(r"abbrev tau : Q := \((-?)Q\.frac \(Z\.ofNat (\d+)\) (\d+)\)", s)
        tau = q(m.group(1), m.group(2), m.group(3))
        i = s.index('theorem zeta_half')
        body = s[i:s.index(':=', i)]
        vals = [q(*g) for g in re.findall(r"\(R\.ofQ \((-?)\(?Q\.frac \(Z\.ofNat (\d+)\) (\d+)\)\)?\)", body)]
        assert len(vals) == 4, (f, vals)
        z = mpmath.zeta(mpmath.mpc(0.5, mpq(tau)))
        rl, rh, il, ih = vals
        zr, zi = fr(z.real, 35), fr(z.imag, 35)
        n += 1
        widths.append(max(rh - rl, ih - il)); margins.append(min(zr - rl, rh - zr, zi - il, ih - zi))
        if not (rl <= zr <= rh and il <= zi <= ih):
            bad += 1; print("  PZH DISAGREE", os.path.basename(f), float(tau), [float(v) for v in vals], z)
    report('PZH zeta boxes (axiom-free)', n, bad, f"max width {float(max(widths)):.4g}, min margin {float(min(margins)):.4g}")


def load_consts():
    src = {f: open(f).read() for f in glob.glob(CONS + '/*.lean')}
    consts = {}
    for s in src.values():
        for m in re.finditer(r"abbrev ([A-Za-z0-9_']+) : Q := \(?" + QLIT, s):
            consts[m.group(1)] = F(int(m.group(2)), int(m.group(3)))
    return src, consts


def check_signs(src, consts):
    """3. Signs of Xi."""
    mpmath.mp.dps = 50
    pat = re.compile(r"^theorem ([A-Za-z0-9_']+) : R\.Le (?:\(RXi \(R\.ofQ ([A-Za-z0-9_]+)\)\) \(R\.ofQ 0\)|"
                     r"\(R\.ofQ 0\) \(RXi \(R\.ofQ ([A-Za-z0-9_]+)\)\))", re.M)
    sg = {}; unres = []
    for f, s in src.items():
        for m in pat.finditer(s):
            name = m.group(1); c = m.group(2) or m.group(3); kind = 'nonpos' if m.group(2) else 'nonneg'
            if c not in consts: unres.append((name, c)); continue
            sg[(name, os.path.basename(f))] = (consts[c], kind)
    bad = 0
    for (name, f), (t, kind) in sorted(sg.items(), key=lambda x: x[1][0]):
        v = Xi(mpq(t))
        if not ((v <= 0) if kind == 'nonpos' else (v >= 0)):
            bad += 1; print("  SIGN DISAGREE", name, f, float(t), kind, mpmath.nstr(v, 6))
    for u in unres: print("  sign theorem with an unresolved height constant (not checked):", *u)
    ts = [v[0] for v in sg.values()]
    report('signs of Xi (constructive)', len(sg), bad,
           f"t in [{float(min(ts))}, {float(max(ts))}], unresolved {len(unres)}")


def check_cx_boxes(src, consts):
    """2. Constructive zeta boxes."""
    mpmath.mp.dps = 50
    n = bad = 0
    for f, s in sorted(src.items()):
        if not os.path.basename(f).startswith('CxZetaHalf'): continue
        m = re.search(r"theorem zeta_half([A-Za-z0-9_]*) :\s*(.*?):=", s, re.S)
        if not m: continue
        body = m.group(2)
        tc = re.search(r"zLine \(R\.ofQ ([A-Za-z0-9_]+)\)", body).group(1)
        vals = [F(int(a), int(b)) for a, b in re.findall(QLIT, body)]
        t = consts[tc]; z = mpmath.zeta(mpmath.mpc(0.5, mpq(t)))
        rl, rh, il, ih = vals
        zr, zi = fr(z.real), fr(z.imag)
        n += 1
        if not (rl <= zr <= rh and il <= zi <= ih):
            bad += 1; print("  ZBOX DISAGREE", os.path.basename(f), float(t), [float(v) for v in vals], z)
    report('CxZetaHalf zeta boxes (constructive)', n, bad)


def check_phases():
    """4. Phase boxes."""
    mpmath.mp.dps = 40
    n = bad = 0
    for f in sorted(glob.glob(CONS + '/CxPhaseHalf*.lean')):
        s = open(f).read()
        tm = re.search(r"abbrev (t[0-9A-Za-z_]*p) : Q := " + QLIT, s)
        t = F(int(tm.group(2)), int(tm.group(3)))
        m = re.search(r"theorem phase_half[A-Za-z0-9_]* : (.*?) := by", s, re.S)
        lo, hi = [F(int(a), int(b)) for a, b in re.findall(QLIT, m.group(1))]
        th = fr(mpmath.siegeltheta(mpq(t)), 35)
        n += 1
        if not lo <= th <= hi:
            bad += 1; print("  PHASE OUTSIDE", os.path.basename(f), float(t), float(lo), float(hi), float(th),
                            "offset in units of 2 pi", float((th - (lo + hi) / 2) / fr(2 * mpmath.pi, 35)))
    report('phase boxes theta(t) (constructive)', n, bad)


def zeros(k):
    mpmath.mp.dps = 50
    return [mpmath.zetazero(j + 1).imag for j in range(k)]


def check_windows(src, consts, gam):
    """5. Zero windows at 308."""
    s = src[os.path.join(CONS, 'CxRH308A.lean')]
    def lst(name):
        i = s.index('def ' + name + ' : Nat → Q'); j = s.index('| _ =>', i)
        return [consts[c] for c in re.findall(r"\| \d+ => ([A-Za-z0-9_]+)", s[i:j])]
    a = lst('azW'); b = lst('bzW')
    assert len(a) == len(b) == 143, (len(a), len(b))
    bad = 0
    for k in range(143):
        G = fr(gam[k])
        if not (a[k] <= G <= b[k]): bad += 1; print("  WINDOW DISAGREE", k, float(a[k]), float(b[k]), gam[k])
        if k and a[k] < b[k - 1]: bad += 1; print("  WINDOWS OVERLAP", k)
    report('zero windows at 308', 143, bad, f"max width {float(max(b[k] - a[k] for k in range(143))):.3g}; "
           f"zero 143 at {mpmath.nstr(gam[142], 10)}, zero 144 at {mpmath.nstr(gam[143], 10)}")


def check_counts(gam):
    """6. Counts."""
    claim = {F(15): 1, F(45, 2): 2, F(117, 4): 3, F(103, 2): 10, F(100): 29, F(200): 79, F(308): 143}
    bad = 0
    for T, c in claim.items():
        N = sum(1 for g in gam if fr(g) <= T)
        if N != c: bad += 1; print("  COUNT DISAGREE", float(T), "claimed", c, "mpmath", N)
    report('zero counts 0 < gamma <= T', len(claim), bad)


def check_rho1(gam):
    """7. First zero and simplicity bound."""
    mpmath.mp.dps = 50
    c = 2 * (F(45, 8) + F(721181, 500000)); r = 2 * (F(101729, 8000000) + 2 * (F(1, 2 ** 32 + 1) + F(1, 2 ** 34)))
    d = abs(fr(gam[0]) - c)
    bad = 0 if d <= r else 1
    if bad: print("  RHO15_LOC DISAGREE", float(c), float(r), gam[0])
    rho = mpmath.mpc(0.5, gam[0])
    xd = 2 * mpmath.diff(xi, rho)          # Xid is the derivative in w = s/2: d/dw xi(2w) = 2 xi'(s)
    n1 = abs(xd.real) + abs(xd.imag)
    if not fr(n1) >= F(1, 96000): bad += 1; print("  RHO15_SIMPLE DISAGREE", n1)
    report('first zero and simplicity', 2, bad, f"t1 = {mpmath.nstr(gam[0], 12)}, |t1 - centre| = {float(d):.3g} "
           f"<= radius {float(r):.4g}; |Xid(rho1/2)|_1 = {mpmath.nstr(n1, 6)} >= 1/96000")


def check_slow(gam_all):
    """8. Xi' sign changes below 51.5, the zero near 1000, the sign at 10000.5."""
    mpmath.mp.dps = 30
    bad = 0
    pts = [mpmath.mpf(i) / 20 for i in range(1, 20 * 515 // 10 + 1)]
    vals = [mpmath.diff(Xi, t) for t in pts]
    ch = [float(pts[i]) for i in range(len(pts) - 1) if vals[i] * vals[i + 1] < 0]
    if len(ch) != 10: bad += 1; print("  XI' SIGN CHANGES", len(ch), "expected 10:", ch)
    z = [mpmath.zetazero(k).imag for k in range(645, 655)]
    zin = [g for g in z if 999.5 <= g <= 1000.5]
    if len(zin) < 1: bad += 1; print("  NO ZERO IN [999.5, 1000.5]")
    mpmath.mp.dps = 40
    s = Xi(mpmath.mpf('10000.5'))
    if not s <= 0: bad += 1; print("  XI(10000.5) not <= 0:", s)
    report('slow checks', 3, bad, f"Xi' sign changes in (0, 51.5]: {len(ch)}; zeros in [999.5, 1000.5]: "
           f"{[mpmath.nstr(g, 9) for g in zin]}; sign Xi(10000.5) = {mpmath.sign(s)}")


def main():
    print("mpmath", mpmath.__version__, "| sources under", LEAN, flush=True)
    check_pzh()
    src, consts = load_consts()
    check_cx_boxes(src, consts)
    check_signs(src, consts)
    check_phases()
    gam = zeros(144)
    check_windows(src, consts, gam)
    check_counts(gam)
    check_rho1(gam)
    if '--skip-slow' not in sys.argv: check_slow(gam)
    print(f"TOTAL disagreements: {TOTAL}")
    sys.exit(1 if TOTAL else 0)


if __name__ == '__main__':
    main()
