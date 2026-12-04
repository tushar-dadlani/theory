"""Tune the BSDp5Gen4 certificate for E_p : y^2 = x^3 - p^2 x (p = 5 mod 8) and plan the Lean module split.

usage: python3 cert_tune.py p [--T 1] [--budget 480] [--mem 12] [--tail]

Steps:
  1. r = a/(a+1) with the smallest a such that r > e^{-1.1106/p}, which gives the fastest tail decay that Lean
     accepts; e0 is the largest 5-digit rational below e^{-1.1108/p}.
  2. The minimal head N0 with Cc4 >= T, by exact rational evaluation (gen4.Cc4: the same rounded tables as the
     Lean check), using doubling, then bisection, then a final check.
  3. A cost model fitted to scripts/bsdp5/cost_data.json (GNU time output of the p = 317..389 builds):
       sign-table module:  sec ~ c * residues * (2*Mb + 1)^2  (+ an overhead for the first and last modules);
       table module b0:    sec, GB linear in N0;
       final check b:      GB linear in N0, so it is split with BSDp5Gen5 when that exceeds the cap.
     It prints the blocks-per-module list for mk_v2.py with every module under the time budget.
  4. With --tail: the N0 needed if the tail constant At were smaller by a factor 2, 6 or 36 (a sharper
     |a_n| bound in a future generic file). This measures how much a better tail lemma would save.

Notes:
  T is an integer (the Lean statement uses mq T) and gives Re Lambda'(1) >= 2T. T = 1 suffices for the BSD bridge
  (k = 0 needs Re Lambda'(1) >= 1). The head bound Lw hardly depends on N0, and the tail term
  Kt*At*r^(N0+2) decides N0, so a small T barely shortens the head.
"""
import math, sys, json, os
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gen4  # noqa: E402
from cert import an  # noqa: E402

D = gen4.D
BLOCK = 16  # residues per sgnL block


def params(p):
    a = math.ceil(1 / (math.exp(1.1106 / p) - 1))
    while not F(a, a + 1) > math.exp(-1.1106 / p):
        a += 1
    while a > 1 and F(a - 1, a) > math.exp(-1.1106 / p):
        a -= 1
    e0 = F(math.floor(math.exp(-1.1108 / p) * 100000), 100000)
    return a, e0


def cc(p, a, e0, N0, scale=1, k=99999):
    """Cc4 with the tail constant multiplied by `scale` (scale = 1 is the real Gen4 check)."""
    r = F(a, a + 1); Kt = F(a + 1, 1)
    U, L, pw = gen4.tables(p, r, e0, k, N0)
    iLo = lambda m: p * gen4.ilo17 / (m + 1)
    Umg = lambda m: gen4.iq17 * p / (m + 1)
    Lw = iLo(0) * F(L[0], D); rows = 0
    for m in range(1, N0 + 1):
        d = an(p, m + 1)
        if d == 0:
            continue
        rows += 1
        Lw += -(-d) * (Umg(m) * F(U[m], D)) if d < 0 else d * (iLo(m) * F(L[m], D))
    At = 6 * gen4.E117 * 2 * p * gen4.iq17
    return Lw - scale * Kt * At * pw[N0 + 2], Lw, rows


def min_N0(p, a, e0, T, scale=1, start=None):
    ok = lambda N: cc(p, a, e0, N, scale)[0] >= T
    lo = 8; hi = start or max(64, 4 * p)
    while not ok(hi):
        lo, hi = hi, hi * 2
    while hi - lo > 4:
        mid = (lo + hi) // 2
        if ok(mid):
            hi = mid
        else:
            lo = mid
    N = hi
    while N > 8 and ok(N - 1):
        N -= 1
    return N


def box(N0):
    I = (N0 + 4) // 4
    Mb = math.isqrt(4 * I)
    while (Mb + 1) ** 2 <= 4 * I:
        Mb += 1
    return I, Mb


def lsq(xs, ys):
    """Least squares y = c0 + c1 x."""
    n = len(xs); mx = sum(xs) / n; my = sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    c1 = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sxx if sxx else 0
    return my - c1 * mx, c1


def cost_model():
    rows = json.load(open(os.path.join(HERE, 'cost_data.json')))
    mid = [r for r in rows if r['blocks'] and r['module'][-2:-1] == 'a' and r['module'][-1].isdigit()
           and not r['module'].endswith('a0')]
    c = sum(r['sec'] for r in mid) / sum(r['residues'] * (2 * r['Mb'] + 1) ** 2 for r in mid)
    gb_sign = max(r['rss_gb'] for r in rows if r['blocks'])
    first = [r for r in rows if r['module'].endswith('a0')]
    ov0 = sum(r['sec'] - c * r['residues'] * (2 * r['Mb'] + 1) ** 2 for r in first) / len(first)
    last = [r for r in rows if r['blocks'] and r['module'][-1] == 'a']
    ovL = sum(r['sec'] - c * r['residues'] * (2 * r['Mb'] + 1) ** 2 for r in last) / len(last)
    # b0 / b need N0: recovered from the module name via the commit table below (measured runs).
    N0s = {317: 1750, 349: 2300, 373: 1900, 389: 2125}
    b0 = [r for r in rows if r['module'].endswith('b0')]
    bfull = [r for r in rows if r['module'].endswith('b')]
    pnum = lambda r: int(''.join(ch for ch in r['module'][6:] if ch.isdigit())[:3])
    t_b0 = lsq([N0s[pnum(r)] for r in b0], [r['sec'] for r in b0])
    g_b0 = lsq([N0s[pnum(r)] for r in b0], [r['rss_gb'] for r in b0])
    # final check memory: modules b that import b0 (split tables), i.e. the Cc4 decide alone
    bsplit = [r for r in bfull if r['lines'] < 100]
    g_b = lsq([N0s[pnum(r)] for r in bsplit], [r['rss_gb'] for r in bsplit])
    t_b = lsq([N0s[pnum(r)] for r in bsplit], [r['sec'] for r in bsplit])
    return dict(c=c, gb_sign=gb_sign, ov0=ov0, ovL=ovL, t_b0=t_b0, g_b0=g_b0, g_b=g_b, t_b=t_b)


def plan(p, T=1, budget=480, mem=12, tail=False):
    a, e0 = params(p)
    N0 = min_N0(p, a, e0, T)
    C, Lw, rows = cc(p, a, e0, N0)
    I, Mb = box(N0)
    nblk = (I + BLOCK - 1) // BLOCK
    M = cost_model()
    per_blk = M['c'] * BLOCK * (2 * Mb + 1) ** 2
    groups = []; cur = 0; cap = budget - M['ov0']
    for _ in range(nblk):
        if cur and (cur + 1) * per_blk > cap:
            groups.append(cur); cur = 0; cap = budget
        cur += 1
    groups.append(cur)
    if len(groups) > 1 and groups[-1] * per_blk + M['ovL'] > budget:
        groups.append(0)
    lin = lambda m, x: m[0] + m[1] * x
    gb_b = lin(M['g_b'], N0); pieces = max(1, math.ceil(gb_b / mem))
    t_sign = nblk * per_blk + M['ov0'] + M['ovL']
    t_total = t_sign + lin(M['t_b0'], N0) + lin(M['t_b'], N0) + 120
    print(f"p = {p}: a = {a} (r = {a}/{a+1}), e0 = {e0}, T = {T}")
    print(f"  minimal head N0 = {N0}   (Cc4 = {float(C):.2f}, Lw = {float(Lw):.2f}, rows = {rows})")
    print(f"  box Mb = {Mb}, residues I = {I}, sgnL blocks = {nblk} (~{per_blk:.0f} s each)")
    print(f"  sign-table modules (blocks each, budget {budget} s): {','.join(map(str, groups))}")
    print(f"  predicted: sign table {t_sign/60:.0f} min at ~{M['gb_sign']:.1f} GB; b0 {lin(M['t_b0'], N0)/60:.1f} min "
          f"at ~{lin(M['g_b0'], N0):.1f} GB; final check ~{gb_b:.1f} GB -> "
          + ("one module" if pieces == 1 else f"split into {pieces} pieces with BSDp5Gen5"))
    print(f"  predicted total build ~{t_total/60:.0f} min")
    print(f"  mk_v2.py {p} {a} 0 {e0} 99999 {N0} {T} {Mb} <outdir> {','.join(map(str, groups))}")
    if tail:
        for s in (F(1, 2), F(1, 6), F(1, 36)):
            n = min_N0(p, a, e0, T, scale=s, start=N0)
            print(f"  tail constant x{s}: N0 = {n} ({100*(N0-n)/N0:.0f}% shorter head, "
                  f"sign table ~{100*(1-(n/N0)**2):.0f}% cheaper)")
    return N0


if __name__ == "__main__":
    args = sys.argv[1:]
    if not args:
        print(__doc__); sys.exit(1)
    p = int(args[0]); kw = dict(T=1, budget=480, mem=12, tail=False)
    i = 1
    while i < len(args):
        if args[i] == '--tail':
            kw['tail'] = True; i += 1
        else:
            kw[args[i][2:]] = int(args[i + 1]); i += 2
    plan(p, **kw)
