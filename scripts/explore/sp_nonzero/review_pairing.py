"""Referee check of docs/sp_nonzero_probe_p1.md section 6, Steps 1-2, at the level of SINGLE orbit units
(the doc only tests subgroup sums).

Claim under test.  At a place v0 | 2 of L = K(x^2(E[p])) with inertia tau = sigma_alpha c, the local images
a_h of the orbit units satisfy  a_{iota h} = i * conj_tau(a_h),  iota(h) = alpha * conj(h),  and
a_h = 1 mod (1+i).  Writing a = A + B i (A, B in O_U) one gets, for a pair (h, iota h):
      a_h + i a_{iota h} = a - conj(a) = 2 B i        ->  ord_2 >= 1,
whereas a generic sum a_k + i a_m of two residue-1 units only has ord_2 >= 1/2.

Sharp consequence (independent of how alpha is normalised, and of the choice of p-torsion generator):
for f in G = (O/p)^x/mu4 consider  Z_f = w_1 + i w_f  and its |G| K-conjugates  w_g + i w_{gf}.
At v0 the conjugate g is a tau-pair iff g f = alpha conj(g); a solution g exists iff f1*f2 = -1 (mod p)
(in CRT coordinates), and then there are exactly p-1 such g in G.  Hence:
      f1 f2 = -1:   at least p-1 of the |G| conjugates have ord_2 >= 1          (prediction)
      otherwise:    no conjugate is forced (controls: f = (2,1), and f = (2,1/2), the latter being the
                    pairing that complex conjugation c itself would give if c were an inertia element)
Also checked: (w_1 - 1)/(1+i) is 2-integral at every conjugate (Lemma A residue form, doc section 5).

The orbit units are computed here DIRECTLY from x-coordinates, w = (1+i)(x^2-1)/(x^2+1), x = x([beta]P0),
not from the E_1^* values of probe_modl; only the generic CRT / rational-reconstruction / Newton-polygon
driver of scripts/explore/l4/probe_modl.py is reused (cross-validated against the analytic pipeline with
`--analytic` for small p).

usage: python3 -I review_pairing.py P1 [P2 ...]           (mod-l, exact; p <= 97 in a few minutes)
       python3 -I review_pairing.py --analytic 17          (theta functions, real P = 1/p, dps 300)
"""
import math
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "l4"))
from probe_modl import charpolys, newton_slopes, ec_gauss, primary  # noqa: E402


def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def crt_tools(p):
    a0, b0 = primary(p)
    rp = (-a0 * pow(b0, -1, p)) % p          # i mod pi
    inv2, invr = pow(2, -1, p), pow(rp, -1, p)

    def beta(x, y):
        return ((x + y) * inv2 % p, (x - y) * inv2 * invr % p)
    return rp, beta


def G_reps(p, rp):
    seen, reps = set(), []
    for x in range(1, p):
        for y in range(1, p):
            if (x, y) in seen:
                continue
            seen.update((x * pow(rp, k, p) % p, y * pow(-rp, k, p) % p) for k in range(4))
            reps.append((x, y))
    return reps


def test_fs(p):
    two = 2 % p
    h = pow(2, -1, p)
    return {
        'e=(1,-1)': (1, p - 1),
        '(2,-1/2)': (two, (p - h) % p),
        'ctl(2,1)': (two, 1),
        'ctl(2,1/2)': (two, h),
    }


class Fam:
    def __init__(self, p, which):
        self.p, self.which = p, which

    def __call__(self, T, lab):
        p, l, r = self.p, T.l, T.r
        rp, beta = crt_tools(p)
        key = '_rev_w'
        if not hasattr(T, key):
            wd = {}
            for x in range(1, p):
                for y in range(1, p):
                    a, b = beta(x, y)
                    X = ec_gauss(a, b, T.P0, r, l)[0]
                    X2 = X * X % l
                    wd[(x, y)] = (1 + r) * (X2 - 1) * pow(X2 + 1, -1, l) % l
            setattr(T, key, wd)
        wd = getattr(T, key)
        reps = G_reps(p, rp)
        if self.which == 'lemmaA':
            inv = pow(1 + r, -1, l)
            return [(wd[g] - 1) * inv % l for g in reps]
        f = test_fs(p)[self.which]
        return [(wd[g] + r * wd[(g[0] * f[0] % p, g[1] * f[1] % p)]) % l for g in reps]


def count_ge(slopes, t):
    return sum(m for s, m in slopes if s >= t)


def run_modl(p, workers):
    fams = {k: Fam(p, k) for k in list(test_fs(p)) + ['lemmaA']}
    res = charpolys(p, fams, batch=8, workers=workers)
    nG = (p - 1) ** 2 // 4
    ok = True
    for k in fams:
        sl = newton_slopes(res[k])
        if k == 'lemmaA':
            good = min(s for s, m in sl) >= 0
            print('p=%d %-11s min ord2 of (w-1)/(1+i) over %d conj = %s  %s'
                  % (p, k, nG, min(s for s, m in sl), 'OK' if good else 'FAIL'))
            ok &= good
            continue
        f = test_fs(p)[k]
        forced = (f[0] * f[1] + 1) % p == 0
        c = count_ge(sl, 1)
        pred = p - 1 if forced else 0
        good = c >= pred
        ok &= good
        print('p=%d %-11s f1f2=-1:%-5s #conj ord2>=1: %4d / %4d   predicted >= %4d  %s   slopes %s'
              % (p, k, forced, c, nG, pred, 'OK' if good else 'FAIL',
                 sorted((str(s), m) for s, m in sl)), flush=True)
    return ok


def run_analytic(p, dps=300):
    try:
        import mpmath  # noqa: F401
    except ImportError:
        sys.path.insert(0, os.environ.get("HEH_MPMATH", ""))
    from mpmath import mp, mpc, jtheta, exp, pi, nint, mpf, floor
    from fractions import Fraction as Fr
    mp.dps = dps
    q = exp(-pi)
    I = mpc(0, 1)

    def X(u):
        u = mpc(u.real - floor(u.real), u.imag - floor(u.imag))
        return (jtheta(3, pi * u, q) / jtheta(1, pi * u, q)) ** 2
    rp, beta = crt_tools(p)
    wd = {}
    for x in range(1, p):
        for y in range(1, p):
            a, b = beta(x, y)
            xx = X(mpc(a, b) / p)
            wd[(x, y)] = (1 + I) * (xx * xx - 1) / (xx * xx + 1)
    reps = G_reps(p, rp)

    def charpoly(vals):
        co = [mpc(1)]
        for v in vals:
            new = [mpc(0)] * (len(co) + 1)
            for k, c in enumerate(co):
                new[k + 1] += c
                new[k] -= v * c
            co = new
        tol = mpf(10) ** (-(dps // 3))
        for e in range(0, 400):
            sc = mpf(p) ** e
            out = []
            for c in co:
                A, B = nint(c.real * sc), nint(c.imag * sc)
                if abs(c.real * sc - A) > tol or abs(c.imag * sc - B) > tol:
                    break
                out.append((Fr(int(A), p ** e), Fr(int(B), p ** e)))
            else:
                return out, e
        return None, None
    fs = test_fs(p)
    for k in list(fs) + ['lemmaA']:
        if k == 'lemmaA':
            vals = [(wd[g] - 1) / (1 + I) for g in reps]
        else:
            f = fs[k]
            vals = [wd[g] + I * wd[(g[0] * f[0] % p, g[1] * f[1] % p)] for g in reps]
        co, e = charpoly(vals)
        if co is None:
            print('p=%d %-11s analytic: coefficients not recognised (raise dps)' % (p, k))
            continue
        sl = newton_slopes(co)
        print('p=%d %-11s analytic (real P=1/p, den p^%d): #conj ord2>=1: %d   slopes %s'
              % (p, k, e, count_ge(sl, 1), sorted((str(s), m) for s, m in sl)), flush=True)


def main():
    args = sys.argv[1:]
    if args and args[0] == '--analytic':
        for p in [int(a) for a in args[1:]] or [17]:
            run_analytic(p)
        return
    workers = int(os.environ.get('SP_WORKERS', '2'))
    ok = True
    for p in [int(a) for a in args] or [17, 41]:
        ok &= run_modl(p, workers)
    print('ALL OK' if ok else 'SOME PREDICTION FAILED')


if __name__ == '__main__':
    main()
