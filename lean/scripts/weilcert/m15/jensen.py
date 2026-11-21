# Jensen polynomials J^{d,n}(X) = sum_j C(d,j) gamma(n+j) X^j  (GORZ normalisation of gamma)
# usage: jensen.py gamma.json dps DMAX NMAX out.json [n0DMAX]
import sys, json, time, mpmath
from mpmath import mp, mpf
gj, dps, DMAX, NMAX, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
D0 = int(sys.argv[6]) if len(sys.argv) > 6 else DMAX
mp.dps = dps
G = [mpf(x) for x in json.load(open(gj))['gB']]
def coeffs(d, n): return [mp.binomial(d, j) * G[n + j] for j in range(d + 1)]
def ev(c, x): return sum(c[j] * x ** j for j in range(len(c)))
def evabs(c, x): return sum(abs(c[j] * x ** j) for j in range(len(c)))
# Hermite (physicists): x^k = k!/2^k sum_m H_{k-2m}/(m!(k-2m)!)
def to_hermite(c):
    d = len(c) - 1; h = [mpf(0)] * (d + 1)
    for k in range(d + 1):
        for m in range(k // 2 + 1):
            h[k - 2 * m] += c[k] * mp.factorial(k) / (mpf(2) ** k * mp.factorial(m) * mp.factorial(k - 2 * m))
    return h
def shift_scale(c, a, b):   # coefficients of p(a X + b)
    d = len(c) - 1; r = [mpf(0)] * (d + 1)
    for k in range(d + 1):
        for i in range(k + 1):
            r[i] += c[k] * mp.binomial(k, i) * a ** i * b ** (k - i)
    return r
def turan_ratio(c):
    """Turan Thm III (Hermite basis): sum_{j<=d-2} 2^j j! c_j^2 < 2^d (d-1)! c_d^2 => real simple zeros.
    affine normalisation: centre at mean of roots (c'_{d-1}=0 in Hermite basis is automatic? no) - choose b = mean root,
    a so that the Hermite coefficient h_{d-2} vanishes; return LHS/RHS (< 1 certifies)."""
    d = len(c) - 1
    if d < 2: return mpf(0)
    b = -c[d - 1] / (d * c[d])            # mean of roots
    p = shift_scale(c, mpf(1), b)        # centred: monomial coeff of X^{d-1} is 0
    # in Hermite basis with X -> aX: h_{d-2} = p_{d-2} a^{d-2} + p_d a^d * d(d-1)/4 ; zero when a^2 = -4 p_{d-2}/(d(d-1) p_d)
    a2 = -4 * p[d - 2] / (d * (d - 1) * p[d])
    if a2 <= 0: return mpf('inf')
    q = shift_scale(p, mp.sqrt(a2), mpf(0))
    h = to_hermite(q)
    lhs = sum(mpf(2) ** j * mp.factorial(j) * h[j] ** 2 for j in range(d - 1))
    return lhs / (mpf(2) ** d * mp.factorial(d - 1) * h[d] ** 2)
def analyse(d, n):
    c = coeffs(d, n)
    rts = mpmath.polyroots(c[::-1], maxsteps=400, extraprec=4 * dps)
    imx = max(abs(mpmath.im(r)) for r in rts)
    re = sorted([mpmath.re(r) for r in rts])            # negative, ascending: most negative first
    mags = [-x for x in re][::-1]                       # increasing magnitudes
    # log-ratio gaps of consecutive roots
    lg = [mp.log(mags[i + 1] / mags[i]) for i in range(d - 1)] if d > 1 else []
    minlg = min(lg) if lg else None
    # gap relative to mean spacing (scale-free)
    gaps = [mags[i + 1] - mags[i] for i in range(d - 1)]
    rel = (min(gaps) / ((mags[-1] - mags[0]) / (d - 1))) if d > 1 else None
    # certificate: d+1 test points with alternating signs; best ratio |J|/sum|terms| on a log grid between roots
    pts = [mpf(0)]
    for i in range(d - 1):
        lo, hi = mags[i], mags[i + 1]
        best = None
        for t in range(1, 40):
            x = -lo * (hi / lo) ** (mpf(t) / 40)
            r = abs(ev(c, x)) / evabs(c, x)
            if best is None or r > best[0]: best = (r, x)
        pts.append(best[1])
    pts.append(-2 * mags[-1])
    sg = [mpmath.sign(ev(c, x)) for x in pts]
    alt = all(sg[i] == (-1) ** i for i in range(len(sg)))
    eps = min(abs(ev(c, x)) / evabs(c, x) for x in pts)
    tr = turan_ratio(c)
    return dict(d=d, n=n, imax=mpmath.nstr(imx, 3), minlog=mpmath.nstr(minlg, 6) if minlg is not None else None,
                relgap=mpmath.nstr(rel, 6) if rel is not None else None, alt=alt,
                eps=mpmath.nstr(eps, 4), digits=mpmath.nstr(-mp.log10(eps), 4),
                turan=mpmath.nstr(tr, 5), r1=mpmath.nstr(mags[0], 8), rd=mpmath.nstr(mags[-1], 8))
t0 = time.time()
res = []
for d in range(2, DMAX + 1):
    for n in list(range(0, NMAX + 1)):
        res.append(analyse(d, n))
for d in range(DMAX + 1, D0 + 1):
    res.append(analyse(d, 0))
# Turan d=2 and higher order Turan d=3 margins
tur2 = [mpmath.nstr(1 - G[n - 1] * G[n + 1] / G[n] ** 2, 8) for n in range(1, len(G) - 1)]
def dl3(n):
    a, b, c, e = G[n - 1], G[n], G[n + 1], G[n + 2]
    v = 4 * (b * b - a * c) * (c * c - b * e) - (b * c - a * e) ** 2
    return v / (b * c) ** 2
tur3 = [mpmath.nstr(dl3(n), 8) for n in range(1, len(G) - 2)]
json.dump(dict(res=res, tur2=tur2, tur3=tur3, time=time.time() - t0), open(out, 'w'), indent=0)
print("time", time.time() - t0)
