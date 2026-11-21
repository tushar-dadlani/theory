import sys, mpmath as mp; sys.path.insert(0, '/home/dev/pureport/port308/weil/m16')
sys.argv = [sys.argv[0], '0', '3']; 
import importlib
mp.mp.dps = 30
sys.path.insert(0, '/home/dev/pureport/port308/weil'); import weil
def setup(a, k):
    a = mp.mpf(a); d = 2*a/(k+1); inf = []; Mc = []
    for j in range(k):
        D = j*d; Mc.append(weil.G(d, D, 0)); inf.append(weil.h_term(d, D) - weil.G(d, D, 0)*mp.log(mp.pi) + weil.arch_u(d, D))
    def toe(c):
        Q = mp.matrix(k, k)
        for i in range(k):
            for j in range(k): Q[i, j] = c[abs(i-j)]
        return Q
    Li = mp.inverse(mp.cholesky(toe(Mc)))
    def lmin(p):
        L = mp.log(p); c = [inf[j] - L/mp.sqrt(p)*(weil.G(d, j*d, L) + weil.G(d, j*d, -L)) for j in range(k)]
        return min(mp.eigsy(Li*toe(c)*Li.T, eigvals_only=True))
    return lmin
def edge(f, lo, hi, it=30):   # f(lo) >= 0 > f(hi)
    for _ in range(it):
        m = (lo+hi)/2
        if f(m) >= 0: lo = m
        else: hi = m
    return lo
for a, k in [(0.38, 39), (0.42, 39), (0.46, 45), (0.50, 49), (0.53, 53), (0.549, 59)]:
    f = setup(a, k); l2 = f(mp.mpf(2))
    if l2 < 0: print(a, 'p=2 negative', l2); continue
    pmax = min(mp.mpf(3)-mp.mpf('1e-9'), mp.e**(2*mp.mpf(a))-mp.mpf('1e-9'))
    lo = edge(lambda p: f(p), mp.mpf(2), mp.mpf('1.0001'))
    hi = edge(lambda p: f(p), mp.mpf(2), pmax) if f(pmax) < 0 else pmax
    print('a=%.3f k=%d lam(2)=%.2e  positivity window p in [%.8f, %.8f]  width %.2e' % (a, k, l2, lo, hi, hi-lo), flush=True)
