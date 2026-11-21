# E7: rigidity of the prime 2: at support a (only n = 2 in the window), replace 2 by a fake p' with weight
# log p' * p'^{-1/2} at u = log p'; scan lambda_min of W_inf + W_{p'} on the hat span (mpmath 30 digits).
import sys, mpmath as mp; sys.path.insert(0, '/home/dev/pureport/port308/weil'); import weil
mp.mp.dps = 30
a = mp.mpf(sys.argv[1]); k = int(sys.argv[2]); d = 2*a/(k+1)
inf = []; Mc = []
for j in range(k):
    D = j*d; Mc.append(weil.G(d, D, 0)); inf.append(weil.h_term(d, D) - weil.G(d, D, 0)*mp.log(mp.pi) + weil.arch_u(d, D))
def toe(c):
    Q = mp.matrix(k, k)
    for i in range(k):
        for j in range(k): Q[i, j] = c[abs(i-j)]
    return Q
M = toe(Mc); Li = mp.inverse(mp.cholesky(M))
def lmin(p):
    L = mp.log(p); c = [inf[j] - L/mp.sqrt(p)*(weil.G(d, j*d, L) + weil.G(d, j*d, -L)) for j in range(k)] if p else inf
    ev = mp.eigsy(Li*toe(c)*Li.T, eigvals_only=True); return min(ev)
print('a=%s k=%d  W_inf alone: %.3e' % (sys.argv[1], k, lmin(0)))
for p in sys.argv[3:]:
    print('  p=%s  lam_min=%.4e' % (p, lmin(mp.mpf(p))), flush=True)
