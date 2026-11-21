# Move 13: lambda_min of semi-local Weil forms W_S = W_inf + sum_{p in S} W_p on PWL(A) (hat basis).
# W_inf = pole + (-log pi) + digamma term (as in move-11 "arch only"); W_p = all prime powers p^k < e^{2A}.
# Normalisation: generalized eigenproblem Q c = lambda M c, M = L^2 Gram, i.e. lambda = inf W(f*f~)/||f||^2 (Python units).
import sys, json; sys.path.insert(0,'/home/dev/pureport/port308/weil')
import mpmath as mp
mp.mp.dps = 30
def load(A, k): return json.load(open(f'/home/dev/pureport/port308/weil/m13/cols_{A}_{k}.json'))
def col(o, S, pole=True):
    k = o['k']; c = [mp.mpf(o['arch'][j]) + mp.mpf(o['logpi'][j]) + (mp.mpf(o['pole'][j]) if pole else 0) for j in range(k)]
    for n, v in o['pp'].items():
        n = int(n); p = min(q for q in range(2, n+1) if n % q == 0)
        if p in S: c = [c[j] + mp.mpf(v[j]) for j in range(k)]
    return c
def toe(c):
    k = len(c); Q = mp.matrix(k, k)
    for i in range(k):
        for j in range(k): Q[i, j] = c[abs(i-j)]
    return Q
def eig(o, cs, want_vec=False):
    """even-sector ground state (ground state is even in all cases checked) and odd-sector min"""
    k = o['k']; M = toe([mp.mpf(x) for x in o['M']]); res = []
    h = k//2; Be = mp.matrix(k, h+1); Bo = mp.matrix(k, h)
    for j in range(h+1): Be[j, j] = 1; Be[k-1-j, j] = 1
    for j in range(h): Bo[j, j] = 1; Bo[k-1-j, j] = -1
    L = {}
    for nm, B in (('e', Be), ('o', Bo)):
        Mb = B.T*M*B; Lc = mp.cholesky(Mb); Li = mp.inverse(Lc); L[nm] = (B, Li)
    out = []
    for c in cs:
        Q = toe(c); r = {}
        for nm in ('e', 'o'):
            B, Li = L[nm]; E, V = mp.eigsy(Li*(B.T*Q*B)*Li.T)
            i0 = min(range(len(E)), key=lambda i: E[i]); r[nm] = E[i0]
            if nm == 'e': r['v'] = B*(Li.T*V[:, i0])   # ground state in the hat basis, M-normalised
        out.append(r)
    return out, M
