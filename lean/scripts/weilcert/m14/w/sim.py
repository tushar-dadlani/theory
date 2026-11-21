# simulate certificate: moments k<=K with rel err eps, tails for k>K by X^{k-K} m_K + k! T
import sys, json, mpmath
from mpmath import mp, mpf, iv
mp.dps = 60
d = json.load(open("mom110.json")); ma=[mpf(x) for x in d["ma"]]; mb=[mpf(x) for x in d["mb"]]
N = 100
def g(v,x): return mp.exp(v*x)*sum(mp.exp(-mp.pi*m*m*mp.exp(x)) for m in range(1,5))
def run(K, X, eps):
    X = mpf(X)
    T = {v: mp.quad(lambda x: mp.exp(x)*g(v,x), [X, X+1, X+3]) for v in (mpf(0), mpf(1)/2)}
    lo = {}; hi = {}
    for v, m in ((mpf(1)/2, ma), (mpf(0), mb)):
        for k in range(N+1):
            if k <= K: lo[(v,k)] = m[k]*(1-eps); hi[(v,k)] = m[k]*(1+eps)
            else: lo[(v,k)] = mpf(0); hi[(v,k)] = X**(k-K)*m[K]*(1+eps) + mp.factorial(k)*T[v]
    iv.dps = 60
    A = [iv.mpf(mpf(1)/2)] + [None]*N
    def L0(k):
        a = iv.mpf([lo[(mpf(1)/2,k)], hi[(mpf(1)/2,k)]]); b = iv.mpf([lo[(mpf(0),k)], hi[(mpf(0),k)]])
        return (a + (b if k%2==0 else -b))/int(mp.factorial(k)*2**k)
    for j in range(1,N+1):
        A[j] = L0(j-1)/2 + (L0(j-2)/2 if j>=2 else 0)
        if j > K+1: A[j] = iv.mpf([0, A[j].b])   # a_j >= 0 known
    C = [A[0]] + [sum((A[j]*int(mp.binomial(k-1,j-1)) for j in range(1,k+1)), iv.mpf(0)) for k in range(1,N+1)]
    l = [None]*(N+1)
    for n in range(N):
        l[n+1] = 2*((n+1)*C[n+1] - sum((l[j+1]*C[n-j] for j in range(n)), iv.mpf(0)))
    worst = min((l[n].a/ ((l[n].a+l[n].b)/2)) for n in range(1,N+1))
    bad = [n for n in range(1,N+1) if l[n].a <= 0]
    print("K",K,"X",X,"eps",eps,"bad",bad[:5],"min lo/mid", mpmath.nstr(worst,6), "T", mpmath.nstr(T[mpf(0)],3), mpmath.nstr(T[mpf(1)/2],3))
for K in []:
    for X in [2.5, 3]:
        for eps in [1e-6]:
            run(K, X, mpf(eps))

for k in [0,10,20,25,30]: print(k, mpmath.nstr(ma[k],5), mpmath.nstr(mb[k],5))
print("----")
for K in [25]:
    for eps in [1e-7, 3e-7, 1e-6]:
        run(K, 3, mpf(eps))
