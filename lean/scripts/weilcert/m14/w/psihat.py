# a-posteriori certificate: Delta = g - lamhat, sigma = -rho + dphi' - lamhat*dphi, Delta = sigma*psihat - Delta*(eta + dphi*psihat)
import sys, json, mpmath
from mpmath import mp, mpf
mp.dps = 80
d = json.load(open("mom110.json")); ma=[mpf(x) for x in d["ma"]]; mb=[mpf(x) for x in d["mb"]]
N = 100; K = int(sys.argv[2]) if len(sys.argv)>2 else 25; X = mpf(3)
eps = mpf(sys.argv[1])
def g(v,x): return mp.exp(v*x)*sum(mp.exp(-mp.pi*m*m*mp.exp(x)) for m in range(1,5))
T = {v: mp.quad(lambda x: mp.exp(x)*g(v,x), [X, X+1, X+3]) for v in (mpf(0), mpf(1)/2)}
# a_j center and radius
def L0c(k): return (ma[k] + (-1)**k*mb[k])/(mp.factorial(k)*2**k)
def L0r(k):
    if k <= K: return eps*(ma[k]+mb[k])/(mp.factorial(k)*2**k)
    return None
A = [mpf(1)/2]+[0]*N; Ar = [mpf(0)]*(N+1)
for j in range(1,N+1):
    ks = [j-1] + ([j-2] if j>=2 else [])
    if max(ks) <= K:
        A[j] = sum(L0c(k) for k in ks)/2; Ar[j] = sum(L0r(k) for k in ks)/2
    else:
        hi = sum((X**(k-K)*(ma[K]+mb[K])*(1+eps) + mp.factorial(k)*(T[mpf(0)]+T[mpf(1)/2]))/(mp.factorial(k)*2**k) for k in ks)/2
        A[j] = hi/2; Ar[j] = hi/2
C = [A[0]] + [sum(mp.binomial(k-1,j-1)*A[j] for j in range(1,k+1)) for k in range(1,N+1)]
Cr = [mpf(0)] + [sum(mp.binomial(k-1,j-1)*Ar[j] for j in range(1,k+1)) for k in range(1,N+1)]
# lamhat: exact from centers, rounded to 2^-P
P = 64
rnd = lambda x: mp.floor(x*2**P)/2**P
lam = [None]*(N+1)   # lam[n] = lambda_n ; g_m = lam[m+1]
for n in range(N): lam[n+1] = 2*((n+1)*C[n+1] - sum(lam[j+1]*C[n-j] for j in range(n)))
gh = [rnd(lam[m+1]) for m in range(N)]      # g coefficients hat
# psihat ~ 1/phi
ps = [mpf(2)] + [0]*N
for n in range(1,N): ps[n] = rnd(-2*sum(C[i]*ps[n-i] for i in range(1,n+1)))
# rho = gh*phi - phi'  (coeff m, m<N): rho_m = sum_{j<=m} gh_j C_{m-j} - (m+1) C_{m+1}
rho = [sum(gh[j]*C[m-j] for j in range(m+1)) - (m+1)*C[m+1] for m in range(N)]
eta = [sum(ps[i]*C[m-i] for i in range(m+1)) - (1 if m==0 else 0) for m in range(N)]
sig = [abs(rho[m]) + (m+1)*Cr[m+1] + sum(abs(gh[j])*Cr[m-j] for j in range(m)) for m in range(N)]
dps_ = [sum(Cr[i]*abs(ps[m-i]) for i in range(1,m+1)) for m in range(N)]   # |dphi|*|psihat|
D = [0]*N
for m in range(N):
    D[m] = sum(sig[i]*abs(ps[m-i]) for i in range(m+1)) + sum(D[j]*(abs(eta[m-j]) + dps_[m-j]) for j in range(m))
print("max |psihat|", mpmath.nstr(max(abs(x) for x in ps),5))
print("min (lam - D)/lam", mpmath.nstr(min((lam[m+1]-D[m])/lam[m+1] for m in range(N)),6), "worst n", min(range(N), key=lambda m:(lam[m+1]-D[m])/lam[m+1])+1)
