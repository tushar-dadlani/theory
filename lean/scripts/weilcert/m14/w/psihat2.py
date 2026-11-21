import sys, json, mpmath
from mpmath import mp, mpf
mp.dps = 80
d = json.load(open("mom110.json")); ma=[mpf(x) for x in d["ma"]]; mb=[mpf(x) for x in d["mb"]]
pa = json.load(open("proto_0.5.json")); pb = json.load(open("proto_0.0.json"))
N = 100
ra = [mpf(pa["rad"][k]) + 2*abs(mpf(pa["cen"][k])-ma[k]) for k in range(N)]
rb = [mpf(pb["rad"][k]) + 2*abs(mpf(pb["cen"][k])-mb[k]) for k in range(N)]
def L0c(k): return (ma[k] + (-1)**k*mb[k])/(mp.factorial(k)*2**k)
def L0r(k): return (ra[k]+rb[k])/(mp.factorial(k)*2**k)
A = [mpf(1)/2]+[0]*N; Ar = [mpf(0)]*(N+1)
for j in range(1,N+1):
    ks = [j-1] + ([j-2] if j>=2 else [])
    A[j] = sum(L0c(k) for k in ks)/2; Ar[j] = sum(L0r(k) for k in ks)/2
C = [A[0]] + [sum(mp.binomial(k-1,j-1)*A[j] for j in range(1,k+1)) for k in range(1,N+1)]
Cr = [mpf(0)] + [sum(mp.binomial(k-1,j-1)*Ar[j] for j in range(1,k+1)) for k in range(1,N+1)]
P = 64
rnd = lambda x: mp.floor(x*2**P)/2**P
lam = [None]*(N+1)
for n in range(N): lam[n+1] = 2*((n+1)*C[n+1] - sum(lam[j+1]*C[n-j] for j in range(n)))
gh = [rnd(lam[m+1]) for m in range(N)]
ps = [mpf(2)] + [0]*N
for n in range(1,N): ps[n] = rnd(-2*sum(C[i]*ps[n-i] for i in range(1,n+1)))
rho = [sum(gh[j]*C[m-j] for j in range(m+1)) - (m+1)*C[m+1] for m in range(N)]
eta = [sum(ps[i]*C[m-i] for i in range(m+1)) - (1 if m==0 else 0) for m in range(N)]
sig = [abs(rho[m]) + (m+1)*Cr[m+1] + sum(abs(gh[j])*Cr[m-j] for j in range(m)) for m in range(N)]
dps_ = [sum(Cr[i]*abs(ps[m-i]) for i in range(1,m+1)) for m in range(N)]
D = [0]*N
for m in range(N):
    D[m] = sum(sig[i]*abs(ps[m-i]) for i in range(m+1)) + sum(D[j]*(abs(eta[m-j]) + dps_[m-j]) for j in range(m))
print("min (lam - D)/lam", mpmath.nstr(min((lam[m+1]-D[m])/lam[m+1] for m in range(N)),6))
