import sys, json, mpmath
from mpmath import mp, mpf
mp.dps = 60
d = json.load(open("mom110.json")); ma=[mpf(x) for x in d["ma"]]; mb=[mpf(x) for x in d["mb"]]
N = 100
def lam(ma, mb):
    L0 = [(ma[k] + (-1)**k*mb[k])/(mp.factorial(k)*2**k) for k in range(N+1)]
    a = [mpf(1)/2]+[mpf(0)]*N
    for k in range(1,N+1): a[k] += L0[k-1]/2 + (L0[k-2]/2 if k>=2 else 0)
    c = [a[0]] + [sum(mp.binomial(k-1,j-1)*a[j] for j in range(1,k+1)) for k in range(1,N+1)]
    l = [None]*(N+1)
    for n in range(0,N):
        l[n+1] = 2*((n+1)*c[n+1] - sum(l[j+1]*c[n-j] for j in range(n)))
    return a, c, l
a, c, l = lam(ma, mb)
ref = json.load(open("../b1000_100.json"))["lam"]
print("diff", max(abs(l[n]-mpf(ref[n-1])) for n in range(1,N+1)))
for k in [0,1,2,5,10,20,50,99,100]: print(k, mpmath.nstr(a[k],8), mpmath.nstr(c[k],8), mpmath.nstr(ma[k],8), mpmath.nstr(mb[k],8))
# sensitivity
S = [mpf(0)]*(N+1); Sa=[mpf(0)]*(N+1)
h = mpf(10)**-25
for k in range(N+1):
    for which in (0,1):
        m2a = list(ma); m2b = list(mb)
        if which==0: m2a[k] *= (1+h)
        else: m2b[k] *= (1+h)
        _,_,l2 = lam(m2a, m2b)
        for n in range(1,N+1): S[n] += abs(l2[n]-l[n])/h
for n in [1,2,5,10,20,50,80,100]: print("n",n,"lam",mpmath.nstr(l[n],8),"sens/rel",mpmath.nstr(S[n],5), "eps for 1/10:", mpmath.nstr(l[n]/S[n]/10,3))
print("min eps", mpmath.nstr(min(l[n]/S[n] for n in range(1,N+1)),3))
