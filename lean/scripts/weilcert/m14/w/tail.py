import sys, json, mpmath
from mpmath import mp, mpf
mp.dps = 80
d = json.load(open("mom110.json")); ma=[mpf(x) for x in d["ma"]]; mb=[mpf(x) for x in d["mb"]]
N = 100
L0 = [(ma[k] + (-1)**k*mb[k])/(mp.factorial(k)*2**k) for k in range(N+1)]
a = [mpf(1)/2]+[mpf(0)]*N
for k in range(1,N+1): a[k] += L0[k-1]/2 + (L0[k-2]/2 if k>=2 else 0)
def lamA(a):
    c = [a[0]] + [sum(mp.binomial(k-1,j-1)*a[j] for j in range(1,k+1)) for k in range(1,N+1)]
    l = [None]*(N+1)
    for n in range(0,N):
        l[n+1] = 2*((n+1)*c[n+1] - sum(l[j+1]*c[n-j] for j in range(n)))
    return l
l = lamA(a)
# derivatives wrt a_j (relative)
h = mpf(10)**-40
D = {}
for j in range(1,N+1):
    a2 = list(a); a2[j] += h*a[j]
    l2 = lamA(a2); D[j] = [(l2[n]-l[n])/(h*a[j]) for n in range(1,N+1)]; D[j].insert(0,0)
def I(v):  # int_0^inf e^{vx} psi(e^x) dx
    f = lambda x: mp.exp(v*x)*mp.jtheta(3,0,mp.exp(-mp.pi*mp.exp(x)))/2 - mp.exp(v*x)/2 if False else mp.exp(v*x)*sum(mp.exp(-mp.pi*m*m*mp.exp(x)) for m in range(1,6))
    return mp.quad(f,[0,1,2,3,4,6])
for rho in [4,8,12,16]:
    Ia, Ib = I(mpf(1)/2+rho), I(mpf(rho))
    Lb = [(Ia+Ib)/rho**k/2**k for k in range(N+1)]   # bound for L0[k] (times k!/k!)
    U = [0]+[Lb[j-1]/2 + (Lb[j-2]/2 if j>=2 else 0) for j in range(1,N+1)]
    for J in [20,25,30,35,40,50]:
        E = max(sum(abs(D[j][n])*U[j] for j in range(J+1,N+1))/l[n] for n in range(1,N+1))
        print("rho",rho,"J",J,"max rel tail err", mpmath.nstr(E,3))
# precision on a_j (relative eps) for j<=J
for J in [30,40]:
    E = max(sum(abs(D[j][n])*a[j] for j in range(1,J+1))/l[n] for n in range(1,N+1))
    print("J",J,"relsens a", mpmath.nstr(E,4))
