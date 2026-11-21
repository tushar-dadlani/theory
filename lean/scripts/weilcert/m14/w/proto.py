# prototype of the Lean moment checker: cubic models per piece (quart_rem constants), exact J, balls
import json, sys, math
from fractions import Fraction as F
import mpmath
from mpmath import mp, mpf
mp.dps = 50
KMAX = 99
def ex(x): return mp.exp(x)
def grid(X=F(3), q=12, target=0.1):
    # dyadic endpoints n/2^q; width chosen so A*delta <= target with A = pi*e^x
    pts=[F(0)]; s = 2**q
    while pts[-1] < X:
        x = pts[-1]
        A = 0.5 + math.pi*math.exp(float(x))*1.02
        w = 2*target/A
        n = max(1, int(w*s))
        nx = min(X, x + F(n, s))
        pts.append(nx)
    return pts
def quartK(Nv, Ce, Fm, ed, eA):
    A = Nv + Ce*ed
    return Fm*(A**4*eA/24 + Ce*ed/24 + (Nv+Ce)*Ce*ed/6 + Ce*Ce*ed*ed/8 + Ce*ed*(A*A + A*(Nv+Ce) + (Nv+Ce)**2)/12)
def run(v0, pts):
    cen = [mpf(0)]*(KMAX+1); rad = [mpf(0)]*(KMAX+1)
    for j in range(len(pts)-1):
        a, b = pts[j], pts[j+1]; m = (a+b)/2; d = (b-a)/2
        mm = mpf(m.numerator)/m.denominator; dd = mpf(d.numerator)/d.denominator
        es = [mpf(0)]*4; Ks = mpf(0)
        for c in (0,1):
            C = mp.pi*(c+1)**2; y = C*ex(mm); Phi = ex(v0*mm - y)
            aa = v0 - y
            e = [Phi, aa*Phi, (aa*aa - y)*Phi/2, (aa**3 - 3*aa*y - y)*Phi/6]
            for i in range(4): es[i] += e[i]
            ed = ex(dd)*(1+mpf(10)**-20); Ce = y*(1+mpf(10)**-18)
            eA = ex((v0 + Ce*ed)*dd)*(1+mpf(10)**-18)
            Ks += quartK(mpf(v0), Ce, Phi*(1+mpf(10)**-15), ed, eA)
        # radius of e's from evaluation: ~ 2^-80 absolute on Phi (rdn) -> use relative 1e-15 + abs 2^-120
        er = [abs(x)*mpf(10)**-15 + mpf(2)**-118 for x in es]
        # J_{k,i} exact via mp (high precision)
        bp = mpf(b.numerator)/b.denominator; ap = mpf(a.numerator)/a.denominator
        D = [(bp**(p+1) - ap**(p+1))/(p+1) for p in range(KMAX+5)]
        for k in range(KMAX+1):
            J = [D[k], -mm*D[k] + D[k+1], mm*mm*D[k] - 2*mm*D[k+1] + D[k+2], -mm**3*D[k] + 3*mm*mm*D[k+1] - 3*mm*D[k+2] + D[k+3]]
            cen[k] += sum(es[i]*J[i] for i in range(4))
            rad[k] += sum(er[i]*abs(J[i]) for i in range(4)) + Ks*bp**k*dd**5*2/5
    return cen, rad
d = json.load(open("mom110.json")); ma=[mpf(x) for x in d["ma"]]; mb=[mpf(x) for x in d["mb"]]
target = float(sys.argv[1]) if len(sys.argv)>1 else 0.1
pts = grid(target=target)
print("pieces", len(pts)-1)
for v0, mt in ((mpf(1)/2, ma), (mpf(0), mb)):
    cen, rad = run(v0, pts)
    # true moment over [0,3] of gT only differs from full by tails (GV-gT, x>3): compare to full moments
    worst = max((rad[k]/mt[k]) for k in range(21))
    dev = max(abs(cen[k]-mt[k])/mt[k] for k in range(21))
    print("v0", v0, "max rel radius k<=20", mpmath.nstr(worst,3), "max rel dev from full moment k<=20", mpmath.nstr(dev,3))
    print("   k=99 rel radius", mpmath.nstr(rad[99]/mt[99],3), "dev", mpmath.nstr(abs(cen[99]-mt[99])/mt[99],3))
    json.dump({"cen":[str(x) for x in cen],"rad":[str(x) for x in rad]}, open(f"proto_{float(v0)}.json","w"))
