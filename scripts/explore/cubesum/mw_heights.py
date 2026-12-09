"""Numerical checks for Audit/BridgeBSDCubeMW*: chord formula, x(3Q) = Phi/M, the resultant
certificates F1 Phi + G1 M = 243 a^17 and F2 Phi + G2 M = 124416 D^5 b^17, and the ratios
H(P+S)/H(P)^2, H(P+2S)/H(P)^2, H(P)^9/H(3P) along multiples of S (p = 17, 53, 71, 89).
"""
from fractions import Fraction as F
import random
def add(P,Q):
    if P is None: return Q
    if Q is None: return P
    (x1,y1),(x2,y2)=P,Q
    if x1==x2:
        if y1+y2==0: return None
        l=3*x1*x1/(2*y1)
    else: l=(y2-y1)/(x2-x1)
    x3=l*l-x1-x2; return (x3,-(l*(x3-x1)+y1))
H=lambda P: 1 if P is None else max(abs(P[0].numerator),P[0].denominator)
pts={17:(F(84),F(684)),53:(F(2604),F(132876)),71:(F(516),F(11628)),89:(F(156),F(612))}
for p,S in pts.items():
    D=-432*p*p
    S2=add(S,S); worst_add={1:0,2:0}; worst_trip=0; worst_K=0
    P=None
    for n in range(1,9):
        P=add(P,S)
        x,y=P; a,b=x.numerator,x.denominator
        # chord formula check vs S
        if x!=S[0]:
            x0,y0=S
            assert add(P,S)[0]==(x0*x*x+x0*x0*x-2*y0*y+2*D)/(x-x0)**2
        T=add(add(P,P),P)
        Phi=a**9-96*D*a**6*b**3+48*D**2*a**3*b**6+64*D**3*b**9
        M=9*a**8*b+72*D*a**5*b**4+144*D**2*a**2*b**7
        assert T[0]==F(Phi,M)
        F1=243*a**8+1836*D*a**5*b**3+3600*D**2*a**2*b**6; G1=2388*D*a**6*b**2-1216*D**2*a**3*b**5-1600*D**3*b**8
        F2=1944*D**2*b**8+1044*D*a**3*b**5+135*a**6*b**2; G2=-1112*D**2*a*b**7+1444*D*a**4*b**4-15*a**7*b
        assert F1*Phi+G1*M==243*a**17 and F2*Phi+G2*M==124416*D**5*b**17
        h=H(P)
        for k,R in [(1,S),(2,S2)]: worst_add[k]=max(worst_add[k],H(add(P,R))/h**2)
        worst_trip=max(worst_trip,h**9/H(T))
        from math import gcd
        worst_K=max(worst_K,gcd(Phi,M))
    print(p,'max H(P+S)/H^2=%.3g H(P+2S)/H^2=%.3g max H^9/H(3P)=%.3g gcd=%d  K0=%d'%(worst_add[1],worst_add[2],worst_trip,worst_K,243*124416*abs(D)**5))
