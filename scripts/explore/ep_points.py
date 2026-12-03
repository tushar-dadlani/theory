"""Rational points on the congruent-number curve E_p : y^2 = x^3 - p^2 x (2-descent + conic parametrization).

Usage: python3 ep_points.py p [B]

Looks for points x = -u^2/w^2 with p w^2 - u^2 = e a^2 and p w^2 + u^2 = e b^2 (e | 2p): parametrizes the
first conic from a small point and searches the parameter (m, n) up to B, so u, w reach about B^2.
Found the points used for BSD_E53/61/101/109/149 (Millennium/BSDp5*, Audit/BridgeBSDp5*) in seconds.
"""
import math,sys
from fractions import Fraction
p=int(sys.argv[1]);B=int(sys.argv[2]) if len(sys.argv)>2 else 400
def issq(v): return v>=0 and math.isqrt(v)**2==v
found=[]
for e in (1,2,p,2*p):
  # conic Q(w,u,a)= p w^2 - u^2 - e a^2 = 0 ; find small point
  P0=None
  for w in range(1,200):
    for u in range(0,200):
      r=p*w*w-u*u
      if r>0 and r%e==0 and issq(r//e): P0=(w,u,math.isqrt(r//e));break
    if P0: break
  if not P0: continue
  coef=(p,-1,-e)
  Bf=lambda X,Y: sum(c*x*y for c,x,y in zip(coef,X,Y))
  for D in ((0,1,0),(0,0,1),(1,0,0)):
   for m in range(-B,B+1):
    for n in range(0,B+1):
      if math.gcd(m,n)!=1: continue
      # direction in plane spanned by two basis vectors
      bas=[v for v in ((1,0,0),(0,1,0),(0,0,1)) if v!=D]
      Dv=tuple(m*bas[0][i]+n*bas[1][i] for i in range(3))
      q=Bf(Dv,Dv); b=Bf(P0,Dv)
      P=tuple(q*P0[i]-2*b*Dv[i] for i in range(3))
      w,u,a=map(abs,P)
      if w==0 or u==0: continue
      g=math.gcd(w,u); w//=g;u//=g
      s=p*w*w+u*u
      if s%e==0 and issq(s//e):
        x=Fraction(-u*u,w*w); y2=x**3-p*p*x
        if y2>0 and issq(y2.numerator) and issq(y2.denominator):
          y=Fraction(math.isqrt(y2.numerator),math.isqrt(y2.denominator))
          print(p,e,x,y,flush=True); sys.exit()
   break
print(p,"none")
