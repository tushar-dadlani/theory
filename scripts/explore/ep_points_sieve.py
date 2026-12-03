"""Deeper point search on E_p : y^2 = x^3 - p^2 x: all 2-covers (d, e1 in +-{1,2,p,2p}), conic parametrization, residue sieve.
Usage: python3 ep_points_sieve.py p B   (B = parameter bound; B = 1500 takes ~1 h per p)"""
import math,sys
from fractions import Fraction
p=int(sys.argv[1]);B=int(sys.argv[2])
def issq(v): return v>=0 and math.isqrt(v)**2==v
def sqf(n):
  s=1 if n>0 else -1; n=abs(n); r=1; q=2
  while q*q<=n:
    while n%(q*q)==0: n//=q*q
    if n%q==0: r*=q; n//=q
    q+=1
  return s*r*n
M=64*63*65*11*17
QR=bytearray(M)
for t in range(M): QR[t*t%M]=1
D=[s*k for k in (1,2,p,2*p) for s in (1,-1)]
for d in D:
 for e1 in D:
  e2=sqf(d*e1); coef=(d,-p,-e1); P0=None
  for u in range(0,400):
    for w in range(0,400):
      if (u,w)==(0,0): continue
      r=d*u*u-p*w*w
      if r%e1==0 and issq(r//e1): P0=(u,w,math.isqrt(r//e1)); break
    if P0: break
  if not P0: continue
  # P(m,n) for direction Dv=(m,n,0): coordinates are quadratic forms in (m,n)
  def Pt(Dv):
    q=sum(c*x*x for c,x in zip(coef,Dv)); b=sum(c*x*y for c,x,y in zip(coef,P0,Dv))
    return tuple(q*P0[i]-2*b*Dv[i] for i in range(3))
  for basis in (((1,0,0),(0,1,0)),((1,0,0),(0,0,1)),((0,1,0),(0,0,1))):
   for m in range(-B,B+1):
    for n in range(1 if m<=0 else 0,B+1):
      if math.gcd(m,n)!=1: continue
      Dv=tuple(m*basis[0][i]+n*basis[1][i] for i in range(3))
      u,w,_=Pt(Dv)
      s=d*u*u+p*w*w
      if s==0 or s%e2: continue
      t=s//e2
      if t<0 or not QR[t%M]: continue
      if issq(t):
        u,w=abs(u),abs(w)
        if u==0 or w==0: continue
        g=math.gcd(u,w); u//=g; w//=g
        x=Fraction(d*u*u,w*w); y2=x**3-p*p*x
        if y2>0 and issq(y2.numerator) and issq(y2.denominator):
          print(p,x,Fraction(math.isqrt(y2.numerator),math.isqrt(y2.denominator)),flush=True); sys.exit()
print(p,"none",B)
