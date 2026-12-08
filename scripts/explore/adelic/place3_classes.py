"""Place 3 of the sextic Hecke character: the nine classes of `lam3c c b` (BSDAdelThree1-4).

lam3c c b (z) = u * chi3S(u z)^b * omega^(2 c k),  u = uW k, k = kP z   (exact copy of the Lean definitions).
For each class: the conductor box (q, kappa), W from L_q(lam, kappa) = N(kappa) W, the full box identity
over all gamma mod q, f and s = W / conj f.  Then the map (v3(D) mod 6, D' mod 9) -> (c, b) = (e9(4D') mod 3,
v3 mod 3) is compared with the conductor column of local_global.out (26 seen classes of 36).
Run: python3 -I place3_classes.py
"""
import cmath
# ZW as (a,b) = a + b w, w^2 = -1 - w
def mul(z,w):
    a,b=z; c,d=w
    return (a*c - b*d, a*d + b*c - b*d)
UW=[(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]
def uW(k): return UW[k] if k<6 else (0,0)
def om(j): return uW((2*j)%6)
def prim(z): return z[0]%3==1 and z[1]%3==0
def kP(z):
    r=(z[0]%3, z[1]%3)
    for k in range(6):
        if prim(mul(uW(k),r)): return k
    return 6
def chi3S(z): return om(2*(((-z[1])%9)//3))
def zpow(z,n):
    r=(1,0)
    for _ in range(n): r=mul(r,z)
    return r
def lam3c(c,b,z):
    k=kP(z)
    if k==6: return (0,0)
    return mul(mul(uW(k), zpow(chi3S(mul(uW(k),z)),b)), om((2*c*k)))
W=cmath.exp(2j*cmath.pi/3)
def toC(z): return z[0]+z[1]*W
def cj(z): return (z[0]-z[1], -z[1])
def nW(z): return z[0]**2 - z[0]*z[1] + z[1]**2
def dft(q,lam,g):
    s=0
    for x in range(q):
        for y in range(q):
            beta=(x,y)
            s+=toC(lam(beta))*cmath.exp(2j*cmath.pi*(mul(beta,g)[1]%q)/q)
    return s
def fromC(c):
    # c = a + b W ; Im: b*sqrt3/2
    b=c.imag/(3**0.5/2); a=c.real + b/2
    A,B=round(a),round(b)
    assert abs(A+B*W-c)<1e-6, c
    return (A,B)
kap=(1,2)
def kdv(k,g):
    # k | g ?  g * cj(k) / N(k)
    t=mul(g,cj(k)); n=nW(k)
    return t[0]%n==0 and t[1]%n==0
for c in range(3):
  for b in range(3):
    lam=lambda z: lam3c(c,b,z)
    # periodicity check
    per=None
    for q in (3,9):
        if all(lam((x,y))==lam((x%q,y%q)) for x in range(27) for y in range(27)): per=q;break
    found=[]
    for q in (3,9):
      if q<per: continue
      for kk in ((1,0),kap):
        Wv=dft(q,lam,mul(kk,(1,0)))/nW(kk)
        try: Wz=fromC(Wv)
        except AssertionError: continue
        ok=True
        for gx in range(q):
          for gy in range(q):
            g=(gx,gy)
            L=dft(q,lam,mul(kk,g))
            if abs(L - nW(kk)*toC(cj(lam(g)))*Wv)>1e-6: ok=False
            if not kdv(kk,g) and abs(dft(q,lam,g))>1e-6: ok=False
        if ok: found.append((q,kk,Wz))
    out=[]
    for (q,kk,Wz) in found:
        f = (q,0) if kk==(1,0) else ( -(q//3)*1, -(q//3)*2)
        # s = W / cj f
        cf=cj(f); s=mul(Wz,cj(cf)); n=nW(cf)
        s=(s[0]//n, s[1]//n) if s[0]%n==0 and s[1]%n==0 else None
        out.append((q,kk,Wz,f,s))
    print("c",c,"b",b,"period",per,out)

E9={1:0,8:0,2:1,7:1,4:2,5:2}
A3={}
for c in range(3):
    for b in range(3):
        A3[(c,b)] = 4 if b else (1 if c==2 else 2)
import os, re
out=os.path.join(os.path.dirname(os.path.abspath(__file__)),"local_global.out")
seen={}
sec=False
for line in open(out):
    if "('sextic', 'l0')" in line: sec=True; continue
    if sec:
        m=re.match(r"\s+\((\d+), (\d+)\) \[\((\S+), (\d+), (\d+)\)\]", line)
        if not m: break
        seen[(int(m.group(1)),int(m.group(2)))]=int(m.group(4))
ok=0; unseen=[]
for v in range(6):
    for u in (1,2,4,5,7,8):
        c=E9[(4*u)%9]%3; b=v%3
        if (v,u) in seen:
            assert seen[(v,u)]==A3[(c,b)], (v,u,c,b)
            ok+=1
        else: unseen.append((v,u,c,b,A3[(c,b)]))
print("seen classes agreeing on the conductor exponent:", ok)
print("unseen (v, D' mod 9, c, b, a3):", unseen)
