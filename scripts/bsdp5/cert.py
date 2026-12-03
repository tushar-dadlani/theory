import math, sys
def an32(n):
    s=0; M=int(math.isqrt(n))+1
    for a in range(-M,M+1):
        if a%4!=1: continue
        r=n-a*a
        if r<0 or r%4: continue
        c2=r//4; c=math.isqrt(c2)
        if c*c!=c2: continue
        for cc in ([c,-c] if c else [0]):
            s+=(-1)**abs(cc)*a
    return s
def chi(p,n):
    r=n%p
    if r==0: return 0
    return 1 if pow(r,(p-1)//2,p)==1 else -1
def an(p,n): return an32(n)*chi(p,n)
def cert(p,N,a,b,A,eps=None,E2=None):
    r=a/(a+b+1)
    assert r>=math.exp(-1.1106/p)
    if eps is None: eps=math.exp(-1.1108/p)*0.9999
    if E2 is None: E2=math.exp(2*A)*1.0001
    F0=(A+.5)*p*0.90025*eps-.5*E2*r
    head=0; worst=[]
    for n in range(2,N+2):
        t=max(0,-an(p,n))
        if t:
            m=n-1; U=0.90033*p/(m+1); e=r**(m+1)
            h=t*0.36788*U*(e+U*e); head+=h; worst.append((round(h,2),n,t))
    Kt=(a+b+1)/(b+1); At=6*.36788*2*p*.90033
    tail=Kt*At*r**(N+2)
    return round(F0,2),round(head,2),round(tail,4),round(F0-head-tail,3),sorted(worst)[-4:]
if __name__=="__main__":
    p=int(sys.argv[1])
    for A in [1.5,2,2.5,3]:
        print(A,cert(p,int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),A))
