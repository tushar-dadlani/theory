# Control: curves over F_p, where RH is a theorem (Weil).  s(m) = (q^m + 1 - N_m)/q^(m/2) = sum_i e^{i m theta_i}
# is a positive-definite sequence of rank 2g; a fake off-circle root makes it unbounded and non-PD.
import numpy as np, itertools
def count_Fp(f,p):
    sq=np.zeros(p,int)
    for y in range(p): sq[y*y%p]+=1
    N=1  # one point at infinity (odd degree model)
    for x in range(p): N+=sq[f(x,p)%p]
    return N
def count_Fp2(coef,p):
    # F_{p^2} = F_p[t]/(t^2 - r), r a non-residue
    r=next(a for a in range(2,p) if pow(a,(p-1)//2,p)==p-1)
    mul=lambda a,b:((a[0]*b[0]+r*a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p)
    els=[(a,b) for a in range(p) for b in range(p)]
    sqc={}
    for y in els: s=mul(y,y); sqc[s]=sqc.get(s,0)+1
    N=1
    for x in els:
        v=(0,0); pw=(1,0)
        for c in coef:  # coef[k] for x^k
            v=((v[0]+c*pw[0])%p,(v[1]+c*pw[1])%p); pw=mul(pw,x)
        N+=sqc.get(v,0)
    return N
def angles_g2(N1,N2,p):
    a1=N1-p-1; a2=(N2-p*p-1+a1*a1)//2   # L(T)=1+a1 T+a2 T^2+p a1 T^3+p^2 T^4 (sign conv: a1 = N1-p-1)
    roots=np.roots([p*p,p*a1,a2,a1,1])  # reciprocal roots alpha: L(T)=prod(1-alpha T)
    al=1/roots; return al
def report(name,al,p,M=40):
    th=al/np.sqrt(p)
    s=np.array([np.sum(th**m).real for m in range(M)])
    T=np.array([[s[abs(i-j)] for j in range(M)] for i in range(M)])
    ev=np.linalg.eigvalsh(T)
    print('%s: |alpha|/sqrt(p) = %s ; max|s(m)| (m<%d) = %.3f (2g = %d); Toeplitz eig min %.2e, #eig > 1e-8: %d'%(
        name,np.round(np.abs(th),6),M,np.abs(s[1:]).max(),len(al),ev[0],np.sum(ev>1e-8)))
p=101; f=lambda x,p:x**3+x+1
N1=count_Fp(f,p); a=p+1-N1; al=np.roots([1,-a,p])
report('E: y^2=x^3+x+1 /F_101 (a_p=%d)'%a,al,p)
p=13; coef=[1,1,0,0,0,1]  # y^2 = x^5 + x + 1
N1=count_Fp(lambda x,p:x**5+x+1,p); N2=count_Fp2(coef,p)
al=angles_g2(N1,N2,p); report('C: y^2=x^5+x+1 /F_13 (N1=%d,N2=%d)'%(N1,N2),al,p)
fake=al.copy(); fake[0]*=1.05; fake[1]*=1.05; report('fake: two conjugate roots scaled by 1.05',fake,p)
