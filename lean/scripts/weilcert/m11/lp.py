import numpy as np, sys
from scipy.special import digamma
from scipy.optimize import linprog
def Omega(t): return np.real(digamma(0.25+0.5j*t))-np.log(np.pi)
def qhat(t,a):
    z1=0.5+1j*t; z2=-0.5+1j*t
    return 2*np.real((np.exp(z1*2*a)-1)/z1+(np.exp(z2*2*a)-1)/z2)
def vonM(N):
    L=np.zeros(N+1)
    for p in range(2,N+1):
        if all(p%q for q in range(2,int(p**.5)+1)):
            pk=p
            while pk<=N: L[pk]=np.log(p); pk*=p
    return L
def prime(t,a):
    s=np.zeros_like(t); L=vonM(int(np.exp(2*a))+2)
    for n in range(2,len(L)):
        if L[n]>0 and np.log(n)<2*a: s+=2*L[n]/np.sqrt(n)*np.cos(t*np.log(n))
    return s
def sinc(x): return np.sinc(x/np.pi)
def run(a,h,U,T=400,nt=8000,box=50):
    t=np.concatenate([np.linspace(0,40,nt),np.linspace(40,T,nt)])
    base=Omega(t)+qhat(t,a)-prime(t,a)
    us=np.arange(2*a+2*h,U,h)
    # bump at +-u: h*B((x-u)/h) has FT h^2 sinc(ht/2)^4 e^{-iut}; symmetric pair -> 2cos(ut)
    cols=[h*sinc(h*t/2)**4*2*np.cos(u*t) for u in us]
    A=np.array(cols).T
    n=len(us)
    # vars: c (n), eps ; maximize eps: base + A c >= eps
    cobj=np.zeros(n+1); cobj[-1]=-1
    Aub=np.hstack([-A,np.ones((len(t),1))]); bub=base
    res=linprog(cobj,A_ub=Aub,b_ub=bub,bounds=[(-box,box)]*n+[(None,None)],method='highs')
    c=res.x[:n]; eps=res.x[-1]
    # check on a much finer grid and far tail
    tf=np.linspace(0,T,200000); val=Omega(tf)+qhat(tf,a)-prime(tf,a)+np.array([h*sinc(h*tf/2)**4*2*np.cos(u*tf) for u in us]).T@c
    return eps,val.min(),np.abs(c).sum()*h, (Omega(base*0+T)-(abs(qhat(T,a))+0))
if __name__=="__main__":
 for a in [float(x) for x in sys.argv[1:]]:
    for h in [0.1,0.05]:
        print(a,h,run(a,h,U=2*a+3),flush=True)
