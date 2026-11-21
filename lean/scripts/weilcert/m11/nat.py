import numpy as np
from lp import Omega,qhat
def ktail_ft(t,a,N=200000):
    n=np.arange(N)[:,None]; c=2*n+0.5
    terms=2*np.exp(-2*a*c)*(c*np.cos(2*a*t)-t*np.sin(2*a*t))/(c**2+t**2)
    return 2*terms.sum(0)   # symmetric: both sides
t=np.concatenate([np.linspace(0,60,3000),np.linspace(60,400,1500)])
for a in [0.04,0.06,0.08,0.1,0.15,0.2,0.25,0.3,0.3466]:
    K=np.concatenate([ktail_ft(t[i:i+500],a,N=int(40/a)) for i in range(0,len(t),500)])
    base=Omega(t)+qhat(t,a)
    best=max(((base+al*K).min(),al) for al in np.linspace(0,2,81))
    i=np.argmin(base+best[1]*K)
    print(a,'best alpha %.3f min %.4f at t=%.2f'%(best[1],best[0],t[i]),' alpha=1: %.4f'%((base+K).min()),flush=True)
