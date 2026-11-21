# maximise eps on a grid (no tail, no regularisation), report where Phi is tight.  usage: diag.py a T pb wmax wstep
import sys, numpy as np
sys.path.insert(0,'/home/dev/pureport/port308/weil/m11/g3')
from lp3 import atomv, base
from scipy.optimize import linprog
from fractions import Fraction as Fr
a=float(Fr(sys.argv[1])); T=float(sys.argv[2]); pb=[float(Fr(x)) for x in sys.argv[3].split(',')]; wmax=float(sys.argv[4]); wst=float(sys.argv[5])
b2=2*a; pps=[(n,L) for n,L in [(2,np.log(2)),(3,np.log(3)),(4,np.log(2)),(5,np.log(5))] if np.log(n)<b2]
u=np.unique(np.concatenate([np.linspace(0,T,int(T*20)),np.linspace(0,30,6000)]))
B=base(u,a,639)-sum(2*L/np.sqrt(n)*np.cos(u*np.log(n)) for n,L in pps)
atoms=[(b,0.0) for b in [2.0**k for k in range(-2,9)]]+[(b,w) for b in pb for w in np.arange(wst,wmax+1e-9,wst)]
A=np.array([atomv(u,a,at) for at in atoms]).T
od=np.where(u>0,-np.sin(b2*u)/np.where(u>0,u,1),-b2)
for name,M in [('Krein only',A),('Krein+odd',np.hstack([A,od[:,None]]))]:
    sc=np.abs(M).max(0); sc[sc==0]=1; Ms=M/sc; n=Ms.shape[1]
    r=linprog(np.concatenate([np.zeros(2*n),[-1]]),A_ub=np.hstack([-Ms,Ms,np.ones((len(u),1))]),b_ub=B,
              bounds=[(0,1e4)]*(2*n)+[(None,1)],method='highs-ipm')
    if r.x is None: print(name,'fail',r.message[:50]); continue
    c=r.x[:n]-r.x[n:2*n]; v=B+Ms@c
    tight=u[v<v.min()+0.1*abs(v.min())+1e-12]
    print('%s a=%.3f grid-eps %.4e status %d ; tight u in [%.2f..%.2f] (%d pts) ; sum|c| %.0f'%(name,a,v.min(),r.status,tight.min(),tight.max(),len(tight),np.abs(c/sc).sum()),flush=True)
