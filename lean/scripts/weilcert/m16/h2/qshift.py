# Move 16 H2: the continuous-shift sequence q_d(u) = W(g_d(. - u)), g_d = hat_d * hat_d, and the Landau-type
# criterion q_d(u) <= q_d(0) (odd 2x2: Q(hat(x-u/2) - hat(x+u/2)) = 2(q(0) - q(u))).  usage: qshift.py d umax step
import sys; sys.path.insert(0,'/home/dev/pureport/port308/weil/m16')
import numpy as np
from math import log, sqrt, pi, cosh, sinh, exp
from fcols import G, arch, vm
d=float(sys.argv[1]); umax=float(sys.argv[2]); st=float(sys.argv[3])
N=int(exp(umax+2*d))+2; lam=vm(N); ns=np.nonzero(lam)[0]; Ls=np.log(ns); w=lam[ns]/np.sqrt(ns)
def q(u):
    v=d*d*2*cosh(u/2)*(sinh(d/4)/(d/4))**4 - G(d,u,0.0)*log(pi) + arch(d,u)
    m=np.abs(Ls-u)<2*d
    for L,ww in zip(Ls[m],w[m]): v-=ww*(G(d,u,L)+G(d,u,-L))
    return v
q0=q(0.0); zs=np.load('/home/dev/pureport/port308/weil/m16/h1/zeros.npy')
H=lambda g: (16*np.sin(g*d/2)**4/(d*d*g**4))
us=np.arange(st,umax+1e-9,st); qs=np.array([q(u) for u in us])
gap=(q0-qs)/q0
zside=lambda u: 2*np.sum(H(zs)*np.cos(zs*u))
print('d',d,'q(0) %.10e  zero side %.10e'%(q0,zside(0.0)))
i=np.argmin(gap); print('min_u (q0-q(u))/q0 = %.4e at u=%.3f ; max q(u)/q0 = %.4e'%(gap[i],us[i],qs.max()/q0))
for U in [1,2,4,6,8,10,12,14]:
    m=us<=U
    if m.any(): j=np.argmin(gap[m]); print('  u<=%g: min gap %.4e at %.3f   check zero side at that u: %.4e'%(U,gap[m][j],us[m][j],(q0-zside(us[m][j]))/q0))
print('profile (u, gap, gap/u^2 for small u):')
for u0 in [0.01,0.05,0.1,0.2,0.3,0.44,0.5,1,2]:
    j=np.argmin(np.abs(us-u0)); print('  u=%.3f gap %.4e  gap/u^2 %.4e'%(us[j],gap[j],gap[j]/us[j]**2))
for lo,hi in [(0.3,2),(2,4),(4,6),(6,8),(8,10),(10,12),(12,14)]:
    m=(us>=lo)&(us<=hi)
    if m.any(): j=np.argmin(gap[m]); print('  [%g,%g]: min gap %.4e at %.3f (zeros: %.4e)'%(lo,hi,gap[m][j],us[m][j],(q0-zside(us[m][j]))/q0))
