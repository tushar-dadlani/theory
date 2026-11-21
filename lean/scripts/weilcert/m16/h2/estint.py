"""Rough interval-count estimator for a slope (second-order) checker: N ~ int sqrt(M2(u)/(2(Phi(u)-eps))) du,
M2 = sum |c_j| |atom_j''| + |base''| (numerical second differences).  usage: estint.py cert.json eps [primes as 2,3]"""
import sys, json, numpy as np
sys.path.insert(0,'/home/dev/pureport/port308/weil/m11/g3')
from lp3 import atomv, base
from fractions import Fraction as Fr
C=json.load(open(sys.argv[1])); eps=float(sys.argv[2]); a=float(Fr(C['a'])); T=float(C['T']); K=C.get('K',639)
pp=[int(x) for x in sys.argv[3].split(',')] if len(sys.argv)>3 else [2]
lam={2:np.log(2),3:np.log(3),4:np.log(2),5:np.log(5)}
u=np.linspace(1e-4,T,int(T*400)); h=u[1]-u[0]
def oddat(u): return -np.sin(2*a*u)/u
def s2at(u):
    b=2*a; return -(-b*b*np.sin(b*u)/u-2*b*np.cos(b*u)/u**2+2*np.sin(b*u)/u**3)
B=base(u,a,K)-sum(2*lam[n]/np.sqrt(n)*np.cos(u*np.log(n)) for n in pp)
terms=[B]+[c*atomv(u,a,(b,w)) for b,w,c in C['atoms'] if abs(c)>0]
if C.get('c_odd'): terms.append(C['c_odd']*oddat(u))
if C.get('d'): terms.append(C['d']*s2at(u))
if C.get("c_delta"): terms.append(C["c_delta"]*np.cos(2*a*u))
Phi=sum(terms)
M2=sum(np.abs(np.gradient(np.gradient(t,h),h)) for t in terms)
gap=np.maximum(Phi-eps,1e-30)
print('min Phi %.4e  ; est intervals %.0f (first-moment proxy %.0f)'%(Phi.min(),np.sum(np.sqrt(M2/(2*gap)))*h, np.sum(np.sum([np.abs(np.gradient(t,h)) for t in terms],0)/gap)*h))
