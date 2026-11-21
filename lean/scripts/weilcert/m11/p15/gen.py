import sys; sys.path.insert(0,'/home/dev/pureport/port308/weil/m11/p15')
from mirror import *
import time
d=D(); d.a=F(1,5); d.K=79; d.P=40; d.NT=96; d.M=25; d.Mp=25
d.eT=F(1,2**40)
assert tm(F(d.M),d.NT)<=d.eT
d.eL=F(12214027,10**7); d.eH=F(12214028,10**7)
lpiU=F(114473,100000); gU=F(57721566490153291,10**17)
d.c0L=-lpiU-gU-F(3,4)*invSucc(d.K)
bs=[F(1,2),F(1),F(2),F(4),F(8),F(16),F(64)]
cs=[F(12,1000),F(-99,1000),F(792,1000),F(-1095,1000),F(10266,1000),F(-32308,1000),F(76776,1000)]
d.L=[(-b,1,max(1,math.ceil(b)),c) for b,c in zip(bs,cs)]
d.eps=F(1,100)
k=2**20-1; dl=invSucc(k)+invSucc(k)
t0=time.time()
print('chk0',chk0(d,k)[0], float(chk0(d,k)[1]))
T=F(60); print('tail',tail(d,T)[0], float(tail(d,T)[1]))
# adaptive breakpoints
xs=[F(0)]; stack=[(F(0),T)]; out=[]
while stack:
    x0,x1=stack.pop()
    ok,lb=chkI(d,x0,x1+dl)
    if ok: out.append((x0,x1)); continue
    m=(x0+x1)/2; stack+=[(m,x1),(x0,m)]
    if x1-x0<F(1,2**30): print('FAIL',float(x0)); sys.exit(1)
out.sort()
bp=[F(0)]+[b for (_,b) in out]
print('intervals',len(out),'time',time.time()-t0)
open('/home/dev/pureport/port308/weil/m11/p15/bp.txt','w').write('\n'.join(f'{x.numerator}/{x.denominator}' for x in bp))
