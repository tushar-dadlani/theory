import sys, json, math
sys.path.insert(0,'/home/dev/pureport/port308/weil/m11/fast')
import mirror2 as M
from mirror2 import *
cj=json.load(open(sys.argv[1]))
exec(open('/home/dev/pureport/port308/weil/m11/r14/gen.py').read().split("g=G()")[0].split("d=D()",1)[1].join(["d=D()",""]) if False else "")
d=D(); d.a=F(cj['a']); d.K=cj['K']; d.P=40; T=F(cj['T']); d.M=math.ceil(float(2*d.a*T))+1; d.Mp=d.M; d.eT=F(1,2**40); d.NT=2*d.M
while tm(F(d.M),d.NT)>d.eT: d.NT+=2
ea=math.exp(float(d.a)); d.eL=F(math.floor(ea*1e8)-2,10**8); d.eH=F(math.ceil(ea*1e8)+2,10**8)
d.c0L=-F(114473,100000)-F(57721566490153291,10**17)-F(3,4)*invSucc(d.K)
d.L=[(-F(b),math.ceil(1/F(b)),max(1,math.ceil(F(b))),F(c)) for b,c in zip(cj['betas'],cj['c'])]
d.eps=F(-100)
g=G(); g.K0=10; g.NR=16; g.MR=1; g.eR=F(1,2**40); g.PB=230
for x0 in []:
    B=blk(d,g,x0); tb,_=wtLB(d,x0*x0,g.K0,d.K-g.K0)
    p=chkIF(d,g,x0,B,tb,x0,x0)[1]
    for w in [F(1,4096),F(1,1024),F(1,256)]:
        print(float(x0),float(w),'point %.5f  LB %.5f loss %.5f'%(p,chkIF(d,g,x0,B,tb,x0,x0+w)[1],p-chkIF(d,g,x0,B,tb,x0,x0+w)[1]))
x0=F(sys.argv[2])
B=blk(d,g,x0); tb,_=wtLB(d,x0*x0,g.K0,d.K-g.K0)
print('B',[float(v) for v in B],'tb',float(tb))
print('point',float(chkIF(d,g,x0,B,tb,x0,x0)[1]))
import numpy as np
