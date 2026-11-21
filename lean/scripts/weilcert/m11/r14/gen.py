"""Stage 2: adaptive blocks for the fast checker CxPhiFast (exact mirror mirror2.py). Writes blocks json."""
import sys, json, math, time
sys.path.insert(0,'/home/dev/pureport/port308/weil/m11/fast')
from mirror2 import *
cj=json.load(open(sys.argv[1])); eps=F(sys.argv[2]); out=sys.argv[3]
K0=int(sys.argv[4]) if len(sys.argv)>4 else 10
BL=int(sys.argv[5]) if len(sys.argv)>5 else 40
Tlim=F(sys.argv[6]) if len(sys.argv)>6 else None
d=D(); d.a=F(cj['a']); d.K=cj['K']; d.P=40; T=F(cj['T'])
th=float(2*d.a*T); d.M=math.ceil(th)+1; d.Mp=d.M
d.eT=F(1,2**40); NT=2*d.M
while tm(F(d.M),NT)>d.eT: NT+=2
d.NT=NT
ea=math.exp(float(d.a)); d.eL=F(math.floor(ea*1e8)-2,10**8); d.eH=F(math.ceil(ea*1e8)+2,10**8)
lpiU=F(114473,100000); gU=F(57721566490153291,10**17)
d.c0L=-lpiU-gU-F(3,4)*invSucc(d.K)
d.L=[(-F(b),math.ceil(1/F(b)),max(1,math.ceil(F(b))),F(c)) for b,c in zip(cj['betas'],cj['c'])]
d.eps=eps
PBits=40+math.ceil(float(2*d.a*T)/math.log(2))+8
import os
g=G(); g.K0=K0; g.NR=int(os.environ.get('NR','16')); g.MR=int(os.environ.get('MR','1')); g.eR=F(1,2**40); g.PB=PBits
assert tm(F(g.MR),g.NR)<=g.eR
k=2**20-1; dl=invSucc(k)+invSucc(k)
print('M',d.M,'NT',d.NT,'PB',g.PB,flush=True)
t0=time.time()
o0=chk0(d,k); print('chk0',o0[0],float(o0[1]),flush=True)
ot=tail(d,T); print('tail',ot[0],float(ot[1]),flush=True)
if not (o0[0] and ot[0]): sys.exit(1)
x=F(0); blocks=[]; w=F(1,64); nint=0; Tend=Tlim if Tlim else T
while x<Tend:
    xb=x; B=blk(d,g,xb); tb,ok=wtLB(d,xb*xb,g.K0,d.K-g.K0); assert ok
    blk_pts=[]
    while x<Tend and len(blk_pts)<BL:
        while True:
            x1=min(x+w,Tend)
            if (d.a+d.a)*(x-xb)>g.MR: x1=None; break
            o,lb=chkIF(d,g,xb,B,tb,x,x1+dl)
            if o: break
            w/=2
            if w<F(1,2**24):
                if blk_pts: x1=None; break
                print('FAIL at',float(x)); sys.exit(1)
        if x1 is None: break
        blk_pts.append(x1); x=x1; nint+=1
        if (d.a+d.a)*(x-xb)<=g.MR: w=min(w*2,F(1,2))
    if not blk_pts: print('empty block at',float(x)); sys.exit(1)
    blocks.append((xb,blk_pts))
    if len(blocks)%50==0: print('x',float(x),'blocks',len(blocks),'intervals',nint,'t',round(time.time()-t0),flush=True)
print('DONE blocks',len(blocks),'intervals',nint,'time',round(time.time()-t0))
json.dump({'cert':cj,'eps':str(eps),'K0':K0,'PB':g.PB,'NR':g.NR,'MR':g.MR,'M':d.M,'NT':d.NT,'eL':str(d.eL),'eH':str(d.eH),
  'blocks':[[str(xb),[str(p) for p in pts]] for xb,pts in blocks]},open(out,'w'))
