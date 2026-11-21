import sys; sys.path.insert(0,'/home/dev/pureport/port308/weil/m11/fast')
from mirror2 import *
import time
exec(open('/home/dev/pureport/port308/weil/m11/fast/p15par.py').read())
bp=[F(l) for l in open('/home/dev/pureport/port308/weil/m11/p15/bp.txt').read().split()]
g=G(); g.K0=int(sys.argv[1]); g.NR=int(sys.argv[2]); g.MR=1; g.eR=F(1,2**40)
assert 2*g.MR<=g.NR and tm(F(g.MR),g.NR)<=g.eR, tm(F(g.MR),g.NR)
BL=int(sys.argv[3])
k=2**20-1
sizes=[]; t0=time.time(); i=0; nb=0; worst=None
while i<len(bp)-1:
    j=min(i+BL,len(bp)-1)
    while (d.a+d.a)*(bp[j-1]-bp[i])>g.MR: j-=1
    ok,m=chkB(d,g,k,bp[i],bp[i+1:j+1])
    while not ok:
        if m is None or m[0]==0: print('FAIL block',i,float(bp[i]),m); sys.exit(1)
        j=i+m[0]; ok,m=chkB(d,g,k,bp[i],bp[i+1:j+1])
    sizes.append(j-i); worst=m if worst is None else min(worst,m); nb+=1; i=j
sizes.append(0)
import collections; print(sorted(collections.Counter(sizes).items())[:12]); print('blocks',nb,'worst',float(worst),'time',time.time()-t0)
