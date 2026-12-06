import math,sys
from fractions import Fraction as F
import gen4
p=int(sys.argv[1]); T=int(sys.argv[2]); N0=int(sys.argv[3])
a=math.ceil(1/(math.exp(1.1106/p)-1))
while not F(a,a+1)>math.exp(-1.1106/p): a+=1
e0=F(math.floor(math.exp(-1.1108/p)*100000),100000)
while True:
    C,Lw,U,L,tb=gen4.Cc4(p,a,0,e0,99999,N0,N0)
    if C>=T+10: break
    N0+=25
I=(N0+4)//4; Mb=math.isqrt(4*I)
while (Mb+1)**2<=4*I: Mb+=1
print(p,"a",a,"e0",e0,"N0",N0,"Cc4 %.2f"%float(C),"Lw %.2f"%float(Lw),"rows",len(tb),"I",I,"Mb",Mb)
