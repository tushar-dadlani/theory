import json, mpmath as mp
mp.mp.dps=40
A=lambda m: mp.pi*(m+1)**2
def phi(u,d=0,M=12):
    return sum(mp.diff(lambda t: A(m)*mp.e**(mp.mpf(5)/4*t-A(m)*mp.e**t)*(A(m)*mp.e**t-mp.mpf(3)/2),u,d) for m in range(M))
print("Phi'(0)=",phi(0,1)," Phi'''(0)=",phi(0,3))
print("Phi(u)-Phi(-u) at .3:",phi(mp.mpf('0.3'))-phi(mp.mpf('-0.3')))
g1=sum((mp.mpf(1)/4-A(m))*mp.e**(-A(m)) for m in range(12)); print("1/2+4g'(0)=",mp.mpf(1)/2+4*g1)
beta=lambda k: mp.quad(lambda u:u**k*phi(u),[0,0.5,1,2,4])
G=json.load(open('/home/dev/pureport/port308/weil/m15/g130.json'))
gam=[mp.mpf(x) for x in G['gA']][:8]
for n in range(1,4):
    k=2*n
    print(n, gam[n]/(8*mp.factorial(n)*mp.mpf(4)**(-n)*4/mp.factorial(2*n)) / beta(2*n) if n>=1 else 0)
print("b0 vs 4beta0:", gam[0]/8, 4*beta(0))
# W spot check
def W(u,v):
    return (v*v-u*u)*(v*phi(u,1)*phi(v)-u*phi(u)*phi(v,1))
mn=min(W(mp.mpf(i)/20,mp.mpf(j)/20) for i in range(0,40) for j in range(i+1,41))
print("min W grid",mn)
