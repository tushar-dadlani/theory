import mpmath as mp
mp.mp.dps=20
Om0=mp.digamma(0.25)-mp.log(mp.pi)
k=lambda u: mp.exp(u/2)/mp.sinh(u)
def tailK(x):
    V=mp.exp(-x/2); return mp.log((1+V)/(1-V))+2*mp.atan(V)
def crude(a): return tailK(2*a)+Om0-2*(mp.sinh(a)-a)
def bk(a,M=400):
    s=tailK(2*a)+Om0-2*(mp.sinh(a)-a)
    for m in range(1,M):
        s+=(1-mp.cos(mp.pi/(m+2)))*mp.quad(k,[2*a/(m+1),2*a/m])
    return s
print('Omega(0)',Om0)
for a in [0.02,0.03,0.04,0.045,0.05,0.06,0.08,0.1,0.12,0.15]:
    print(a, mp.nstr(crude(a),6), mp.nstr(bk(a),6))
print('crude root',mp.findroot(crude,0.044),'BK root',mp.findroot(lambda a:bk(a,200),0.1))
def bk1(a):
    return tailK(2*a)+Om0-2*(mp.sinh(a)-a)+0.5*mp.quad(k,[a,2*a])
print('BK1 root',mp.findroot(bk1,0.06))
for a in [0.05,1/16.,0.0625]: print(a,bk1(a),bk(a))
