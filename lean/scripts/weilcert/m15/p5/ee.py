import mpmath as mp
mp.mp.dps=50
A=lambda m: mp.pi*(m+1)**2
F=mp.mpf
def Ec(c,a,u,d):  # d-th derivative of exp(c u - a e^u)
    return mp.diff(lambda t: mp.e**(c*t-a*mp.e**t),u,d)
def ph(m,u,d=0):
    a=A(m); return a*a*Ec(F(9)/4,a,u,d)-F(3)/2*a*Ec(F(5)/4,a,u,d)
def P(u,d=0,M=8): return sum(ph(m,u,d) for m in range(M+1))
def E(u,M=8):
    p,p1,p2=P(u,0,M),P(u,1,M),P(u,2,M)
    return p*p1+u*(p1*p1-p*p2)
c=[P(0,k)/mp.factorial(k) for k in range(9)]
print("c0..c8",[mp.nstr(x,8) for x in c])
kap=4*c[2]**2-8*c[0]*c[4]
print("kappa(E~kap u^3)=",kap, " kap'=2c2^2-4c0c4=",2*c[2]**2-4*c[0]*c[4])
print("(logF)''(0) u-var =",(2*c[4]*c[0]-c[2]**2)/c[0]**2, " *256 =",256*(2*c[4]*c[0]-c[2]**2)/c[0]**2)
for u in [0.05,0.1,0.2,0.3,0.4,0.5,0.7,1,1.5,2,3]:
    u=F(u); e=E(u); e0=E(u,0)
    X=mp.pi*mp.e**u; N=X-F(5)/4-X/(X-F(3)/2)
    print(mp.nstr(u,3)," E=",mp.nstr(e,6)," E/u^3=",mp.nstr(e/u**3,6)," E0=",mp.nstr(e0,6)," (E-E0)/E=",mp.nstr((e-e0)/e,4), " E/P^2=",mp.nstr(e/P(u)**2,5))
