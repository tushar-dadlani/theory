# crude quartK-based remainder constants at centre 0 for P, P', P'' and resulting r = kappa/K'
import mpmath as mp
mp.mp.dps=30
F=mp.mpf
def quartK(v,C,m,d):
    # Phi(x)=e^{vx-Ce^x}, centre m, |y|<=d
    c=C*mp.e**m; Pm=mp.e**(v*m-c); A=abs(v)+c*mp.e**d
    return Pm*(A**4*mp.e**(A*d)/24 + c*mp.e**d/24 + (abs(v)+c)*c*mp.e**d/6 + c*c*mp.e**(2*d)/8 + c*mp.e**d*(A*A+A*(abs(v)+c)+(abs(v)+c)**2)/12)
def terms(A,k):
    # phi^(k) as combination sum coef*E_v, phi = A^2 E_{9/4} - 3/2 A E_{5/4}; derivative of E_v = v E_v - A E_{v+1}
    t={F(9)/4:A*A, F(5)/4:-F(3)/2*A}
    for _ in range(k):
        n={}
        for v,cf in t.items():
            n[v]=n.get(v,0)+cf*v; n[v+1]=n.get(v+1,0)-cf*A
        t=n
    return t
for d in [0.002,0.005,0.01,0.02,0.05]:
    d=F(d); K=[0,0,0]
    for k in range(3):
        for m in range(6):
            A=mp.pi*(m+1)**2
            K[k]+=sum(abs(cf)*quartK(v,A,0,d) for v,cf in terms(A,k).items())
    c0,c2,c4=F('0.22334845'),F('-0.52282815'),F('0.52875184')
    # cubic-model remainders: |Phi - T3| <= K0 y^4, |Phi'-T3'|<=K1 y^4, |Phi''-T3''|<=K2 y^4 ; c3 terms zero; T3 of Phi'' has 20 c5 = 0 too? (c5 numerically 0) 
    # E >= kappa t^3 - Kp t^4 with Kp ~ c0*K1 + c0*K2 + 4|c2| K0 (leading)
    Kp=c0*K[1]+c0*K[2]+4*abs(c2)*K[0]
    print(mp.nstr(d,3),"K0,K1,K2=",[mp.nstr(x,4) for x in K]," K'=",mp.nstr(Kp,4)," r=kappa/K'=",mp.nstr(F('0.1486')/Kp,4))
