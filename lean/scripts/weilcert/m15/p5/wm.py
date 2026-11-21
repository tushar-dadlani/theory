import mpmath as mp
mp.mp.dps=60
A=lambda m: mp.pi*(m+1)**2
def ph(m,u):
    a=A(m); X=a*mp.e**u
    return a*mp.e**(mp.mpf(5)/4*u-X)*(X-mp.mpf(3)/2)
def dph(m,u):
    a=A(m); X=a*mp.e**u
    # d/du log phi = 5/4 - X + X/(X-3/2)
    return ph(m,u)*(mp.mpf(5)/4-X+X/(X-mp.mpf(3)/2))
def P(M,u): return sum(ph(m,u) for m in range(M+1))
def dP(M,u): return sum(dph(m,u) for m in range(M+1))
def B(M,u,v): return v*dP(M,u)*P(M,v)-u*P(M,u)*dP(M,v)
for M in [0,1,2,3,6]:
    mn=None
    for i in range(0,60):
        u=mp.mpf(i)/30
        for j in range(i+1,61):
            v=mp.mpf(j)/30
            r=B(M,u,v)/(mp.e**(u/4-mp.e**u)*mp.e**(v/4-mp.e**v))
            if mn is None or r<mn[0]: mn=(r,u,v)
    # near zero fine
    mn2=None
    for i in range(0,40):
        u=mp.mpf(i)/400
        for j in range(i+1,41):
            v=mp.mpf(j)/400
            r=B(M,u,v)/(v*(v-u)+mp.mpf(10)**-80)
            if mn2 is None or r<mn2[0]: mn2=(r,u,v)
    print(M, mp.nstr(mn[0],5),mn[1],mn[2], ' near0 B/(v(v-u))', mp.nstr(mn2[0],5),mn2[1],mn2[2])
