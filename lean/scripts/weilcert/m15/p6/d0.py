import mpmath as mp
mp.mp.dps=40
F=mp.mpf
def ph(lam,u): return lam*lam*mp.e**(F(9)/4*u-lam*mp.e**u)-F(3)/2*lam*mp.e**(F(5)/4*u-lam*mp.e**u)
for k in range(9):
    row=[mp.diff(lambda u: ph(mp.pi*(m+1)**2,u),0,k) for m in range(4)]
    print(k,[mp.nstr(x,6) for x in row], mp.nstr(sum(row),8))
