"""Sanity check for the sextic gap D = 64k+16: y^2 + y = x^3 + k (WX k) vs y^2 = x^3 + D (E_D).
a_p agree at odd p (x = 4X, y = 8Y + 4 is invertible mod odd p); at p = 2, WX k is good, a_2 = 0."""
def cnt(a1,a2,a3,a4,a6,p):
    return sum(1 for x in range(p) for y in range(p)
               if (y*y+a1*x*y+a3*y-(x**3+a2*x*x+a4*x+a6)) % p == 0)
primes=[p for p in range(2,80) if all(p%q for q in range(2,p))]
for k in range(-5,6):
    D=64*k+16
    a2 = 2 - cnt(0,0,1,0,k,2)
    assert a2 == 0, (k, a2)
    for p in primes[1:]:
        assert cnt(0,0,1,0,k,p) == cnt(0,0,0,0,D,p), (k,p)
print("ok: a_2(WX k) = 0 and odd counts agree for k in [-5,5]")
