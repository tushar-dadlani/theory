import pickle, cmath, math, sys
from zhao import S, jacobi
W = 2.6220575542921198
def gi(z):
    R, I = round(z.real), round(z.imag); return (R, I), abs(z.real-R)+abs(z.imag-I)
def vg(t):
    N = t[0]**2 + t[1]**2
    if N == 0: return 99
    v = 0
    while N % 2 == 0: N //= 2; v += 1
    return v/2
rows = []
for fn in sys.argv[1:]:
  for p, (a, b), Ps in pickle.load(open(fn, 'rb')):
    binv = pow(b, -1, p); r1 = (-a*binv) % p
    eps = jacobi((a - b*r1) % p, p)
    pi = complex(a, b); pib = complex(a, -b)
    Lpi = Ps[(1, 1)] + Ps[(1, -1)] - Ps[(-1, 1)] - Ps[(-1, -1)]
    lam = 4*Lpi*cmath.sqrt(pi)/W / ((pib - eps)/pib)
    lt, err = gi(lam)
    # a_p of 32a2 from pi: a_p = pi + pibar ? with sign; check against point count
    ap_pt = p - sum(1 + jacobi((x**3 - x) % p, p) for x in range(p))  # a_p = p + 1 - #E
    ap_pt = p + 1 - (1 + sum(1 + jacobi((x**3 - x) % p, p) for x in range(p)))
    d = 1 if (p % 16 == 1) != (b % 8 == 0) else 0
    Sp = S(p)[0]
    rows.append((p, a, b, eps, lt, err, ap_pt, d, Sp))
    print(p, 'pi=%d%+di' % (a, b), 'eps', eps, 'lambda_pi', lt, 'v2', vg(lt), 'err %.0e' % err, 'a_p', ap_pt, '2a', 2*a, 'delta', d, 'S_p', Sp)
pickle.dump(rows, open('lam.pkl', 'wb'))
