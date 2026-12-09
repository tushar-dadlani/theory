"""T1b numerical checks: q-series of the hexagonal Weierstrass zeta, Legendre, eta(1) = 2 pi / sqrt 3,
and the IsEcal bridge E(z) = zeta(z) - (2 pi/sqrt 3) conj z."""
import cmath, math
from cmath import sin, exp, sqrt
pi = math.pi
mpc = complex
cot = lambda u: cmath.cos(u)/cmath.sin(u)

w = mpc(-0.5, sqrt(3)/2)
q = exp(2j*pi*w)

def zeta_direct(z, N=120):
    s = 1/z
    for m in range(-N, N+1):
        for n in range(-N, N+1):
            if m == 0 and n == 0: continue
            l = m + n*w
            s += 1/(z-l) + 1/l + z/l**2
    return s

def A_rows(Nr=40):
    # A = pi^2/3 + sum_{n>=1} 2 pi^2 / sin^2(pi n w)
    return pi**2/3 + sum(2*pi**2/sin(pi*n*w)**2 for n in range(1, Nr))

def zeta_rows(z, Nr=40):
    h = lambda u: pi*cot(pi*u)
    return A_rows(Nr)*z + h(z) + sum(h(z+n*w) + h(z-n*w) for n in range(1, Nr))

def zeta_q(z, eta1, Nq=40):
    return eta1*z + pi*cot(pi*z) + 4*pi*sum(q**n/(1-q**n)*sin(2*pi*n*z) for n in range(1, Nq))

def ecal_lambert(z, M=60):
    s = 0
    for m in range(1, M):
        s += q**m * sum(sin(2*pi*d*z) for d in range(1, m+1) if m % d == 0)
    return 2*pi*(z - z.conjugate())/sqrt(3) + pi*cot(pi*z) + 4*pi*s

e1 = 2*pi/sqrt(3)
print("A_rows        ", A_rows())
print("2pi/sqrt3     ", e1)
for z in [mpc(0.3, 0.1), mpc(1/57, 5/57*sqrt(3)/2) + mpc(-0.5,0)*5/57, mpc(0.2, 0.4)]:
    zr, zq = zeta_rows(z), zeta_q(z, e1)
    print("z", z, "rows-q", abs(zr - zq), "q-(Ecal+2pi/sqrt3 conj)", abs(zq - (ecal_lambert(z) + e1*z.conjugate())))
print("direct vs rows (N=120, slow conv.)", abs(zeta_direct(mpc(0.3,0.1), 60) - zeta_rows(mpc(0.3,0.1))))
z = mpc(0.3, 0.1)
print("eta(w) - (w eta1 - 2 pi i)", abs(zeta_rows(z+w) - zeta_rows(z) - (w*e1 - 2j*pi)))
print("eta(1) - eta1", abs(zeta_rows(z+1) - zeta_rows(z) - e1))
