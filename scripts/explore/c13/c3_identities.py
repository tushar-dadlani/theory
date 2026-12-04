r"""C3 numerics (docs/c13_scoping.md sec. 4): float checks of every identity proposed for the C3 routes.
Lattice Z[i], H = E1* = zeta - pi conj z (c13lib), q = e^{-pi} (tau = i), theta functions in v = pi z.

 1  Lambert / Fourier form (|Im z| < 1):
      H(z) = pi cot(pi z) + 4 pi sum_{n>=1} q^{2n}/(1-q^{2n}) sin(2 pi n z) + 2 pi i Im z
 2  Eisenstein order: H(z) = sum_{|n|<=N} pi cot(pi(z + n i)) + 2 pi i Im z - ... (prints the constant)
 3  addition law  H(u+v) = H(u) + H(v) + (1/2)(wp'(u) - wp'(v))/(wp(u) - wp(v))
 4  wp'^2 = 4 wp^3 - g2 wp (g3 = 0), CM: wp(iz) = -wp(z), H(iz) = -i H(z), H(conj z) = conj H(z)
 5  scaling: c = varpi = 2 H(1/(2+2i))/(1+i); X = wp/c^2, Y = wp'/(2c^3) on y^2 = x^3 - x, E = H/c a cocycle,
      E(u2) = (1+i)/2 at u2 <-> z = 1/(2+2i), (X, Y)(u2) = (i, 1-i); 4 c^4 = g2
 6  product formula (series-only, the shear/parity proof of lattice_bi):
      th1(x+y) th1(x-y) = th3(2x|q^2) th2(2y|q^2) - th2(2x|q^2) th3(2y|q^2)
 7  three-term identity (Pluecker relation of 6) and sigma form
      th1'(0)^2 th1(a+b) th1(a-b) / (th1(a)^2 th1(b)^2) = P(b) - P(a),   P = -(log th1)''
 8  Kronecker theta function: F(z,w) = th1'(0) th1(z+w)/(th1(z) th1(w)) (v-variables)
      = -2i sum_{n in Z} x^n/(1 - y q^{2n}),  x = e^{2iz}, y = e^{2iw}, q^2 < |x| < 1   [Kronecker 1881]
      and the Fay identity F(z1,w1)F(z2,w2) = F(z1,w1+w2)F(z2-z1,w2) + F(z2,w1+w2)F(z1-z2,w1)
 9  Frobenius-Stickelberger: (H(u) + H(v) + H(w))^2 = wp(u) + wp(v) + wp(w) for u + v + w = 0
10  mu_4-orbit sum (v_scoping 2.2): sum_{zeta in mu4} E(u2 + zeta P) = 2(1+i)(x^2-1)/(x^2+1), x = X(P)
11  distribution relations: sum_{v in d^{-1}L/L} H(z+v) = d H(dz) for d in Z[i] (d = 2, 3, 1+i, 2+i)

usage: python3 c3_identities.py
"""
import sys, os, cmath, math, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from c13lib import (PI, Q, e, E1, red, th1, th1d, th1dd, th2, th3, th4, wp, wpd, Zt)

H = E1
def rz(lo=-.5, hi=.5):
    while True:
        z = complex(random.uniform(lo, hi), random.uniform(lo, hi))
        if abs(red(z)) > 0.08: return z

def cot(w): return cmath.cos(w)/cmath.sin(w)

def report(name, errs):
    print('%-62s max err %.1e' % (name, max(errs)))

def main():
    random.seed(7)
    # 1
    errs = []
    for _ in range(30):
        z = complex(random.uniform(-.5, .5), random.uniform(-.45, .45))
        if abs(z) < .05: continue
        lam = PI*cot(PI*z) + 4*PI*sum(Q**(2*n)/(1 - Q**(2*n))*cmath.sin(2*PI*n*z) for n in range(1, 40)) + 2j*PI*z.imag
        errs.append(abs(lam - H(z)))
    report('1 Lambert/Fourier form of H (|Im z| < 1/2)', errs)
    # 2
    z = 0.21 + 0.13j
    eis = sum(PI*cot(PI*(z + n*1j)) for n in range(-30, 31))
    print('2 Eisenstein order: H(z) - sum_n pi cot(pi(z+ni)) = %s ; /(2 pi i Im z) = %s'
          % (H(z) - eis, (H(z) - eis)/(2j*PI*z.imag)))
    # 3
    errs = []
    for _ in range(30):
        u, v = rz(), rz()
        if abs(red(u + v)) < .08 or abs(wp(u) - wp(v)) < 1e-2: continue
        errs.append(abs(H(u + v) - H(u) - H(v) - 0.5*(wpd(u) - wpd(v))/(wp(u) - wp(v))))
    report('3 addition law of H = E1*', errs)
    # 4
    g2 = (wpd(0.3 + 0.2j)**2 - 4*wp(0.3 + 0.2j)**3)/(-wp(0.3 + 0.2j))
    errs = []; errs2 = []
    for _ in range(20):
        z = rz()
        errs.append(abs(wpd(z)**2 - 4*wp(z)**3 + g2*wp(z))/abs(wp(z))**3)
        errs2.append(max(abs(wp(1j*z) + wp(z)), abs(H(1j*z) + 1j*H(z)), abs(H(z.conjugate()) - H(z).conjugate())))
    print('4 g2(Z[i]) = %s  (Gamma(1/4)^8/(16 pi^2) = %.10f)' % (g2, math.gamma(.25)**8/(16*PI**2)))
    report('4 wp\'^2 = 4wp^3 - g2 wp (relative)', errs)
    report('4 CM wp(iz) = -wp(z), H(iz) = -iH(z), H(conj z) = conj H(z)', errs2)
    # 5
    z2 = 1/(2 + 2j); c = 2*H(z2)/(1 + 1j)
    X = lambda z: wp(z)/c**2; Y = lambda z: wpd(z)/(2*c**3); E = lambda z: H(z)/c
    errs = []
    for _ in range(20):
        u, v = rz(), rz()
        if abs(red(u + v)) < .08 or abs(X(u) - X(v)) < 1e-3: continue
        errs.append(max(abs(Y(u)**2 - X(u)**3 + X(u)),
                        abs(E(u + v) - E(u) - E(v) - (Y(u) - Y(v))/(X(u) - X(v)))))
    print('5 c = varpi = %s ; 4c^4 - g2 = %.1e ; X(u2) = %s ; Y(u2) = %s ; E(u2) = %s'
          % (c, abs(4*c**4 - g2), X(z2), Y(z2), E(z2)))
    report('5 (X,Y) on y^2 = x^3 - x and E = H/c chord cocycle', errs)
    # 6
    q2 = Q*Q; errs = []
    for _ in range(20):
        x, y = rz()*2, rz()*2
        errs.append(abs(th1(x + y)*th1(x - y) - (th3(2*x, q2)*th2(2*y, q2) - th2(2*x, q2)*th3(2*y, q2))))
    report('6 product formula th1(x+y)th1(x-y) = th3 th2 - th2 th3 (q^2)', errs)
    # 7
    A = lambda x, y: th1(x + y)*th1(x - y)
    P = lambda v: (th1d(v)**2 - th1(v)*th1dd(v))/th1(v)**2
    errs = []; errs2 = []
    for _ in range(20):
        a, b, cc, d = [rz()*2 for _ in range(4)]
        errs.append(abs(A(a, b)*A(cc, d) - A(a, cc)*A(b, d) + A(a, d)*A(b, cc)))
        errs2.append(abs(th1d(0)**2*A(a, b)/(th1(a)**2*th1(b)**2) - (P(b) - P(a)))/abs(P(b) - P(a)))
    report('7 three-term (Weierstrass) theta identity', errs)
    report('7 sigma form th1\'(0)^2 A(a,b)/(th1(a)th1(b))^2 = P(b) - P(a)', errs2)
    # 8
    F = lambda z, w: th1d(0)*th1(z + w)/(th1(z)*th1(w))
    errs = []
    for _ in range(20):
        zz = complex(random.uniform(-1.5, 1.5), random.uniform(.4, PI - .4))   # |x| = e^{-2 Im z} in (q^2, 1)
        ww = complex(random.uniform(-1.5, 1.5), random.uniform(-.5, .5))
        x = cmath.exp(2j*zz); y = cmath.exp(2j*ww)
        kr = -2j*sum(x**n/(1 - y*Q**(2*n)) for n in range(-60, 61))
        errs.append(abs(kr - F(zz, ww))/abs(F(zz, ww)))
    report('8 Kronecker: F(z,w) = -2i sum_n x^n/(1 - y q^{2n}) (relative)', errs)
    errs = []
    for _ in range(20):
        za, w1, zb, w2 = [rz()*2 for _ in range(4)]
        errs.append(abs(F(za, w1)*F(zb, w2) - F(za, w1 + w2)*F(zb - za, w2) - F(zb, w1 + w2)*F(za - zb, w1))
                    / abs(F(za, w1)*F(zb, w2)))
    report('8 Fay identity for F (relative)', errs)
    # Laurent in w: F(z, w) = 1/w + th1'/th1(z) + O(w); hence H(z) = pi*[F(pi z, w) - 1/w]_{w->0} + 2 pi i Im z
    z = 0.27 + 0.19j; w = 1e-6
    print('8 Laurent: pi(F(pi z,w) - 1/w) + 2 pi i Im z - H(z) = %.1e (w = 1e-6)'
          % abs(PI*(F(PI*z, w) - 1/w) + 2j*PI*z.imag - H(z)))
    # 9
    errs = []
    for _ in range(20):
        u, v = rz(), rz(); w_ = -u - v
        if abs(red(w_)) < .08: continue
        errs.append(abs((H(u) + H(v) + H(w_))**2 - wp(u) - wp(v) - wp(w_))/abs(wp(u) + wp(v) + wp(w_) + 1))
    report('9 Frobenius-Stickelberger (relative)', errs)
    # 10
    errs = []
    for _ in range(20):
        p = rz(); x = X(p)
        if min(abs(red(z2 + zeta*p)) for zeta in (1, 1j, -1, -1j)) < .08 or abs(x*x + 1) < .05: continue
        s = sum(E(z2 + zeta*p) for zeta in (1, 1j, -1, -1j))
        errs.append(abs(s - 2*(1 + 1j)*(x*x - 1)/(x*x + 1))/(1 + abs(s)))
    report('10 mu4-orbit sum = 2(1+i)(x^2-1)/(x^2+1), random P (relative)', errs)
    # 11
    errs = []
    for d in (2, 3, 1 + 1j, 2 + 1j, 3 + 2j):
        Nd = int(round(abs(d)**2))
        # representatives of d^{-1}L/L: k/d for k in Z[i]/d  (Nd of them)
        reps = []
        for a in range(Nd):
            for b in range(Nd):
                k = complex(a, b); r = k/d
                r = red(r)
                if all(abs(red(r - s)) > 1e-9 for s in reps): reps.append(r)
        assert len(reps) == Nd, (d, len(reps))
        for _ in range(5):
            z = rz()
            if min(abs(red(z + v)) for v in reps) < .05 or abs(red(d*z)) < .05: continue
            errs.append(abs(sum(H(z + v) for v in reps) - d*H(d*z)))
    report('11 distribution sum_{v in d^-1 L/L} H(z+v) = d H(dz)', errs)

if __name__ == '__main__':
    main()
