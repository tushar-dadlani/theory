"""Kronecker-Eisenstein E_1^*(z, Z[i]) = zeta(z) - pi*conj(z) via theta_1, tau = i."""
import cmath, math
Q = math.exp(-math.pi)
NT = 12
def th1(v):
    s = 0j; d = 0j
    for n in range(NT):
        c = (-1)**n * Q**((n+0.5)**2)
        s += c*cmath.sin((2*n+1)*v); d += c*(2*n+1)*cmath.cos((2*n+1)*v)
    return 2*s, 2*d
def E1(z):
    # reduce mod Z[i]
    x = z.real - math.floor(z.real + 0.5); y = z.imag - math.floor(z.imag + 0.5)
    z = complex(x, y)
    t, dt = th1(math.pi*z)
    return 2j*math.pi*z.imag + math.pi*dt/t
if __name__ == '__main__':
    for z in [0.1+0.2j, 0.37-0.41j, 0.01+0.003j]:
        print(z, E1(z), E1(z+1), E1(z+1j), -E1(-z), 1/z if abs(z)<0.05 else '')
    # E1(iz) = -i E1(z)? homogeneity: E(lam z, lam L) = lam^-1 E(z,L); L=Z[i] invariant under i
    z = 0.23+0.11j; print(E1(1j*z), E1(z)/1j)
