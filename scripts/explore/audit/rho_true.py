"""Check the reduced 'rho-system' of sixteen_dvd_Sp at p = 17 on the analytic X-labels.

Reduction (see notes in report): with Y odd, Ev odd, X even under sigma^2 = -1, the cocycle forces
  e(v) + e(-v) - 2 e00 = -2(1-i)/(X(v) - i)        (v != 0)
and (Dist) splits into an even and an odd part; the even part is equivalent to the system
  sum_y rho(x,y) = pibar * rho(2x mod p, 0),  sum_x rho(x,y) = pi * rho(0, 2y mod p)
for rho = (X+i)/(X-i), rho(0,0) = 1, rho(sigma v) = 1/rho(v).
"""
from lemn import X

p, a0, b0, r, c = 17, 1, 4, 4, 2
pi_, pib = complex(a0, b0), complex(a0, -b0)
inv = lambda a: pow(a, p - 2, p)


def beta(x, y):
    u = (x + y) * inv(2) % p
    v = (x - y) * inv(2 * r) % p
    return u, v


def check(P):
    """P = (Pa + Pb i)/p as the base torsion point; X(x,y) = x([beta] P)."""
    Pa, Pb = P
    rho = {}
    for x in range(p):
        for y in range(p):
            if x == 0 and y == 0:
                rho[(x, y)] = 1
                continue
            u, v = beta(x, y)
            # beta * P = (u + v i)(Pa + Pb i)/p
            re, im = (u * Pa - v * Pb) % p, (u * Pb + v * Pa) % p
            xv = X(re, im, p)
            rho[(x, y)] = (xv + 1j) / (xv - 1j)
    err = 0
    for x in range(p):
        s = sum(rho[(x, y)] for y in range(p))
        err = max(err, abs(s - pib * rho[(c * x % p, 0)]))
    for y in range(p):
        s = sum(rho[(x, y)] for x in range(p))
        err = max(err, abs(s - pi_ * rho[(0, c * y % p)]))
    # sigma check
    serr = max(abs(rho[(r * x % p, (p - r) * y % p)] * rho[(x, y)] - 1)
               for x in range(p) for y in range(p) if (x, y) != (0, 0))
    return err, serr


if __name__ == "__main__":
    best = []
    for Pa in range(p):
        for Pb in range(p):
            if (Pa, Pb) == (0, 0):
                continue
            err, serr = check((Pa, Pb))
            best.append((err, serr, Pa, Pb))
    best.sort()
    for b in best[:8]:
        print(b)
