"""The dual table of the quartic-twist theta series: a Python port of the Lean `chiD` / `TQ D`
(BSDQChar, BSDQRecip, BSDQTable) and the finite Fourier transform
    Uh(k, l) = sum_{r,s < N} TQ(r, s) e((k r + l s)/N),   N = 8|D|,
with the dual lattice coefficient d(n) = sum_{a^2+b^2=n} Uh(a mod N, b mod N) a.
Checks d(n) = i * eps_D * K * N * c(n / K)  (0 unless K | n),  K = 256 D^2 / N_D,
c(n) = cUP N TQ n = a_n(y^2 = x^3 - D x).

    python3 quartic_gauss.py [DMAX]
"""
import sys
import cmath
from math import isqrt


def lf(n):
    d = 2
    while d * d <= n:
        if n % d == 0:
            return d
        d += 1
    return n


def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gpow_mod(z, k, l):
    r = (1, 0)
    b = (z[0] % l, z[1] % l)
    while k:
        if k & 1:
            r = gmul(r, b)
            r = (r[0] % l, r[1] % l)
        b = gmul(b, b)
        b = (b[0] % l, b[1] % l)
        k >>= 1
    return r


IU = {0: (1, 0), 1: (0, 1), 2: (-1, 0), 3: (0, -1), 4: (0, 0)}


def chiK17(p, I, t):
    if t % p == 0:
        return 4
    v = pow(t % p, p // 4, p)
    if (v - 1) % p == 0:
        return 0
    if (v - I) % p == 0:
        return 1
    if (v + 1) % p == 0:
        return 2
    return 3


def sqm1(l):
    for j in range(l - 1, -1, -1):
        if (j * j + 1) % l == 0:
            return j
    return 0


def chiL1(l, x, y):
    J = sqm1(l)
    a = IU[chiK17(l, J, x + y * J)]
    b = IU[chiK17(l, J, x - y * J)]
    return gmul(a, (b[0], -b[1]))


def chiL3(l, x, y):
    N = x * x + y * y
    z = gpow_mod((x, y), (l + 1) // 2, l)
    n = pow(N % l, (l - 3) // 4, l)
    b = ((z[0] * n) % l, (z[1] * n) % l)
    for c in range(4):
        u = IU[c]
        if (b[0] - u[0]) % l == 0 and (b[1] - u[1]) % l == 0:
            return IU[c]
    return IU[4]


def chiM1(x, y):
    return (1, 0) if ((x * x + y * y) // 4) % 2 == 0 else (-1, 0)


def c8(n):
    r = abs(n) % 8
    return 1 if r in (1, 7) else -1 if r in (3, 5) else 0


def chi2(x, y):
    k = (3 * ((x * x + y * y) // 4)) % 4
    c = c8(x + y)
    u = IU[k]
    return (c * u[0], c * u[1])


def chiP(l, x, y):
    if l == 2:
        return chi2(x, y)
    if l % 4 == 1:
        return chiL1(l, x, y)
    return gmul(chiM1(x, y), chiL3(l, x, y))


def chiD(D, x, y):
    r = chiM1(x, y) if D < 0 else (1, 0)
    n = abs(D)
    while n >= 2:
        l = lf(n)
        r = gmul(r, chiP(l, x, y))
        n //= l
    return r


def primI(x, y):
    return 1 if y % 2 == 0 and (x + y) % 4 == 1 else 0


def TQ(D, r, s):
    return primI(r, s) * chiD(D, r, s)[0] + primI(s, r) * chiD(D, s, r)[1]


def table(D):
    N = 8 * abs(D)
    return N, [[TQ(D, r, s) for s in range(N)] for r in range(N)]


def shell(n):
    out = []
    m = isqrt(n)
    for a in range(-m, m + 1):
        b2 = n - a * a
        b = isqrt(b2)
        if b * b == b2:
            out.append((a, b))
            if b:
                out.append((a, -b))
    return out


def coeff(N, U, n):
    return sum(U[a % N][b % N] * a for a, b in shell(n))


def uhat(N, U):
    w = [cmath.exp(2j * cmath.pi * k / N) for k in range(N)]
    # separable: Uh(k,l) = sum_r w^{kr} sum_s U(r,s) w^{ls}
    inner = [[sum(U[r][s] * w[(l * s) % N] for s in range(N)) for l in range(N)] for r in range(N)]
    return [[sum(w[(k * r) % N] * inner[r][l] for r in range(N)) for l in range(N)] for k in range(N)]


def dual_coeff(N, Uh, n):
    return sum(Uh[a % N][b % N] * a for a, b in shell(n))


if __name__ == "__main__":
    from quartic_fe import fpf
    from ec import short_model, an_table
    DMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    import quartic_fe
    for D in range(-DMAX, DMAX + 1):
        if not fpf(D):
            continue
        N, U = table(D)
        an = an_table(short_model(-D, 0), 60)
        assert all(coeff(N, U, n) == an[n] for n in range(1, 60)), D
        Uh = uhat(N, U)
        ds = [dual_coeff(N, Uh, n) for n in range(1, 200)]
        nz = [(n, d) for n, d in zip(range(1, 200), ds) if abs(d) > 1e-6]
        # find K = first n with d(n) != 0 assumed a_1 = 1
        K = nz[0][0]
        lam = nz[0][1] / (1j * K * N)
        ok = all(abs(d - (1j * lam * K * N * (coeff(N, U, n // K) if n % K == 0 else 0))) < 1e-6
                 for n, d in zip(range(1, 200), ds))
        print(D, "N=%d" % N, "K=%d" % K, "lam=%s" % complex(round(lam.real, 6), round(lam.imag, 6)), ok,
              "N_D=256D^2/K=%s" % (256 * D * D / K))
