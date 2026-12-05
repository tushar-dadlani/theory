"""Torsion x-coordinates of the lemniscatic curve y^2 = x^3 - x (plain Python, no deps).

X(z) = wp(z; Z[i]) / lambda^2, normalised so that g2 = 4, g3 = 0 (i.e. (wp')^2 = 4 wp^3 - 4 wp,
so (X, wp'/2) lies on y^2 = x^3 - x).  Torsion point (a + b i)/N  ->  X.
"""
import cmath, math

PI = math.pi
Q = math.exp(-2 * PI)


def wp1(z, terms=12):
    """Weierstrass wp for the lattice Z + iZ (omega1 = 1, tau = i)."""
    u = cmath.exp(2j * PI * z)
    s = 1 / 12 + u / (1 - u) ** 2
    for n in range(1, terms):
        qn = Q ** n
        s += qn * u / (1 - qn * u) ** 2 + qn / u / (1 - qn / u) ** 2 - 2 * qn / (1 - qn) ** 2
    return (2j * PI) ** 2 * s


def sigma3(n):
    return sum(d ** 3 for d in range(1, n + 1) if n % d == 0)


G2 = (2 * PI) ** 4 / 12 * (1 + 240 * sum(sigma3(n) * Q ** n for n in range(1, 12)))
LAM2 = math.sqrt(G2 / 4)


def X(a, b, N):
    return wp1(complex(a, b) / N) / LAM2


def dbl(x):
    return (x * x + 1) ** 2 / (4 * x * (x * x - 1))


if __name__ == "__main__":
    print("X(1/2) =", X(1, 0, 2), " X(i/2) =", X(0, 1, 2), " X((1+i)/2) =", X(1, 1, 2))
    x0 = X(1, 0, 3)
    print("3-torsion X(1/3) =", x0, " 3x^4-6x^2-1 =", 3 * x0 ** 4 - 6 * x0 ** 2 - 1)
    x5 = X(2, 1, 5)
    print("X((2+i)/5) =", x5, " 5x^4-2x^2+1 =", 5 * x5 ** 4 - 2 * x5 ** 2 + 1, " dbl =", dbl(x5))
