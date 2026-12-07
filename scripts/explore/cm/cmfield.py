"""The nine imaginary quadratic fields of class number 1 and their maximal orders, in the coordinates
used by the scoping note: alpha = (u + v sqrt(dK))/2 with u = v dK (mod 2), N(alpha) = (u^2 + |dK| v^2)/4,
Tr(alpha) = u.  (For dK = -4, -8 this means u even: alpha = u/2 + v sqrt(dK)/2 = x + y i or x + y sqrt(-2).)

Also: primes as elements (one generator per split p), residue symbols of order 4 (Z[i]) and 6 (Z[omega])
computed from Euler's criterion mod pi, exact and integer-only.
"""
from ec import legendre

FIELDS = [-3, -4, -7, -8, -11, -19, -43, -67, -163]


def norm(d, u, v):
    return (u * u - d * v * v) // 4


def is_int(d, u, v):
    return (u - v * d) % 2 == 0


def mul(d, x, y):
    """(u1 + v1 s)/2 * (u2 + v2 s)/2 with s^2 = d, as (u, v)."""
    u1, v1 = x
    u2, v2 = y
    U = u1 * u2 + d * v1 * v2
    V = u1 * v2 + u2 * v1
    assert U % 2 == 0 and V % 2 == 0
    return (U // 2, V // 2)


def conj(x):
    return (x[0], -x[1])


def units(d):
    if d == -4:
        return [(2, 0), (-2, 0), (0, 1), (0, -1)]          # 1, -1, i, -i  (i = sqrt(-4)/2)
    if d == -3:
        return [(2, 0), (-2, 0), (1, 1), (-1, -1), (1, -1), (-1, 1)]   # +-1, +-(1+s)/2, +-(1-s)/2
    return [(2, 0), (-2, 0)]


def prime_element(d, p):
    """Some alpha with N(alpha) = p, or None (p inert)."""
    v = 0
    while -d * v * v <= 4 * p:
        r = 4 * p + d * v * v
        u = int(round(r ** 0.5))
        for uu in (u - 1, u, u + 1):
            if uu >= 0 and uu * uu == r and is_int(d, uu, v):
                return (uu, v)
        v += 1
    return None


def split_type(d, p):
    """'split', 'inert' or 'ramified'."""
    if d % p == 0 or (p == 2 and d % 4 == 0):
        return "ramified"
    if p == 2:
        return "split" if d % 8 == 1 else "inert"
    return "split" if legendre(d, p) == 1 else "inert"


# ---------------------------------------------------------------- residue symbols mod pi (split p)

def root_mod(d, pi, p):
    """The image of sqrt(d) in Z/p under O_K -> O_K/pi = F_p (pi = (u + v s)/2, p = N pi split, p odd)."""
    u, v = pi
    # (u + v s)/2 = 0 mod pi  =>  s = -u / v
    return (-u * pow(v, -1, p)) % p


def reduce_mod(d, alpha, pi, p):
    s = root_mod(d, pi, p)
    u, v = alpha
    return ((u + v * s) * pow(2, -1, p)) % p


def residue_symbol(d, a, pi, p, m):
    """(a/pi)_m for an element a of O_K (as (u, v)) and m | #units, as an element of O_K: the unit zeta with
    a^((p-1)/m) = zeta (mod pi)."""
    assert (p - 1) % m == 0
    x = pow(reduce_mod(d, a, pi, p), (p - 1) // m, p)
    if x == 0:
        return (0, 0)
    for z in units(d):
        if reduce_mod(d, z, pi, p) == x:
            return z
    raise ValueError("no unit matches")


def primary_gauss(pi):
    """The associate of pi = x + y i (as (u, v) with u = 2x) that is = 1 mod (2 + 2i): y even, x + y = 1 mod 4."""
    d = -4
    for z in units(d):
        a = mul(d, z, pi)
        x, y = a[0] // 2, a[1]
        if y % 2 == 0 and (x + y) % 4 == 1:
            return a
    raise ValueError


def primary_eis(pi):
    """The associate of pi = (u + v sqrt(-3))/2 with pi = 2 mod 3 (Ireland-Rosen's 'primary')."""
    d = -3
    for z in units(d):
        a = mul(d, z, pi)
        # a = 2 mod 3 in Z[omega]: a - 2 = 3 beta with beta = ((u - 4)/3 + (v/3) s)/2 integral
        u, v = a
        if (u - 4) % 3 == 0 and v % 3 == 0 and is_int(d, (u - 4) // 3, v // 3):
            return a
    raise ValueError
