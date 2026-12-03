"""Exact Gaussian rationals (pairs of Fractions) and 2-adic valuations; Newton polygon over Q(i)."""
from fractions import Fraction as F
def mul(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def add(*xs): return (sum((x[0] for x in xs), F(0)), sum((x[1] for x in xs), F(0)))
def neg(x): return (-x[0], -x[1])
def conj(x): return (x[0], -x[1])
def inv(x):
    n = x[0]*x[0] + x[1]*x[1]; return (x[0]/n, -x[1]/n)
def sc(c, x): return (c*x[0], c*x[1])
def v2i(n):
    n = abs(n)
    if n == 0: return 10**9
    v = 0
    while n % 2 == 0: n //= 2; v += 1
    return v
def val(x):
    N = x[0]*x[0] + x[1]*x[1]
    if N == 0: return float('inf')
    N = F(N); return (v2i(N.numerator) - v2i(N.denominator))/2
def newton_min(coeffs):
    """coeffs c_0..c_n of monic poly sum c_k T^k (c_n = 1); returns min valuation of roots."""
    n = len(coeffs) - 1
    # min root valuation = min over k<n of (v(c_k) - v(c_n))/(n-k) ... lowest slope of lower hull from right end
    return min(val(coeffs[k])/(n - k) for k in range(n) if val(coeffs[k]) != float('inf'))
def G(a, b=0): return (F(a), F(b))
