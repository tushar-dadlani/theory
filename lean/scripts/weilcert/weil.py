r"""Numerical Weil Gram matrices for hat-function families (move 10 numeric plan).

Normalisation (Weil explicit formula, as in Iwaniec-Kowalski Thm 5.12 / Bombieri): for an even-or-not real
G : R -> R, compactly supported, with h(r) = \int G(u) e^{iru} du,

  sum_rho h(gamma_rho) = h(i/2) + h(-i/2) - G(0) log(pi)
                         + (1/2pi) \int_R h(r) Re psi(1/4 + ir/2) dr
                         - sum_{n>=2} Lambda(n) n^{-1/2} (G(log n) + G(-log n)),

rho = 1/2 + i gamma over the nontrivial zeros (with multiplicity).  The Weil functional is W(G) := right side.
For G = g * g~ (g~(u) = g(-u), real g) one has h = |g^|^2 on the real line, so RH implies W(g*g~) >= 0; the Gram
matrix W_ij = W(g_i * g~_j) is then positive semidefinite on every finite family.

Family: g_{a,t}(u) = hat((u-t)/a), hat(x) = max(0, 1-|x|).  For common width a,
  G_ij(u) = a B((u - (t_i - t_j))/a),  B(x) = 2/3 - x^2 + |x|^3/2 (|x|<=1), (2-|x|)^3/6 (1<=|x|<=2),
  Re h_ij(r) = a^2 cos(r (t_i - t_j)) sinc(ar/2)^4,  sinc(x) = sin(x)/x.

Terms of W_ij (W_entry): h(i/2)+h(-i/2) = \int G 2cosh(u/2) du (= a^2 2cosh(D/2) (sinh(a/4)/(a/4))^4 exactly);
G(0) log pi; the archimedean term in u-space (arch_u, exact, no truncation; from
psi(s) = \int_0^oo (e^{-t}/t - e^{-st}/(1-e^{-t})) dt):
  (1/2pi) \int h(r) Re psi(1/4+ir/2) dr = \int_0^oo [ G(0) e^{-2u}/u - 2 G_e(u) e^{-u/2}/(1-e^{-2u}) ] du,
  G_e(u) = (G(u)+G(-u))/2, integrated with Gauss-Legendre between the breakpoints (tanh-sinh loses the
  cancellation at u -> 0), plus G(0) E1(2U) beyond the support U = |D| + 2a;
and the prime sum over n <= e^{|D|+2a}.
Validation (validate.py, dbg2.py): W(G) agrees with 2 sum_{gamma>0} Re h(gamma) over the first 300-400 zeros up to
the zero tail (a = 1/9, 1/2, 1; D = 0, a, 2a, 0.7): differences 1e-10 .. 4e-8, within the tail bounds; the r-space
quadrature (class Arch) agrees with arch_u to 1e-7 (its tail bound).
"""
import mpmath as mp
mp.mp.dps = 30

def Bspl(x):
    x = abs(x)
    if x <= 1: return mp.mpf(2)/3 - x**2 + x**3/2
    if x <= 2: return (2 - x)**3/6
    return mp.mpf(0)

def G(a, D, u): return a * Bspl((u - D)/a)

def vonmangoldt(N):
    lam = [mp.mpf(0)]*(N+1)
    for p in range(2, N+1):
        if all(p % q for q in range(2, int(p**0.5)+1)):
            pk = p
            while pk <= N:
                lam[pk] = mp.log(p); pk *= p
    return lam

def prime_term(a, D, lam):
    # sum Lambda(n)/sqrt(n) (G(log n) + G(-log n)); G supported in |u - D| <= 2a
    s = mp.mpf(0)
    for n in range(2, len(lam)):
        if lam[n] == 0: continue
        L = mp.log(n)
        if L > abs(D) + 2*a: break
        s += lam[n]/mp.sqrt(n) * (G(a, D, L) + G(a, D, -L))
    return s

def h_term(a, D):
    # h(i/2)+h(-i/2) = \int G(u) 2cosh(u/2) du, exact piecewise integration (G piecewise cubic)
    pts = [D - 2*a, D - a, D, D + a, D + 2*a]
    return sum(mp.quad(lambda u: G(a, D, u) * 2*mp.cosh(u/2), [pts[i], pts[i+1]]) for i in range(4))

class Arch:
    r"""(1/pi) \int_0^R Re h(r) Re psi(1/4+ir/2) dr on a fixed Gauss-Legendre grid, plus a tail bound."""
    def __init__(self, a, R=1500, panel=0.25, nodes=10):
        self.a = a; self.R = R
        xs, ws = [], []
        gl = mp.calculus.quadrature.GaussLegendre(mp.mp)
        # nodes/weights on [-1,1]
        import numpy_free_gl as nfg
        t, w = nfg.gl(nodes)
        k = 0; lo = mp.mpf(0)
        while lo < R:
            hi = lo + panel
            for ti, wi in zip(t, w):
                xs.append((lo + hi)/2 + (hi - lo)/2*ti); ws.append((hi - lo)/2*wi)
            lo = hi
        self.xs = xs
        self.base = [wi * mp.re(mp.digamma(mp.mpf(1)/4 + 1j*x/2)) * (mp.sinc(a*x/2)**4) * a**2 / mp.pi
                     for x, wi in zip(xs, ws)]
        # tail: |Re h| <= a^2 (2/(aR))^4 ; |Re psi(1/4+ir/2)| <= log(r) for r >= 10
        self.tail = a**2 * 16/(a**4) * (mp.log(R) + 1) / (3 * R**3) / mp.pi
    def val(self, D):
        return mp.fsum(b * mp.cos(x*D) for x, b in zip(self.xs, self.base))

def arch_u(a, D):
    """The archimedean term in u-space (from psi(s) = int_0^inf (e^{-t}/t - e^{-st}/(1-e^{-t})) dt):
       T = int_0^inf [ G(0) e^{-2u}/u - 2 G_e(u) e^{-u/2}/(1 - e^{-2u}) ] du,  G_e(u) = (G(u)+G(-u))/2,
       with the part beyond the support of G equal to G(0) E1(2U)."""
    U = abs(D) + 2*a
    G0 = G(a, D, 0)
    Ge = lambda u: (G(a, D, u) + G(a, D, -u))/2
    f = lambda u: G0*mp.exp(-2*u)/u - 2*Ge(u)*mp.exp(-u/2)/(1 - mp.exp(-2*u))
    eps = mp.mpf(10)**(-mp.mp.dps//2)
    bps = sorted(set([mp.mpf(0)] + [abs(D + c*a) for c in (-2, -1, 0, 1, 2) if eps < abs(D + c*a) < U] + [U]))
    return mp.fsum(mp.quad(f, [bps[i], bps[i+1]], method='gauss-legendre') for i in range(len(bps)-1)) + G0*mp.e1(2*U)

def W_entry(a, D, lam):
    return h_term(a, D) - G(a, D, 0)*mp.log(mp.pi) + arch_u(a, D) - prime_term(a, D, lam)

def gram(A, k, R=1500):
    """k translates of hat with width a = 2A/(k+1), centres equally spaced, supports inside [-A, A]."""
    a = mp.mpf(2)*A/(k+1)
    ts = [-A + a + i*a for i in range(k)]
    lam = vonmangoldt(int(mp.exp(2*A)) + 2)
    cache = {}
    W = [[None]*k for _ in range(k)]
    for i in range(k):
        for j in range(k):
            D = (i - j)*a  # exact grid differences (ts are equally spaced by a)
            key = mp.nstr(D, 25)
            if key not in cache:
                cache[key] = W_entry(a, D, lam)
            W[i][j] = cache[key]
    return W, a, ts

def mineig(W):
    M = mp.matrix(W)
    E = mp.eigsy(M)[0]
    return min(E), max(E)
