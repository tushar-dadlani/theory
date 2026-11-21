r"""Exact piecewise decomposition of the archimedean term for the hat family.

T(G) = (1/2pi) \int h(r) Re psi(1/4 + ir/2) dr  (h = G^)
     = -gamma G(0) + sum_{n>=0} [ G(0)/(n+1) - 2 I(c_n) ],   c_n = 2n + 1/2,   I(c) = \int_0^oo G_e(u) e^{-cu} du
(from psi(s) = -gamma + sum_n (1/(n+1) - 1/(n+s)) and 1/(n+s) = \int_0^oo e^{-(n+s)t} dt, t = 2u).
G_e = (G(u)+G(-u))/2 is piecewise cubic with breakpoints 0 = x_0 < x_1 < ... < x_m = U; exactly
  I(c) = sum_{breakpoints x} e^{-cx} sum_{j=0}^{3} J_j(x) / c^{j+1},   J_j(x) = G_e^{(j)}(x+) - G_e^{(j)}(x-)
(G_e^{(j)}(0-) := 0).  The x = 0 part gives, with g_j = G_e^{(j)}(0+), g_0 = G(0):
  T = G(0) psi(1/4) - 2 sum_{j=1}^{3} g_j 2^{-(j+1)} zeta(j+1, 1/4) - 2 sum_{n>=0} E(c_n),
  E(c) = sum_{x>0} e^{-cx} sum_j J_j(x)/c^{j+1}   (geometric decay e^{-2nx}).
Constants: psi(1/4) = -gamma + S,  S = sum_n (1/(n+1) - 1/(n+1/4)) = -3/4 sum_n 1/((n+1)(n+1/4));
zeta(2,1/4), zeta(3,1/4), zeta(4,1/4) (only when |D| <= 2a, i.e. G_e has a breakpoint at 0; otherwise g_1 = g_3 = 0
and only zeta(3,1/4) appears)."""
import mpmath as mp

def Bpiece(t, side):
    """Return the piece index of B containing t (side = +1: right limit, -1: left limit)."""
    tt = t + side*mp.mpf(10)**(-mp.mp.dps//2)
    if tt <= -2 or tt >= 2: return None
    if tt < -1: return 0
    if tt < 0: return 1
    if tt < 1: return 2
    return 3

def Bder(t, j, piece):
    """j-th derivative of the given polynomial piece of B at t."""
    if piece is None: return mp.mpf(0)
    if piece == 0: p = [mp.mpf(8)/6, 2, 1, mp.mpf(1)/6]      # (2+t)^3/6 = 8/6 + 2t + t^2 + t^3/6
    elif piece == 1: p = [mp.mpf(2)/3, 0, -1, -mp.mpf(1)/2]  # 2/3 - t^2 - t^3/2
    elif piece == 2: p = [mp.mpf(2)/3, 0, -1, mp.mpf(1)/2]
    else: p = [mp.mpf(8)/6, -2, 1, -mp.mpf(1)/6]            # (2-t)^3/6
    # derivative of sum p_i t^i
    s = mp.mpf(0)
    for i in range(j, 4):
        s += p[i] * mp.ff(i, j) * t**(i - j)
    return s

def Gder(a, D, u, j, side):
    """j-th derivative of G(u) = a B((u-D)/a), one-sided."""
    t = (u - D)/a
    return a * Bder(t, j, Bpiece(t, side)) / a**j

def Geder(a, D, u, j, side):
    # G_e(u) = (G(u) + G(-u))/2; d^j/du^j G(-u) = (-1)^j G^(j)(-u); right limit at u -> left limit at -u
    return (Gder(a, D, u, j, side) + (-1)**j * Gder(a, D, -u, j, -side))/2

def breakpoints(a, D):
    U = abs(D) + 2*a
    eps = mp.mpf(10)**(-mp.mp.dps//2)
    xs = sorted(set([abs(D + c*a) for c in (-2, -1, 0, 1, 2) if abs(D + c*a) > eps]))
    return xs, U

def arch_exact(a, D, N=None, tol=mp.mpf(10)**-25):
    """Returns (T, nterms)."""
    xs, U = breakpoints(a, D)
    G0 = Geder(a, D, 0, 0, +1)
    g = [Geder(a, D, 0, j, +1) for j in range(4)]
    J = {x: [Geder(a, D, x, j, +1) - Geder(a, D, x, j, -1) for j in range(4)] for x in xs}
    psi14 = mp.digamma(mp.mpf(1)/4)
    T = G0*psi14 - 2*sum(g[j] * mp.mpf(2)**(-(j+1)) * mp.zeta(j+1, mp.mpf(1)/4) for j in range(1, 4))
    n = 0; s = mp.mpf(0)
    while True:
        c = 2*n + mp.mpf(1)/2
        E = sum(mp.exp(-c*x) * sum(J[x][j]/c**(j+1) for j in range(4)) for x in xs)
        s += E; n += 1
        if (N is not None and n >= N) or (N is None and abs(E) < tol and n > 3): break
    return T - 2*s, n, (G0, g, J)

if __name__ == '__main__':
    import sys; sys.path.insert(0, '.')
    import weil
    mp.mp.dps = 50
    for a, D in [(mp.mpf(1)/9, 0), (mp.mpf(1)/9, mp.mpf(1)/9), (mp.mpf(1)/9, 3*mp.mpf(1)/9), (mp.mpf('0.5'), 0),
                 (mp.mpf(1), mp.mpf('0.7')), (mp.mpf(4)/3, mp.mpf(4)), (mp.mpf(2)*6/9, mp.mpf(2)*6*7/9)]:
        Te, n, _ = arch_exact(a, D)
        Tu = weil.arch_u(a, D)
        print(f"a={mp.nstr(a,5)} D={mp.nstr(D,5)}: exact={mp.nstr(Te,25)} u-quad={mp.nstr(Tu,25)} diff={mp.nstr(Te-Tu,3)} terms={n}")
