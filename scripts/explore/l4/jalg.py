"""Exact arithmetic in J = K(s, t), s^2 = pi, t^2 = pibar, K = Q(i); elements = 4-tuples over gq (basis 1, s, t, st)."""
from gq import *
def jmul(x, y, pi, pib):
    p = mul(pi, pib)
    # basis products: s*s = pi, t*t = pib, (st)*(st) = p, s*t = st, s*(st) = pi t, t*(st) = pib s
    tab = {(0,0):(0,G(1)),(0,1):(1,G(1)),(0,2):(2,G(1)),(0,3):(3,G(1)),
           (1,1):(0,pi),(1,2):(3,G(1)),(1,3):(2,pi),(2,2):(0,pib),(2,3):(1,pib),(3,3):(0,p)}
    out = [G(0)]*4
    for i in range(4):
        if x[i] == (0, 0): continue
        for j in range(4):
            if y[j] == (0, 0): continue
            k, c = tab[(min(i,j), max(i,j))]
            out[k] = add(out[k], mul(c, mul(x[i], y[j])))
    return out
def charpoly(c, pi, pib):
    """char poly over K of c0 + c1 s + c2 t + c3 st; returns coefficients [e0..e4] (monic, e4 = 1)."""
    poly = [[G(1), G(0), G(0), G(0)]]   # list of J-coefficients, index = power of T
    for s1 in (1, -1):
        for s2 in (1, -1):
            y = [c[0], sc(s1, c[1]), sc(s2, c[2]), sc(s1*s2, c[3])]
            # multiply poly by (T - y)
            new = [[G(0)]*4 for _ in range(len(poly) + 1)]
            for k, co in enumerate(poly):
                new[k+1] = [add(new[k+1][i], co[i]) for i in range(4)]
                pr = jmul(co, y, pi, pib)
                new[k] = [add(new[k][i], neg(pr[i])) for i in range(4)]
            poly = new
    for co in poly:
        assert all(co[i] == (0, 0) for i in (1, 2, 3)), 'not in K'
    return [co[0] for co in poly]
