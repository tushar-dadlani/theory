"""Blocker B2 and the TorAct data in the good coordinate u (docs/paircong_consolidation.md, Q2, Q5).

Torsor algebra A = (Z[i]/2^K)[T]/F_off(T), F_off = off-axis factor of F_u (u = X^2 - iX = (1 - D x0^2)/4),
deg |G| = (p-1)^2/4, G = (O/p)^x / mu4.  Everything exact mod 2^64 (precision bookkeeping: each good-model
differential addition costs 1 bit, each doubling 2 bits; K is chosen with slack).

  S0  axis/off-axis split of F_u mod (1+i) via the reduced ladder for the integer r = i (mod pi):
      axis <=> X([r]P) = X([i]P) = X + 1 (mod 1+i); degrees (p-1)/2 and (p-1)^2/4; Hensel lift to 2^64.
  S1  sigma_{1+i}(T) = T(T - 1 + i)(1 - 4T)^{-1}: F_off(sigma T) = 0 in A; sigma^k(T) = T for k = the order of
      1+i in G; mod (1+i) sigma is Frobenius, so F_off-bar | X^(2^k) - X (=> separable, reduced, hsep).
  S2  for EVERY g in G: the good-model ladder (EllMulAlg's emMul shape, good X-formulas of cons_formulas F6)
      run in A_X = A[X]/(X^2 - iX - T): every denominator along the ladder is a unit mod (1+i)
      (=> invertible mod (F, 2^k) for all k: "the odd resultant", implied by injectivity of reduction);
      u' = X'^2 - iX' has zero X-part, so L_g := u' in A (a POLYNOMIAL in T over Z[i]/2^64), F_off(L_g) = 0.
  S3  product formula  prod_g (X - L_g(T)) = F_off(X)  in A[X]                     (TorAct.hprod)
      hsep: prod_{g != 1} (T - L_g(T)) a unit mod (1+i)                          (TorAct.hsep)
      multiplicativity L_g(L_h(T)) = L_{gh}(T) on sample pairs; L_{1+i} = S1's formula.
  S4  conjugation c(T) = (i + Dbar T)/D: F_off^c(c T) = 0 (c is a semilinear endomorphism of A), c(c T) = T,
      c sigma_g = sigma_{gbar} c on samples (TorAct.c_sigma);  residue-fixed tau_a = sigma_a c:
      the set {a : tau_a T - T not a unit mod (1+i)} (TorAct.exists_rfix), and its norm/coset structure.
  S5  (p = 17) route C's own ladder at x0, pushed to u over Q(i) EXACTLY (K-inverse of the non-unit
      denominator Psi^2(t(T))): the result has odd denominators only and equals the good-ladder L_g mod 2^64
      ("integrality": no good-model ladder is needed in Lean, once A-bar is reduced).

usage: python3 -I cons_b2.py 17 [41 [73]]
"""
import os
import sys
import time
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cons_common as C  # noqa: E402


# ------------------------------------------------------------------ label arithmetic
def g_reps(p):
    """representatives (a, b), 0 <= a, b < p, of (O/p)^x / mu4 (canonical: lexicographically least rotation)."""
    seen = {}
    for a in range(p):
        for b in range(p):
            if (a * a + b * b) % p == 0:
                continue
            rots = [(a, b), ((-b) % p, a), ((-a) % p, (-b) % p), (b, (-a) % p)]
            c = min(rots)
            seen[c] = True
    return sorted(seen)


def g_canon(p, a, b):
    a, b = a % p, b % p
    return min([(a, b), ((-b) % p, a), ((-a) % p, (-b) % p), (b, (-a) % p)])


def g_mul(p, g, h):
    return g_canon(p, g[0] * h[0] - g[1] * h[1], g[0] * h[1] + g[1] * h[0])


def g_conj(p, g):
    return g_canon(p, g[0], -g[1])


def mult_order(p, g):
    k, cur = 1, g
    one = g_canon(p, 1, 0)
    while cur != one:
        cur = g_mul(p, cur, g)
        k += 1
    return k


# ------------------------------------------------------------------ algebra A_X = A[X]/(X^2 - iX - T)
class AX:
    def __init__(self, A, R):
        self.A, self.R = A, R
        n = A.n
        self.T = [(0, 0), (1, 0)] + [(0, 0)] * (n - 2)
        self.one = [(1, 0)] + [(0, 0)] * (n - 1)
        self.zero = [(0, 0)] * n

    def mul(self, x, y):
        A, R = self.A, self.R
        a, b = x
        c, d = y
        ac, bd = A.mul(a, c), A.mul(b, d)
        adbc = R.add(A.mul(a, d), A.mul(b, c))
        # X^2 = iX + T
        return (R.add(ac, A.mul(bd, self.T)), R.add(adbc, R.scal((0, 1), bd)))

    def add(self, x, y):
        return (self.R.add(x[0], y[0]), self.R.add(x[1], y[1]))

    def sub(self, x, y):
        return (self.R.sub(x[0], y[0]), self.R.sub(x[1], y[1]))

    def scal(self, c, x):
        return (self.R.scal(c, x[0]), self.R.scal(c, x[1]))

    def const(self, c):
        return ([c] + [(0, 0)] * (self.A.n - 1), self.zero)

    def half(self, x):
        """exact division by 2 (asserts evenness); precision drops one bit."""
        M = self.R.M

        def h(v):
            out = []
            for (a, b) in v:
                assert a % 2 == 0 and b % 2 == 0, 'not even'
                out.append(((a // 2) % M, (b // 2) % M))
            return out
        return (h(x[0]), h(x[1]))

    def norm(self, x):
        """N(a + bX) = a^2 + i a b - b^2 T  in A."""
        A, R = self.A, self.R
        a, b = x
        return R.sub(R.add(A.mul(a, a), R.scal((0, 1), A.mul(a, b))), A.mul(A.mul(b, b), self.T))

    def iota(self, x):
        """X -> i - X."""
        a, b = x
        R = self.R
        return (R.add(a, R.scal((0, 1), b)), R.scal((-1, 0), b))


def good_ops(Z):
    """good-model X-level homogeneous operations over the ring Z (an AX instance)."""
    i_ = (0, 1)

    def emI(P):
        N, Dd = P
        return (Z.add(Z.scal((-1, 0), N), Z.scal(i_, Dd)), Dd)

    def em1i(P):
        N, Dd = P
        NN, ND, DD = Z.mul(N, N), Z.mul(N, Dd), Z.mul(Dd, Dd)
        num = Z.add(Z.sub(NN, Z.scal((1, 1), ND)), Z.scal(i_, DD))
        den = Z.mul(Dd, Z.add(Dd, Z.scal((0, 2), N)))
        return (num, den)

    def emDbl(P):
        N, Dh = P
        NN, ND, DD = Z.mul(N, N), Z.mul(N, Dh), Z.mul(Dh, Dh)
        Ap = Z.add(Z.add(Z.scal((-2, 0), NN), Z.scal((0, 2), ND)), Z.scal((1, 1), DD))
        Bp = Z.add(Z.add(Z.scal((-2, 0), NN), Z.scal((0, 2), ND)), Z.scal((0, -1), DD))
        xN = Z.add(Z.scal((0, 2), N), Dh)
        xDB = Z.mul(Z.mul(xN, Dh), Bp)
        num = Z.sub(Z.mul(Ap, Ap), Z.scal((2, 0), xDB))
        num = Z.half(Z.half(num))                 # /4
        num = Z.scal((0, -1), num)                # /i
        return (num, xDB)

    def emDA(P, Q, M):
        NP, DP = P
        NQ, DQ = Q
        NM, DM = M
        S = Z.add(Z.mul(NP, DQ), Z.mul(DP, NQ))
        Dl = Z.sub(Z.mul(DP, NQ), Z.mul(NP, DQ))
        Ep = Z.add(Z.add(Z.scal((0, 1), S), Z.scal((1, 1), Z.mul(DP, DQ))), Z.scal((-2, 0), Z.mul(NP, NQ)))
        DMp = Z.add(DM, Z.scal((0, 2), NM))
        den = Z.mul(Z.mul(Dl, Dl), DMp)
        num = Z.add(Z.mul(Z.mul(Ep, Ep), DM), den)
        num = Z.half(num)
        num = Z.scal((0, 1), num)                 # /(-2i) = (i/2)
        return (num, den)
    return emI, em1i, emDbl, emDA


def ladder(Z, P, a, b, check=None):
    """EllMulAlg.emMul shape with the good formulas; `check` is called on every new denominator."""
    emI, em1i, emDbl, emDA = good_ops(Z)

    def chk(Q):
        if check is not None:
            check(Q[1])
        return Q
    one0 = (Z.const((1, 0)), Z.const((0, 0)))

    def emN(n):
        seq = [one0, P, chk(emDbl(P))]
        for k in range(3, n + 1):
            seq.append(chk(emDA(seq[k - 1], P, seq[k - 2])))
        return seq[n]

    def emH(k):
        seq = [P, chk(em1i(P))]
        IP = emI(P)
        for j in range(2, k + 1):
            seq.append(chk(emDA(seq[j - 1], IP, seq[j - 2])))
        return seq[k]

    if b == 0:
        return emN(a)
    seq = [chk(emI(emN(b))), emH(b)]
    for j in range(2, a + 1):
        seq.append(chk(emDA(seq[j - 1], P, seq[j - 2])))
    return seq[a]


# ------------------------------------------------------------------ F2-level ladder (for the split)
class F2X:
    """F_2[X]/(m) as a ring with the AX-like interface used by good_ops (scalars reduced mod (1+i))."""

    def __init__(self, m):
        self.F = C.F2Mod(m)

    def mul(self, x, y):
        return self.F.mul(x, y)

    def add(self, x, y):
        return x ^ y

    def sub(self, x, y):
        return x ^ y

    def scal(self, c, x):
        return x if (c[0] + c[1]) % 2 else 0

    def const(self, c):
        return 1 if (c[0] + c[1]) % 2 else 0

    def half(self, x):
        raise RuntimeError('no halving over F2')


def f2_good_ops(Z):
    """reduced good-model formulas over F_2: [i]: X+1, [1+i]: X^2+1, [2]: X^4+1, DA: from F6 mod (1+i)."""
    def emI(P):
        return (P[0] ^ P[1], P[1])

    def em1i(P):
        N, Dd = P
        return (Z.mul(N, N) ^ Z.mul(Dd, Dd), Z.mul(Dd, Dd))

    def emDbl(P):
        N, Dd = P
        N2, D2 = Z.mul(N, N), Z.mul(Dd, Dd)
        return (Z.mul(N2, N2) ^ Z.mul(D2, D2), Z.mul(D2, D2))

    def emDA(P, Q, M):
        NP, DP = P
        NQ, DQ = Q
        NM, DM = M
        # N+ mod (1+i) (derive_da_reduction, exact): DP^2 DQ^2 DM + DP^2 NQ^2 NM + NP^2 DQ^2 NM ;  D+ = (NP DQ + DP NQ)^2 DM
        a = Z.mul(NP, DQ)
        b = Z.mul(DP, NQ)
        c = Z.mul(DP, DQ)
        Np = Z.mul(Z.mul(c, c), DM) ^ Z.mul(Z.mul(b, b) ^ Z.mul(a, a), NM)
        Dp = Z.mul(Z.mul(a ^ b, a ^ b), DM)
        return (Np, Dp)
    return emI, em1i, emDbl, emDA


def derive_da_reduction():
    """exact: (E'^2 D_M + Dl^2 (D_M + 2i N_M)) / (-2i) mod (1+i) as a polynomial in
    a = NP DQ, b = DP NQ, c = DP DQ, e = NP NQ, and D_M, N_M (computed with MP, then pattern-checked)."""
    nv = 6
    NP, DP, NQ, DQ, NM, DM = (C.MP.var(j, nv) for j in range(nv))
    S = NP * DQ + DP * NQ
    Dl = DP * NQ - NP * DQ
    Ep = S * (0, 1) + DP * DQ * (1, 1) - NP * NQ * (2, 0)
    num = Ep * Ep * DM + Dl * Dl * (DM + NM * (0, 2))
    Nx = num.div_const((0, -2))
    red = Nx.red1i()
    return red


def run(p, K_extra=0):
    t0 = time.time()
    n_full = (p * p - 1) // 4
    nG = (p - 1) ** 2 // 4
    K = 64 + 2 * (2 * p + 8) + K_extra
    R = C.Ring2K(K)
    psiG = C.good_divpoly(p, R)
    FX = R.scal((pow(p, -1, R.M), 0), psiG)
    Fu = C.descend_u(FX, R)
    fu2 = C.gp_to_f2(Fu)
    fX2 = C.gp_to_f2(FX)
    # ---- S0: axis split via [r]
    a0, b0 = C.primary(p)
    r = (-a0 * pow(b0, -1, p)) % p
    Zf = F2X(fX2)
    emI, em1i, emDbl, emDA = f2_good_ops(Zf)
    # ladder for the integer r over F2 (emN shape)
    P = (Zf.F.S(0b10), 1)
    seq = [(1, 0), P, emDbl(P)]
    for k in range(3, r + 1):
        seq.append(emDA(seq[k - 1], P, seq[k - 2]))
    Nr, Dr = seq[r]
    # axis: X([r]P) = X + 1  <=>  Nr + (X+1) Dr = 0
    expr = Zf.F.P(Nr ^ Zf.F.mul(Zf.F.S(0b11), Dr))
    axX = C.f2_gcd(fX2, expr)
    degax = axX.bit_length() - 1
    # descend axis to u (F2: X^2 + X)
    import pa2_goodmodel as GM
    axu = GM.in_basis_x2x(axX)
    offu, rem = C.f2_divmod(fu2, axu)
    s0 = rem == 0 and degax == p - 1 and offu.bit_length() - 1 == nG
    # Hensel lift F_u = ax * off  to 2^K
    g = C.f2_to_gp(axu, axu.bit_length())
    h = C.f2_to_gp(offu, offu.bit_length())
    gg, s_, t_ = C.f2_xgcd(axu, offu)
    assert gg == 1
    s = C.f2_to_gp(s_, max(1, s_.bit_length()))
    t = C.f2_to_gp(t_, max(1, t_.bit_length()))
    for _ in range(2 * K.bit_length() + 2):
        Gm, Hm = C.MonicMod(R, g), C.MonicMod(R, h)
        e = R.trim(R.sub(Fu, R.mul(g, h)))
        if not e:
            break
        g = R.add(g, Gm.red(R.mul(t, e)))[:len(g)]
        h = R.add(h, Hm.red(R.mul(s, e)))[:len(h)]
        g = R.trim(g)
        h = R.trim(h)
        # update s, t: s g + t h = 1 + d
        Gm, Hm = C.MonicMod(R, g), C.MonicMod(R, h)
        d = R.sub(R.add(R.mul(s, g), R.mul(t, h)), [(1, 0)])
        s = R.sub(s, Hm.red(R.mul(s, d)))
        t = R.sub(t, Gm.red(R.mul(t, d)))
    assert not R.trim(R.sub(Fu, R.mul(g, h))), 'Hensel failed'
    Foff = h
    A = C.MonicMod(R, Foff)
    F2A = C.F2Mod(offu)
    print('p=%d  S0 axis factor deg_X %d (= p-1), F_u = F_ax (deg %d) * F_off (deg %d = |G|): %s, lifted to 2^%d  [%.1fs]'
          % (p, degax, (p - 1) // 2, nG, s0, K, time.time() - t0), flush=True)
    n = A.n
    T = [(0, 0), (1, 0)] + [(0, 0)] * (n - 2)
    one = [(1, 0)] + [(0, 0)] * (n - 1)

    def evalA(f, z):          # f(z) for f a coefficient list over Z[i]/2^K, z in A
        r_ = [(0, 0)] * n
        for c in reversed(f):
            r_ = A.mul(r_, z)
            r_ = R.add(r_, [c] + [(0, 0)] * (n - 1))
        return r_

    def iszero64(z):
        return all(x % (1 << 64) == 0 and y % (1 << 64) == 0 for (x, y) in z)

    ordg = mult_order(p, g_canon(p, 1, 1))
    FA = C.F2Mod(offu)                       # A-bar = F_2[T]/F_off-bar, spread arithmetic
    Nfrob = 1 << ordg                        # z^(2^ord) = z on A-bar (sigma_{1+i}-bar = Frobenius, S1)

    def f2inv_u(zplain):
        zs = FA.S(zplain)
        w = FA.pw(zs, Nfrob - 2)
        if FA.mul(w, zs) != 1:
            return None
        return FA.P(w)

    def unit1i(z):
        zs = FA.S(C.gp_to_f2(z))
        return FA.pw(zs, Nfrob - 1) == 1

    def inv(z):
        return A.inv(z, None, f2inv_u)

    # ---- S1: sigma_{1+i}
    t1 = time.time()
    den = R.sub(one, R.scal((4, 0), T))
    L1i = A.mul(A.mul(T, R.add(T, [(-1, 1)])), inv(den))
    s1a = iszero64(evalA(Foff, L1i))
    z = T
    for _ in range(ordg):                    # sigma^{k+1} T = z (z - 1 + i) / (1 - 4z), z = sigma^k T
        z = A.mul(A.mul(z, R.add(z, [(-1, 1)])), inv(R.sub(one, R.scal((4, 0), z))))
    s1b = iszero64(R.sub(z, T))
    frob = FA.pw(FA.S(0b10), Nfrob)
    s1c = FA.P(frob) == 0b10
    print('      S1 sigma_{1+i} = T(T-1+i)/(1-4T): F_off(sigma T) = 0: %s | sigma^%d = id (order of 1+i in G): %s |'
          ' F_off-bar | X^(2^%d) - X: %s  [%.1fs]' % (s1a, ordg, s1b, ordg, s1c, time.time() - t1), flush=True)
    reps = g_reps(p)
    assert len(reps) == nG
    one_g = g_canon(p, 1, 0)
    # ---- S2 (F_2 level, ALL g): ladders over A_X-bar = F_2[X]/F_off-bar(X^2 + X)
    t2 = time.time()
    import pa2_goodmodel as GM
    fXoff = 0
    pw_ = 1
    for k in range(offu.bit_length()):
        if (offu >> k) & 1:
            fXoff ^= pw_
        pw_ = C.f2_mul_slow(pw_, 0b110)
    Zx = F2X(fXoff)
    FX2 = Zx.F
    NfrobX = 1 << (2 * ordg)                 # sigma_{1+i}-bar = iota o Frobenius on A_X-bar  =>  z^(2^(2 ord)) = z

    def unitX(zs):
        return FX2.pw(zs, NfrobX - 1) == 1

    bad_den = 0
    Lbar = {}
    eI, e1i, eDbl, eDA = f2_good_ops(Zx)
    Pb = (FX2.S(0b10), 1)
    for (a, b) in reps:
        dens = []

        def chk(Q):
            dens.append(Q[1])
            return Q
        one0 = (1, 0)
        if b == 0:
            seq = [one0, Pb, chk(eDbl(Pb))]
            for k in range(3, a + 1):
                seq.append(chk(eDA(seq[k - 1], Pb, seq[k - 2])))
            Nn, Dd = seq[a]
        else:
            seqN = [one0, Pb, chk(eDbl(Pb))]
            for k in range(3, b + 1):
                seqN.append(chk(eDA(seqN[k - 1], Pb, seqN[k - 2])))
            seqH = [Pb, chk(e1i(Pb))]
            IP = eI(Pb)
            for j in range(2, b + 1):
                seqH.append(chk(eDA(seqH[j - 1], IP, seqH[j - 2])))
            col = [chk(eI(seqN[b])), seqH[b]]
            for j in range(2, a + 1):
                col.append(chk(eDA(col[j - 1], Pb, col[j - 2])))
            Nn, Dd = col[a]
        prod_d = 1
        for d_ in dens:
            prod_d = FX2.mul(prod_d, d_)
        prod_d = FX2.mul(prod_d, Dd)
        Dinv0 = FX2.pw(prod_d, NfrobX - 2)            # inverse of the product (if it is a unit)
        if FX2.mul(Dinv0, prod_d) != 1:               # some ladder denominator is not a unit
            bad_den += 1
        Dinv = FX2.pw(Dd, NfrobX - 2)
        Xp = FX2.mul(Nn, Dinv)
        up = FX2.P(FX2.mul(Xp, Xp) ^ Xp)       # u = X^2 + X  (mod 1+i)
        Lbar[(a, b)] = GM.in_basis_x2x(up)      # as an element of A-bar (descends: no X-part)
    s2f = bad_den == 0 and all(v is not None for v in Lbar.values())
    # product formula, hsep, RFix at F_2 level for all g
    prodX = [1]
    if p <= 73:
        for gk in reps:
            Ls = FA.S(Lbar[gk])
            new = [0] * (len(prodX) + 1)
            for k, c in enumerate(prodX):
                new[k + 1] ^= c
                new[k] ^= FA.mul(c, Ls)
            prodX = new
        hprod_f2 = all(FA.P(prodX[k]) == ((offu >> k) & 1) for k in range(len(prodX)))
    hs = 1
    for gk in reps:
        if gk != one_g:
            hs = FA.mul(hs, FA.S(0b10 ^ Lbar[gk]))
    hsep_f2 = FA.pw(hs, Nfrob - 1) == 1
    fixed = []
    for gk in reps:                          # tau_a T - T == 1 + L_a + T  (mod 1+i)
        zs = FA.S(1 ^ Lbar[gk] ^ 0b10)
        if FA.pw(zs, Nfrob - 1) != 1:
            fixed.append(gk)
    norms = {g_mul(p, a_, g_conj(p, a_)) for a_ in fixed}
    coset = set()
    if fixed:
        e0 = fixed[0]
        inv_g = {}
        for gk in reps:
            for hk in reps:
                if g_mul(p, gk, hk) == one_g:
                    inv_g[gk] = hk
                    break
        for gk in reps:
            coset.add(g_mul(p, g_mul(p, gk, e0), g_conj(p, inv_g[gk])))
    e_iota = g_canon(p, r, 0)
    print('      S2 (F_2, all |G| = %d g): ladders with a denominator (any step) that is NOT a unit mod (1+i): %d | S3 hprod mod (1+i): %s |'
          ' hsep: %s | S4 residue-fixed tau_a: %d of %d, a abar = 1: %s, one class {g e gbar^-1}: %s, class of 1 excluded:'
          ' %s, = class of e_iota (r = %d): %s  [%.1fs]'
          % (nG, bad_den, hprod_f2, hsep_f2, len(fixed), nG, norms == {one_g}, set(fixed) == coset,
             one_g not in fixed, r, e_iota in fixed, time.time() - t2), flush=True)
    s_f2 = (s2f and hprod_f2 and hsep_f2 and fixed and norms == {one_g} and set(fixed) == coset
            and one_g not in fixed and e_iota in fixed)
    # ---- S2/S3/S4 at 2^K on a sample closed under the tested products
    t3 = time.time()
    Z = AX(A, R)
    P0 = ((Z.zero, one), Z.const((1, 0)))
    g1 = g_canon(p, 1, 1)
    g2 = reps[len(reps) // 3]
    g3 = reps[(2 * len(reps)) // 3]
    sample = [g1, g2, g3, g_mul(p, g2, g3), g_mul(p, g1, g2), g_conj(p, g2)]
    if p >= 73:
        g3 = g1
        sample = [g1, g2, g_mul(p, g1, g2), g_conj(p, g2)]
    if p <= 17:
        sample = reps
    sample = sorted(set(sample))
    L = {}
    bad = 0
    for gk in sample:
        a, b = gk
        Nn, Dd = ladder(Z, P0, a, b, None)
        nd = Z.norm(Dd)
        Dinv = Z.mul(Z.iota(Dd), (inv(nd), Z.zero))
        Xp = Z.mul(Nn, Dinv)
        up = Z.sub(Z.mul(Xp, Xp), Z.scal((0, 1), Xp))
        if not iszero64(up[1]):
            bad += 1
        L[gk] = up[0]
        if not iszero64(evalA(Foff, L[gk])):
            bad += 1
        if C.gp_to_f2(L[gk]) != Lbar[gk]:
            bad += 1
    mult_ok = iszero64(R.sub(evalA(L[g2], L[g3]), L[g_mul(p, g2, g3)])) and \
        iszero64(R.sub(evalA(L[g1], L[g2]), L[g_mul(p, g1, g2)]))
    l1i_ok = iszero64(R.sub(L[g1], L1i))
    hprod = None
    if p <= 17:
        prodX = [one]
        for gk in reps:
            negL = R.scal((-1, 0), L[gk])
            new = [[(0, 0)] * n for _ in range(len(prodX) + 1)]
            for k, c in enumerate(prodX):
                new[k + 1] = R.add(new[k + 1], c)
                new[k] = R.add(new[k], A.mul(c, negL))
            prodX = new
        hprod = all(iszero64(R.sub(prodX[k], [Foff[k]] + [(0, 0)] * (n - 1))) for k in range(n + 1))
    Dinv = R.inv_unit(C.D)
    cT = R.scal(Dinv, R.add([(0, 1)], R.scal(C.Dc, T)))
    cT = cT + [(0, 0)] * (n - len(cT))
    c_ok = iszero64(evalA([C.gconj(c) for c in Foff], cT))
    cc_ok = iszero64(R.sub(evalA([C.gconj(c) for c in cT], cT), T))
    lhs = evalA([C.gconj(c) for c in L[g2]], cT)          # c(sigma_g T)
    rhs = evalA(cT, L[g_conj(p, g2)])                     # sigma_gbar (c T)
    csig_ok = iszero64(R.sub(lhs, rhs))
    print('      2^64 sample (%d g): ladder -> L_g with zero X-part, F_off(L_g) = 0, L_g == F_2 value: %s | L_g o L_h = L_gh: %s |'
          ' L_{1+i} = S1: %s | hprod at 2^64: %s | c: F_off^c(cT) = 0 %s, c(cT) = T %s, c sigma_g = sigma_gbar c %s  [%.1fs]'
          % (len(sample), bad == 0, mult_ok, l1i_ok, hprod, c_ok, cc_ok, csig_ok, time.time() - t3), flush=True)
    res = (s0 and s1a and s1b and s1c and s_f2 and bad == 0 and mult_ok and l1i_ok and hprod in (True, None)
           and c_ok and cc_ok and csig_ok)
    if p == 17:
        res &= s5(p, R, A, Foff, L, offu)
    print('      p=%d all: %s  [total %.1fs]' % (p, res, time.time() - t0), flush=True)
    return res


# ------------------------------------------------------------------ S5: route C's ladder over Q(i), exact
class Q:
    """Q(i) as pairs of Fractions."""
    @staticmethod
    def m(a, b):
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    @staticmethod
    def inv(a):
        n = a[0] * a[0] + a[1] * a[1]
        return (a[0] / n, -a[1] / n)


def qpoly_mul(a, b):
    out = [(Fr(0), Fr(0))] * (len(a) + len(b) - 1) if a and b else []
    out = [list(z) for z in out]
    for i, x in enumerate(a):
        if x == (0, 0):
            continue
        for j, y in enumerate(b):
            out[i + j][0] += x[0] * y[0] - x[1] * y[1]
            out[i + j][1] += x[0] * y[1] + x[1] * y[0]
    return [tuple(z) for z in out]


def qpoly_add(a, b):
    n = max(len(a), len(b))
    z = (Fr(0), Fr(0))
    return [((a[k] if k < len(a) else z)[0] + (b[k] if k < len(b) else z)[0],
             (a[k] if k < len(a) else z)[1] + (b[k] if k < len(b) else z)[1]) for k in range(n)]


def qtrim(a):
    a = list(a)
    while a and a[-1] == (0, 0):
        a.pop()
    return a


def qdivmod(a, m):
    a = [list(z) for z in qtrim(a)]
    m = qtrim(m)
    lc_inv = Q.inv(m[-1])
    dm = len(m) - 1
    q = [(Fr(0), Fr(0))] * max(0, len(a) - dm)
    q = [list(z) for z in q]
    for k in range(len(a) - 1, dm - 1, -1):
        c = Q.m(tuple(a[k]), lc_inv)
        if c == (0, 0):
            continue
        q[k - dm] = list(c)
        for j in range(dm + 1):
            pr = Q.m(c, m[j])
            a[k - dm + j][0] -= pr[0]
            a[k - dm + j][1] -= pr[1]
    return [tuple(z) for z in q], qtrim([tuple(z) for z in a[:dm]])


def qinv_mod(a, m):
    """inverse of a mod m over Q(i) (extended Euclid)."""
    r0, r1 = qtrim(m), qtrim(a)
    s0, s1 = [], [(Fr(1), Fr(0))]
    while len(r1) > 1:
        q, r = qdivmod(r0, r1)
        r0, r1 = r1, r
        s0, s1 = s1, qpoly_add(s0, [(-x, -y) for (x, y) in qpoly_mul(q, s1)])
    assert len(r1) == 1, 'not coprime'
    c = Q.inv(r1[0])
    return qdivmod([Q.m(z, c) for z in s1], m)[1]


def s5(p, R, A, Foff, L, offu):
    """route C's x0-ladder for small beta, pushed to u, inverted over Q(i), compared with the good ladder."""
    t5 = time.time()
    # exact F_off over Q(i): lift the 2^K coefficients to Z[i][1/p]? -- not available exactly; instead use the
    # exact FULL F_u over Z[i][1/p] (good-model psi with symmetric lift) and project at the end.
    Rb = C.Ring2K(4000)
    psi = C.good_divpoly(p, Rb)

    def sym(v):
        return v - Rb.M if v > Rb.M // 2 else v
    psiZ = [(sym(a), sym(b)) for (a, b) in psi]
    assert max(max(abs(a), abs(b)) for a, b in psiZ).bit_length() < 3000
    FX = [(Fr(a, p), Fr(b, p)) for (a, b) in psiZ]
    # descend exactly: F_X(X) = F_u(X^2 - iX)
    g = [(Fr(0), Fr(0)), (Fr(0), Fr(-1)), (Fr(1), Fr(0))]
    digits = []
    a = qtrim(FX)
    while a:
        q, rr = qdivmod(a, g)
        rr = rr + [(Fr(0), Fr(0))] * (2 - len(rr))
        assert rr[1] == (0, 0)
        digits.append(rr[0])
        a = qtrim(q)
    Fu = digits                                  # exact monic F_u over Q(i)
    den_odd = all(z[0].denominator % 2 == 1 and z[1].denominator % 2 == 1 for z in Fu)
    dens = set()
    for z in Fu:
        for c in z:
            d = c.denominator
            for q_ in (3, 5, 7, 11, 13, p):
                while d % q_ == 0:
                    dens.add(q_)
                    d //= q_
            if d > 1:
                dens.add(d)
    ok = den_odd
    # route C's emMul at x0 for beta = 1+i, 2, 3, 2+i (small), as polys over Z[i][x]; parity -> polys in t
    nv = 1
    x = C.MP.var(0, nv)
    onep = C.MP.const(1, nv)

    def emDbl(P):
        Nn, Dd = P
        return ((Nn * Nn + Dd * Dd) ** 2, C.MP.const(4, nv) * Nn * Dd * (Nn * Nn - Dd * Dd))

    def emI(P):
        return (-P[0], P[1])

    def em1i(P):
        return (P[0] * P[0] - P[1] * P[1], C.MP.const((0, 2), nv) * P[0] * P[1])

    def emDA(P, Q_, M):
        return ((P[0] * Q_[0] + P[1] * Q_[1]) ** 2 * M[1], (P[1] * Q_[0] - P[0] * Q_[1]) ** 2 * M[0])
    P = (x, onep)
    cases = {(1, 1): em1i(P), (2, 0): emDbl(P), (3, 0): emDA(emDbl(P), P, P)}
    cases[(2, 1)] = emDA(em1i(P), P, emI(P))      # [2+i] = [1+i] (+) [1], difference [i]
    results = []
    for (aa, bb), (Phi, Psi) in cases.items():
        def to_t(f):
            # f even polynomial in x -> list in t
            deg = max(k[0] for k in f.t)
            out = [(Fr(0), Fr(0))] * (deg // 2 + 1)
            for k, v in f.t.items():
                assert k[0] % 2 == 0
                out[k[0] // 2] = (Fr(v[0]), Fr(v[1]))
            return out
        P2, S2 = to_t(Phi * Phi), to_t(Psi * Psi)
        # t(T) = (1 - 4T)/D  as a polynomial in T over Q(i)
        Dinv = Q.inv((Fr(1), Fr(2)))
        tT = [Dinv, Q.m((Fr(-4), Fr(0)), Dinv)]

        def comp(f):
            r_ = []
            for c in reversed(f):
                r_ = qpoly_add(qpoly_mul(r_, tT) if r_ else [], [c])
                r_ = qdivmod(r_, Fu)[1] if len(r_) > len(Fu) - 1 else r_
            return r_
        Pt, St = comp(P2), comp(S2)
        # u' = (1 - D P/S)/4 = (S - D P) / (4 S)
        num = qpoly_add(St, [Q.m((Fr(-1), Fr(-2)), z) for z in Pt])
        dS = qinv_mod([Q.m((Fr(4), Fr(0)), z) for z in St], Fu)
        Lq = qdivmod(qpoly_mul(num, dS), Fu)[1]
        integral = all(z[0].denominator % 2 == 1 and z[1].denominator % 2 == 1 for z in Lq)
        # 2-adic valuation of the denominator S(t(T)) as an element (its norm is not needed: report the
        # content of S(t(T)) mod F_u)
        vS = min((min((Fr(z[0]).numerator and C.v2(abs(Fr(z[0]).numerator)) - C.v2(Fr(z[0]).denominator)) if z[0] else 10 ** 9,
                      (Fr(z[1]).numerator and C.v2(abs(Fr(z[1]).numerator)) - C.v2(Fr(z[1]).denominator)) if z[1] else 10 ** 9)
                  for z in St), default=0)
        # compare with the good ladder on the OFF-axis factor: reduce Lq mod F_off (mod 2^64)
        M64 = 1 << 64
        Lm = []
        for z in Lq:
            re = z[0].numerator * pow(z[0].denominator, -1, M64) % M64
            im = z[1].numerator * pow(z[1].denominator, -1, M64) % M64
            Lm.append((re, im))
        R64 = C.Ring2K(64)
        Foff64 = R64.norm(Foff)
        A64 = C.MonicMod(R64, Foff64)
        Lm_off = A64.red(Lm)
        gk = g_canon(p, aa, bb)
        same = all(((x_ - y_[0]) % M64, (yv - y_[1]) % M64) == (0, 0)
                   for (x_, yv), y_ in zip(Lm_off, R64.norm(L[gk])))
        results.append(((aa, bb), integral, vS, same))
        ok &= integral and same
    print('      S5 exact F_u over Q(i): odd denominators only: %s (primes in denominators: %s) | route C ladder at x0 pushed'
          ' to u, Q(i)-inverse of the non-unit Psi^2(t(T)): %s  [%.1fs]'
          % (den_odd, sorted(dens), ', '.join('beta=%s: 2-integral %s, v2-content(Psi^2(t(T))) = %s, == good L_g %s'
                                              % (b_, i_, v_, s_) for b_, i_, v_, s_ in results), time.time() - t5),
          flush=True)
    return ok


def main():
    ps = [int(a) for a in sys.argv[1:]] or [17]
    ok = True
    for p in ps:
        ok &= run(p)
    print('ALL OK' if ok else 'SOME CHECK FAILED')


if __name__ == '__main__':
    main()
