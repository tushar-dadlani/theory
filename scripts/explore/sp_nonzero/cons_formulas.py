"""Symbolic identities for the good coordinate u = (1 - D x0^2)/4 = X^2 - iX (docs/paircong_consolidation.md).

All exact (rational-function identities checked at random points of Q(i), multivariate polynomial
identities checked with exact Z[i] arithmetic).  D = 1 + 2i.

  F1  t = x0^2 = (1 - 4u)/D   and   x_D^2 = (2iX + 1)^2 = 1 - 4u   (u = X^2 - iX).
  F2  route C's orbit unit  w = (1+i)(t-1)/(t+1) = -(2u + i)/(1 - (1-i)u)   (EllGoodModel.w_dn in u),
      denominator Dn = 1 - (1-i)u == 1 (mod 1+i);  y = (w-1)/(1+i) = -(u+1)/(1-(1-i)u).
  F3  [1+i] on u (from x((1+i)P) = (x^2-1)/(2ix)):  u' = u(u - 1 + i)/(1 - 4u);  mod (1+i): u' == u^2.
  F4  [2] on u (from x(2P) = (x^2+1)^2/(4x(x^2-1))):
          u' = -(u^4 + 2(1-i)u^3 - (1-7i)u^2 - 2iu) / ((1 - 4u)(i + 2u)^2);   mod (1+i): u' == u^4.
  F5  complex conjugation (route C's N1, c(t_v) = t_vbar):  c(u) = (i + Dbar u)/D, an affine map with
      2-integral coefficients; c(c(u)) = u; and  w^c(c(u)) = -i w(u)  (the u-form of N1, with w^c the
      coefficient-conjugate of w).
  F6  good model X-level maps (homogeneous (N, D), x_D = 2iX + 1), every division by 2 exact:
        [i]   : (N, D) -> (-N + iD, D)                                          mod (1+i): X -> X + 1
        [1+i] : (N, D) -> (N^2 - (1+i)ND + iD^2, D(D + 2iN))                    mod (1+i): X -> X^2 + 1
        [2]   : derived from E_D's doubling, denominator == D^4 (mod 1+i)      mod (1+i): X -> X^4 + 1
        DA    : x(P+Q) from x(P), x(Q), x(P-Q); denominator i (D_P N_Q - N_P D_Q)^2 (D_M + 2i N_M)
      (so every ladder denominator is, mod (1+i), a product of D's and of (X_P - X_Q)^2: a unit at a
      point whose reduction is not O, as long as X_P != X_Q mod (1+i)).
  F7  route C's ladder (EllMulAlg.emMul) has definite parity: Phi(-x) = +-Phi(x), Psi(-x) = -+Psi(x),
      so N_h = (1+i)(Phi^2 - Psi^2), D_h = Phi^2 + Psi^2 are even (functions of t = x^2), checked
      for all a, b <= 4.

usage: python3 -I cons_formulas.py
"""
import os
import random
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cons_common as C  # noqa: E402
from pa2_goodmodel import Gq  # noqa: E402

I = Gq(0, 1)
Dq = Gq(1, 2)
Dqc = Gq(1, -2)


def rnd():
    return Gq(Fr(random.randint(-50, 50), random.randint(1, 30)), Fr(random.randint(-50, 50), random.randint(1, 30)))


def conjq(z):
    return Gq(z.a, -z.b)


def F1_F5():
    ok = True
    for _ in range(6):
        X = rnd()
        u = X * X - I * X
        xD = 2 * I * X + 1
        x0sq = (1 - 4 * u) / Dq
        ok &= (xD * xD == 1 - 4 * u) and (Dq * x0sq == xD * xD)
        t = x0sq
        w = Gq(1, 1) * (t - 1) / (t + 1)
        ok &= w == -(2 * u + I) / (1 - Gq(1, -1) * u)
        y = (w - 1) / Gq(1, 1)
        ok &= y == -(u + 1) / (1 - Gq(1, -1) * u)
        # [1+i]: x' = (x^2-1)/(2ix)  =>  t' = (t-1)^2 / (-4t)
        t1 = (t - 1) * (t - 1) / (-4 * t)
        u1 = (1 - Dq * t1) / 4
        ok &= u1 == u * (u - 1 + I) / (1 - 4 * u)
        # [2]: t' = (t+1)^4 / (16 t (t-1)^2)
        t2 = (t + 1) ** 4 / (16 * t * (t - 1) * (t - 1))
        u2 = (1 - Dq * t2) / 4
        num = -(u ** 4 + 2 * Gq(1, -1) * u ** 3 - Gq(1, -7) * u * u - 2 * I * u)
        den = (1 - 4 * u) * (I + 2 * u) * (I + 2 * u)
        ok &= u2 == num / den
        # conjugation: c(t) = t_bar-orbit value, as a map of u: c(u) = (i + Dbar u)/D  (with u_bar = (1-Dbar tbar)/4)
        tb = conjq(t)
        ub = (1 - Dq * tb) / 4                   # u-value of the conjugate orbit (computed with D)
        cu = conjq(u)                            # complex conjugate of the number u
        ok &= cu == (I + Dqc * ub) / Dq
        ok &= (I.__neg__() + Dq * ((I + Dqc * u) / Dq)) / Dqc == u     # c(c(u)) = u (c conj on coeffs)
        # N1 in u-form: w^c(z) = -(2z - i)/(1 - (1+i) z) at z = c(u) equals -i w(u) ... with c(u) = (i+Dbar u)/D
        z = (I + Dqc * u) / Dq
        wc = -(2 * z - I) / (1 - Gq(1, 1) * z)
        ok &= wc == -I * (-(2 * u + I) / (1 - Gq(1, -1) * u))
    # reductions mod (1+i) of F3/F4 numerators/denominators (coefficients):
    #   F3: u(u-1+i) -> u^2 (since -1+i == 0), 1-4u -> 1;  F4: num -> -u^4 (1-7i == 0, 2(1-i) == 0, 2i == 0)
    red3 = (C.vg((-1, 1)) >= 1) and C.odd((1, 0))
    red4 = all(C.vg(c) >= 1 for c in [(2, -2), (1, -7), (0, 2)]) and C.odd((-1, 0))
    print('F1 x0^2 = (1-4u)/D, x_D^2 = 1-4u | F2 w = -(2u+i)/(1-(1-i)u), y = -(u+1)/(1-(1-i)u) |'
          ' F3 [1+i]: u(u-1+i)/(1-4u) | F4 [2]: explicit, | F5 c(u) = (i + Dbar u)/D, c^2 = id, w^c(c u) = -i w(u):',
          ok)
    print('   reductions mod (1+i): [1+i] -> u^2 (Frobenius): %s ; [2] -> u^4 (Frobenius^2): %s' % (red3, red4))
    return ok and red3 and red4


def F6():
    """good-model X-level formulas, derived from E_D (x_D = 2iX + 1) with exact divisions."""
    nv = 6
    NP, DP, NQ, DQ, NM, DM = (C.MP.var(j, nv) for j in range(nv))
    one = C.MP.const(1, nv)
    two_i = C.MP.const((0, 2), nv)
    Dc = C.MP.const(C.D, nv)
    ok = True
    # x = N_x / D_x with N_x = 2i N + D, D_x = D
    xNP, xNQ, xNM = two_i * NP + DP, two_i * NQ + DQ, two_i * NM + DM
    # differential addition on E_D: x+ = (xP xQ + D)^2 x-denominators ... homogeneous:
    #   N_x+ = (N_xP N_xQ + D D_P D_Q)^2 D_xM,  D_x+ = (D_P N_xQ - N_xP D_Q)^2 N_xM
    E = xNP * xNQ + Dc * DP * DQ
    Nxp = E * E * DM
    Dxp = (DP * xNQ - xNP * DQ) ** 2 * xNM
    # X+ = (x+ - 1)/(2i):  N_X+ = (N_x+ - D_x+)/(2i),  D_X+ = D_x+   then remove the common factor 4
    num = Nxp - Dxp
    v_num, v_den = num.content_v(), Dxp.content_v()
    # Dxp = (2i)^2 (D_P N_Q - N_P D_Q)^2 (2i N_M + D_M)  -> content (1+i)^4; num has content (1+i)^6
    NX = num.div_const((0, 2)).div_const((-4, 0))     # /(2i) then /(-4)
    DX = Dxp.div_const((-4, 0))
    Delta = DP * NQ - NP * DQ
    ok &= (DX - Delta * Delta * (DM + two_i * NM)).iszero()
    # reductions mod (1+i): D_X+ == Delta^2 D_M ; check NX mod (1+i) is the Ybar DA numerator
    nx_red = NX.red1i()
    da_ok = v_num >= 6 and v_den == 4
    print('F6 DA: content v(N_x+ - D_x+) = %d, v(D_x+) = %d; N_X+ = (N_x+ - D_x+)/(-8i) exact, D_X+ = Delta^2 (D_M + 2i N_M):'
          ' %s;  N_X+ mod (1+i) has %d monomials' % (v_num, v_den, da_ok and ok, len(nx_red)))
    ok &= da_ok
    # doubling on E_D: x' = (x^2 + D)^2 / (4 x (x^2 - D)), homogeneous in (N_x, D_x)
    nv1 = 2
    N, Dd = C.MP.var(0, nv1), C.MP.var(1, nv1)
    two_i1 = C.MP.const((0, 2), nv1)
    Dc1 = C.MP.const(C.D, nv1)
    xN = two_i1 * N + Dd
    Nx2 = (xN * xN + Dc1 * Dd * Dd) ** 2
    Dx2 = C.MP.const(4, nv1) * xN * Dd * (xN * xN - Dc1 * Dd * Dd)
    num2 = Nx2 - Dx2
    vn2, vd2 = num2.content_v(), Dx2.content_v()
    # divide N_X' = num2 / (2i) and D_X' = Dx2 by the common 2-content
    k = min(vn2 - 2, vd2)        # (1+i)-adic: (2i) has v = 2
    NX2, DX2 = num2.div_const((0, 2)), Dx2
    while NX2.content_v() >= 1 and DX2.content_v() >= 1:
        NX2, DX2 = NX2.div_const((1, 1)), DX2.div_const((1, 1))
    redN = NX2.red1i()
    redD = DX2.red1i()
    # expect mod (1+i): N == N^4 + D^4, D == D^4  (X' = X^4 + 1)
    dbl_ok = redN == {(4, 0), (0, 4)} and redD == {(0, 4)}
    print('F6 [2]: after removing the common (1+i)-content, N_X\' mod (1+i) = %s, D_X\' mod (1+i) = %s  ->  X\' == X^4 + 1: %s'
          % (sorted(redN), sorted(redD), dbl_ok))
    # [1+i]: x' = (x^2 - D)/(2i x)
    Nx3 = xN * xN - Dc1 * Dd * Dd
    Dx3 = two_i1 * xN * Dd
    num3 = (Nx3 - Dx3).div_const((0, 2))     # (x' - 1)/(2i) numerator before cancelling
    NX3, DX3 = num3, Dx3
    while NX3.content_v() >= 1 and DX3.content_v() >= 1:
        NX3, DX3 = NX3.div_const((1, 1)), DX3.div_const((1, 1))
    target_N = N * N - C.MP.const((1, 1), nv1) * N * Dd + C.MP.const((0, 1), nv1) * Dd * Dd
    target_D = Dd * (Dd + two_i1 * N)
    # equal up to a unit scalar
    i1_ok = False
    for u in [(1, 0), (-1, 0), (0, 1), (0, -1)]:
        if (NX3 - target_N * u).iszero() and (DX3 - target_D * u).iszero():
            i1_ok = True
    print('F6 [1+i]: (N^2 - (1+i)ND + iD^2, D(D + 2iN)) up to a unit: %s;  mod (1+i): X -> X^2 + 1' % i1_ok)
    return ok and dbl_ok and i1_ok


def F7():
    """parity of route C's emMul (EllMulAlg) in x, a, b <= 4, over Z[i][x] (exact, small)."""
    from fractions import Fraction  # noqa: F401
    nv = 1

    def pm(a, b):
        return a * b

    i = C.MP.const((0, 1), nv)
    x = C.MP.var(0, nv)
    one = C.MP.const(1, nv)

    def emDbl(P):
        Nn, Dd = P
        return ((Nn * Nn + Dd * Dd) ** 2, C.MP.const(4, nv) * Nn * Dd * (Nn * Nn - Dd * Dd))

    def emI(P):
        return (-P[0], P[1])

    def em1i(P):
        return (P[0] * P[0] - P[1] * P[1], C.MP.const((0, 2), nv) * P[0] * P[1])

    def emDA(P, Q, M):
        return ((P[0] * Q[0] + P[1] * Q[1]) ** 2 * M[1], (P[1] * Q[0] - P[0] * Q[1]) ** 2 * M[0])

    P = (x, one)

    def emN(n):
        seq = [(one, C.MP.const(0, nv)), P, emDbl(P)]
        for k in range(3, n + 1):
            seq.append(emDA(seq[k - 1], P, seq[k - 2]))
        return seq[n]

    def emH(k):
        seq = [P, em1i(P)]
        for j in range(2, k + 1):
            seq.append(emDA(seq[j - 1], emI(P), seq[j - 2]))
        return seq[k]

    def emC(b, a):
        seq = [emI(emN(b)), emH(b)]
        for j in range(2, a + 1):
            seq.append(emDA(seq[j - 1], P, seq[j - 2]))
        return seq[a]

    def emMul(a, b):
        return emN(a) if b == 0 else emC(b, a)

    def parity(f):
        ps = {k[0] % 2 for k in f.t}
        return ps.pop() if len(ps) == 1 else (None if ps else 'zero')

    ok = True
    for a in range(0, 5):
        for b in range(0, 5):
            if a == 0 and b == 0:
                continue
            Phi, Psi = emMul(a, b)
            pa, pb = parity(Phi), parity(Psi)
            ok &= (pa in (0, 1) and pb in (0, 1) and pa != pb)
    print('F7 route C emMul: Phi, Psi of opposite definite parity for all a, b <= 4 (so N_h, D_h even): %s' % ok)
    return ok


def main():
    random.seed(1)
    ok = F1_F5()
    ok &= F6()
    ok &= F7()
    print('ALL OK' if ok else 'SOME CHECK FAILED')


if __name__ == '__main__':
    main()
