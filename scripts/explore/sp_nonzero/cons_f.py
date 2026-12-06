"""The explicit F (docs/paircong_consolidation.md, Q4): sizes and shapes, x0 versus the good coordinate u.

  E1  F_u^full = psi_p^good(X)/p descended to u (X^2 - iX): exact over Z[i][1/p] (the good-model EDS has
      Z[i] coefficients and lc p); report max coefficient size and denominators.
  E2  F_u^off (deg (p-1)^2/4): exact, by 2-adic Hensel lifting of the mod-(1+i) split (cons_b2 S0) to 2^K,
      then rational reconstruction p^m * coefficient in Z[i] (symmetric lift), checked by exact
      multiplication F_ax * F_off = F_u^full over Q(i).
  E3  RootPoly's F (x0-level, deg (p-1)^2/2, Z[i] coefficients, as HeckeC3LocalPC needs): obtained from
      F_u^off by t = x0^2, u = (1 - D t)/4:  G_off(t) = (-4/D)^n F_u^off((1 - D t)/4), cleared of
      denominators; report lc and size.  (So the explicit F can be produced in u and transported to x0 by an
      affine substitution in t = x0^2; the leading coefficient picks up D^n p^m, odd.)
  E4  (p = 17) the emMul route to F: xroot_tors gives H_1 = Phi_{P+1}Psi_P - Phi_P Psi_{P+1} (all p-torsion
      x0-values are roots); degree is exponential (EllMulAlg.dN).  Over F_q (q prime, q = 1 mod 4, i in F_q):
      deg gcd(H_1, H_2) for H_2 = Phi_{P+2}Psi_{P-1} - Phi_{P-1}Psi_{P+2}, compared with (p^2 - 1)/2 and with
      the EDS psi_p (does a gcd of two ladder identities cut out exactly E[p]?).

usage: python3 -I cons_f.py 17 [41]
"""
import os
import sys
import time
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cons_common as C  # noqa: E402
import cons_b2 as B  # noqa: E402
import pa2_goodmodel as GM  # noqa: E402


def exact_Fu_full(p, K=None):
    n = (p * p - 1) // 4
    K = K or (60 * n + 2000)
    R = C.Ring2K(K)
    psi = C.good_divpoly(p, R)

    def sym(v):
        return v - R.M if v > R.M // 2 else v
    psiZ = [(sym(a), sym(b)) for (a, b) in psi]
    mx = max(max(abs(a), abs(b)) for a, b in psiZ).bit_length()
    assert mx < K - 64, 'increase K'
    # descend over Z[i] (exact: X^2 - iX monic): psi(X) = Psi_u(X^2 - iX), Psi_u in Z[i][u], lc p
    digits = C.descend_u(psiZ, C.Ring2K(K))
    digits = [(sym(a), sym(b)) for (a, b) in digits]
    return psiZ, digits, mx


def run(p):
    t0 = time.time()
    n_full = (p * p - 1) // 4
    nG = (p - 1) ** 2 // 4
    psiZ, PsiU, mx = exact_Fu_full(p)
    bits_u = max(max(abs(a), abs(b)) for a, b in PsiU).bit_length()
    print('p=%d  E1 psi_p^good in X: deg %d, lc %s, max coeff %d bits | in u (= p * F_u^full): deg %d, lc %s, max %d bits'
          ' [%.1fs]' % (p, len(psiZ) - 1, psiZ[-1], mx, len(PsiU) - 1, PsiU[-1], bits_u, time.time() - t0), flush=True)
    # E2: off-axis factor exactly
    t1 = time.time()
    K = 4 * bits_u + 64 * (p.bit_length()) + 512
    R = C.Ring2K(K)
    Fu = R.scal((pow(p, -1, R.M), 0), R.norm(PsiU))
    fu2 = C.gp_to_f2(Fu)
    fX2 = C.gp_to_f2(R.scal((pow(p, -1, R.M), 0), R.norm(psiZ)))
    a0, b0 = C.primary(p)
    r = (-a0 * pow(b0, -1, p)) % p
    Zf = B.F2X(fX2)
    emI, em1i, emDbl, emDA = B.f2_good_ops(Zf)
    P = (Zf.F.S(0b10), 1)
    seq = [(1, 0), P, emDbl(P)]
    for k in range(3, r + 1):
        seq.append(emDA(seq[k - 1], P, seq[k - 2]))
    Nr, Dr = seq[r]
    axX = C.f2_gcd(fX2, Zf.F.P(Nr ^ Zf.F.mul(Zf.F.S(0b11), Dr)))
    axu = GM.in_basis_x2x(axX)
    offu, rem = C.f2_divmod(fu2, axu)
    assert rem == 0
    g = C.f2_to_gp(axu, axu.bit_length())
    h = C.f2_to_gp(offu, offu.bit_length())
    gg, s_, t_ = C.f2_xgcd(axu, offu)
    s = C.f2_to_gp(s_, max(1, s_.bit_length()))
    t = C.f2_to_gp(t_, max(1, t_.bit_length()))
    for _ in range(2 * K.bit_length() + 4):
        Gm, Hm = C.MonicMod(R, g), C.MonicMod(R, h)
        e = R.trim(R.sub(Fu, R.mul(g, h)))
        if not e:
            break
        g = R.trim(R.add(g, Gm.red(R.mul(t, e)))[:len(g)])
        h = R.trim(R.add(h, Hm.red(R.mul(s, e)))[:len(h)])
        Gm, Hm = C.MonicMod(R, g), C.MonicMod(R, h)
        d = R.sub(R.add(R.mul(s, g), R.mul(t, h)), [(1, 0)])
        s = R.sub(s, Hm.red(R.mul(s, d)))
        t = R.sub(t, Gm.red(R.mul(t, d)))
    assert not R.trim(R.sub(Fu, R.mul(g, h)))

    def recon(poly):
        """smallest m with p^m * poly symmetric-lifting to an exact Z[i] polynomial whose product checks."""
        for m in range(0, 2 * nG + 2):
            pm = pow(p, m, R.M)
            cand = []
            ok = True
            for (a, b) in poly:
                aa, bb = (a * pm) % R.M, (b * pm) % R.M
                aa = aa - R.M if aa > R.M // 2 else aa
                bb = bb - R.M if bb > R.M // 2 else bb
                if max(abs(aa), abs(bb)).bit_length() > K - 80:
                    ok = False
                    break
                cand.append((aa, bb))
            if ok:
                yield m, cand
    found = None
    for mh, Hz in recon(h):
        for mg, Gz in recon(g):
            # exact check:  Gz * Hz = p^(mg+mh) * F_u^full * p ... F_u^full = PsiU / p
            prod = C.Ring2K(4 * K).mul([(a % (1 << (4 * K)), b % (1 << (4 * K))) for a, b in Gz],
                                       [(a % (1 << (4 * K)), b % (1 << (4 * K))) for a, b in Hz])
            M4 = 1 << (4 * K)
            prod = [((a - M4) if a > M4 // 2 else a, (b - M4) if b > M4 // 2 else b) for a, b in prod]
            # PsiU = p F_u^full  =>  p * Gz Hz = p^(mg+mh) PsiU
            target = [(a * p ** (mg + mh), b * p ** (mg + mh)) for a, b in PsiU]
            if [(p * a, p * b) for a, b in prod] == target:
                found = (mg, Gz, mh, Hz)
                break
            if mg > 3:
                break
        if found or mh > 2 * nG:
            break
    if not found:
        print('      E2 exact reconstruction FAILED (increase K)')
        return False
    mg, Gz, mh, Hz = found
    bits_off = max(max(abs(a), abs(b)) for a, b in Hz).bit_length()
    print('      E2 F_u^off exact: p^%d * F_off in Z[i][u], deg %d, monic up to p^%d, max coeff %d bits; F_ax: p^%d * F_ax'
          ' in Z[i][u], deg %d  [%.1fs]' % (mh, len(Hz) - 1, mh, bits_off, mg, len(Gz) - 1, time.time() - t1), flush=True)
    # E3: x0-level polynomial  G_off(t) = (-4/D)^n F_off((1 - D t)/4)   (n = nG), cleared
    t2 = time.time()
    # F_off(u) = p^-mh * Hz(u).  Substitute u = (1 - D t)/4:  sum_k h_k ((1 - D t)/4)^k
    # times 4^n:  sum_k h_k (1 - D t)^k 4^(n-k)   (Z[i][t]),  then times (-1/D)^n ... keep (-1)^n D^-n as lc factor
    nn = len(Hz) - 1
    acc = [(0, 0)] * (nn + 1)
    pw = [(1, 0)]          # (1 - D t)^k
    for k, hk in enumerate(Hz):
        c4 = 4 ** (nn - k)
        for j, c in enumerate(pw):
            v = C.gm(C.gm(hk, c), (c4, 0))
            acc[j] = C.ga(acc[j], v)
        pw = [C.ga(pw[j] if j < len(pw) else (0, 0), C.gm((-1, -2), pw[j - 1]) if j >= 1 else (0, 0))
              for j in range(len(pw) + 1)]
    # acc(t) = 4^n p^mh F_off((1 - Dt)/4) = p^mh (-D)^n prod (t - t_O): content and lc
    from math import gcd
    cont = 0
    for a, b in acc:
        cont = gcd(cont, gcd(abs(a), abs(b)))
    v2c = C.v2(cont)
    lc = acc[-1]
    bits_t = max(max(abs(a), abs(b)) for a, b in acc).bit_length()
    print('      E3 RootPoly F (x0-level, in t = x0^2): 4^n p^%d F_off((1-Dt)/4) in Z[i][t], deg %d in t (= %d in x0), lc %s'
          ' (= p^%d (-D)^n: %s), integer content 2^%d * odd, max coeff %d bits (u-level: %d bits)  [%.1fs]'
          % (mh, len(acc) - 1, 2 * (len(acc) - 1), 'odd' if C.odd(lc) else 'EVEN', mh,
             lc == C.gm((p ** mh, 0), pow_g((-1, -2), nn)), v2c, bits_t, bits_off, time.time() - t2), flush=True)
    return True


def pow_g(z, k):
    r = (1, 0)
    for _ in range(k):
        r = C.gm(r, z)
    return r


# ------------------------------------------------------------------ E4: emMul ladder identities mod q
def e4(p):
    t0 = time.time()
    q = (1 << 61) - 1          # Mersenne prime, = 3 mod 4: no i; use q = 2^61 - 1 ... need q = 1 mod 4
    q = 2305843009213693951    # 2^61 - 1 = 3 mod 4 (not usable)
    q = 4611686018427387847    # check below
    import random

    def isprime(m):
        if m < 2:
            return False
        for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            if m % a == 0:
                return m == a
        d, s = m - 1, 0
        while d % 2 == 0:
            d //= 2
            s += 1
        for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            x = pow(a, d, m)
            if x in (1, m - 1):
                continue
            for _ in range(s - 1):
                x = x * x % m
                if x == m - 1:
                    break
            else:
                return False
        return True
    q = (1 << 61) + 1
    while not (q % 4 == 1 and isprime(q)):
        q += 4
    # sqrt(-1) mod q
    while True:
        a = random.randrange(2, q - 1)
        ii = pow(a, (q - 1) // 4, q)
        if ii * ii % q == q - 1:
            break

    def pmul(a, b):
        if not a or not b:
            return []
        w = 2 * q.bit_length() + max(len(a), len(b)).bit_length() + 1
        A_ = 0
        for c in reversed(a):
            A_ = (A_ << w) | c
        B_ = 0
        for c in reversed(b):
            B_ = (B_ << w) | c
        Cc = A_ * B_
        mask = (1 << w) - 1
        out = []
        for _ in range(len(a) + len(b) - 1):
            out.append((Cc & mask) % q)
            Cc >>= w
        return out

    def padd(a, b):
        n = max(len(a), len(b))
        return [((a[k] if k < len(a) else 0) + (b[k] if k < len(b) else 0)) % q for k in range(n)]

    def pneg(a):
        return [(-c) % q for c in a]

    def ptrim(a):
        while a and a[-1] == 0:
            a.pop()
        return a

    def pmod(a, m):
        a = list(a)
        inv = pow(m[-1], -1, q)
        dm = len(m) - 1
        for k in range(len(a) - 1, dm - 1, -1):
            c = a[k] * inv % q
            if c:
                for j in range(dm + 1):
                    a[k - dm + j] = (a[k - dm + j] - c * m[j]) % q
        return ptrim(a[:dm])

    def pgcd(a, b):
        a, b = ptrim(list(a)), ptrim(list(b))
        while b:
            a, b = b, pmod(a, b)
        return a
    x = [0, 1]
    one = [1]

    def emDbl(P):
        N, Dd = P
        N2, D2 = pmul(N, N), pmul(Dd, Dd)
        return (pmul(padd(N2, D2), padd(N2, D2)), pmul([4], pmul(pmul(N, Dd), padd(N2, pneg(D2)))))

    def emDA(P, Q_, M):
        s1 = padd(pmul(P[0], Q_[0]), pmul(P[1], Q_[1]))
        s2 = padd(pmul(P[1], Q_[0]), pneg(pmul(P[0], Q_[1])))
        return (pmul(pmul(s1, s1), M[1]), pmul(pmul(s2, s2), M[0]))
    P = (x, one)
    PP = (p - 1) // 2
    seq = [(one, []), P, emDbl(P)]
    for k in range(3, PP + 3):
        seq.append(emDA(seq[k - 1], P, seq[k - 2]))
    H1 = ptrim(padd(pmul(seq[PP + 1][0], seq[PP][1]), pneg(pmul(seq[PP][0], seq[PP + 1][1]))))
    H2 = ptrim(padd(pmul(seq[PP + 2][0], seq[PP - 1][1]), pneg(pmul(seq[PP - 1][0], seq[PP + 2][1]))))
    g = pgcd(H1, H2)
    print('      E4 (p=%d, F_q, q = %d): deg H_1 = %d, deg H_2 = %d (exponential, EllMulAlg.dN), deg gcd(H_1, H_2) = %d,'
          ' (p^2-1)/2 = %d  [%.1fs]' % (p, q, len(H1) - 1, len(H2) - 1, len(g) - 1, (p * p - 1) // 2, time.time() - t0),
          flush=True)
    return len(g) - 1


def main():
    ps = [int(a) for a in sys.argv[1:]] or [17]
    ok = True
    for p in ps:
        ok &= run(p)
        if p == 17:
            e4(p)
    print('ALL OK' if ok else 'SOME CHECK FAILED')


if __name__ == '__main__':
    main()
