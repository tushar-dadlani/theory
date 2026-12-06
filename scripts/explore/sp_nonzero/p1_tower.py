"""Probe P1, part 1: the (1+i)-distribution relation across the 2-power torsion, exactly
(docs/sp_nonzero_probe_p1.md, sections 2-3).

E on E[(1+i)^k] is computed from the 2-torsion values E(t) = 0 and the relation itself, level by level:
    E(tau) = ((1+i) E((1+i) tau) - slope(tau, t0)) / 2,      t0 = (0, 0) = the (1+i)-torsion point,
(consistent because translation by t0 negates y/x; at level 3 it returns E(u2) = (1+i)/2, the value route C
uses).  Mixed values use the addition law  E(tau + w) = E(tau) + E(w) + slope(tau, w)  with w in E[p]
(scripts/explore/l4/probe_modl.py).  Everything is exact mod split primes l = N(lambda),
lambda = 1 mod 8p(1+i)^?  (E[(1+i)^6 p] in E(F_l)), CRT over Q(i) for characteristic polynomials.

Checks / outputs, per prime p:
  D   the relation  E(z) + E(z + t0) = (1+i) E((1+i) z)  at random mixed points z = tau + w, levels 3..KMAX
      (an independent check: the p-part enters only through the addition law);
  V3  level 3: s_H(u2) + s_H(u2 + t0) = s_H(u2) + s_H(-u2) = 0 identically (the relation is vacuous on
      H-sums: it only sees the w -> -w odd part);
  T   level k >= 4: s_H(tau) + s_H(tau + t0) = (1+i) s_{(1+i)H}((1+i) tau)  (a trace in the totally
      ramified 2-tower), and the Newton polygon (min / multiset of ord_2 over all K-conjugates) of
      s_H(tau_k), k = 4, 5: the higher-level partial traces are global quantities of the same kind.

usage: python3 -I p1_tower.py P1 [P2 ...]      (KMAX = 5; p <= 241 in a few minutes)
"""
import math
import os
import random
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "l4"))
from probe_modl import (ec_add, ec_mul, ec_i, ec_gauss, slope, isprime, primary, random_point, Labels,  # noqa: E402
                        polyprod, crt_pair, GaussCRT, check_against, newton_slopes)

KMAX = 5


def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gpow(a, n):
    r = (1, 0)
    for _ in range(n):
        r = gmul(r, a)
    return r


def gdivexact(a, b):
    n = b[0] ** 2 + b[1] ** 2
    c = gmul(a, (b[0], -b[1]))
    assert c[0] % n == 0 and c[1] % n == 0
    return (c[0] // n, c[1] // n)


def units_mod(k):
    """representatives of (O/(1+i)^k)^x / mu4 (k >= 3), normalised to 1 mod (1+i)^3."""
    m = 2 ** ((k + 1) // 2)
    reps, seen = [], set()
    pk = gpow((1, 1), k)
    n = pk[0] ** 2 + pk[1] ** 2

    def red(a):  # canonical rep of a mod (1+i)^k: reduce via exact arithmetic on the lattice
        best = None
        for x in range(m):
            for y in range(m):
                d = (a[0] - x, a[1] - y)
                c = gmul(d, (pk[0], -pk[1]))
                if c[0] % n == 0 and c[1] % n == 0:
                    return (x, y)
        return best
    for x in range(m):
        for y in range(m):
            if (x + y) % 2 == 0:
                continue
            key = min(red(gmul((x, y), z)) for z in ((1, 0), (0, 1), (-1, 0), (0, -1)))
            if key not in seen:
                seen.add(key)
                # Galois-normalised representative: = 1 mod (1+i)^3, so sigma_eps E(z) = E(eps z)
                rep = next(gmul((x, y), z) for z in ((1, 0), (0, 1), (-1, 0), (0, -1))
                           if Tower._is_one_mod(gmul((x, y), z), 3))
                reps.append(rep)
    return reps


def split_primes8(p, count, seed):
    rnd = random.Random(seed * 7919 + p)
    out, seen = [], set()
    lim = int(math.isqrt(2 ** 62) // (64 * p * 1.5))
    while len(out) < count:
        s, t = rnd.randrange(1, lim), rnd.randrange(1, lim)
        A, B = 1 + 64 * p * s, 64 * p * t       # lambda = 1 mod 64p, so E[(1+i)^12 p] in E(F_l)
        l = A * A + B * B
        if l not in seen and isprime(l):
            seen.add(l)
            out.append((l, A, B, s, t))
    return out


class Tower:
    def __init__(self, p, rec, sgn):
        l, A, B, s, t = rec
        self.l, self.p = l, p
        r = (-A * pow(B, -1, l)) % l
        if sgn < 0:
            r = (-r) % l
        self.r = r
        rnd = random.Random(l + sgn)
        lam1 = (64 * p * s, 64 * p * t * sgn)                 # lambda - 1 w.r.t. this embedding
        a, b = primary(p)
        # p-torsion generator and its E-table (as in probe_modl.Torsion)
        cp = gdivexact(lam1, (p, 0))
        while True:
            P0 = ec_gauss(cp[0], cp[1], random_point(l, rnd), r, l)
            if P0 is not None and ec_gauss(a, b, P0, r, l) is not None and ec_gauss(a, -b, P0, r, l) is not None:
                break
        mult, C = [None, P0], [0, 0]
        for k in range(1, p - 1):
            C.append((C[k] + slope(mult[k], P0, l)) % l)
            mult.append(ec_add(mult[k], P0, l))
        E0 = (-C[p - 1]) * pow(p, -1, l) % l
        self.mult, self.Ek = mult, [None] + [(k * E0 + C[k]) % l for k in range(1, p)]
        # 2-power torsion: tau_k with (1+i) tau_k = tau_{k-1}, tau_3 = u2
        self.t0 = (0, 0)
        self.u2 = (r, (1 - r) % l)
        self.E2 = {self.t0: 0, (1, 0): 0, (l - 1, 0): 0}
        self.tau = {3: self.u2}
        cof = gdivexact(lam1, gpow((1, 1), KMAX))
        while True:
            R = ec_gauss(cof[0], cof[1], random_point(l, rnd), r, l)
            Q = self.gmulpt(gpow((1, 1), KMAX - 1), R)
            if Q is not None:
                break
        # normalise: find a unit eps with (1+i)^(KMAX-3) R = eps u2, then tau_KMAX = eps^-1 R
        base = self.gmulpt(gpow((1, 1), KMAX - 3), R)
        eps = None
        for e in units_mod(KMAX):
            for z in ((1, 0), (0, 1), (-1, 0), (0, -1)):
                if self.gmulpt(gmul(e, z), self.u2) == base:
                    eps = gmul(e, z)
        assert eps is not None
        inv = next(u for u in [(x, y) for x in range(-8, 9) for y in range(-8, 9)]
                   if self._is_one_mod(gmul(u, eps), KMAX))
        self.tau[KMAX] = self.gmulpt(inv, R)
        for k in range(KMAX - 1, 3, -1):
            self.tau[k] = self.gmulpt((1, 1), self.tau[k + 1])
        assert self.gmulpt((1, 1), self.tau[4]) == self.u2

    @staticmethod
    def _is_one_mod(a, k):
        pk = gpow((1, 1), k)
        n = pk[0] ** 2 + pk[1] ** 2
        c = gmul((a[0] - 1, a[1]), (pk[0], -pk[1]))
        return c[0] % n == 0 and c[1] % n == 0

    def gmulpt(self, a, P):
        return ec_gauss(a[0], a[1], P, self.r, self.l)

    def E2val(self, P):
        """E at a 2-power torsion point P != 0, by the distribution recursion."""
        if P in self.E2:
            return self.E2[P]
        l = self.l
        Q = self.gmulpt((1, 1), P)
        v = ((1 + self.r) * self.E2val(Q) - slope(P, self.t0, l)) * pow(2, -1, l) % l
        self.E2[P] = v
        return v

    def Ew(self, a, b):
        l, r, p = self.l, self.r, self.p
        a %= p
        b %= p
        if b == 0:
            return self.mult[a], self.Ek[a]
        Pb, Eb = ec_i(self.mult[b], r, l), (-r * self.Ek[b]) % l
        if a == 0:
            return Pb, Eb
        Pa = self.mult[a]
        return ec_add(Pa, Pb, l), (self.Ek[a] + Eb + slope(Pa, Pb, l)) % l

    def Emix(self, tau, ab):
        """E(tau + [a+bi]P0)."""
        W, Ew = self.Ew(*ab)
        if tau is None:
            return W, Ew
        if W is None:
            return tau, self.E2val(tau)
        return ec_add(tau, W, self.l), (self.E2val(tau) + Ew + slope(tau, W, self.l)) % self.l


def check_D(T, lab, rnd, n=30):
    l, r = T.l, T.r
    bad = 0
    for _ in range(n):
        k = rnd.randrange(3, KMAX + 1)
        eps = rnd.choice(units_mod(k))
        tau = T.gmulpt(eps, T.tau[k])
        ab = (rnd.randrange(1, T.p), rnd.randrange(T.p))
        z, Ez = T.Emix(tau, ab)
        Ezt = (Ez + slope(z, T.t0, l)) % l            # E(z + t0), E(t0) = 0
        a, b = ab
        ab2 = (a - b, a + b)                          # (1+i)(a+bi)
        _, E2z = T.Emix(T.gmulpt((1, 1), tau), ab2)
        if (Ez + Ezt - (1 + r) * E2z) % l:
            bad += 1
    return bad


def H_labels(p, lab, g):
    sq = [t for t in range(1, p) if pow(t, (p - 1) // 2, p) == 1]
    return [lab.gauss((g[0] * s1) % p, (g[1] * s2) % p) for s1 in sq for s2 in sq]


def main():
    for p in [int(a) for a in sys.argv[1:]] or [17, 41, 73]:
        lab = Labels(p)
        n = next(t for t in range(2, p) if pow(t, (p - 1) // 2, p) == p - 1)
        cosets = [(1, 1), (n, 1), (1, n), (n, n)]
        Hl = {g: H_labels(p, lab, g) for g in cosets}
        rnd = random.Random(p)
        crts = {k: GaussCRT() for k in (4, 5)}
        done = {}
        seed, badD, badV, badT = 1, 0, 0, 0
        while len(done) < 2 and seed < 200:
            for rec in split_primes8(p, 2, seed):
                vals = {}
                for sgn in (1, -1):
                    T = Tower(p, rec, sgn)
                    l, r = T.l, T.r
                    if sgn == 1:
                        rplus = r
                    badD += check_D(T, lab, rnd, 10)
                    sH = lambda tau, g: sum(T.Emix(tau, ab)[1] for ab in Hl[g]) % l
                    # V3: s_H(u2) + s_H(-u2)
                    mu2 = (T.u2[0], (-T.u2[1]) % l)
                    if (sH(T.u2, (1, 1)) + sH(mu2, (1, 1))) % l:
                        badV += 1
                    # T at level 4: (1+i)H coset = coset of the label of 1+i
                    x1, y1 = lab.coords(1, 1)
                    leg = lambda t: pow(t, (p - 1) // 2, p) == 1
                    g1 = (1 if leg(x1) else n, 1 if leg(y1) else n)
                    tau4 = T.tau[4]
                    tau4b = ec_add(tau4, T.t0, l)
                    if (sH(tau4, (1, 1)) + sH(tau4b, (1, 1)) - (1 + r) * sH(T.u2, g1)) % l:
                        badT += 1
                    for k in (4, 5):
                        roots = [sH(T.gmulpt(e, T.tau[k]), g) for e in units_mod(k) for g in cosets]
                        vals.setdefault(k, []).append(polyprod(roots, l))
                for k in (4, 5):
                    if k in done:
                        continue
                    pairs = [crt_pair(c1, c2, rec[0], rplus) for c1, c2 in zip(*vals[k])]
                    c = crts[k]
                    if c.M > 1:
                        rr = c.recon()
                        if rr is not None and check_against(rr, rec[0], pairs):
                            done[k] = rr
                            continue
                    c.add(rec[0], pairs)
            seed += 1
        a, b = primary(p)
        delta = 1 if (p % 16 == 1) != (b % 8 == 0) else 0
        out = ['p=%d delta=%d  D-fail %d  V3-fail %d  T4-fail %d' % (p, delta, badD, badV, badT)]
        for k in (4, 5):
            if k in done:
                sl = newton_slopes(done[k])
                out.append('s_H(tau_%d): deg %d slopes %s' % (k, len(done[k]) - 1, sorted((str(s), m) for s, m in sl)))
        print(' | '.join(out), flush=True)


if __name__ == '__main__':
    main()
