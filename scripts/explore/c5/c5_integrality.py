r"""C5 (docs/c5_scoping.md): 2-adic size of the pieces of  p S_p = (1+i)^7 z,  z = tau * W,

    W = W_H - N(pi-1)/16 * (1+i) - ((pibar-1)/4) W_pi - ((pi-1)/4) W_pibar,

computed by the exact method of docs/l4_scoping.md 7.1: the K-conjugates (K = Q(i)) of each piece are
obtained by letting alpha in (O/p)^x act on the labels (and zeta -> zeta^{N alpha}, so tau -> (N alpha/p) tau);
the characteristic polynomial over Q(i) is recovered by CRT + rational reconstruction over split primes
(probe_modl.charpolys) and its Newton polygon at (1+i) gives the 2-adic valuations of all conjugates.

Pieces (ord2(1+i) = 1/2):
  W_H      : sum of w_O over the mu4-orbits O in H = {leg x = leg y = 1}      (4 conjugates: cosets of H)
  W_pi     : sum over the mu4-orbits in E[pi]\0 of leg(x) w_O                 (conjugates +-W_pi)
  W_pibar  : likewise for E[pibar]
  z        : tau * W   (should be the single rational value p S_p / (1+i)^7, all conjugates equal)
  w_O(pi)  : a single orbit unit in E[pi]  (degree (p-1)/4)
  w_O      : a single orbit unit in (O/p)^x (degree (p-1)^2/4; only with --singles, small p)

usage: python3 c5_integrality.py P1 [P2 ...] [--singles]
example: python3 c5_integrality.py 17 41 73 89 97 113
"""
import sys, os
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'l4'))
sys.path.insert(0, os.path.join(HERE, '..', 'hecke'))
from probe_modl import charpolys, newton_slopes, primary, ec_i, v2int
from cusp_modl import kap, weil


def leg(a, p):
    a %= p
    if a == 0: return 0
    return 1 if pow(a, (p - 1)//2, p) == 1 else -1


def nonres(p):
    return next(n for n in range(2, p) if leg(n, p) == -1)


def wtab(T, lab):
    if not hasattr(T, '_w'):
        p, l, r = T.p, T.l, T.r; d = {}
        for x in range(p):
            for y in range(p):
                if x == 0 and y == 0: continue
                a, b = lab.gauss(x, y); W, _ = T.Ew(a, b); X = W[0]
                d[(x, y)] = (1 + r) * (X*X - 1) * pow((X*X + 1) % l, -1, l) % l
        T._w = d
        T._zeta = pow(weil(T.P0, ec_i(T.P0, r, l), p, l), 8, l)
        T._tau = sum(leg(a, p) * pow(T._zeta, a, l) for a in range(1, p)) % l
    return T._w


def pieces(T, lab, ax, ay):
    """(W_H, W_pi, W_pibar)^alpha for alpha = (ax, ay) in F_p^x x F_p^x."""
    p, l = T.p, T.l; w = wtab(T, lab); q4 = pow(4, -1, l)
    WH = sum(w[(ax*x % p, ay*y % p)] for x in range(1, p) for y in range(1, p)
             if leg(x, p) == 1 and leg(y, p) == 1) * q4 % l
    Wpi = sum(leg(x, p) * w[(ax*x % p, 0)] for x in range(1, p)) * q4 % l
    Wpb = sum(leg(y, p) * w[(0, ay*y % p)] for y in range(1, p)) * q4 % l
    return WH, Wpi, Wpb


class Piece:
    def __init__(self, p, which): self.p = p; self.which = which
    def __call__(self, T, lab):
        p, l, r = self.p, T.l, T.r; n = nonres(p)
        reps = [(1, 1), (n, 1), (1, n), (n, n)]
        out = []
        a0, b0 = primary(p); A1, B1 = a0 - 1, b0
        for ax, ay in reps:
            WH, Wpi, Wpb = pieces(T, lab, ax, ay)
            if self.which == 'WH': out.append(WH)
            elif self.which == 'Wpi': out.append(Wpi)
            elif self.which == 'Wpb': out.append(Wpb)
            elif self.which == 'z':
                nrm = (A1*A1 + B1*B1) // 16
                G = lambda u, v: (u + v*r) % l
                Wv = (WH - nrm*(1 + r) - G(A1//4, -B1//4)*Wpi - G(A1//4, B1//4)*Wpb) % l
                out.append(leg(ax*ay, p) * T._tau * Wv % l)
        return out


class SinglePi:
    """Galois orbit of one w_O, O in E[pi]\\0 (one value per mu4-orbit: x mod <r>)."""
    def __init__(self, p): self.p = p
    def __call__(self, T, lab):
        p = self.p; w = wtab(T, lab); seen = set(); out = []
        for x in range(1, p):
            if x in seen: continue
            o = {x * pow(lab.rp, k, p) % p for k in range(4)}; seen |= o; out.append(w[(x, 0)])
        return out


class SingleAll:
    """Galois orbit of one w_O, O in (O/p)^x: one value per mu4-orbit."""
    def __init__(self, p): self.p = p
    def __call__(self, T, lab):
        p = self.p; w = wtab(T, lab); seen = set(); out = []; rp = lab.rp
        for x in range(1, p):
            for y in range(1, p):
                if (x, y) in seen: continue
                v = (x, y)
                for _ in range(4): seen.add(v); v = (rp*v[0] % p, (-rp*v[1]) % p)
                out.append(w[(x, y)])
        return out


def fmt_slopes(c):
    return ', '.join('%s^%d' % (s, m) for s, m in newton_slopes(c))


if __name__ == '__main__':
    args = sys.argv[1:]
    if not args: print(__doc__.split('usage:')[1].strip()); sys.exit(1)
    singles = '--singles' in args; args = [a for a in args if a != '--singles']
    for p in map(int, args):
        assert p % 8 == 1
        fam = {'W_H': Piece(p, 'WH'), 'W_pi': Piece(p, 'Wpi'), 'W_pibar': Piece(p, 'Wpb'),
               'z': Piece(p, 'z'), 'w_O(pi)': SinglePi(p)}
        if singles: fam['w_O'] = SingleAll(p)
        res = charpolys(p, fam)
        S = sum(leg(a, p) * kap(4*a, p)[0] for a in range(1, p))
        print('p=%d  S_p=%d  v2(S_p)=%s  expected ord2 z = v2(S_p) - 7/2' % (p, S, v2int(S) if S else 'inf'))
        for k in fam:
            c = res.get(k)
            if c is None: print('   %-8s not reconstructed' % k); continue
            extra = ''
            if k == 'z':
                # all roots equal?  report the root if the polynomial is (X - z0)^4
                z0 = (-c[3][0] / 4, -c[3][1] / 4)
                extra = '  root (if 4-fold) = %s + %s i' % (z0[0], z0[1])
            print('   %-8s deg %3d  root valuations: %s%s' % (k, len(c) - 1, fmt_slopes(c), extra), flush=True)
