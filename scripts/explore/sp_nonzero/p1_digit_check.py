"""Probe P1, part 5: exact check of the pieces of the real-structure argument for the digit
(docs/sp_nonzero_probe_p1.md, section 6).

Route C (docs/c5_scoping.md):   p S_p = (1+i)^7 tau_p W,
    W = W_H - (N(pi-1)/16)(1+i) - V,    V = ((pibar-1)/4) W_pi + ((pi-1)/4) W_pibar,
    W_H = sum_{O in H} w_O,   W_pi = sum_{O in E[pi]-0} (x/p) w_O,   w_O = (mu4-orbit sum)/2.
The argument (proved (paper), section 6 of the doc) shows, at a place v0 of L over 2 whose inertia
involution is sigma_(1,+-1) c:
    (a) w_O = 1 mod (1+i) for every orbit (Lemma A);
    (b) ord_v0 W_H >= 3/2;          (c) ord_v0 V >= 3/2;
    hence ord_v0 W = 1/2 if delta = 1 (N(pi-1)/16 odd), >= 3/2 if delta = 0.
W_H and V lie in J = K(sqrt pi, sqrt pibar) (4 conjugates); W lies in K(sqrt p).  The script prints the
Newton-polygon multiset of ord_2 over all K-conjugates of each element (exact, CRT over Q(i)), the
predicted lower bound on how many conjugates satisfy (b), (c), and checks (a) via the charpoly of
(w_O - 1)/(1+i) over all orbits (2-integral <=> (a); only for small p, degree (p-1)^2/4).

usage: python3 -I p1_digit_check.py P1 [P2 ...]      (p <= 257 in a few minutes)
       P1_ORBITS=1 additionally checks (a) (p <= 41 recommended)
"""
import os
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "l4"))
from probe_modl import Labels, charpolys, newton_slopes, primary, _cached  # noqa: E402


def leg(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)


def nonsquare(p):
    return next(n for n in range(2, p) if leg(n, p) == -1)


class Pieces:
    """K-conjugates (one per coset of Hbar, i.e. g in {(1,1),(n,1),(1,n),(n,n)}) of W_H, V, W."""
    def __init__(self, p, which):
        self.p, self.which = p, which
        a, b = primary(p)
        self.pi = (a, b)

    def __call__(self, T, lab):
        p, l, r = self.p, T.l, T.r
        d = _cached(T, lab)
        inv2 = pow(2, -1, l)
        a, b = self.pi
        n = nonsquare(p)
        # orbit units w at a label u: (mu4 orbit sum)/2; mu4 acts on labels by (rp^k, (-rp)^k)
        rp = lab.rp

        def w(u):
            x, y = u
            s = 0
            for k in range(4):
                s += d[((x * pow(rp, k, p)) % p, (y * pow(-rp, k, p)) % p)]
            return s * inv2 % l

        sq = [t for t in range(1, p) if leg(t, p) == 1]
        out = []
        for gx, gy in ((1, 1), (n, 1), (1, n), (n, n)):
            # W_H^g: sum over orbits in g*H = each orbit counted once: sum over labels / 4 of w = sum labels e / 2... use labels
            WH = sum(d[((gx * s1) % p, (gy * s2) % p)] for s1 in sq for s2 in sq) * inv2 % l  # = sum_O w_O
            # W_pi^g = sum over orbits in E[pi]-0 of (x/p) w_O; labels (x, 0), 4 per orbit
            Wpi = sum(leg(x, p) * d[((gx * x) % p, 0)] for x in range(1, p)) * inv2 % l
            Wpib = sum(leg(y, p) * d[(0, (gy * y) % p)] for y in range(1, p)) * inv2 % l
            # Gaussian constants mod l (i -> r)
            pim1 = (a - 1 + b * r) % l
            pibm1 = (a - 1 - b * r) % l
            V = (pibm1 * Wpi + pim1 * Wpib) * pow(4, -1, l) % l
            Npm1 = ((a - 1) ** 2 + b * b) // 16
            W = (WH - Npm1 * (1 + r) - V) % l
            out.append({'WH': WH, 'V': V, 'W': W}[self.which])
        return out


class OrbitUnits:
    """all K-conjugates of (w_O - 1)/(1+i): one per mu4-orbit of off-axis labels."""
    def __init__(self, p):
        self.p = p

    def __call__(self, T, lab):
        p, l, r = self.p, T.l, T.r
        d = _cached(T, lab)
        rp = lab.rp
        inv = pow(2 * (1 + r), -1, l)
        seen = set()
        out = []
        for x in range(1, p):
            for y in range(1, p):
                if (x, y) in seen:
                    continue
                orb = [((x * pow(rp, k, p)) % p, (y * pow(-rp, k, p)) % p) for k in range(4)]
                seen.update(orb)
                s = sum(d[u] for u in orb)            # = 2 w_O
                out.append((s - 2) * inv % l)        # (w_O - 1)/(1+i)
        return out


def main():
    workers = int(os.environ.get("SP_WORKERS", "2"))
    for p in [int(a) for a in sys.argv[1:]] or [17, 41, 73, 89, 97]:
        a, b = primary(p)
        delta = 1 if (p % 16 == 1) != (b % 8 == 0) else 0
        t0 = time.time()
        fam = {k: Pieces(p, k) for k in ('WH', 'V', 'W')}
        if os.environ.get('P1_ORBITS'):
            fam['orb'] = OrbitUnits(p)
        res = charpolys(p, fam, batch=8, workers=workers)
        line = []
        for k in fam:
            sl = newton_slopes(res[k])
            hi = sum(m for s, m in sl if s >= 1.5)
            line.append('%s %s (#>=3/2: %d)' % (k, sorted((str(s), m) for s, m in sl), hi))
        print('p=%d delta=%d N(pi-1)/16=%d | ' % (p, delta, ((a - 1) ** 2 + b * b) // 16) + ' | '.join(line)
              + '  (%.0fs)' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
