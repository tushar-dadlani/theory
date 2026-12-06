"""Probe P1, part 4: falsifiable test of the real-structure (place-level) prediction
(docs/sp_nonzero_probe_p1.md, section 6).

Prediction (proved (paper) in the doc, from Lemma A + complex conjugation + Noether's normal basis):
for a subgroup A' of G = (O/p)^x/mu4 with  conj(A') = A',  e = (1,-1) in A',  |A'| = 0 mod 4,
the partial trace  s_{A'} = sum over the labels of A' (mu4-orbit sums)  satisfies  ord_2 >= 5/2  at every
place v_h of L with  h/conj(h) in A'  (in particular at the places above the distinguished place of L^{A'}).
Among the K-conjugates s_{gA'} (one per coset, all read at one fixed place), at least
#{g in G/A' : g/conj(g) in A'} must therefore have ord_2 >= 5/2.  The Newton polygon gives the exact
multiset of ord_2 over all conjugates, so the prediction can fail.

Families tested (preimages in (F_p^x)^2 = CRT labels):
    mu4sq  = mu4 x mu4        (A' = M = A_pi cap A_pibar, order 4 in G)
    H      = squares x squares (A' = Hbar)
    M8     = <mu4 x mu4, (g^((p-1)/8), g^(-(p-1)/8))>   (order 8 in G, conj-stable, contains e)
    R      = diagonal {(t, t)} (ring class group quotient; contains e)
    N1     = anti-diagonal {(t, 1/t)}: conj-stable, order = 0 mod 4, but e NOT in it (negative control:
             no prediction; the count of high-valuation conjugates is printed for comparison)
usage: python3 -I p1_place_test.py P1 [P2 ...]
"""
import os
import sys
import time

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "l4"))
from probe_modl import Labels, CosetFamily, charpolys, newton_slopes, subgroup  # noqa: E402


def primitive_root(p):
    fac = [q for q in range(2, p) if (p - 1) % q == 0 and all(q % s for s in range(2, q))]
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac):
            return g


def predicted_good(gens, p):
    """#cosets gA' (A' = image of <gens, mu4> in G) with g/conj(g) in A'.  Labels g = (x, y), conj = swap."""
    A, _ = subgroup(gens, p, 'p')
    A = set(A)
    good = sum(1 for x in range(1, p) for y in range(1, p)
               if ((x * pow(y, -1, p)) % p, (y * pow(x, -1, p)) % p) in A)
    return good // len(A)


def main():
    workers = int(os.environ.get("SP_WORKERS", "2"))
    for p in [int(a) for a in sys.argv[1:]] or [17, 41]:
        lab = Labels(p)
        r = lab.rp
        g = primitive_root(p)
        c8 = pow(g, (p - 1) // 8, p)
        fams = {
            'mu4sq': [(r, 1), (1, r)],
            'M8': [(r, 1), (1, r), (c8, pow(c8, -1, p))],
            'H': [(pow(t, 2, p), 1) for t in range(1, p)] + [(1, pow(t, 2, p)) for t in range(1, p)],
            'R': [(g, g), (r, p - r)],                      # ring class (diagonal), contains e
            'N1': [(g, pow(g, -1, p)), (r, p - r)],         # anti-diagonal: conj-stable, |.| = 0 mod 4, e NOT in it
        }
        has_e = {k: ((1, p - 1) in set(subgroup(v + [(r, p - r)], p, 'p')[0])) for k, v in fams.items()}
        t0 = time.time()
        res = charpolys(p, {k: CosetFamily(v, p) for k, v in fams.items()}, batch=8, workers=workers)
        for k, gens in fams.items():
            sl = newton_slopes(res[k])
            hi = sum(m for s, m in sl if s >= 2.5)
            pg = predicted_good(gens + [(r, p - r)], p) if has_e[k] else 0
            print('p=%d %-5s deg %4d  e in A: %-5s #ord>=5/2: %4d  predicted >= %4d  %s  slopes %s' % (
                p, k, len(res[k]) - 1, has_e[k], hi, pg, 'OK' if hi >= pg else 'FAIL',
                sorted((str(s), m) for s, m in sl)), flush=True)
        print('  (%.0fs)' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
