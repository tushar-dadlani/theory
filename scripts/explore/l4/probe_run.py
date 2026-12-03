"""Integrality probe: table of minimal 2-adic valuations of grouped Eisenstein sums, per prime.

Groupings G (each a coset family of a subgroup A of (O/p)^x, so the sums over the cosets are exactly the
K-conjugates; min is over all conjugates = over all places above 2):
  pi-level (torsion of order (2+2i) pi, enters (I2), bound ord2 >= 1):
     pi:1      singletons e'(beta)
     pi:mu4    orbits under the units  (beta, i beta, -beta, -i beta)
     pi:H'     squares mod pi (the actual partial trace of (I2))
  p-level (torsion of order (2+2i) p, enters (I1), bound ord2 >= 5/2):
     p:1, p:pm, p:mu4      singletons, +-, units           (skipped for p > 'maxsmall')
     p:mu4^2   units acting separately on the pi- and pibar-components
     p:HcapD   H n D,  D = <i, 1+i> = decomposition group at 2 (image in (O/p)^x)
     p:D       D
     p:H       H = squares x squares  (the partial trace of (I1))
     p:HD      H D
     p:all     full trace to K
Also prints the lemma check: ord2 of x(w), x(w)^2 - 1, x(w)^2 + 1 for odd torsion w (expected 0, 1, 3/2).

usage: python3 probe_run.py P1 [P2 ...] [--maxsmall N]     (primes p = 1 mod 8)
"""
import sys, time
from probe_modl import (Labels, subgroup, CosetFamily, charpolys, newton_slopes, primary)

class XFam:
    """values f(x(w)) for w in E[pi]\\0 (level 'pi') with f in {x, x^2-1, x^2+1}."""
    def __init__(self, p, kind): self.p = p; self.kind = kind
    def __call__(self, T, lab):
        l = T.l; out = []
        for x in range(1, self.p):
            a, b = lab.gauss(x, 0); W, _ = T.Ew(a, b); X = W[0]
            out.append({'x': X, 'x2-1': (X*X - 1) % l, 'x2+1': (X*X + 1) % l}[self.kind])
        return out

def families(p, maxsmall):
    lab = Labels(p); ip = lab.coords(0, 1); rp = ip[0]
    sqp = [(pow(g, 2, p), 0) for g in range(1, p)]
    Hg = [(pow(g, 2, p), 1) for g in range(1, p)] + [(1, pow(g, 2, p)) for g in range(1, p)]
    D, _ = subgroup([ip, lab.coords(1, 1)], p, 'p')
    H, _ = subgroup(Hg, p, 'p'); HcapD = sorted(set(D) & set(H))
    f = {'pi:1': CosetFamily([], p, 'pi'), 'pi:mu4': CosetFamily([(rp, 0)], p, 'pi'),
         'pi:H\'': CosetFamily(sqp, p, 'pi'),
         'p:mu4^2': CosetFamily([(rp, 1), (1, p - rp)], p),
         'p:HcapD': CosetFamily(HcapD, p), 'p:D': CosetFamily(D, p), 'p:H': CosetFamily(Hg, p),
         'p:HD': CosetFamily(Hg + D, p),
         'p:all': CosetFamily([(g, 1) for g in range(1, p)] + [(1, g) for g in range(1, p)], p),
         'lem:x': XFam(p, 'x'), 'lem:x2-1': XFam(p, 'x2-1'), 'lem:x2+1': XFam(p, 'x2+1')}
    if p <= maxsmall:
        f.update({'p:1': CosetFamily([], p), 'p:pm': CosetFamily([(p - 1, p - 1)], p),
                  'p:mu4': CosetFamily([ip], p)})
    return f, len(D), set(D) <= set(H)

ORDER = ['pi:1', 'pi:mu4', 'pi:H\'', 'p:1', 'p:pm', 'p:mu4', 'p:mu4^2', 'p:HcapD', 'p:D', 'p:H', 'p:HD',
         'p:all', 'lem:x', 'lem:x2-1', 'lem:x2+1']

def run(p, maxsmall=41):
    a, b = primary(p); delta = 1 if (p % 16 == 1) != (b % 8 == 0) else 0
    fam, nD, DinH = families(p, maxsmall)
    t = time.time(); res = charpolys(p, fam, batch=8, workers=6)
    row = {}
    for k in ORDER:
        if k in res:
            sl = newton_slopes(res[k]); row[k] = (min(s for s, _ in sl), max(s for s, _ in sl), len(res[k]) - 1)
    return dict(p=p, pi=(a, b), delta=delta, D=nD, DinH=DinH, row=row, sec=time.time() - t)

if __name__ == '__main__':
    args = sys.argv[1:]
    if not args: print(__doc__); sys.exit(1)
    maxsmall = 41
    if '--maxsmall' in args:
        k = args.index('--maxsmall'); maxsmall = int(args[k + 1]); del args[k:k + 2]
    for p in map(int, args):
        r = run(p, maxsmall)
        print('p=%d pi=%d%+di delta=%d |D|=%d D<=H=%s (%.0fs)' % (p, r['pi'][0], r['pi'][1], r['delta'], r['D'],
              r['DinH'], r['sec']))
        for k in ORDER:
            if k in r['row']:
                mn, mx, d = r['row'][k]; print('   %-9s deg %5d  min %5s  max %5s' % (k, d, mn, mx))
        sys.stdout.flush()
