# zeta zeros n = 1 + i (mod 6), skipping those already computed, ascending order
import sys, mpmath
mpmath.mp.dps = 20
i, top, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
have = set(int(x) for x in open('have.txt'))
with open(out, 'w') as f:
    for n in range(1 + i, top + 1, 6):
        if n in have: continue
        f.write("%d %s\n" % (n, mpmath.nstr(mpmath.zetazero(n).imag, 18))); f.flush()
