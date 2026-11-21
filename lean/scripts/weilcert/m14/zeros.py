# compute imaginary parts of zeta zeros n in [a,b) with mpmath, write to file
import sys, mpmath
mpmath.mp.dps = 25
a, b, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
with open(out, 'w') as f:
    for n in range(a, b):
        f.write("%d %s\n" % (n, mpmath.nstr(mpmath.zetazero(n).imag, 22)))
        if n % 200 == 0: f.flush()
