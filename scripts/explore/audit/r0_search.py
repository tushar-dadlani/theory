"""Search: can the row-0 equation of the reduced system be met with small odd torsion?

Row 0 (labels (0,y), 4 sigma-orbits): sum_{j=1..4} beta(X_j) = -i,  beta(X) = (X^2-1)/(X^2+1).
Column 0: sum_{j} beta = +i.  X ranges over x-coordinates of odd-order torsion (periodic points).
"""
import itertools, math
from lemn import X


def betas(N):
    out = {}
    for a in range(N):
        for b in range(N):
            if (a, b) == (0, 0):
                continue
            if math.gcd(math.gcd(a, b), N) != 1:
                continue  # exact order N only
            x = X(a, b, N)
            bt = (x * x - 1) / (x * x + 1)
            key = (round(bt.real, 9), round(bt.imag, 9))
            out[key] = bt
    return list(out.values())


if __name__ == "__main__":
    import sys
    Ns = [int(a) for a in sys.argv[1:]] or [3, 5, 7, 9, 11, 13, 15]
    vals = []
    for N in Ns:
        bs = betas(N)
        print(N, len(bs), "mean Re beta = %.4f" % (sum(b.real for b in bs) / len(bs)))
        vals += [(N, b) for b in bs]
    target = -1j
    pairs = {}
    for (n1, b1), (n2, b2) in itertools.combinations_with_replacement(vals, 2):
        s = b1 + b2
        pairs.setdefault((round(s.real, 6), round(s.imag, 6)), []).append((n1, n2, b1, b2))
    hits = 0
    for k, lst in pairs.items():
        need = (round(target.real - k[0], 6), round(target.imag - k[1], 6))
        if need in pairs:
            hits += 1
            if hits <= 10:
                print("hit:", lst[0][:2], pairs[need][0][:2], lst[0][2:], pairs[need][0][2:])
    print("hits:", hits)
