"""Subgroup sums over the ring class group Cl(O_p): which subgroups give the next 2-adic digit?
(docs/sp_nonzero_scoping.md, section 4.4, table R.)

Cl(O_p) = (O/p)^x / (R mu4) is cyclic of order n = (p-1)/2 (R = rational subgroup {(t,t)} in CRT
coordinates).  For each divisor d of n let C_d be its subgroup of order d; print the minimal ord_2
(ord_2(1+i) = 1/2) over all K-conjugates of the coset sums  sum_{t in C_d} F(t),  F(t) = s_{t R mu4}.
d = 1: the conductor-p CM values F(t); d = 2: local traces at 2 (C_2 = <class of 1+i>);
d = n/2: ker chi (genus character), which carries S_p:  T1 for delta = 1  <=>  ord_2 >= 7/2 there.

Exact (mod split primes + CRT over Q(i)) via scripts/explore/l4/probe_modl.py.
usage: python3 -I ringclass_subgroups.py P1 [P2 ...]     (p <= 257: about 2 minutes for four primes)
"""
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "l4"))
from probe_modl import Labels, CosetFamily, charpolys, newton_slopes, primary  # noqa: E402


def primitive_root(p):
    qs = [q for q in range(2, p) if (p - 1) % q == 0 and all(q % k for k in range(2, q))]
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in qs):
            return g


def main():
    workers = int(os.environ.get("SP_WORKERS", "2"))
    for p in map(int, sys.argv[1:]):
        lab = Labels(p)
        ip = lab.coords(0, 1)
        g = primitive_root(p)
        n = (p - 1) // 2
        R = [(t, t) for t in range(2, p)]
        fams = {}
        for d in [d for d in range(1, n + 1) if n % d == 0]:
            u = pow(g, n // d, p)        # the class of (u, 1) generates C_d
            fams["d%d" % d] = CosetFamily(R + [ip, (u, 1)], p)
        res = charpolys(p, fams, batch=8, workers=workers)
        a, b = primary(p)
        delta = 1 if (p % 16 == 1) != (b % 8 == 0) else 0
        out = []
        for d in sorted(int(k[1:]) for k in res):
            sl = newton_slopes(res["d%d" % d])
            out.append("%d:%s" % (d, min(s for s, _ in sl)))
        print(p, "delta", delta, "v2(p-1)", ((p - 1) & -(p - 1)).bit_length() - 1, " ".join(out), flush=True)


if __name__ == "__main__":
    main()
