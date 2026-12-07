"""Quartic twists y^2 = x^3 - D x (D fourth-power-free): conductor N_D and root number eps_D by the numerical
theta FE (cm_table.conductor_by_fe), and a closed-form fit.

    python3 quartic_fe.py [DMAX]      (default 40)
"""
import sys
from ec import factor, short_model, minimal_model
from cm_table import conductor_by_fe


def fpf(D):
    return D != 0 and all(e < 4 for e in factor(abs(D)).values())


def rows(DMAX):
    out = []
    for D in range(-DMAX, DMAX + 1):
        if not fpf(D):
            continue
        a = short_model(-D, 0)
        N, eps, defect = conductor_by_fe(a, 10 ** 7)
        out.append((D, N, eps))
    return out


if __name__ == "__main__":
    DMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    for D, N, eps in rows(DMAX):
        e2 = 0
        m = abs(D)
        while m % 2 == 0:
            m //= 2
            e2 += 1
        a2 = 0
        n = N or 0
        while n and n % 2 == 0:
            n //= 2
            a2 += 1
        print(D, N, eps, "v2(D)=%d" % e2, "odd=%d" % m, "D%%16=%d" % (D % 16), "a2=%d" % a2, "Nodd=%d" % n)
