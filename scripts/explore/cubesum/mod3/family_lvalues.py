"""Task 1 of docs/cube_family_probe.md: rank-0 data for the intermediate families of x^3 + y^3 = D.

Families (D, prime p, class of p mod 9):
  sq   : D = p^2, p = 2, 5 (mod 9)          [uniform target (a)]
  2p   : D = 2p,  p = 5 (mod 9)             [uniform target (b)]
  notes (control, rank 0 "mostly"):  3p for p = 1,4,7;  2p and p^2 for p = 1 (mod 9);  2p for p = 2, 8 and p^2 for
  p = 4, 7, 8 (mod 9) (reported as root number / rank only).
For each D: E_D : y^2 = x^3 - 432 D^2, minimal model (PARI), conductor, Tamagawa numbers, torsion, analytic rank,
L(E_D,1), Omega (real period of the minimal model, one real component since disc < 0),
  Lalg := L(E_D,1)/Omega   (checked = L * D^{1/3}/Omega_1),   Sha_an := L/(Omega * prod c_l / #tors^2)  (PARI ellbsd).
PARI is an exploratory oracle only (MEASURED).
Run: /var/tmp/pari-venv/bin/python -I family_lvalues.py [PMAX=3000] [NOTEMAX=600]
Output: family_lvalues.json, printed summary (family_lvalues.out).
"""
import json
import math
import os
import sys
from collections import Counter

import cypari2

HERE = os.path.dirname(os.path.abspath(__file__))
pari = cypari2.Pari()
pari.allocatemem(2 * 10 ** 9)
pari.set_real_precision(38)
OMEGA1 = math.gamma(1 / 3) ** 3 / (2 * math.pi * math.sqrt(3))


def v3(n):
    if n == 0:
        return None
    k = 0
    while n % 3 == 0:
        n //= 3
        k += 1
    return k


def curve_data(D, full=True):
    E = pari.ellminimalmodel(pari.ellinit([0, 0, 0, 0, -432 * D * D]))
    gr = pari.ellglobalred(E)
    N = int(gr[0])
    rn = int(pari.ellrootno(E))
    row = dict(D=D, N=N, rootno=rn)
    if not full and rn == -1:
        row.update(rank=None)
        return row
    ar = pari.ellanalyticrank(E)
    rank = int(ar[0])
    fac = pari.factor(N)
    tam = {int(fac[0][i]): int(pari.elllocalred(E, fac[0][i])[3]) for i in range(len(fac[0]))}
    tors = int(pari.elltors(E)[0])
    om = float(E.omega()[0])
    row.update(rank=rank, tam=tam, ctam=math.prod(tam.values()), tors=tors, Omega=om,
               omega_norm=om * D ** (1 / 3) / OMEGA1)
    if rank == 0:
        L = float(pari.ellL1(E, 0))
        r = L / om
        n = round(r)
        bsd = float(pari.ellbsd(E))
        sha = L / bsd
        row.update(L1=L, Lalg=n, err=abs(r - n), sha=round(sha), sha_err=abs(sha - round(sha)),
                   v3=v3(n), mod3=n % 3, mod9=n % 9, mod27=n % 27)
    return row


def main():
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    NOTEMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 600
    ps = [int(q) for q in pari.primes([5, PMAX])]
    fams = {
        "sq": [(p, p * p) for p in ps if p % 9 in (2, 5)],
        "2p": [(p, 2 * p) for p in ps if p % 9 == 5],
    }
    notes = {
        "3p_p147": [(p, 3 * p) for p in ps if p % 9 in (1, 4, 7) and p < NOTEMAX],
        "2p_p1": [(p, 2 * p) for p in ps if p % 9 == 1 and p < NOTEMAX],
        "sq_p1": [(p, p * p) for p in ps if p % 9 == 1 and p < NOTEMAX],
        "2p_p2": [(p, 2 * p) for p in ps if p % 9 == 2 and p < NOTEMAX],
        "2p_p8": [(p, 2 * p) for p in ps if p % 9 == 8 and p < NOTEMAX],
        "sq_p478": [(p, p * p) for p in ps if p % 9 in (4, 7, 8) and p < NOTEMAX],
    }
    out = {}
    for name, lst in fams.items():
        rows = []
        for p, D in lst:
            r = curve_data(D)
            r.update(p=p, r9=p % 9, r27=p % 27)
            rows.append(r)
        out[name] = rows
        print(f"== family {name}: {len(rows)} primes 5 <= p < {PMAX}")
        print("  ranks          ", dict(Counter(r["rank"] for r in rows)), " root numbers", dict(Counter(r["rootno"] for r in rows)))
        r0 = [r for r in rows if r["rank"] == 0]
        print("  max |Lalg - round|", max(r["err"] for r in r0), "  max sha err", max(r["sha_err"] for r in r0))
        print("  Omega D^(1/3)/Omega_1 ", dict(Counter(round(r["omega_norm"], 8) for r in r0)))
        print("  torsion        ", dict(Counter(r["tors"] for r in r0)))
        for r9 in sorted({r["r9"] for r in r0}):
            sub = [r for r in r0 if r["r9"] == r9]
            print(f"  -- p = {r9} mod 9 ({len(sub)} primes)")
            print("    Tamagawa (l -> c_l, 'p' = the prime p)", dict(Counter(tuple(sorted(("p" if int(l) == r["p"] else str(l), c) for l, c in r["tam"].items())) for r in sub)))
            print("    conductor/p^2 ", dict(Counter(r["N"] // (r["p"] ** 2) for r in sub)))
            print("    Lalg values   ", sorted(Counter(r["Lalg"] for r in sub).items())[:20])
            print("    Sha_an        ", sorted(Counter(r["sha"] for r in sub).items()))
            print("    v3(Lalg)      ", dict(Counter(r["v3"] for r in sub)))
            print("    Lalg mod 3    ", dict(Counter(r["mod3"] for r in sub)))
            print("    Lalg mod 9    ", dict(Counter(r["mod9"] for r in sub)))
            print("    Lalg/3^v3 mod 3", dict(Counter((r["Lalg"] // 3 ** r["v3"]) % 3 for r in sub)))
            print("    v3(Sha_an)    ", dict(Counter(v3(r["sha"]) for r in sub)))
            tab = {}
            for r in sub:
                tab.setdefault(r["r27"], Counter())[(r["Lalg"] // 3 ** r["v3"]) % 3] += 1
            print("    (p mod 27) -> Counter(unit part mod 3):", {k: dict(v) for k, v in sorted(tab.items())})
    for name, lst in notes.items():
        rows = []
        for p, D in lst:
            r = curve_data(D, full=True)
            r.update(p=p, r9=p % 9)
            rows.append(r)
        out[name] = rows
        bad = [(r["p"], r["rank"]) for r in rows if r["rank"] != 0]
        print(f"== note {name} (p < {NOTEMAX}, {len(rows)} primes): ranks {dict(Counter(r['rank'] for r in rows))}, "
              f"root numbers {dict(Counter(r['rootno'] for r in rows))}; positive rank at {bad[:12]}")
        r0 = [r for r in rows if r["rank"] == 0]
        if r0:
            print(f"    v3(Lalg) {dict(Counter(r['v3'] for r in r0))}  Sha_an {sorted(Counter(r['sha'] for r in r0).items())[:10]}")
    json.dump(out, open(os.path.join(HERE, "family_lvalues.json"), "w"), indent=0)


if __name__ == "__main__":
    main()
