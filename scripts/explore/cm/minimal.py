"""Q4 of docs/cm_continuation_scoping.md: global minimal models for every curve in each CM twist family.

    python3 minimal.py [B]     (default B = 3000; seconds)

For each family we take the naive integral model and compute (Laska-Kraus-Connell, `ec.minimal_model`) the
scaling u with Delta_min = Delta / u^12, and find the residue-class rule for u at 2 and 3:

* quartic  y^2 = x^3 - D x,  D fourth-power-free:    expected: always minimal;
* sextic   y^2 = x^3 + D,    D sixth-power-free:      u = 2^e2 3^e3 with explicit congruence conditions;
* quadratic twists of the base curves E (j != 0, 1728), D squarefree: naive model of E^D is
  y^2 = x^3 - 27 c4 D^2 x - 54 c6 D^3; u depends only on D modulo 2^k 3^l (found below).

Also: at bad primes the point count on the minimal model gives a_p = 0 (additive reduction everywhere,
as CM curves have potentially good reduction), and the cases where a non-minimal model would change L.
"""
import sys
from ec import (minimal_model, short_model, quad_twist, factor, invariants, vp, ap, is_minimal)
from cm_table import BASE, CM


def fpf(D, k):
    return all(e < k for e in factor(D).values())


def quartic(B):
    nonmin = [D for D in range(-B, B + 1) if D and fpf(D, 4) and not is_minimal(short_model(-D, 0))]
    return nonmin


def sextic(B):
    rows = {}
    for D in range(-B, B + 1):
        if not D or not fpf(D, 6):
            continue
        _, u = minimal_model(short_model(0, D))
        e2, e3 = vp(2, u), vp(3, u)
        if u != 1:
            key = (e2, e3)
            rows.setdefault(key, []).append(D)
    return rows


def sextic_rule(D):
    """Conjectured rule (checked below): u = 2^[v2(D) = 4 and D/16 = 1 mod 4... ] -- see `explain_sextic`."""
    e2 = 1 if (vp(2, D) == 4 and (D >> 4) % 4 == 1) else 0
    D3 = D // 27 if vp(3, D) == 3 else None
    e3 = 1 if (D3 is not None and D3 % 9 in (7, 2)) else 0     # placeholder, fitted in explain_sextic
    return e2, e3


def explain_sextic(rows, B):
    """Fit the residue classes of D for which 2 resp. 3 divides u."""
    out = []
    two = sorted(set((D // 16) % 8 for (e2, e3), Ds in rows.items() if e2 for D in Ds if vp(2, D) == 4))
    two_v = sorted(set(vp(2, D) for (e2, e3), Ds in rows.items() if e2 for D in Ds))
    three = sorted(set((D // 27) % 9 for (e2, e3), Ds in rows.items() if e3 for D in Ds if vp(3, D) == 3))
    three_v = sorted(set(vp(3, D) for (e2, e3), Ds in rows.items() if e3 for D in Ds))
    # completeness: every D with v2 = 4 and D/16 in `two` classes is non-minimal at 2, and conversely
    ok2 = all((vp(2, minimal_model(short_model(0, D))[1]) == 1) == (vp(2, D) == 4 and (D // 16) % 8 in two)
              for D in range(-B, B + 1) if D and fpf(D, 6))
    ok3 = all((vp(3, minimal_model(short_model(0, D))[1]) == 1) == (vp(3, D) == 3 and (D // 27) % 9 in three)
              for D in range(-B, B + 1) if D and fpf(D, 6))
    out.append("  u divisible by 2 iff v2(D) in %s and (D/16) mod 8 in %s : rule exact on range: %s" % (two_v, two, ok2))
    out.append("  u divisible by 3 iff v3(D) in %s and (D/27) mod 9 in %s : rule exact on range: %s" % (three_v, three, ok3))
    return out


def quadratic(B):
    """For each base curve E (j != 0, 1728): u(D) for the naive twist model, D squarefree, |D| <= B; the rule
    as a function of (D mod 8 or 2|D, D mod 9 or 3|D) and whether it is consistent (a function of the class)."""
    res = {}
    for j, Dord, dK, f in CM:
        if dK in (-3, -4):
            continue
        a = BASE[j][1]
        tab = {}
        consistent = True
        for D in range(-B, B + 1):
            if D in (0,) or not fpf(D, 2):
                continue
            _, u = minimal_model(quad_twist(a, D))
            key = (D % 16, D % 9)
            if key in tab and tab[key] != u:
                consistent = False
            tab[key] = u
        res[j] = (consistent, sorted(set(tab.values())))
    return res


def bad_ap_zero(B):
    """a_p = 0 at every bad prime of the minimal model, for family members with |D| <= B."""
    cnt = 0
    for D in range(-B, B + 1):
        if not D:
            continue
        for a in ([minimal_model(short_model(-D, 0))[0]] if fpf(D, 4) else []) + \
                 ([minimal_model(short_model(0, D))[0]] if fpf(D, 6) else []):
            disc = invariants(a)["disc"]
            for p in factor(disc):
                assert ap(a, p) == 0, (D, a, p)
                cnt += 1
    return cnt


def nonminimal_changes_L():
    """Example: y^2 = x^3 + 16 is not minimal at 2 (u = 2, minimal model y^2 + y = x^3 = 27a3); BSD.lean's `L` on
    the naive model has a_2 = 0 and drops the good Euler factor at 2, while 27a3 has a_2 = 0 but is good at 2
    (a_4 = -2 vs 0)."""
    naive = short_model(0, 16)
    mini, u = minimal_model(naive)
    return naive, mini, u, ap(naive, 2), ap(mini, 2), invariants(naive)["disc"], invariants(mini)["disc"]


def main():
    B = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    nm = quartic(B)
    print("quartic y^2 = x^3 - Dx, D fourth-power-free, |D| <= %d: non-minimal D: %s" % (B, nm[:20] or "none"))
    rows = sextic(B)
    print("sextic y^2 = x^3 + D, D sixth-power-free, |D| <= %d: non-minimal classes (v2(u), v3(u)) -> #D, examples:" % B)
    for k, Ds in sorted(rows.items()):
        print("   ", k, len(Ds), Ds[:8])
    for line in explain_sextic(rows, B):
        print(line)
    print("quadratic twists (D squarefree, |D| <= 400): u(D) a function of (D mod 16, D mod 9)? and values of u:")
    for j, (c, us) in quadratic(400).items():
        print("    j = %d: %s, u in %s" % (j, c, us))
    print("a_p = 0 at all bad primes of minimal models (quartic + sextic, |D| <= 200): %d checks" % bad_ap_zero(200))
    print("non-minimal model changes BSD.lean's L:", nonminimal_changes_L())


if __name__ == "__main__":
    main()
