"""Data for the fast coefficient table `TbOKF` of `lean/TDLean/Millennium/BSDCubeApFast.lean`.

For the head a_1 .. a_N of y² + y = x³ + k (E = 4k + 1 = −27p²) this builds the Braun-tree data

  * st[m]: 0 at a prime (or n ≢ 1 mod 3, n = 1), u = q^e ‖ n (q least prime factor) for a coprime split,
    q for a prime power n = q^e, e ≥ 2 (Hecke recursion);
  * pd[m] = (a, b, w) at a good prime n ≡ 1 (mod 3): π = a + bω primary (a ≡ 2, b ≡ 0 mod 3) of norm n,
    w² + w + 1 ≡ 0 and a + bw ≡ 0 (mod n); (0, 0, 0) elsewhere,

and checks every entry exactly as the kernel will (`tbokf`, a mirror of `TbOKF` with Lean's `Int.emod`).

Use: st, pd = fast_data(E, tbl)  (tbl[m] = a_{m+1}); entry_cost(n) estimates the kernel work of entry n.
"""
import re
from fractions import Fraction as F
from math import gcd, isqrt


def lpf(n):
    q = 2
    while q * q <= n:
        if n % q == 0:
            return q
        q += 1
    return n


def tdOF(q, f, d):
    while f > 0:
        if q < d * d:
            return True
        if q % d == 0:
            return False
        d += 2
        f -= 1
    return False


def primeF(q):
    return q == 2 or (q > 2 and q % 2 == 1 and tdOF(q, 1000, 3))


def ppF(q, f, n):
    while f > 0:
        if n == 1:
            return True
        if n % q == 0 and n > 0:
            n //= q
            f -= 1
        else:
            return False
    return False


def zz(w, j):
    return [1, 1 + w, w, -1, -1 - w, -w][j] if j < 6 else 0


UW = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1), (0, 0)]


def uW(j):
    return UW[j] if j < 6 else (1, 0)  # uW 6 is never used (t ≢ 0)


def zmul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def chiK6M(p, w, t):
    if t % p == 0:
        return 6
    s = pow(t % p, p // 6, p)
    for j in range(5):
        if (s - zz(w, j)) % p == 0:
            return j
    return 5


def apFv(q, w, D, a, b):
    u = uW(chiK6M(q, w, 4 * D))
    c = (u[0] - u[1], -u[1])
    z = zmul(c, (a, b))
    z = (-z[0], -z[1])
    return 2 * z[0] - z[1]


def prim_data(q):
    """(a, b, w): π = a + bω primary (a ≡ 2, b ≡ 0 mod 3) of norm q ≡ 1 (mod 3), w with q | a + bw."""
    B = isqrt(4 * q // 3) + 2
    for b in range(-B, B + 1):
        D = 4 * q - 3 * b * b
        if D < 0:
            continue
        s = isqrt(D)
        if s * s != D:
            continue
        for a2 in (b + s, b - s):
            if a2 % 2:
                continue
            a = a2 // 2
            if a * a - a * b + b * b != q:
                continue
            z = (a, b)
            for j in range(6):
                x = zmul(UW[j], z)
                if x[0] % 3 == 2 and x[1] % 3 == 0:
                    a1, b1 = x
                    w = (-a1 * pow(b1, -1, q)) % q
                    assert (w * w + w + 1) % q == 0 and (a1 + b1 * w) % q == 0
                    return a1, b1, w
    raise ValueError(q)


def fast_data(E, tbl):
    N = len(tbl)
    st, pd = [0] * N, [(0, 0, 0)] * N
    for m in range(N):
        n = m + 1
        if n % 3 != 1 or n == 1:
            continue
        q = lpf(n)
        if q == n:
            if (16 * E) % n != 0:
                pd[m] = prim_data(n)
            continue
        u, v = 1, n
        while v % q == 0:
            v //= q
            u *= q
        st[m] = u if v > 1 else q
    for m in range(N):
        assert tbokf(E, tbl, st, pd, m), m + 1
    return st, pd


def get(xs, i, d):
    return xs[i] if 0 <= i < len(xs) else d


def tbokf(E, tr, st, pd, m):
    """The mirror of `TbOKF E tr st pd m`."""
    n = m + 1
    v = get(tr, m, 0)
    if not (n % 3 == 1 or v == 0):
        return False
    if n % 3 != 1:
        return True
    if m == 0 and v == 1:
        return True
    s = get(st, m, 0)
    if s == 0:
        a, b, w = get(pd, m, (0, 0, 0))
        if primeF(n):
            if (16 * E) % n == 0 and v == 0:
                return True
            if ((16 * E) % n != 0 and a * a - a * b + b * b == n and a % 3 == 2 and b % 3 == 0
                    and (w * w + w + 1) % n == 0 and (a + b * w) % n == 0 and v == apFv(n, w, 16 * E, a, b)):
                return True
    if s > 1 and n // s > 1 and s * (n // s) == n and gcd(s, n // s) == 1 \
            and v == get(tr, s - 1, 0) * get(tr, n // s - 1, 0):
        return True
    q = s
    if q >= 1 and primeF(q) and n % q == 0 and (n // q) % q == 0 and ppF(q, 64, n // q // q):
        g = 0 if (27 * (E * E)) % q == 0 else q
        if v == get(tr, q - 1, 0) * get(tr, n // q - 1, 0) - g * get(tr, n // q // q - 1, 0):
            return True
    return False


def entry_cost(n, st_m):
    """Rough kernel work of entry n (arbitrary units ~ one Nat op): lookups, trial division, one power."""
    if n % 3 != 1:
        return 3
    if st_m:
        return 12
    return 12 + isqrt(n) // 2 + 40 * n.bit_length()


def noncomp(txt):
    """The fast-mode post-processing: every `def`/`abbrev` noncomputable (the kernel checks need no compiled
    code), and the `braun` markers (certM_gen.COMPACT) as the compact literals `btmZ%`, `btmN%`, `btmZ3%` of
    `BSDCubeTreeLit` (one info node per table instead of one per entry: the `.ilean` of the written-out trees took
    half the build of BSDCubeCertF1409)."""
    txt = re.sub(r"(?m)^(def|abbrev) ", r"noncomputable \1 ", txt)
    lit = {"BTM ℤ": "btmZ%", "BTM ℕ": "btmN%", "BTM (ℤ × ℤ × ℤ)": "btmZ3%"}
    txt = re.sub(r": (BTM ℤ|BTM ℕ|BTM \(ℤ × ℤ × ℤ\)) := BRAUN⟦([^⟧]*)⟧", lambda m: f': {m.group(1)} := {lit[m.group(1)]} "{m.group(2)}"', txt)
    assert "BRAUN⟦" not in txt
    return txt


class compact:
    """`with apfast.compact(): …` sets certM_gen.COMPACT for the duration."""

    def mods(self):
        import sys
        import certM_gen
        return [m for m in (certM_gen, sys.modules.get("__main__")) if m is not None and hasattr(m, "COMPACT")]

    def __enter__(self):
        for m in self.mods():
            m.COMPACT = True

    def __exit__(self, *a):
        for m in self.mods():
            m.COMPACT = False


HEADCH = 2000   # head-pass terms per kernel check (`goT`, BSDCubeApFast §4)


def head_text(d, C, V, ILO, IQ, chunk=HEADCH):
    """The rank-0 head pass in checkpoints: chunk lemmas `hg<C>_j` (`goT … = literal state`, `decide +kernel`),
    the chain `hg<C>` (`goT_step`), spliced in before the validity theorem `V`; returns (text, hheadM proof)."""
    rL, rH, tbl, N0 = d["rL"], d["rH"], d["tbl"], d["N0"]
    XL, XH = d["qEl"] * ILO, d["qEh"] * IQ
    DEN = d["ld"] + 1
    pl, ph, S = DEN, DEN, 0
    bnd = list(range(0, N0 + 1, chunk)) + [N0 + 1]
    states = [(pl, ph, S)]
    for c in range(len(bnd) - 1):
        for m in range(bnd[c], bnd[c + 1]):
            t = tbl[m]
            pl = pl * rL.numerator // rL.denominator
            ph = (ph * rH.numerator + rH.denominator - 1) // rH.denominator
            if t >= 0:
                S += t * XL.numerator * pl // ((m + 1) * XL.denominator)
            else:
                S += t * XH.numerator * ph // ((m + 1) * XH.denominator)
        states.append((pl, ph, S))
    assert d["T"] + d["D"] * F(ph, DEN) <= F(S, DEN)
    go = f"AD.goT {C}.rL {C}.rH ({C}.qEl * ilo17) ({C}.qEh * iq17) {C}.tr"
    s0 = f"(({C}.ld + 1 : ℕ), ({C}.ld + 1 : ℕ), 0)"
    lit = lambda st: f"({st[0]}, {st[1]}, {st[2]})"  # noqa: E731
    out = []
    for c in range(len(bnd) - 1):
        a, k = bnd[c], bnd[c + 1] - bnd[c]
        start = s0 if c == 0 else lit(states[c])
        out.append(f"set_option maxRecDepth 100000 in\n/-- The head pass, terms `{a}…{a + k - 1}`. -/\n"
                   f"theorem hg{C}_{c} : {go} {k} {a} {start} = {lit(states[c + 1])} := by decide +kernel\n")
    out.append(f"/-- **The head pass** over `a₁, …, a_{N0 + 1}` in {len(bnd) - 1} checkpoints. -/")
    out.append(f"theorem hg{C} : {go} {N0 + 1} 0 {s0} = {lit(states[-1])} := by")
    out.append(f"  have H0 := hg{C}_0")
    for c in range(1, len(bnd) - 1):
        out.append(f"  have H{c} := AD.goT_step _ _ _ _ _ (a' := {bnd[c + 1]}) H{c - 1} hg{C}_{c} rfl")
    out.append(f"  exact H{len(bnd) - 2}\n")
    return "\n".join(out) + "\n", f"AD.CCertM.hhead_of_T {C} hg{C} (by decide +kernel)"


def splice_head(txt, d, C, V, ILO, IQ):
    """Insert `head_text` before the theorem `V` and use it for the field `hheadM`."""
    ht, proof = head_text(d, C, V, ILO, IQ)
    anchor = f"set_option maxRecDepth 100000 in\nset_option maxHeartbeats 4000000 in\ntheorem {V} "
    assert txt.count(anchor) == 1
    txt = txt.replace(anchor, ht + "\n" + anchor)
    txt, n = re.subn(r"(?m)^  hheadM := .*$", f"  hheadM := {proof}", txt)
    assert n == 1
    return txt


def pd_lit(t):
    a, b, w = t
    return f"({a}, {b}, {w})"


if __name__ == "__main__":
    import sys
    sys.path.insert(0, __file__.rsplit("/", 1)[0])
    import cert_gen
    for p in (383, 499, 433):
        E = -27 * p * p
        tbl = cert_gen.an_table(p, 3000)[1:3000]
        st, pd = fast_data(E, tbl)
        print(p, "ok", sum(1 for x in pd if x != (0, 0, 0)), "primes", sum(1 for x in st if x), "splits/powers")
