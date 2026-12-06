"""Probe P1, part 3: Galois-equivariant, conjugation-compatible fakes in the group-ring model
(docs/sp_nonzero_probe_p1.md, section 5).

Model (proved (paper) in the doc, from Noether's normal integral basis for L = K(p), unramified at 2,
and the class of the inertia involution at 2, which Lemma A pins down):

    O_L (x) Z_2  =  Z_2[i]-valued functions on G = (O/p)^x / mu4  (translation action),
    complex conjugation  c f (g) = conj( f( iota g ) ),   iota(x, y) = (y, -x)   in CRT coordinates.

A Galois-equivariant perturbation of the mu4-orbit units that keeps every orbit unit a unit and keeps all
linear relations (Dist at pi, pibar, the (1+i)-tower, [i], oddness, conjugation) is, after projecting to the
2-Sylow quotient G2 (averaging over the odd part is 2-integral), an element psi : G2 -> Z_2[i] with
    conj psi(iota g) = - psi(g),     sum over every A_pi-coset of psi = 0     (A_pi = image of F_p^x x 1),
and it moves S_p by 16 (mod 32)  iff  sum_{g in ker chi} psi(g)  is not in 4 Z_2[i].
Writing psi = alpha + i beta, alpha drops out (iota-odd) and the question is:

    is there beta : G2 -> Z_2, iota-invariant, with zero A_pi-coset sums, and (1/2) sum_{ker chi} beta odd?

G2 depends only on v = v_2(p - 1) and on m = (exponent of r = i mod pi)/2^(v-2) mod 4.  Answer per (v, m),
by exact Smith elimination over Z_(2) (mod 2^K arithmetic, K large); witnesses are re-checked.

Two classes are reported:
  class A  perturbations d = 0 mod (1+i) (they keep every residue w_O mod (1+i)): t_A = v_2 of the generator
           of the digit functional; flip possible iff t_A = 0.  Result: t_A = 1 always (no flip) -- this is
           the parity identity  sum chi psi = 4 sum_{ee} psi  plus the fixed-point-free iota-pairing.
  class B  arbitrary perturbations (residues may move): flip iff t_B = 1.  Result: t_B = 1, i.e. the
           linear algebra alone allows a flip; it is excluded only by the residue hypothesis w_O = 1
           mod (1+i) (Lemma A), which forces class A.  (Section 5 of the doc.)

usage: python3 -I p1_galois_model.py [VMAX]       (default 6; v = 6 takes about a minute)
"""
import sys

K = 256
MOD = 1 << K


def v2(n):
    n %= MOD
    if n == 0:
        return K
    return (n & -n).bit_length() - 1


def model(v, m):
    N = 2 ** v
    rho = (2 ** (v - 2) * m) % N
    half = 2 ** (v - 1)
    gen = (rho, (rho + half) % N)          # i <-> (r, -r): exponents (rho, rho + 2^(v-1))

    def canon(x, y):
        return min(((x + k * gen[0]) % N, (y + k * gen[1]) % N) for k in range(4))

    els = sorted({canon(x, y) for x in range(N) for y in range(N)})

    def iota(g):                            # g -> conj(g) * (1, -1)
        return canon(g[1], (g[0] + half) % N)

    reps, seen = [], set()
    for g in els:
        if g in seen:
            continue
        h = iota(g)
        assert h != g and iota(h) == g
        seen |= {g, h}
        reps.append(g)
    ridx = {}
    for j, g in enumerate(reps):
        ridx[g] = j
        ridx[iota(g)] = j
    cos, seen = [], set()
    for g in els:
        if g in seen:
            continue
        c = {canon(g[0] + a, g[1]) for a in range(N)}
        seen |= c
        cos.append(sorted(c))
    rows = []
    for c in cos:
        row = [0] * len(reps)
        for g in c:
            row[ridx[g]] += 1
        rows.append(row)
    ell = [1 if (g[0] + g[1]) % 2 == 0 else 0 for g in reps]   # one rep per iota-pair in ker chi
    return els, reps, ridx, cos, rows, ell, canon, iota


def solve(rows, ell, target=1):
    """Smith elimination over Z_(2) for  rows.b = 0, ell.b = 1.  Returns a Z-valued solution mod 2^K'
    (as a list) or None."""
    n = len(ell)
    A = [[x % MOD for x in r] for r in rows] + [[x % MOD for x in ell]]
    rhs = [0] * len(rows) + [target % MOD]
    R = len(A)
    ops = []                                 # column operations, replayed backwards for the solution
    r0 = 0
    while r0 < R:
        best = None
        for i in range(r0, R):
            for j in range(r0, n):
                if A[i][j]:
                    vv = v2(A[i][j])
                    if best is None or vv < best[0]:
                        best = (vv, i, j)
                        if vv == 0:
                            break
            if best and best[0] == 0:
                break
        if best is None:
            break
        s, i, j = best
        A[r0], A[i] = A[i], A[r0]
        rhs[r0], rhs[i] = rhs[i], rhs[r0]
        if j != r0:
            for row in A:
                row[r0], row[j] = row[j], row[r0]
            ops.append(('swap', r0, j))
        p = A[r0][r0]
        u = p >> s
        uinv = pow(u, -1, MOD)
        for i2 in range(R):
            if i2 != r0 and A[i2][r0]:
                f = ((A[i2][r0] >> s) * uinv) % MOD
                A[i2] = [(a - f * c) % MOD for a, c in zip(A[i2], A[r0])]
                rhs[i2] = (rhs[i2] - f * rhs[r0]) % MOD
        for j2 in range(r0 + 1, n):
            if A[r0][j2]:
                f = ((A[r0][j2] >> s) * uinv) % MOD
                ops.append(('add', r0, j2, f))      # col j2 -= f col r0
                A[r0][j2] = 0
        r0 += 1
    for k in range(r0, R):
        if rhs[k] % MOD:
            return None
    y = [0] * n
    for k in range(r0):
        p = A[k][k]
        s = v2(p)
        if v2(rhs[k]) < s:
            return None
        y[k] = ((rhs[k] >> s) * pow(p >> s, -1, MOD)) % MOD
    # undo column ops: we solved A' y = rhs with A' = A U; x = U y
    for op in reversed(ops):
        if op[0] == 'swap':
            _, a, b = op
            y[a], y[b] = y[b], y[a]
        else:
            _, c0, j2, f = op
            y[c0] = (y[c0] - f * y[j2]) % MOD
    return y


def model_B(v, m):
    """residue-changing class: psi' : G2 -> Z_2[i] with psi'(iota g) = -i conj psi'(g), zero A_pi-coset
    sums; real unknowns (a_h, b_h) per iota-pair rep h; functional ell' = sum_{reps in ker chi} (a - b)."""
    els, reps, ridx, cos, rows, ell, canon, iota = model(v, m)
    n = len(reps)
    rowsB = []
    for c in cos:
        re_, im_ = [0] * (2 * n), [0] * (2 * n)
        for g in c:
            j = ridx[g]
            if reps[j] == g:             # a + b i
                re_[2 * j] += 1
                im_[2 * j + 1] += 1
            else:                        # -i (a - b i) = -b - a i
                re_[2 * j + 1] -= 1
                im_[2 * j] -= 1
        rowsB += [re_, im_]
    ellB = [0] * (2 * n)
    for j, g in enumerate(reps):
        if (g[0] + g[1]) % 2 == 0:
            ellB[2 * j] = 1
            ellB[2 * j + 1] = -1
    return rowsB, ellB


def min_t(rows, ell, tmax=6):
    for t in range(tmax + 1):
        x = solve(rows, ell, 1 << t)
        if x is not None:
            M = 1 << 64
            assert all(sum(r[j] * x[j] for j in range(len(x))) % M == 0 for r in rows)
            assert sum(ell[j] * x[j] for j in range(len(x))) % M == (1 << t) % M
            return t
    return None


def main():
    vmax = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    print('class A: orbit-unit perturbations d = 0 mod (1+i)  (residues kept);  flip <=> t_A = 0')
    print('class B: arbitrary orbit perturbations d (residues may move);         flip <=> t_B = 1')
    print('t = v_2 of the generator of ell(Lambda)  (ell = the digit functional on admissible perturbations)')
    print(' v m  |G2|  t_A  t_B')
    for v in range(3, vmax + 1):
        for m in (1, 3):
            els, reps, ridx, cos, rows, ell, canon, iota = model(v, m)
            tA = min_t(rows, ell)
            tB = min_t(*model_B(v, m))
            print('%2d %d %5d  %s  %s' % (v, m, len(els), tA, tB), flush=True)


if __name__ == '__main__':
    main()
