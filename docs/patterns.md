# Patterns: Birch sums of y² = x³ − n²x

**Status: exploratory.** Every entry is a numerical finding unless it says *proved* and names a Lean theorem.
The point of this file is to keep the candidates, their evidence and their consequences in one place, so
that the next proving target comes from data rather than from the code alone. Scripts: `scripts/explore/`.

## Objects

- `S_n = Σ_{a<n} (a/n) κ(4a/n) ∈ ℤ[i]`, Birch's sum, with the κ recursion of `K41.S` / `KN.SN`. By the
  proved Birch formulas (`LamP_one_zero_iff`, `LamPQ_one_zero_iff`), `Λ(E_n, 1) ≈ 0 ↔ S_n = 0` for `n = p`
  and `n = pq` (primes ≡ 3 mod 8).
- `k` is the number of prime factors of `n`, and `s(n)` is the 2-Selmer rank from the Monsky matrix over 𝔽₂.
- `A(n) = #{x²+2y²+8z² = n}` and `B(n) = #{x²+2y²+32z² = n}` (Tunnell, odd `n`).
- The class sums are `C_v = Σ κ(4a/n)` over `a` coprime to `n` whose Legendre vector `((a/p₁), …, (a/p_k))`
  is `v`, so that `S_n = Σ_v (∏v) C_v`.

## Data

The data cover all odd squarefree `n < 6000`, plus products of up to 4 primes ≡ 3 (mod 8) below 120 000.
That is 2639 objects at first, more after the rerun. The rules below have no counterexamples in the data.

| # | pattern | support | status |
|---|---|---|---|
| P1 | `\|S_n\| = (A(n) − 2B(n))²/4` | all | known (Tunnell + Waldspurger), here in our normalisation; deep |
| P2 | `S_n = 0 ⟺ A(n) = 2B(n)` | all | follows from P1 |
| P3 | `s(n) = 0 ⟺ v₂(S_n) = 2k`; `v₂(S_n) < 2k` never occurs | 790 + | the 2-part of the BSD formula (Zhao-type results) |
| P4 | `s(n) = 2 ⇒ S_n = 0` or `v₂(S_n) ≥ 2k + 2` | 622 | consistent with BSD |
| P5 | `s(n)` odd or `n ≡ 5, 7 (mod 8)` ⇒ `S_n = 0` | 1221 | parity (root number −1). *Proved* for `n = p ≡ 5, 7 (8)`: `LamP_one_zero_odd` |
| P6 | Iskra's condition ⇒ `s(n) = 0` | 500 | Iskra 1996 |
| P7 | if `s(n) = 0` then `S_n = u·4^k·m²` with `m` odd, `u = i` for `n ≡ 3 (8)` and `u = 1` for `n ≡ 1 (8)`; the sign is always `+` | all such | new shape statement in our normalisation |
| P8 | `S_p ≡ 4i (mod 32)` for primes `p ≡ 3 (8)` | 51 primes | *proved* mod 8 (`KM8.S_p_mod8`); mod 16 and mod 32 open |
| P9 | the class sums `C_v` mod 16 are determined by `v` and the Legendre symbols among the primes (k = 2, 3); mod 32 they are not, even adding `pᵢ mod 64` | 195 pairs, 92 triples | new |
| P10 | `S_pq = 4C₊₊ − 4 + 2(q/p)(S_p − S_q)` exactly | 195 pairs | from the Hecke relation (`a_ℓ(32a2) = 0`, ℓ ≡ 3 mod 4); unproved in Lean |
| P11 | `C₊₊ ≡ 5 (mod 16)` for `n = pq` | 195 pairs | special case of P9 |
| P12 | `m_{np}` is not related to `m_n m_p` mod 8 | — | negative: no multiplicative shortcut |

## What follows

**The uniform target.** By P3 and P7, BSD for every family of products of primes ≡ 3 (mod 8) with
`s(n) = 0` reduces to a single parity statement: **`S_n / 4^k` is odd** (equivalently `v₂(A − 2B) = k + 1`).
For `k = 1` this is the proved `S_p ≡ 4i (mod 8)`. For `k = 2` it is `S_pq ≡ 16 (mod 32)`, the step that
blocked a uniform `BSD_Epq`.

**An elementary route for pq.** By P10, `S_pq ≡ 16 (mod 32)` follows from three inputs:
1. `C₊₊ ≡ 5 (mod 8)`, a class-sum congruence. By P9/P11 it is "local" (it holds mod 16 for every pair).
2. `S_p ≡ S_q (mod 16)`, which follows from P8 mod 16.
3. The identity P10 itself, from the Hecke relation on κ.

Each input looks more tractable than the original statement. Individual κ values are not local mod 8 (no
residue table up to `2^7`), but the class sums are local mod 16. So the proof must sum over a class before
reducing. The averaging is the mechanism, and a termwise residue table cannot be.

**The limit of this route.** Class sums are *not* local mod 32 (P9). So for `k ≥ 3`, which needs
`S_n mod 2^{2k+1} ≥ 128`, the class-sum route alone runs out. An induction would need a P10-type identity
at each step, expressing `S_{np}` through class sums of `n` and `S_p`, together with the class-sum
locality mod 16.

## Next candidates

- **The P10 analogue for `k = 3`.** Look for an exact identity expressing `S_{pqr}` through class sums and
  smaller `S`. If one exists with power-of-2 coefficients that grow with `k`, the induction above becomes
  concrete.
- **Even `n`** (`2p`, `2pq`, twists of conductor 64). Rerun the table once the Birch sum for even `n`
  exists, using Tunnell's even forms, and test P1, P3 and P7.
- **Why the class sums are local.** Find the mechanism behind P9. It is probably a Hecke- or Gauss-sum
  averaging, and the mechanism *is* the proof of input 1.
- **The odd part `m`.** Compare it with `h(−n)` and `h(−2n)` (Sha structure). This is low priority for Lean.
