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
| P13 | **lifting identity**: for `d \| n`, `Σ_{(a,n)=1} (a/d) κ(4a/n) = ∏_{ℓ \| n/d} (−2(ℓ/d)) · S_d` (with `S_1 = 1`); e.g. `Σ κ(4a/p) = −2`, `Σ κ(4a/pq) = 4`, `Σ (a/p) κ(4a/pq) = −2(q/p) S_p` | 20 primes, 51 pairs | the Hecke relation (`a_ℓ(32a2) = 0`); explains P9–P10; *proved* for `n = p, pq` (`heckeK`, `lift_p`, `lift_pq_p`; `BSDHecke1–2`), general `n` open |
| P15 | Iskra triples `n < 12000`: `S_n ∈ {64i, 576i}`; the first Iskra quadruples (`n ≥ 161601`): `S_n ∈ 256·{1, 9, 25}` | 17 + 6 | consistent with P3 and P7 (from the Iskra agent) |
| P14 | **sum over squares**: with `Q_n = Σ_{(b,n)=1} κ(4b²/n)`, `S_p = Q_p + 2` and `S_pq = Q_pq − 4 + 2(q/p)(S_p − S_q)` | 20 primes, 60 pairs | follows from P13; *proved* (`S_eq_Q`, `QN_eq`) |
| P16 | **exact square-root identity**: `S_n = u_n·c(n)²`, `c(n) = (2B − A)/2 = ½ Σ_{x²+2y²+8z²=n} (−1)^z` = the `qⁿ` coefficient of `η(8z)η(16z)θ(2z)` (`= −t_n`), `u_n = 1, i` for `n ≡ 1, 3 (8)`, both sides 0 for `n ≡ 5, 7 (8)`; never sign −1 | 1213 odd squarefree `n < 3000` | Tunnell/Waldspurger; *kernel-checked* for all odd squarefree `n < 120` (`Th3h.idOk_*`); `c(n) = 0` for `n ≡ 5, 7 (8)` *proved* (`repA_repB_zero_mod8`) |
| P17 | **Fricke symmetry of κ**: `κ(4a/n) = κ(4a*/n)` when `32aa* ≡ −1 (mod n)`; hence `S_n = (−2/n) S_n`, so `S_n = 0` for every odd squarefree `n ≡ 5, 7 (8)` | 129 758 pairs, odd `n < 800` | *proved* for all `n` (`kappa_fricke`, `SK_fricke_zero`; `BSDFricke1–3`), via `Γ₀(2)⁺`-equivariance of κ along the nearest-integer Euclid algorithm — not a continued-fraction reversal, which fails |
| P18 | **linear formula for `c(n)`** (Shintani cycle integrals): `c(n)` is a signed sum of κ values `r_Q = κ(2(t − bu)/(au))` over `Γ₀(32)`-classes of forms `[a, b, c]`, `128 \| a`, of discriminant `16nm` (`m = 1, 3`), selected by the genus character `χ_{−4n}` and `c mod 4` (see `docs/theta_correspondence_plan.md`) | fitted on 238 `n`, then exact on 203 fresh `n` | new (numerical); proof needs an indefinite theta transformation + weight-3/2 Sturm bound |
| P19 | even `n`: `S_{2p} = 16·k²`, `k` odd, for all 110 primes `p ≡ 5 (8)` below 3000; `S_{2pq} = 64·k²`, `k` odd (91 pairs, `pq < 6000`); `p ≡ 3, 7 (8)` give 0 | 201 | the same shape as P7 with `4^k` replaced by `4^{k+1}`; from the even-`n` agent (`BSDeBirch2`: `S = Σ_{a<8m} χ₈χ_m(a)κ(4a/8m)`) |
| P20 | **Tunnell for even `n = 2m`**: `\|S_{2m}\| = (A − 2B)²` with `A = #{x²+4y²+8z² = m}`, `B = #{x²+4y²+32z² = m}` (`S_{2m}` real); both 0 for `m ≡ 3, 7 (8)` | all 244 odd squarefree `m < 600` | Tunnell's even-`n` formula, in the even-`n` Birch normalisation (no ¼, unlike P1) |
| P21 | **even `n` obeys the same laws**: with Monsky's even matrix `[[D₂, A+D₂], [Aᵀ+D₂, D₋₁]]` (the only candidate tested that satisfies 2-Selmer parity on all 609 `m < 1500`), for `n = 2m`: `s(n) = 0 ⟺ v₂(S_{2m}) = 2k + 2`; never below; `s(n) = 2 ⇒ S = 0` or `v₂ > 2k + 2`; `s(n)` odd `⟺ n ≡ 6, 14 (16)` `⇒ S = 0`; all primes `≡ 5 (8)` (the `2p`, `2pq`, … family) `⇒ s(n) = 0` | 610 even `n` (and the 1452 odd `n` again) | the 2-part of BSD for even `n`; the uniform target for the even families is `S_{2m}/4^{k+1}` odd |

## What follows

**The uniform target.** (For even `n` see P21: the same statement with `4^{k+1}`.) By P3 and P7, BSD for every family of products of primes ≡ 3 (mod 8) with
`s(n) = 0` reduces to a single parity statement: **`S_n / 4^k` is odd** (equivalently `v₂(A − 2B) = k + 1`).
For `k = 1` this is the proved `S_p ≡ 4i (mod 8)`. For `k = 2` it is `S_pq ≡ 16 (mod 32)`, the step that
blocked a uniform `BSD_Epq`.

**The class-sum route is circular (P13).** A class indicator is `∏(1 + vᵢ(a/pᵢ))/2`, so every class sum
is a signed combination of the partial sums in P13. That makes P9–P11 consequences of P13 plus the
congruences for `S_d`, `d | n`, including `d = n`. In particular `C₊₊ ≡ 5 (mod 8)` is *equivalent* to
`S_pq ≡ 16 (mod 32)`, not a reduction of it. What survives is the identity P13, which a uniform proof
needs anyway.

**The irreducible core is a sum over squares (P14).** With the smaller `S_d` known, the uniform target
becomes a congruence for `Q_n = Σ_b κ(4b²/n)` alone. For `n = p` this is `Q_p ≡ 4i − 2 (mod 32)`; mod 8
it is the proved `S_p ≡ 4i (mod 8)`. Sums over squares are where theta series and ternary forms enter.
This is the elementary face of Tunnell/Waldspurger, and by P1 `S_n` is the *square* `((A − 2B)/2)²`
(times a unit). Two routes follow:

- **R1, a direct 2-adic proof for `Q_n`.** The terms `κ(4b²/p) mod 8` take only the four values
  `3 ± 2i, 7 ± 2i` (seen for `p = 67`). A route would count the four classes 2-adically, but individual κ
  values are not local mod 8, so the counts need a mechanism of their own.
- **R2, a square-root formula.** Prove `S_n = u·((A(n) − 2B(n))/2)²` elementarily for this CM curve: a
  Rodriguez-Villegas–Zagier-type identity via theta series of `ℚ(i)`, with `Q_n` as the theta-lift. Then
  the 2-adic statement is about the linear count `A − 2B` of a ternary form, `v₂(A − 2B) = k + 1 ⟺ s(n) = 0`.
  That is a statement about quadratic forms, plausibly provable by genus theory and 2-adic orbit counting.
  The square-root identity is the hard part.

## Next candidates

- **The P10 analogue for `k = 3`.** Look for an exact identity expressing `S_{pqr}` through class sums and
  smaller `S`. If one exists with power-of-2 coefficients that grow with `k`, the induction above becomes
  concrete.
- **Even `n`** (`2p`, `2pq`, twists of conductor 64). Rerun the table once the Birch sum for even `n`
  exists, using Tunnell's even forms, and test P1, P3 and P7.
- **R2: outcome** (`docs/theta_correspondence_plan.md`). The square root *is* linear in κ (P18), via Shintani
  cycle integrals rather than class counts, so the remaining step is the quadratic identity `S_n = −¼(Σ r_Q)²`.
  That is Waldspurger / Gross–Kohnen–Zagier, and no finite mechanism is known, so it blocks for `n ≡ 1, 3 (8)`.
  The classes `n ≡ 5, 7 (8)` are feasible (P16 + P17).
- **R2 probe, first result: negative** (`scripts/explore/r2.py`). `t_n = (A − 2B)/2` is *not* a fixed
  linear combination of counts of reduced binary forms of discriminant `−cn` (`c ∈ {4, 8, 16, 32}`),
  bucketed by `(a, c) mod 4` or `mod 8`. Elimination over 𝔽_P was inconsistent in all 17 configurations,
  on 234 products of primes ≡ 3 (mod 8) and 502 general `n`. This is expected: `A − 2B` is the
  coefficient of a weight-3/2 *cusp* form, and class-number data only sees the Eisenstein part. The
  elementary square root is the signed count itself, `t_n = −½ Σ_{x²+2y²+8z²=n} (−1)^z`. So R2 *is* the
  identity `S_n = u·t_n²`: a modular-symbol sum equals the square of a theta coefficient. The natural proof
  is a constructive theta correspondence (Shimura lift / Rankin–Selberg with theta series of `ℚ(i)`).
  That is large, but it is built from the theta/Mellin machinery the repo already has choice-free.
- **Lean: P13.** The lifting identity is needed by any uniform proof. It is a Hecke relation on κ, provable
  from `kapO`'s recursion or from the Gauss-sum layer.
- **The odd part `m`.** Compare it with `h(−n)` and `h(−2n)` (Sha structure). This is low priority for Lean.

## Discovery loop: held-out and novelty steps (`scripts/explore/discover.py`)

Every candidate now goes through three gates:
1. **Fit.** Find the simplest exact formula on a training range: rational combinations of at most 3
   basis functions (`1, n, σ, φ, ψ, d, a_n, a⋆μ, a⋆μ⋆μ, χ₋₄, h(−4n), …`), or multiplicativity.
2. **Held-out.** The formula must hold on *every* n in a disjoint larger range, or it is rejected.
3. **Novelty.**
   - An automatic OEIS lookup of the sequence (trivial sequences skipped).
   - A literature search by hand, recorded as *known* / *reformulation* / *apparently new*.

First run on κ (train n < 500, held out 500 ≤ n < 1500):

| # | candidate | held-out | OEIS | literature | status |
|---|---|---|---|---|---|
| D1 | `Σ_{a<n} κ(4a/n) = (a⋆μ)(n)` for every odd `n` (so `= a_p − 1` at primes, `−1` for `p ≡ 3 (4)`) | 500/500 | no hit | **known**: the Hecke relation on modular symbols, `a_ℓ[r] = [ℓr] + Σ_{i<ℓ} [(r+i)/ℓ]`, at `r = 0`, iterated multiplicatively ([Stein, *Modular symbols*](https://wstein.org/books/modform/modform/modular_symbols.html); [Merel, arXiv math/0001021](https://arxiv.org/pdf/math/0001021)) | known, in our normalisation; generalises the proved `lift_p` (only `p ≡ 3 mod 4` so far) |
| D2 | `Σ_{(a,n)=1} κ(4a/n) = (a⋆μ⋆μ)(n)` for every odd `n` | 500/500 | no hit | follows from D1 by Möbius inversion over `gcd(a, n)` together with κ scaling (`kappa_scH`) | reformulation of D1 |
| D3 | multiplicativity of both sums on coprime odd factors | 521/521 | — | consequence of D1/D2 | — |
| D4 | `Σ_a \|κ(4a/n)\|²` and `Re Σ_a κ(4a/n)²`: **no** formula within the basis | — | — | second moments of modular symbols are not elementary in the literature either (Petridis–Risager; [Diamantis et al., arXiv 1905.10743](https://arxiv.org/pdf/1905.10743)) | negative; expected |

So the loop rediscovered a known theorem blind, and the novelty step labelled it known. That is the
calibration we wanted. A Lean consequence: D1 for primes `p ≡ 1 (mod 4)` is the Hecke relation with
`a_p ≠ 0`, which `heckeK` does not yet cover.

### Round 2: generated features and richer targets (`scripts/explore/discover2.py`)

**Features.** About 560 multiplicative functions, each a Dirichlet convolution of up to 3 primitives from
`{1, μ, id, idμ, χ₋₄, χ₈, χ₋₈ (and their μ-twists), a, aχ₈, aχ₋₄}`. Multiplicative targets are matched
against them on prime powers. Linear fits use library functions, `n×` library functions, simple terms,
and Tunnell's `(A−2B)²/4`.

**Targets.** Each sum runs over `a < n`, Re and Im separately, on odd `n` and on odd squarefree `n`:
character twists `χ₋₄(a), χ₈(a), χ₋₈(a), (a/n), (−1)^a`; the first moment `a·κ`; the Euclid-length
parity; sums over squares `κ(4c·a²/n)` for `c = 1, 2, 3`; the Fricke-type product `κ(4a/n)κ(4a⁻¹/n)`.

| # | survivor (held out on all `400 ≤ n < 1000`) | literature / status |
|---|---|---|
| D5 | `Re Σ (a/n)κ = ½(1 + χ₋₄(n))·(A−2B)²/4` and `Im Σ (a/n)κ = ½(1 − χ₋₄(n))·(A−2B)²/4` (odd squarefree `n`) | **Tunnell** (= P1 with its unit), rediscovered blind once `(A−2B)²/4` was a feature: calibration |
| D6 | `Re Σ a·κ(4a/n) = (n/2)((a⋆μ)(n) − 1)` | follows from D1 and `κ(−x) = conj κ(x)` (pair `a ↔ n−a`); elementary |
| D7 | `Re Σ (−1)^a κ = 1` | follows from `κ(−x) = conj κ(x)`; elementary |
| — | `Σ (−1)^{len} κ = −(a⋆μ)(n)` | **artifact**: the Euclid length of `(4a, n)` is always odd, so the weight is constant. The loop now flags constant weights (`DEGENERATE`) |

**No candidate within the generated features** (open targets, held for the next round):
- the character twists `Σ χ(a)κ` for `χ = χ₋₄, χ₈, χ₋₈`. These are presumably twisted central values `L(E ⊗ ψ, 1)`
  mixing the moduli `n` and 8, and would need Tunnell-type counts for other ternary forms as features;
- `Im Σ a·κ`, the genuine first moment;
- the sums over squares `Σ κ(4c·a²/n)`. By P14 these are the irreducible core of the uniform BSD problem;
- the product moment `Σ κ(4a/n)κ(4a⁻¹/n)`.

**Lessons recorded in the loop.**
1. *Degeneracy check*: flag weights constant on the domain (caught the Euclid-length artifact).
2. *Rank-deficient windows*: a fast fitting window can miss a sparse feature; retry other windows (bug
   found and fixed while calibrating on Tunnell).
3. *OEIS false positives*: sparse sequences (mostly zeros) match unrelated theta series on their first
   terms, so OEIS hits on sparse data are not evidence.
4. *Domain matters*: Tunnell's formula only appears on squarefree `n`.

### Round 3: generated ternary-form features (`scripts/explore/discover3.py`)
**Features.** Theta counts `r_Q(n)` for every diagonal ternary form `Q = ax² + by² + cz²`, with
`a ≤ b ≤ c` in `{1, 2, 3, 4, 6, 8, 12, 16, 24, 32}` and at least one coefficient odd. That gives 100
forms with distinct counts on odd `n`, plus the base `{1, a_n, (a⋆μ)(n)}`.

**Shapes.** Linear (≤ 2 features, or 2 base features + 1 form); `c·r_Q²`; and the Tunnell/Waldspurger
shape `c₁r_{Q₁}² + c₂r_{Q₁}r_{Q₂} + c₃r_{Q₂}²`. The quadratic shape is tried only when the target
passes a **square-class prefilter**: all nonzero values have the same sign and are rational squares of
each other. Domains are odd squarefree `n` in one class mod 8, so the units are constant.
Training uses `n < 350`, held-out data `350 ≤ n < 900`.

| # | survivor | literature / status |
|---|---|---|
| D8 | `Σ (a/n)κ = (r₃(n)/6 − r_{1,2,32}(n))²` for `n ≡ 1 (8)` (real part) and `(r₃(n)/4 − r_{1,2,32}(n))²` for `n ≡ 3 (8)` (imaginary part); `0` for `n ≡ 5, 7 (8)` | **Tunnell again**, in a different but equivalent form: blind calibration with ~5000 quadratic candidates per domain |
| D8′ | `#{x² + 2y² + 8z² = n} = r₃(n)/3` (`n ≡ 1 (8)`), `= r₃(n)/2` (`n ≡ 3 (8)`): checked on every odd `n < 3000` | elementary. Mod 8 forces the parity pattern of `(x, y, z)`, and `y ↦ 2w` gives `x² + 8w² + 8z²`, a rotation of `r₃` restricted to one odd coordinate |
| D9 | `Im Σ κ(4a/n)κ(4a⁻¹/n) = 0` | elementary: conjugate, use `κ(−x) = conj κ(x)`, `(−a)⁻¹ = −a⁻¹`, and reindex `a ↦ n − a` |

**Negative results.** No candidate fits any of these:
- the twists `Σ χ(a)κ` for `χ = χ₋₄, χ₈, χ₋₈`;
- `Σ a·κ`;
- `Σ κ(4a²/n)`, `Σ κ(12a²/n)`;
- `Re Σ κ(4a/n)κ(4a⁻¹/n)`.

None of these targets is in a square class on any class mod 8, so **no single Waldspurger-type formula
(a constant times a square) exists for them**. This tells us something:
- **The χ-twists:** the weight `χ(a)` on `0 ≤ a < n` is not periodic mod `n`, so these sums are not
  twisted `L`-values of a single form. They are incomplete sums, and no closed formula is expected.
  **Retire them.**
- **The sums over squares `Q_n`:** they are square-class on primes. For example `Im Q_p = 4·□` for
  `p ≡ 3 (8)`, and on primes `p ≡ 5 (8)` with `p = x² + y²`, `x ≡ 3 (4)`, we get `Re Q_p = 2x − 1`. On
  composite `n` the square class breaks, as P14 predicts: `Q_n` is a divisor sum of lifted `S_d`. So the
  next shape to try for `Q_n` is `Σ_{d|n} (unit)·(Tunnell square of d)`, not a single square. This is
  exactly the Hecke/`QN_eq` structure, so it is a calibration rather than a discovery target.

**Lessons.**
5. *The square-class prefilter* is the right gate for Waldspurger-shaped searches. It is cheap, it
   kills ~95% of the targets before the quadratic search, and it explains *why* there is no formula.
6. *Equivalent rediscovery*: the loop found Tunnell in a basis we didn't give it (`r₃` instead of
   `x² + 2y² + 8z²`). Candidates should be reduced modulo the known linear relations among theta
   series before novelty is claimed.

### Round 4: the 2-adic excess `v₂(S_n) − 2k` (`scripts/explore/sha2.py`)
By BSD, for odd squarefree `n` with `k` prime factors and `S_n ≠ 0`, the excess `e(n) = v₂(S_n) − 2k`
should be `v₂ |Ш(E_n)|`. The Tamagawa factors account for the `4^k`. Our rank-0 results use only
`e = 0`, so this round asks what decides `e` beyond that. Data: odd squarefree `n ≡ 1, 3 (8)` below
4000, and primes `p ≡ 1 (8)` below 20000.

| `n mod 8` | Selmer rank `s` | `S = 0` | `e = 0` | `e = 2` | `e = 4` | `e = 6` |
|---|---|---|---|---|---|---|
| 1 | 0 | — | 126 | — | — | — |
| 1 | 2 | 78 | — | 136 | 51 | 7 |
| 1 | 4 | 2 | — | — | 1 | — |
| 3 | 0 | — | 287 | — | — | — |
| 3 | 2 | 47 | — | 54 | 17 | — |

| # | finding | literature / status |
|---|---|---|
| D10 | `e(n)` is always even, and `e(n) ≥ s` whenever `S_n ≠ 0`; `s = 0 ⟹ e = 0` | consistent with `|Ш|` a square and `Ш[2] ≅ (ℤ/2)^s` for rank 0 (Cassels); `s = 0 ⟹ e = 0` is P2 |
| D11 | **for primes `p ≡ 1 (8)`: `p ≠ x² + 32y²` ⟹ `e(p) = 2` exactly** (285/285 primes below 20000). Equivalent forms found in the data: `(2/p)₄ ≠ (−1)^{(p−1)/8}`; `p = a² + b²` with `a + b ≢ ±1 (8)` | **known**: `p = x² + 32y² ⟺ ((1+i)/p)₄ = 1`, and `((1+i)/p)₄ = −1` ⟹ `p` non-congruent (Bastien; Tunnell; Hemenway's `(a+b)² ≡ 9 (16)` form; see Evink, arXiv:2105.01450). `Ш[2^∞] ≅ (ℤ/2)²` is the Cassels-pairing (Li–Tian type) criterion. Rediscovered blind |
| D12 | inside the branch `p = x² + 32y²`, the outcome (`S = 0` 27%, `e = 4` 50%, `e = 6` 21%, `e = 8` 1.5%) is **not** decided by `p mod 32`, by `(2/p)₈`, or by `x, y, a, b` mod 16 | consistent with the random-matrix (Swinnerton-Dyer / Kane / Smith) heuristics for 4-Selmer: the next level is "random". **Stop searching here** |
| D13 | for `n = pq` with `s = 2`, single quartic-symbol conjunctions only cut sub-families (largest exact rule covers 33/232) | the uniform rule is a rank condition on a matrix of quartic symbols (Tian–Yuan–Zhang 2017; Smith). A data search for monomial rules is the wrong shape |

**Next proving target suggested by D11.** In Lean, prove `v₂(S_p) = 4` for primes `p ≡ 1 (8)` with
`p ≠ x² + 32y²`: a 2-adic congruence for the Birch sum, like `SN` mod 32 for pq. This gives
`L(E_p, 1) ≠ 0`. With a second descent showing rank 0 (Bastien's argument, elementary but
long), it would give **BSD for a family of primes with Selmer rank 2** (non-trivial `Ш`). That
would be the first family where `Ш[2] ≠ 0`.

### Round 5: toward `v₂(S_p) = 4` for `p ≢ x² + 32y²` (the proof route)
- **κ mod 8 is not local.** `κ(4a/p) mod 4` is a table on `(a mod 8, p mod 8)` (`kap_mod4`), which is
  what proves `Im S_p ≡ 4 (mod 8)` for `p ≡ 3 (8)` (`BSDpMod8`). Mod 8 there is **no** such table:
  - no table on `(a, p) mod 2^m` for any `m ≤ 8`;
  - not even with the number of recursion steps or the sum of its partial quotients mod 8 added.
  So `S_p mod 32` cannot be computed termwise from residues; it needs a global input.
- **D14: `S_p ≡ 4·h(−4p) (mod 32)` for every prime `p ≡ 1 (8)`.** Trained on `p < 3000`; held out on all
  240 primes `3000 < p < 12000` with 0 failures. It **fails** mod 64 (129/240), so mod 32 is exact.
  A congruence search found it with three unknown coefficients
  (`α h(−4p) + β h(−8p) + γ`): the only solutions are `α ≡ 4 (mod 8)`, `β ≡ 0`, `γ ≡ 0`.
  Status: congruences between `L(E_n, 1)` and class numbers mod powers of 2 are in the style of
  Zhao and of Tian–Yuan–Zhang. **Literature check pending; treat as known-type, not yet located.**
- **Consequence (route).** By Barrucand–Cohn, `8 ∣ h(−4p) ⟺ p = x² + 32y²` (for `p ≡ 1 (8)`; also
  `4 ∣ h(−4p)` always, by genus theory). With D14 this gives exactly D11:
  `p ≠ x² + 32y² ⟹ S_p ≡ 16 (mod 32) ⟹ v₂(S_p) = 4`.

**Proof plan.**
- **(A) D14 in Lean, choice-free:** `S_p ≡ 4·h(−4p) (mod 32)`. Two candidate routes:
  - via an elementary formula for `h(−4p)` as a Legendre-symbol sum
    (`h(−4p) = Σ_{0<a<p/2} (a/p)`-type, Dirichlet) and a matching formula for `κ mod 8`
    (table + 4·(global correction));
  - via the Hecke structure (`BSDHecke*`).

  Identifying the global correction term is the first concrete sub-target.
- **(B) Barrucand–Cohn, choice-free:** `h(−4p) ≡ 4 (mod 8)` for `p ≡ 1 (8)`, `p ≠ x² + 32y²`. This is
  classical: Rédei 4-rank plus a quartic-symbol computation, or Hasse's elementary proof. It needs
  reduced forms of discriminant `−4p`, which can be enumerated.
- **(C) The bridge:** `v₂(S_p) = 4 ⟹ S_p ≠ 0 ⟹ L(E_p, 1) ≠ 0`, through the existing prime-`p` Birch
  machinery (`BSDpBirch`, `Audit/BridgeBSDpL`).
