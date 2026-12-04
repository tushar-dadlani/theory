# L4 scoping: a 2-adic route to `v₂(S_p) = 4` that avoids the theta correspondence

**Status (2026-12-03):** scoping note. It covers research and numerics only: no Lean was written, and no
Lean build was run. Every claim is tagged with one of these marks:

- *literature*: with a reference, and *read* when I read the text;
- *numerical*: with the range tested;
- *unverified*: I could not check it, usually because the paper is paywalled.

The scripts are in `scripts/explore/l4/` (§6). `lam.py`, `zhao2.py` and `big.py` write `.pkl` result files
(not committed); the `an*.py` checks take those files as arguments, so run the generators first.

Background: `docs/theta_correspondence_plan.md` §3 (L4) and `docs/conjectures.md` ("What C1 is").

## 0. Summary

- **Zhao's method proves exactly our target, and it uses no Waldspurger formula.**
  - The result is Zhao, *A criterion for elliptic curves with second lowest 2-power in L(1)*, Math. Proc.
    Camb. Phil. Soc. 131 (2001). Rhoades (arXiv:0706.4344, Thm 6.4) quotes it as Theorem 1.
  - Statement: for `n = p₁⋯p_k` with every `p_i ≡ 1 (8)`, `ord₂(L(E_n,1)/Ω_n) ≥ 2k`, with **equality iff
    `δ(n)` is odd and the graph `G(n)` is odd**.
  - For `k = 1` the graph condition is empty. So the theorem says `ord₂ = 2` (in our normalisation,
    **`v₂(S_p) = 4`**) iff `δ(p) = 1` iff `p ≠ x² + 32y²`.
  - That is precisely D11 / the target of C1. *literature, quoted second-hand; Zhao's papers themselves are
    paywalled and unread.*
- **The method is "classical".** It uses three ingredients:
  - Hecke's formula for `L(ψ̄χ, 1)` as a sum of Kronecker–Eisenstein values `E₁*(β/g)` at torsion points of
    `ℂ/ℤ[i]`;
  - an averaging over the twists by the **Gaussian** divisors `{1, π, π̄, p}` of `p`, which is plain
    character orthogonality;
  - **2-adic integrality** of the resulting partial traces, from Weierstrass `℘`/`ζ` values at torsion
    points.

  There is no Waldspurger, Gross–Zagier, Siegel–Weil or Iwasawa theory. *literature, read in
  Coates–Kim–Liang–Zhao arXiv:1303.5218 §§2–4, which reproves the method in the good-reduction-at-2
  setting.*
- **What we verified numerically in our normalisation.** The reduction of `v₂(S_p) = 4` to two
  integrality statements (I1) and (I2) plus a finite local check holds on **all 1029 primes
  `p ≡ 1 (8)` below 40000**, with 0 failures. The range `[20000, 40000)` was held out (§3).
- **Why this escapes the "κ mod 8 is not local" obstruction.** The 2-adic information is local in the
  **Gaussian prime `π`**, not in rational residues `a mod 2^m`.
  - `δ(p) = 1 ⟺ ord₂(π − 1) = 2` for the primary `π ≡ 1 (4)`.
  - The rational analogue of the averaging is vacuous (§3.5).
- **Lean cost.** The route needs CM machinery that the repo does not have: Hecke's `E₁*` formula, and
  algebraicity and 2-integrality of `℘` at torsion points. The estimate is 12–30 kloc, at high risk. That is
  large, but it is finite and Waldspurger-free, which L4 is not.

## 1. Target statements

All of these are for primes `p ≡ 1 (mod 8)`, with `S_p = Σ_{0<a<p} (a/p) κ(4a/p) ∈ ℤ`.

- **(T1) [what the Lean chain needs].** `p ≠ x² + 32y² ⟹ v₂(S_p) = 4`.
  - Then `S_p ≠ 0`, so `L(E_p, 1) ≠ 0` via `BSDpV2Chain` (in that file the hypothesis is C1).
  - Equivalent forms of the hypothesis (*proved classically; numerical* `p < 40000`):
    - `δ(p) = 1`, where `δ(p) = 1` iff [`p ≡ 1 (16)` and `(2/p)₄ = −1`] or [`p ≡ 9 (16)` and `(2/p)₄ = 1`];
    - `p = a² + b²` with `a + b ≢ ±1 (8)`;
    - **`ord₂(π − 1) = 2`**, where `π = a + bi ≡ 1 (mod 4)` is the primary prime above `p`.
- **(T1′) [weaker, also sufficient].** Any uniform statement of the form `δ(p) = 1 ⟹ S_p ≢ 0 (mod 32)`.
- **(T2) [Zhao's full statement].** `v₂(S_n) ≥ 2k + 2` for `n = p₁⋯p_k` with every `p_i ≡ 1 (8)`, with
  equality iff `δ(n) = Σ δ(p_i)` is odd and `G(n)` is odd.
  - `G(n)` is the graph on `{p_i}` with an edge iff `(p_i/p_j) = −1`. It is "odd" iff its Laplacian over
    `𝔽₂` has rank `k − 1`.

**Normalisation.** Tunnell's formula `L(E_n,1) = ϖ (A−2B)²/(16√n)`, with `ϖ = 2.62205755…`, gives
`S_n = 4·L(E_n,1)·√n/ϖ`. In Rhoades's notation `Ω_n = ϖ/√n`, this is `S_n = 4 L/Ω_n`, so Zhao's `2k`
corresponds to our `v₂(S_n) = 2k + 2`.

*Caveat:* Rhoades also restates Zhao 1997, Thm 2 (`n ≡ 3 (8)`, one prime `≡ 3 (8)`: `ord₂ ≥ 2m − 1`). For
`m = 1` this does **not** match the Tunnell normalisation, where `L/Ω_p` is an odd square. So at least one
of the restated normalisations differs. This is *unverified*, and it does not affect the `p ≡ 1 (8)`
statement, whose criterion we checked directly (§3.4).

## 2. Route Z: Zhao's averaging, transcribed

### 2.1 The ingredients (*literature, read: CKLZ arXiv:1303.5218 Prop. 2, Thm 3, §3*)

Setup:

- `E: y² = x³ − x` has CM by `O = ℤ[i]`.
- `ψ((α)) = α` for `α ≡ 1 (mod 2+2i)`, so the conductor is `(1+i)³`.
- `χ` is a finite-order character mod `𝔠`, with `(𝔠, 2) = 1`, and `g = (2+2i)·c`.

1. **Hecke/Kronecker.** With `E₁*(z) = ζ(z) − π z̄` the Kronecker–Eisenstein series of `ℤ[i]` (whose
   value at `s = 1` is defined by Hecke's continuation),

       L_S(ψ̄χ, 1) = (1/g) Σ_{β mod g, β ≡ 1 (2+2i)} χ(β) · E₁*(β/g).

   Here `S` is the set of primes dividing `g`.
2. **Averaging.** For `M ∈ {1, π, π̄, p}`, with `p = ππ̄`:

       Σ_M L_S(ψ̄χ_M, 1) = 4·Ψ₊₊,      Ψ₊₊ = (1/g) Σ_{β ∈ H} E₁*(β/g),
       H = {β : (β/π)₂ = (β/π̄)₂ = 1}.

   This is only orthogonality of the characters `χ_π`, `χ_π̄`. The partial trace `Ψ₊₊` lies in
   `J = K(√π, √π̄)`.
3. **Integrality.** `E₁*` at a torsion point of exact order `m` equals `m⁻¹ Σ ±(℘((k+1)w) + ℘(kw) +
   ℘(w))^{1/2}` (CKLZ Cor. 11, after Swinnerton-Dyer). This uses the classical addition formulas for `ζ`
   and `℘`.
   - With good reduction at 2 and `m` odd, every `℘` value is 2-integral, which gives `ord₂(Ψ) ≥ 0`.
   - For `ℚ(i)`, `E` has bad (additive) reduction at 2 and `ψ(𝔭) = ζπ` with `ζ ∈ μ₄`. Zhao's 1997–2005
     papers handle this case with extra work. *Unverified (paywalled): the exact `ℚ(i)` integrality lemma.*
4. **Induction.** Divide the averaged sum by `2^k` and remove the proper divisors using the inductive
   bound and the Euler factors `1 − ψ̄χ(𝔭)/N𝔭`, which are `≡ 0 (mod 2)` for `π ≡ 1 (4)`. The *exact*
   ("second lowest") criterion needs the next 2-adic digit of each term. This is where `δ(p)` enters.

**Analytic inputs, complete list:**

- (a) `L(E_p/ℚ, s) = L(ψ̄χ_p, s)`. This is Deuring. The repo has the coefficient form as
  `BSDThetaCoeff.aN_W32_eq`, and the Birch-sum identification of `L(E_p, 1)`.
- (b) Hecke's formula 1 for `L(ψ̄χ, 1)`: absolute convergence for `Re s > 3/2`, continuation to `s = 1`,
  and the identity `E₁* = ζ − π z̄`.
- (c) Algebraicity of `E₁*` at torsion points, together with the period normalisation. For the
  `K`-rationality of the normalised values one also needs the CM main theorem
  (`E₁*(ψ(𝔟)Ω/g)^{σ_𝔟}` Galois equivariance). For integrality alone one needs only that the individual
  `℘` values are integral algebraic numbers.

Nothing else is needed. In particular no half-integral weight form, no Shimura lift and no Waldspurger
formula. CKLZ call it "rather elementary". CLTZ (arXiv:1312.3884, §§6–7) give both a Zhao proof and a
Waldspurger proof for `X₀(49)`, and remark that the Waldspurger version gives sharper bounds in their
setting.

### 2.2 Our-language translation and the reduction (*numerical*, new bookkeeping)

Set `s = √π` (principal value), `t = √p/s`, so that `t² = π̄` and `st = √p`. All quantities below are
normalised by `4/ϖ`:

- `λ_π = 4·L(ψ̄χ_π, 1)·√π/ϖ`. This is the central value of the **Gaussian** twist (primitive, conductor
  `(2+2i)π`). It is **not** a rational Birch sum.
- `Y′ = 8√π·Ψ′₊/ϖ = (π−1)s/π + λ_π` is the one-prime partial trace, with `g′ = (2+2i)π`.
- `Y₁ = 16√p·Ψ₊₊/ϖ` is the two-prime partial trace, with `g = (2+2i)p`.

**The core identity** (the averaging, with Euler factors made explicit; *numerical*, exact to `10⁻⁶`
against direct coset sums for `p < 420`):

    S_p = Y₁ − (p + 1 − a_p)·st/p − λ_π·(π̄ − 1)·t/π̄ − λ̄_π·(π − 1)·s/π,       a_p = 2 Re π.

It expresses the rational Birch sum as a partial Eisenstein trace minus Euler-corrected Gaussian twist
values, inside `J = ℚ(i, √π, √π̄)`.

**Reduction.** `δ(p) = 1 ⟹ v₂(S_p) = 4` follows from three facts:

- **(I2) one-prime integrality:** every conjugate of `Y′` has `ord₂ ≥ 5/2`.
  - It gives **`ord₂(λ_π) = 2 ⟺ ord₂(π − 1) = 2 ⟺ δ(p) = 1`**, since `λ_π = Y′ − (π−1)s/π`, `s` is a unit
    and `λ_π ∈ ℤ[i]`.
- **(I1) two-prime integrality:** every conjugate of `Y₁` has `ord₂ ≥ 5`.
- **(L) local identity:** if `ord₂(π − 1) = 2` and `λ ≡ 4u (mod 8)` with `u ∈ {1, i}`, then
  `16 + (p+1−a_p)st/p + λ(π̄−1)t/π̄ + λ̄(π−1)s/π ≡ 0 (mod 32·O_J)`.
  - This depends only on `π mod 2^k`, so it is a finite check.

Proof of the reduction: subtract (L) from the core identity and use (I1). The difference
`(λ_π − 4u)(π̄ − 1)` has `ord₂ ≥ 3 + 2`. So `S_p ≡ 16 (mod 32)`.

For `δ(p) = 0` the same argument gives `S_p ≡ 0 (mod 32)`, which matches C1, since `8 ∣ h(−4p)` there.

**Weakest sufficient statement.** (I1) for all `p ≡ 1 (8)`, together with the `δ = 1` half of (I2), i.e.
`ord₂(λ_π) = 2` whenever `ord₂(π−1) = 2`.

- (I2) is the "lowest 2-power" criterion for a **single Gaussian prime** twist, of Zhao 1997/2003 type.
- (I1) is the two-prime averaging step.
- Both are statements about sums of `E₁*` over subgroups of `(ℤ[i]/g)ˣ`.

## 3. Numerical results

Every quantity is computed from scratch:

- `E₁*` via `θ₁` at `τ = i`, which was checked for periodicity, `i`-equivariance and the `1/z` pole;
- `L(32a, 1) = 0.6555143885730` is reproduced;
- the exact algebra in `J` uses `Fraction` arithmetic (Newton polygons of characteristic polynomials over
  `ℚ(i)`).

| # | check | range | result |
|---|---|---|---|
| 3.1 | `4·L(ψ̄χ_p,1)·√p/ϖ = S_p`, via the Eisenstein sum over `(ℤ[i]/(2+2i)p)` | 17 primes `p ≡ 1 (8)`, `p < 420` | exact, err `< 10⁻¹²` |
| 3.2 | core identity of §2.2, formula vs direct coset sums `Ψ_{±±}` | the same 17 primes | agree to 6 decimals |
| 3.3a | `λ_π ∈ ℤ[i]`, and `ord₂ λ_π = 2 ⟺ δ = 1` (`≥ 3` otherwise) | 1029 primes `< 40000` | 0 failures (rounding err `< 2·10⁻¹⁰`) |
| 3.3a′ | finer shape: `δ = 1 ⟹ λ_π ∈ 4i·(odd)`; `δ = 0 ⟹ λ_π ∈ 8ℤ` (36 zeros) | 556 primes `< 20000` | 0 failures |
| 3.3b | (I2) `ord₂(Y′) ≥ 5/2`, all conjugates; equality occurs (277/556 `< 20000`), so the bound is sharp | 1029 primes `< 40000` | 0 failures |
| 3.3c | (I1) `ord₂(Y₁) ≥ 5`, all conjugates (exact characteristic polynomial); equality occurs (sharp) | 1029 primes `< 40000` | 0 failures |
| 3.3d | (L) the local identity, with `λ` replaced by `4`, and separately by `4i` | all 285 `δ = 1` primes `< 20000` | holds |
| 3.4 | `v₂(S_p) = 4 ⟺ δ(p) = 1` | 1029 primes `< 40000` (`[20000, 40000)` held out) | 0 failures |
| 3.4′ | Zhao (T2): `v₂(S_n) ≥ 2k+2`, `=` iff `δ(n)` odd and `G(n)` odd | 256 `n = pq < 60000`, 31 `n = pqr < 300000`, all `p_i ≡ 1 (8)` | 0 violations |
| 3.5 | rational averaging: `Σ_{a=1}^{p−1} κ(4a/p) = a_p − 2`, so `S_p = 2T_p − (a_p − 2)` with `T_p = Σ_{(a/p)=1} κ(4a/p)` | primes `< 6000` | identity holds; **no 2-adic gain** (`T_p mod 16` carries the same information as `S_p mod 32`) |
| 3.6 | Guo–Ye–Yin square formula (§4.3) against `S_n` | 133 squarefree `n < 1200`, all `p ∣ n` with `p ≡ 1 (4)` | 0 mismatches |

**Reading of the results.**

- (I1) and (I2) are tight, and they are exactly what the reduction needs.
- 3.5 shows why every rational, modular-symbol-only approach (this repo's κ calculus, Birch's lemma,
  Shu–Zhai) stops at the lowest 2-power: averaging over rational characters gives back the same unknown.
- The gain in Zhao's method comes from splitting `p = ππ̄` and from the 2-adic integrality of Eisenstein
  values in ray-class fields of `ℚ(i)`.

## 4. Other routes (one paragraph each, with a rating)

### 4.1 Eisenstein congruence for the Birch sum (E1). Rating: **poor**.

E1 says that `32a2 ≡ ½(E(1,1) + E(χ₋₄,χ₋₄))` coefficientwise mod 8, and no single Eisenstein series
works mod 8 (`conjectures.md`).

- A Stevens/Vatsal-style congruence of modular symbols would give the twisted sum `S_p` only modulo the
  congruence modulus, i.e. mod 8 at best. Even that needs care with the Eisenstein ideal and the period
  normalisation.
- (T1) needs mod 32, so two binary digits are missing. Nothing suggests the congruence improves on the
  `(a/p)`-twisted sum.
- It could reprove the lowest-power facts already in the repo, but not (T1).

### 4.2 Monsky matrix / Heath-Brown 2-Selmer, plus parity. Rating: **not a route to `L ≠ 0`**.

These give `s(E_p) = 2` and the Cassels–Tate structure (Li–Tian: `Ш[2^∞] ≅ (ℤ/2)²` when `δ = 1`), which
is algebraic.

- Parity only fixes the parity of the rank.
- Going from rank 0 to `L(E,1) ≠ 0` is a *converse theorem* (Skinner–Urban, Zhang, Burungale–Tian), which
  is Iwasawa-theoretic and far heavier than Waldspurger.
- These results are useful for the *BSD* half (rank 0 via Bastien's second descent), not for (T1).

### 4.3 Rodriguez-Villegas–Zagier / Guo–Ye–Yin square formula. Rating: **medium for "square", low for 2-adic**.

Guo–Ye–Yin (arXiv:2505.13133, Thm 1.1; *read*): for squarefree `n` with every prime `≡ 1 (4)`,

    L(E_n, 1) = π·|θ_{χ_n}(τ_n)|² / (4√2·n),      θ_χ(τ) = Σ_k χ(k) e^{2πik²τ},   τ_n = (b+i)/(2n²),   b² ≡ −1 (n²).

*Numerically confirmed* on 133 `n` (check 3.6).

- The proof uses Hecke's Eisenstein formula, Kronecker's limit formula and the RVZ "factorization lemma".
  It is **Waldspurger-free**, and it covers exactly our primes.
- It gives `S_p = |ϑ_p|²` with `ϑ_p` an algebraic CM theta value. So `v₂(S_p) = 4 ⟺ v₂(ϑ_p) = 2`, but it
  says nothing about that valuation.
- Its analytic input overlaps heavily with route Z (Hecke/Kronecker). If route Z is built, GYY is a cheap
  corollary that supplies the "square" structure.

### 4.4 Sturm bounds. Rating: **poor (circular)**.

- A Sturm-bound proof of "Tunnell mod 32" needs `S_n` already identified as the coefficient of a weight-3/2
  form. That identification *is* L4 (Shimura/Waldspurger).
- A Sturm bound for weight 3/2 on `Γ₀(128)` is also missing from the repo.

### 4.5 Birch's lemma / Shu–Zhai / CLTZ "generalized Birch lemma". Rating: **lowest power only**.

These are modular-symbol arguments of exactly our kind: Manin's `|E(𝔽_q)| L(E,1) = Σ_k ⟨{0, k/q}, f⟩` plus
`a_q mod 4` (Shu–Zhai arXiv:2102.11808 §2, *read*).

- They need `E[2](ℚ)` cyclic, which `E_n` violates.
- They reach the lowest 2-power, which is our existing `BSDpMod8` result for `p ≡ 3 (8)`. Check 3.5 shows
  why they cannot reach the second-lowest power.

### 4.6 Waldspurger / Tian–Yuan–Zhang genus periods. Rating: **infeasible constructively** (as in the plan's §4).

TYZ (arXiv:1411.4728) and Wang (Sci. China 2016) obtain the `δ`-criterion through explicit
Waldspurger/Gross formulas.

## 5. Lean estimate and recommendation

### Route Z decomposed

| piece | content | estimate | risk |
|---|---|---|---|
| Z0 | (L): finite local identity in `J`, as a statement about `π mod 2^k` (via norms or characteristic-polynomial coefficients over `ℤ[i]`), `decide`-able | 0.3–0.8 kloc | low |
| Z1 | Hecke's formula: `L(ψ̄χ, 1) = g⁻¹ Σ χ(β) E₁*(β/g)` for Gaussian characters `χ`, plus the match with `S_p`. Builds on `BSDThetaCoeff` (ψ, Hecke relations), the Mellin/theta machinery and `BSDpBirch` | 3–6 kloc | medium |
| Z2 | `λ_π ∈ ℤ[i]` and the algebraicity of the partial traces: `℘`, `ζ` at torsion points of `y² = x³ − x`, division values over `ℤ[i]`, and enough CM Galois equivariance for the `K`-rationality | 5–15 kloc | high |
| Z3 | (I1), (I2): Zhao's 2-adic integrality for `ℚ(i)` (bad reduction at 2, `μ₄`). The exact lemma is unknown to us, because the paper is paywalled | 3–8 kloc after Z2 | high |
| — | total | **12–30 kloc** | high, but no unknown *mathematics*: every step is classical and finite |

Compared with L4: Waldspurger has no constructive route in sight (`theta_correspondence_plan.md` §4). Route Z
replaces it with 19th-century CM analysis and a 2-adic integrality argument. It is the only route found that
reaches the *second-lowest* 2-power without the theta correspondence.

### Single best next concrete step

**Get Zhao 1997 (MPCPS 121, 385–400) and Zhao 2001 (MPCPS 131), and extract the exact `ℚ(i)` integrality
lemma(s) behind (I1)/(I2).** Then decide by experiment whether that integrality is *termwise* or needs
Galois structure:

- **termwise** means the individual `16√p·E₁*(β/g)/(gϖ)` values are 2-integral after pairing `β ↔ iβ`;
- the alternative is that it genuinely needs the partial-trace (Galois) structure.

This decides whether Z2 needs the CM main theorem or only integrality of division values, which is the
difference between the low and the high end of the estimate. The code in `scripts/explore/l4/` (`lam.py`, `zhao2.py`,
`jalg.py`) already computes all the relevant sums, so the probe is about a day of work.

The cheapest Lean warm-up that is useful either way is **Z0**, the local identity (L), stated with `π`
as a parameter.

## 6. Scripts (`scripts/explore/l4/`)

| file | content |
|---|---|
| `eis.py` | `E₁*(z, ℤ[i]) = 2πi Im z + π θ₁′/θ₁(πz)` |
| `zhao.py`, `zhao2.py` | Eisenstein sums over `(ℤ[i]/(2+2i)p)` and the coset sums `Ψ_{±±}` |
| `lam.py` | `λ_π` and `Y′` by an `O(p)` sum |
| `gq.py`, `jalg.py` | exact `ℚ(i)` and `J` arithmetic, characteristic polynomials and Newton polygons |
| `an4.py`–`an7.py`, `big.py` | checks 3.3–3.4 |
| `comp.py` | check 3.4′ |
| `rat.py` | check 3.5 |
| `gyy.py` | check 3.6 |

## References

- C. Zhao, *A criterion for elliptic curves with lowest 2-power in L(1)*, MPCPS 121 (1997) 385–400.
  Cambridge: https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/criterion-for-elliptic-curves-with-lowest-2power-in-l1/42608A963959B94A3AF1F34CB136144C
  (paywalled, unread).
- C. Zhao, *… second lowest 2-power in L(1)*, MPCPS 131 (2001) 385–404; *… lowest 2-power (II)*, MPCPS 134
  (2003) 407–420 (https://doi.org/10.1017/S0305004102006436); *… second lowest (II/III)*, Acta Math.
  Sinica 21 (2005) 961–976. All paywalled and unread; bibliographies disagree on the numbering.
- J. Coates, M. Kim, Z. Liang, C. Zhao, *On the 2-part of BSD for elliptic curves with CM*,
  https://arxiv.org/abs/1303.5218 (read §§1–4: the method in full, for good reduction at 2).
- J. Coates, Y. Li, Y. Tian, S. Zhai, *Quadratic twists of elliptic curves*, https://arxiv.org/abs/1312.3884
  (§6 Zhao's method, §7 Waldspurger, for `X₀(49)`).
- R. C. Rhoades, *2-Selmer groups and the BSD conjecture for the congruent number curves*,
  https://arxiv.org/abs/0706.4344 (§6 restates Zhao's theorems, with `δ(n)` and `G(n)`).
- X. Guo, D. Ye, H. Yin, *Central L values of congruent number elliptic curves*,
  https://arxiv.org/abs/2505.13133.
- J. Shu, S. Zhai, *Generalized Birch lemma and the 2-part of BSD*, https://arxiv.org/abs/2102.11808.
- Y. Tian, X. Yuan, S. Zhang, *Genus periods, genus points and congruent number problem*,
  https://arxiv.org/abs/1411.4728.
- Z. Wang, *Congruent elliptic curves with non-trivial Shafarevich–Tate groups* (Sci. China Math. 2016);
  distribution part: https://arxiv.org/abs/1511.03813.
- Kezuka and Kezuka–Li (Doc. Math. 25 (2020) 2115–2147) generalise Zhao's method 3-adically. Not used
  here.

## 7. Integrality probe (2026-12-03)

**Question (§5).** Is the 2-integrality behind (I1)/(I2) *termwise* (single Eisenstein values, or sums
over a small explicit orbit), or does it only appear for the full partial trace? This decides whether
Z2/Z3 need the CM main theorem.

**Verdict.**

- **(I2): small group.** The sums over `μ₄`-orbits already satisfy the bound. The reason is an elementary
  lemma about odd-order torsion on `y² = x³ − x` (Lemma A below), which needs no Galois theory.
- **(I1): full partial trace only.** Singletons, `±` pairs, `μ₄`-orbits, `μ₄ × μ₄`, complex-conjugate
  pairs, and `H ∩ D` (with `D` the decomposition group at 2) all fail. In the case that matters
  (`δ = 1`), no proper subgroup of `H` works in general.
- **(I1) is not an independent input in the `δ = 1` case.** Given (I2) and (L), we have
  `Y₁ ≡ S_p − 16 (mod 32·O_J)`, so for `δ = 1` primes (I1) is *equivalent* to (T1). The reduction in §2.2
  is therefore a reformulation, not a decomposition into easier pieces.
- **The claim that CKLZ-style termwise integrality transfers is false here** (§2.1 item 3, §2.1(c)). Every
  single term has `ord₂ = −1/2` exactly. *numerical, all conjugates, 9 primes.*

### 7.1 Method: exact, not PSLQ

`mpmath` is not installed and `pip` is unavailable, so the probe uses no transcendental numerics. All of
the following identities are algebraic:

- `E(u+v) = E(u) + E(v) + slope(u,v)` for `E = E₁*(·, ϖℤ[i])` on the model `y² = x³ − x`;
- `E([i]u) = −iE(u)`;
- `E(−u) = −E(u)`;
- `E(u₂) = (1+i)/2` for `u₂ = ϖ/(2+2i) = (i, 1−i)`, a `K`-rational point.

So every value `e(β) = E₁*(β/g)/ϖ` can be computed exactly in `𝔽_l`:

- the primes are `l = N(λ)`, `λ ≡ 1 (mod 4p)`, so `E[p] ⊂ E(𝔽_l)`;
- both embeddings `i ↦ ±r` are used.

The `K`-conjugates of a coset sum `s_{γA} = Σ_{β∈γA} e(β)` are the other coset sums. The probe recovers
the characteristic polynomial over `ℚ(i)` by CRT and rational reconstruction (checked against a fresh
prime) and reads off the minimal valuation over all conjugates from the Newton polygon.

Cross-checks:

- The `s_H` characteristic polynomial reproduces the analytic `Y₁` of §2.2 for `p = 17, 41, 73` (roots
  agree to `10⁻⁶`).
- `s_{H′}` reproduces `λ_π` (for example `λ₁₇ = ±4i`).
- The `μ₄`-orbit formula below was checked pointwise mod `l`.

Normalisation: `Y₁ = (16√p/g)·s_H` and `Y′ = (8√π/g′)·s_{H′}`. So **(I1) ⟺ `ord₂ s_H ≥ 5/2`** and
**(I2) ⟺ `ord₂ s_{H′} ≥ 1`**.

### 7.2 Evidence (minimal `ord₂` over all conjugates; `D = ⟨i, 1+i⟩ ⊂ (O/p)ˣ`)

All entries are *numerical, exact*. Each `s_A` column means the coset sums of the subgroup `A`. "—" means
not computed (the characteristic-polynomial degree was too large).

| p | δ | \|D\| | single | ± | μ₄ | μ₄² | H∩D | D | **s_H** (≥5/2) | π-level μ₄ (≥1) | s_{H′} |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 17 | 1 | 32 | −1/2 | 1/2 | 1 | 3/2 | 3/2 | 5/2 | 7/2 | 1 | 3/2 |
| 41 | 0 | 80 | −1/2 | 1/2 | 1 | 3/2 | 5/2 | 5/2 | 5/2 | 1 | 1 |
| 73 | 1 | 72 | — | — | — | 3/2 | 1 | **3/2** | 5/2 | 1 | 1 |
| 89 | 1 | 88 | — | — | — | 3/2 | 1 | **3/2** | 5/2 | 1 | 1 |
| 97 | 1 | 192 | — | — | — | 3/2 | 3/2 | 5/2 | 7/2 | 1 | 3/2 |
| 113 | 0 | 112 | — | — | — | 3/2 | 5/2 | 5/2 | 7/2 | 1 | 2 |
| 137 | 0 | 272 | — | — | — | 3/2 | 5/2 | 5/2 | 5/2 | 1 | 1 |
| 193 | 1 | 384 | — | — | — | 3/2 | 3/2 | 5/2 | 7/2 | 1 | 3/2 |
| 233 | 1 | 232 | — | — | — | 3/2 | 1 | **3/2** | 5/2 | 1 | 1 |

- **Singletons at the π-level** are also exactly `−1/2` for all nine primes.
- **Complex-conjugate pairs** (`p = 17`, all pair families `{β, βδ}` with `δ` of norm 1) give at most `5/8`.
- **Subgroup lattice** (`probe_lattice.py`): for each prime, which subgroups `A ⊆ H` reach `5/2`?
  - `p = 17`: all 83 subgroups of `(O/p)ˣ` were tested. Only `H` reaches `5/2`. The two order-32 groups
    that also reach it (`D` and one other) are not inside `H`.
  - `p = 41, 113, 137` (`δ = 0`): the minimal ones contain `D`, and `D ⊆ H`.
  - `p = 89` (`δ = 1`): only `H`.
  - `p = 73, 97` (`δ = 1`): one subgroup of index 3 in `H`, plus `H` itself.
- **Fact:** `D ⊆ H ⟺ (1+i | π)₂ = 1 ⟺ δ = 0`. *proved:* `(1+i)² = 2i`, and the symbol is `(2/p)₄·i^{(p−1)/4}`.
- **The `D`-cosets are local traces** (`D` = the decomposition group at 2; *literature, standard reciprocity,
  not verified*). They reach `5/2` exactly when `v₂(|D|/4) ≥ 2` (observed; 73, 89 and 233 fail).
  - So for `δ = 0` (I1) follows from local traces. For `δ = 1`, `D ⊄ H` and nothing local suffices.
- **Full trace** (elementary): `s_all = N(π−1)·(1+i)/2`, by the distribution relation, since `p, π, π̄ ≡ 1
  (mod 2+2i)`. It matches the table: `7/2` for `δ = 1`, and `9/2` or `13/2` for `δ = 0`.

### 7.3 The lemma for (I2) (termwise after `μ₄`)

**Lemma A.** Let `F ⊇ ℚ(i)` be a field with a valuation `v`, `v(2) > 0`. Let `P ≠ O` be a point of odd
order on `y² = x³ − x`. Then

    v(x) = 0,      v(x² − 1) = v(2),      v(x² + 1) = 3v(2)/2.

*numerical:* every conjugate, for all 9 primes. Finer: `v(x ∓ 1) = v(y) = v(2)/2` and `v(x ∓ i) = 3v(2)/4`.

*Proof sketch* (verified on paper, not in Lean):

1. Doubling gives `x(2P) = (x²+1)²/(4x(x²−1))`.
2. If `v(x) < 0`, then `v(x(2P)) = v(x) − 2v(2) < v(x)`. But `P ↦ 2P` permutes the finitely many points
   `2ᵏP`, so it cannot strictly decrease `v(x)` forever. Contradiction.
3. If `v(x) > 0`, then `v(x(2P)) < 0`, which contradicts step 2 for `2P`.
4. From `x((1+i)P) = (x²−1)/(2ix)`, a unit by steps 2–3, we get `v(x²−1) = v(2)`.
5. Then `x(2P)` being a unit gives `2v(x²+1) = 3v(2)`.

No formal groups, division polynomials or Galois theory are used.

**`μ₄`-orbit identity** (algebraic, from the addition law and `E(u₂) = (1+i)/2`). For odd-order `w`:

    e(β) + e(−β) = (1+i)(x_w + i)/(x_w − i),
    Σ_{ζ∈μ₄} E(u₂ + [ζ]w) = 2(1+i)(x_w² − 1)/(x_w² + 1),    of ord₂ exactly 1 by Lemma A.

Here `ζ` acts on the odd part only.

**Consequences:**

- `μ₄ ⊆ H′` (because `p ≡ 1 (8)`), so `ord₂ s_{H′} ≥ 1`. That is (I2), at every place at once, so no
  conjugation argument is needed.
- The same bound gives `ord₂ Y₁ ≥ 7/2`. With the Euler terms (which need only `ord λ ≥ 2`, not
  `λ ∈ ℤ[i]`), this gives **`v₂(S_p) ≥ 4` for all `p ≡ 1 (8)`**: the lowest-power half.
- Exactly the last factor of 2 is missing for (T1).
- **Equivalent form of (I1):** `T_H = Σ_{w∈H·P₀/μ₄} 1/(x_w² + 1)` is 2-integral, while each term has
  `ord −3/2`. The terms `u_w = (1+i)³/(x_w²+1)` satisfy `u_w ≡ 1 (mod 1+i)` exactly. So the second and
  third 2-adic digits are residue-field data, and only global structure over `H` controls their sum.

Size: Lemma A plus the identity is about 0.4–0.8 kloc of Lean. It is pure field and valuation algebra:
`field_simp` / `linear_combination` on the curve formulas.

### 7.4 What (I1) would need (`δ = 1`)

1. **Galois structure.**
   - The `H`-coset sums are the `J`-conjugates, with `J = K(√π, √π̄)`.
   - The map `Gal(K(E[p])/K) ↪ (O/p)ˣ` is elementary: Galois commutes with `[i]`.
   - Knowing that `s_H ∈ J`, and that `J_w = K_v(√π)` is the unramified quadratic extension when
     `δ = 1`, needs the quadratic subfields of `K(E[π])`. That is Shimura reciprocity for `√π`, or a
     Kummer plus ramification argument (*unverified* which is cheaper).
2. **The integrality itself.**
   - Writing `2s_H = s_{HD} + (s_{χ_π} + s_{χ_π̄})/2` (local traces plus `λ`-terms) gives only `ord s_H ≥ 3/2`.
   - The missing congruence is (T1) itself.
   - The resolvent form `T_H = −F_H′(−1)/F_H(−1)`, with `F_H` the `H`-period factor of the `x²`-division
     polynomial over `J`, restates the problem. It is not uniform in `p`.
   - **No finite workaround was found.** Zhao 2001's actual argument for the "second-lowest digit" (some
     global count over `H`) remains the missing mathematics.

### 7.5 Bad reduction at 2 versus CKLZ (where the corrections enter)

- (a) `ψ` has conductor `(1+i)³`, so every term carries the `K`-rational 2-part `u₂` with
  `E(u₂) = (1+i)/2`, and `ord = −1/2`.
- (b) All odd-order torsion reduces to the cusp `(1, 0)` of `y′² = x³ + x (mod 1+i)`. The chord
  denominators `x_P − x_Q` are non-units, so CKLZ's "all `℘`-values integral, hence termwise" fails.
- (c) The correction is wild inertia `μ₄`, a gain of exactly `3/2` (Lemma A). Locally, Frobenius gives a
  further gain only when `v₂(|D|/4) ≥ 2`.
- (d) There is no Euler factor at 2, since `ψ` is ramified there. The constant `16√p/g` contributes
  `2^{5/2}`.

### 7.6 Revised Lean picture

| piece | estimate | status |
|---|---|---|
| Z0 (L) | 0.3–0.8 kloc | unchanged |
| Lemma A plus the `μ₄` identity | 0.4–0.8 kloc | **elementary, recommended first** |
| Z1 plus the algebraic `E₁*` calculus | 5–10 kloc | analytic; gives (I2) and `v₂(S_p) ≥ 4` |
| `λ_π ∈ ℤ[i]`, needed by (L) | 1–3 kloc | reciprocity for `√π`, or Kummer theory |
| **(I1) for `δ = 1`** | **no estimate** | equivalent to (T1); mathematics not identified |

Route Z does **not** currently bound (T1). The 12–30 kloc range assumed a classical integrality lemma
that the probe shows does not exist in termwise or small-group form.

**Next steps:**

- Obtain Zhao 2001 (MPCPS 131) and check how it gets `Ψ₊₊` modulo the next power.
- Only then commit to Z1.

**Hecke step scoped (2026-12-04, `docs/hecke_scoping.md`):** κ satisfies an exact termwise finite identity with E₁* at torsion points of ℂ/ℤ[i] (checked exactly for every odd n < 400), so Hecke's formula for S_p needs no L-functions. The recommended route C goes through `cuspP` (5–10 kloc). A new gap V (2–5 kloc) is a concrete 2-adic setting for Lemma A.

**Done (2026-12-04):** `Millennium/LemniscateOddTorsion.lean` proves Lemma A, the finer valuations and the `μ₄` corollary, choice-free. Odd order is taken as a periodic doubling orbit.

**First Lean module (as planned):** `LemniscateOddTorsion` (Lemma A plus the orbit identity). It is cheap, self-contained,
and needed in any variant.

### 7.7 Scripts (new)

| file | content |
|---|---|
| `probe_modl.py` | exact library: `e(β)` mod split primes, coset families, CRT over `ℚ(i)`, Newton slopes. Self-test: `python3 probe_modl.py P` |
| `probe_run.py` | the §7.2 table: `python3 probe_run.py P1 P2 … [--maxsmall N]` |
| `probe_lattice.py` | subgroup lattice: `python3 probe_lattice.py P [H|all]` |
