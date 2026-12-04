# C5 scoping: from Hecke's formula to `p·S_p = (1+i)⁷·z`

**Status (2026-12-04):** scoping note. It contains the math design, a repo survey and exact Python checks.
No Lean was written and no Lean build was run. Tags are those of `docs/l4_scoping.md` and
`docs/v_scoping.md`: *proved (paper)*, *numerical* (with range), *unverified*. Scripts are in
`scripts/explore/c5/` (§6).

Context: `docs/hecke_scoping.md` §3 (row C5); `docs/l4_scoping.md` §2.2 and §7; `docs/v_scoping.md` §1,
interface **(C5-out)**; Lean `Millennium/HeckeC4.lean`, `LemniscateOddTorsion.lean`,
`LemniscateIntegral*.lean`, `MonomialSpan.lean`.

## 0. Summary

- **The (C5-out) shape is confirmed exactly, with `N = p` and exponent 7.** For every prime
  `p ≡ 1 (mod 8)`, with `p = ππ̄` and `π` primary:

      p · S_p = (1+i)⁷ · z,      z = τ_p · W,      τ_p = Σ_{a<p} (a/p) ζ_p^a,
      W = W_H − (N(π−1)/16)·(1+i) − ((π̄−1)/4)·W_π − ((π−1)/4)·W_π̄.

  Here every `W_•` is a signed sum of **μ₄-orbit units** `w_O = (1+i)(x_O²−1)/(x_O²+1)`:
  - `W_H = Σ_{O ⊂ H} w_O`;
  - `W_π = Σ_{O ⊂ E[π]∖0} (x/p)·w_O`, and `W_π̄` likewise.

  Each `w_O` satisfies `w_O² = −x((1+i)P_O) · (1/x(2P_O))`, a monic relation over the integral
  elements of V2. Since `4 ∣ π − 1`, the quotients `N(π−1)/16`, `(π−1)/4` and `(π̄−1)/4` lie in `ℤ[i]`.
  - *numerical, exact mod split primes:* the identity holds, together with every intermediate step,
    for **all 19 primes `p ≡ 1 (8)` below 450**.
  - *numerical, exact over `ℚ(i)`:* `z = p·S_p/(1+i)⁷` for `p ∈ {17, …, 233}`, and `W_H`, `W_π`,
    `W_π̄` and every single `w_O` are 2-integral at all conjugates.
- **The E-term disappears.** After μ₄-averaging, no value `E(w)` at an odd-order point survives.
  - The orbit sum `Σ_{ζ∈μ₄} E(u₂+[ζ]w) = 2(1+i)(x_w²−1)/(x_w²+1)` uses only `E(u₂) = (1+i)/2`, the
    chord slope from `u₂`, and `E([i]w) = −iE(w)`. The `y`-coordinate cancels.
  - The only `E`-value in `z` is `E(u₂) = (1+i)/2`, inside the `N(π−1)/16·(1+i)` term.
  - So `z` is a `ℤ_(2)[i]`-polynomial in `ζ_p` and in the units `w_O`, *proved (paper)*.
- **Not everything is algebra on the torsion: one non-algebraic input is needed, the distribution
  relations (Dist).** In CRT coordinates `β ↔ (β mod π, β mod π̄) = (x, y)`:

      Σ_y e(x, y) = π̄ · e(c·x, 0),     Σ_x e(x, y) = π · e(0, c·y),     c = 2a₀ mod p,

  with `e(x, y) = E(u₂ + [β]P)`.
  - (Dist) does **not** follow from (K′), from Lemma A, or from the addition law.
  - An algebraic proof needs Vélu-type isogeny formulas for `[π̄]`, which is the same "constructive
    Liouville" problem as C3.
  - **It is cheap on the analytic side.** If C2 is stated as a class limit
    `L(β) = lim_{t→0} Σ_{α≡β (g)} e^{−tNα}/ᾱ` at the single modulus `g = (2+2i)p`, then (Dist) is a
    reindexing of the lattice sum at fixed `t`, followed by the rescaling `t ↦ t/p` (§1.6).
  - **This is an interface requirement on C1–C3** that hecke_scoping §3 did not list.
- **A number-theory input was hidden in "reduce to level π":** `(π̄ mod π | p) = (2a₀/p) = 1`.
  - It needs `(2/p) = 1` (the repo has this as `leg_two_mod8`), plus `(a₀/p) = 1` for `p = a₀² + b₀²`.
    The latter is quadratic reciprocity.
  - If the symbol were `−1`, the Euler factor would be `−(π̄+1)`, of order 1 instead of 2, and the
    bound would fail.
- **Lean estimate for C5 proper: 1.0–2.0 kloc, risk low-medium.** On top of that:
  - (Dist) in the analytic layer, 0.2–0.5 kloc;
  - QR, if it is not already available choice-free.

  No division and no decidable `≠ 0` in `Cx` is needed. All inverses are data (`InvOrbit`, `HalfI`,
  `GaussInvData`), and every case split is on labels mod `p`.
- **Single best next Lean step: `Millennium/HeckeC5Split.lean`.** It is the pure finite-sum core.
  - Inputs: an abstract `e : ℕ → ℕ → A` on `[0,p)²` satisfying (Dist), and `leg c = 1`.
  - Conclusion: `T(χ_πχ_π̄) = 4s_H − (π−1)(π̄−1)e(0,0) − (π̄−1)U_π − (π−1)U_π̄`.
  - It does not depend on analysis, `Cx` or C1–C3, and it reuses `HeckeC4.rsum` / `rsum_perm` and
    `BSD.CF.leg`.

## 1. The derivation

### 1.0 Notation

- `E : y² = x³ − x`, `O = ℤ[i]`, `[i](x, y) = (−x, iy)`.
- `u₂ = (i, 1−i)`, the `K`-rational `(2+2i)`-torsion point, with `E(u₂) = (1+i)/2`.
- `E` is the algebraic `E₁*` calculus on the torsion (hecke §0, l4 §7.1): it is odd,
  `E(u+v) = E(u) + E(v) + slope(u, v)`, and `E([i]u) = −iE(u)`.
- `p ≡ 1 (mod 8)`, `p = a₀² + b₀²`, and `π = a₀ + b₀i` primary (`π ≡ 1 mod (2+2i)`).
- `P` is an `O`-generator of `E[p]`, and `ζ = ζ_p = e_p(P, [i]P)⁸` (the convention of
  `cusp_modl.py`).
- **CRT coordinates.** Let `r ≡ i (mod π)` in `𝔽_p`. Then `β = a + bi ↦ (x, y) = (a + br, a − br) mod p`.
  - Multiplication is coordinatewise.
  - `Nβ ≡ x·y (mod p)`.
  - `E[π̄] = {[β]P : x = 0}` and `E[π] = {y = 0}`.
  - `π̄ ↔ (c, 0)` and `π ↔ (0, c)` with `c = 2a₀ mod p`.
  - `[i]` acts as `σ(x, y) = (rx, −ry)`.
- Write `e(x, y) := E(u₂ + [β]P)`, so `e(0, 0) = E(u₂)`.
- `χ = χ_π = (x/p)` and `χ′ = χ_π̄ = (y/p)`.
- For a function `f` on `(𝔽_p^×)²`, write `T(f) = Σ_{x,y≠0} f(x,y)·e(x,y)`.
- `H = {(x, y) : (x/p) = (y/p) = 1}`.

### 1.1 Step 1: Hecke form (C4, in Lean given (K′))

    S_p = ((1−i)·τ_p / p) · Σ_{β mod p} (Nβ/p)·e(β) = ((1−i)τ_p/p) · T(χχ′).            (HF)

- This is `HeckeC4.hecke_Sp` applied to (K′). For `p ≡ 1 (mod 4)`, `t = u₂`.
- The terms with `x = 0` or `y = 0` drop out because `(Nβ/p) = (x/p)(y/p) = 0` there.
- The passage to CRT coordinates is the bijection `(a, b) ↦ (x, y)` of `[0,p)²`.
- *proved (paper)*; *numerical, exact* (§2).

### 1.2 Step 2: the `χ_π`/`χ_π̄` split (character orthogonality)

On `(𝔽_p^×)²` we have `4·1_H = (1 + χ)(1 + χ′)`, so

    T(χχ′) = 4·s_H − T(1) − T(χ) − T(χ′),        s_H = Σ_{(x,y)∈H} e(x, y).                (SPL)

*proved (paper)*: `χ(x)² = 1` for `x ≠ 0`.

### 1.3 Step 3: distribution relations reduce `T(1)`, `T(χ)`, `T(χ′)` to level `π`

(Dist) in coordinates:

    (Dpb)   Σ_{y<p} e(x, y) = π̄ · e(cx, 0)      for every x,
    (Dp)    Σ_{x<p} e(x, y) = π  · e(0, cy)      for every y.

- (Dpb) is `Σ_{v∈E[π̄]} E(z+v) = π̄·E([π̄]z)` at `z = u₂ + [β]P`. It uses `[π̄]u₂ = u₂`, which holds
  because `π̄ ≡ 1 mod (2+2i)`.
- For `x ≠ 0`, subtract the `y = 0` term:
  `Σ_{y≠0} e(x, y) = π̄·e(cx, 0) − e(x, 0)`.
- Then, reindexing `x ↦ c⁻¹x` (with `(c⁻¹/p) = (c/p)`):

      T(χ)  = (π̄·(c/p) − 1)·U_π,      U_π  = Σ_{x≠0} (x/p)·e(x, 0),
      T(χ′) = (π·(c/p) − 1)·U_π̄,      U_π̄ = Σ_{y≠0} (y/p)·e(0, y),
      T(1)  = (π̄ − 1)·Σ_{x≠0} e(x, 0) = (π̄ − 1)(π − 1)·E(u₂)      (by (Dp) at y = 0).

  The derivation is *proved (paper)* given (Dist).
- **Number theory (`p ≡ 1 mod 8`).** *proved (paper)*; *numerical* for all 19 primes below 450.
  - `(c/p) = (2a₀/p) = (2/p)(a₀/p) = 1·1`. Here `(a₀/p) = (p/|a₀|) = (b₀²/|a₀|) = 1` by Jacobi
    reciprocity, since `p ≡ 1 (4)`.
  - `π ≡ 1 (mod 4)`:
    - `p ≡ 1 (8)` forces `4 ∣ b₀`;
    - then primary forces `a₀ ≡ 1 (4)`.
  - Hence `4 ∣ π − 1` and `4 ∣ π̄ − 1`.

### 1.4 Step 4: μ₄-averaging (Lemma A, integrality form)

- `(r/p) = r^{(p−1)/2} = (−1)^{(p−1)/4} = 1` for `p ≡ 1 (8)` (Euler's criterion, `BSDGaussLeg.euler_leg`).
- Therefore:
  - `χ` and `χ′` are constant on σ-orbits;
  - `H`, `E[π]∖0` and `E[π̄]∖0` are unions of free σ-orbits of size 4.
- For `w = [β]P` with `x_w = x(w)`, the **orbit identity** is *proved (paper)*, by a short computation
  in which `y_w` cancels:

      Σ_{ζ∈μ₄} E(u₂ + [ζ]w) = 4E(u₂) + Σ_ζ slope(u₂, [ζ]w) = 2(1+i) − 4(1+i)/(x_w²+1)
                             = 2(1+i)(x_w²−1)/(x_w²+1) = 2·w_O,                          (ORB)

  It uses `Σ_ζ E([ζ]w) = 0`. The right side is the expression of `LemniscateIntegralMu4.orbit_sum_eq`.
- So `s_H = 2W_H`, `U_π = 2W_π` and `U_π̄ = 2W_π̄`, with the `W`'s of §0.

### 1.5 Step 5: assembly

    T(χχ′) = 8·W_H − (π−1)(π̄−1)(1+i)/2 − 2(π̄−1)W_π − 2(π−1)W_π̄ = 8·W,

- This holds because `16 ∣ N(π−1)` and `4 ∣ π−1`.
- Then `S_p = (1−i)·8·τ_p·W/p`, and `(1−i)·8 = (−i(1+i))·(i(1+i)⁶) = (1+i)⁷`.
- Therefore

      p · S_p = (1+i)⁷ · τ_p · W.                                                          (C5-out)

- *proved (paper)* given (HF), (Dist), (ORB), and the NT facts.
- *numerical, exact:* all 19 primes `p ≡ 1 (8)`, `p < 450`.

**Exponent.** The guaranteed power is exactly `(1+i)⁷`.
- For `δ(p) = 1` we have `v₂(S_p) = 4`, so `ord₂ z = 1/2`.
- The `T(1)` piece `N(π−1)/16·(1+i)` of `W` has `ord₂` exactly `1/2` whenever `ord₂(π−1) = 2`.
- So no term-by-term argument gives `(1+i)⁸`.
- V turns `(1+i)⁷` into `16 ∣ S_p` using `S_p ∈ ℤ` (v_scoping §1), which is enough.
- **Refinement**, *proved (paper)*, *numerical* at 17, 73, 97, 113:
  `W_π = 2W_{H′} − (π−1)(1+i)/4`, with `H′ = {x : (x/p) = 1}`, by (Dp) at `y = 0`. So `W_π` is
  divisible by `(1+i)`, but the `T(1)` term is not.

### 1.6 What is algebra and what is not

| ingredient | nature | source |
|---|---|---|
| (HF) Hecke form | algebra given (K′) | `HeckeC4.hecke_Sp`, `gauss_twist` (done) |
| index change `(a,b) ↔ (x,y)`, `Nβ ≡ xy` | finite algebra mod `p` | new (C5-2) |
| (SPL) character split | algebra | new; `BSD.CF.leg`, `leg_mul` |
| reindex `x ↦ cx` | finite algebra | `HeckeC4.rsum_perm` |
| (ORB) μ₄ orbit sum | ring identity given the cocycle at `u₂`, `E∘[i] = −iE`, `[i](x,y) = (−x,iy)` | new (C5-1); right side is `orbit_sum_eq` |
| `w_O` integral | done | `LemniscateIntegralMu4.w_sq`, `InvOrbit.int_x/int_xinv`, `mapM`, `shift1` |
| `(r/p) = 1`, `π ≡ 1 (4)` | elementary NT | `euler_leg` |
| `(2a₀/p) = 1` | **quadratic reciprocity** | `leg_two_mod8` plus QR (`Spectral/QuadraticReciprocity.lean`; choice-freeness *unverified*) |
| **(Dist)** | **not algebra on the torsion** | analytic (C1/C2 class sums), or algebraic Vélu (hard) |

**Why (Dist) is not available from what we have.**
- (K′) sees only sums grouped by `Nβ mod p`, i.e. by cosets of the norm-one torus.
- The `χ_π`-sums are not of this form.
- The `a = 0` case of (K′) gives `Σ_β e(β) = p·E(u₂)`, but that is only (Dist) for `[p]` at `u₂`.
- Cocycle uniqueness (`HeckeC4Cocycle`) would give (Dpb) if
  `z ↦ Σ_{v∈E[π̄]} E(z+v)` were known to have cocycle `π̄·slope([π̄]z, [π̄]z′)`. That is a Vélu/isogeny
  identity for a degree-`p` map, which is not uniform in `p` without function-field theory.
- Without (Dist), μ₄-averaging alone gives only `ord₂ T(1), T(χ) ≥ 1`. Then `T(χχ′) = 2s_{ker χχ′} − T(1)`
  has `ord₂ ≥ 1`, which gives only `4 ∣ S_p`. (Dist) supplies the Euler factors `(π−1)`, `(π̄−1)`, of order 2 each.

**Why (Dist) is cheap analytically.** *proved (paper)*.
- Let `g = (2+2i)p`, `g′ = (2+2i)π = g/π̄`, and `f_t(α) = e^{−tNα}/ᾱ`.
- For `β ≡ 1 (2+2i)`, the class `β + g′O` is the disjoint union of the `p` classes
  `β + (2+2i)πγ + gO`, for `γ` running over representatives of `O/π̄` (say `γ = 0, …, p−1`).
- `α ↦ π̄α` is a bijection `β + g′O → π̄β + gO`, with `f_t(α) = π·f_{t/p}(π̄α)`.
- Hence for every `t > 0`

      Σ_{γ<p} Σ_{α≡β+(2+2i)πγ (g)} f_t(α) = π · Σ_{α≡π̄β (g)} f_{t/p}(α),

  and letting `t → 0` gives `Σ_γ L(β + (2+2i)πγ) = π·L(π̄β)` for the class limits `L` of C2. Only the
  modulus `g = (2+2i)p` of (K′) is used.
- With C2's identification `L(β) = conj(E(β/g))/ḡ` (the conjugations of hecke §1) this is (Dpb).
- Cost: rearranging absolutely convergent `ℤ²` series by an explicit lattice bijection, then a
  rescaled limit. About 0.2–0.5 kloc on top of C1/C2, with the `fubiniD`/shear tools as template.
- **Requirement on C1–C3:** export the class limits `L(β)` (or the fixed-`t` class sums), not only the
  summed (K′).

### 1.7 Which `E`-values enter, and integrality

- `E(u₂) = (1+i)/2`, of `ord₂ = −1/2`. It enters only through `T(1)` (§1.3) and through the constant
  `4E(u₂) = 2(1+i)` in (ORB).
- Single values `E(w)`, `w ∈ E[p]`, have `ord₂ = −1/2` (l4 §7.2). They cancel in every μ₄-orbit, so
  none appears in `z`.
- `E` at `π`-torsion (`e(x, 0)`) enters through `U_π`, again only via μ₄-orbits, so as `2w_O`.

## 2. Verification

**Method.** Everything is computed exactly in `𝔽_l`, `l = N(λ)`, `λ ≡ 1 (4p)`:
- both embeddings `i ↦ ±√−1`, and 2 split primes per `p`;
- `E` on `E[(2+2i)p]` from the addition law (`probe_modl.Torsion`);
- `ζ` from the Weil pairing (`cusp_modl.weil`);
- `S_p` from the κ recursion (`cusp_modl.kap`).

Conjugate-wise valuations come from characteristic polynomials over `ℚ(i)` (CRT plus rational
reconstruction, Newton polygon at `1+i`), as in l4 §7.1.

| check | content | range | result |
|---|---|---|---|
| HF | `S_p = ((1−i)τ_p/p)·T(χχ′)`, `ζ = e_p(P,[i]P)⁸` | 19 primes `p ≡ 1 (8)`, `17 ≤ p < 450`; 7 primes `p ≡ 5 (8)`, `5 ≤ p ≤ 101` (one split prime each) | all OK. Negative control: `ζ ↦ ζ^j` fails exactly for non-square `j` |
| Dpb, Dp | (Dist) at every `x`, resp. every `y` (all `p` points) | same | all OK |
| ORB | orbit sum `= 2w(v)`, `w` σ-invariant, every `v ≠ 0` | same | all OK |
| WSQ | `w² = −x((1+i)W)/x(2W)` (group law) | same | all OK |
| SPL | (SPL), the formulas for `T(1)`, `T(χ)`, `T(χ′)` | same | all OK |
| NT | `(r/p) = 1`, `(c/p) = 1`, `π ≡ 1 (4)` | 19 primes `p ≡ 1 (8)` | all hold |
| **C5** | `p·S_p = (1+i)⁷·τ_p·W` | 19 primes `p ≡ 1 (8)`, `p < 450` | **all OK** |
| tower | `ζ^p = 1`, `Φ_k(x_M) = 0`, `Φ_k(x₂) = 0`, `w² + x_M·x₂⁻¹ = 0` per orbit; `z` rebuilt from generator values | 17, 41, 73, 89, 97, 113 | all OK |
| integrality | min `ord₂` over all `ℚ(i)`-conjugates | see next table | as predicted |

**Valuations** (*numerical, exact over `ℚ(i)`*; `ord₂(1+i) = 1/2`). The root of `z` is the single
`ℚ(i)`-value `p·S_p/(1+i)⁷ = p(1+i)S_p/16`, with multiplicity 4.

| p | v₂(S_p) | W_H | W_π, W_π̄ | z (value) | ord z | single w_O |
|---|---|---|---|---|---|---|
| 17 | 4 | 5/2 | 1/2 | 17(1+i) | 1/2 | 0 (all 64 conjugates; 4 at `π`-level) |
| 41 | ∞ (S=0) | 3/2 | 3/2 | 0 | ∞ | 0 (π-level, 10) |
| 73 | 4 | 3/2 | 1/2 | 73(1+i) | 1/2 | 0 (18) |
| 89 | 4 | 3/2 | 1/2 | 89(1+i) | 1/2 | 0 (22) |
| 97 | 4 | 5/2 | 1/2 | 97(1+i) | 1/2 | 0 (24) |
| 113 | 6 | 5/2 | ∞ (=0) | 452(1+i) | 5/2 | 0 (28) |
| 137 | ∞ | 3/2 | 3/2 | 0 | ∞ | 0 (34) |
| 193 | 4 | 5/2 | 1/2 | 193(1+i) | 1/2 | 0 (48) |
| 233 | 4 | 3/2 | 1/2 | 233(1+i) | 1/2 | 0 (58) |

Reading:
- Every piece is 2-integral, as the paper argument predicts. All pieces are `≥ 0`, `W_π` is `≥ 1/2`
  by the §1.5 refinement, and the observed `W_H ≥ 3/2` is extra.
- `ord z = v₂(S_p) − 7/2` in every case.
- `W_π` has `ord 1/2` exactly when `δ(p) = 1` (compare `λ_π`, l4 3.3a).

**Other classes.**
- For `p ≡ 5 (mod 8)`, `S_p = 0` for all seven primes tested (root number `−1`). The structural
  identities HF, Dist, ORB and SPL still hold verbatim, but `(r/p) = (c/p) = −1` and
  `ord₂(π−1) = 3/2`. So steps 4–5 do not apply, and there is nothing to prove.
- For `p ≡ 3 (4)` the prime is inert and the split of §1.2 does not exist. These are outside C5's
  target.

## 3. The generator tower (for `MonomialSpan.Tower`)

Generators are listed in the order adjoined, with `Z₂ = ℤ_(2)[i]`. `k = k(p)` is the least `k ≥ 1` with
`2^k ≡ ±1 (mod p)`, the doubling period of `x` on `E[p]∖0`. For each μ₄-orbit `O` in
`H ∪ (E[π]∖0) ∪ (E[π̄]∖0)`, fix a representative `v_O` (σ changes the sign of `x`, so the
representative matters for `x_M` and `x₂`, but not for `w_O`).

| # | generator | monic relation | degree | coefficients lie in | Lean source |
|---|---|---|---|---|---|
| 0 | `ζ = ζ_p` | `X^p − 1` | `p` | `ℤ` | (K′) data (`ζ^p = 1`) |
| per `O` | `x_M,O = x((1+i)P_O)` | `Φ_k(X)/lc_k` | `4^k` | `Z₂` | `InvOrbit.int_x` on `mapM` |
| per `O` | `x₂inv,O = 1/x(2P_O)` | reversed `Φ_k` | `4^k` | `ℤ` | `InvOrbit.int_xinv` on `shift1` |
| per `O` | `w_O` | `X² + x_M,O·x₂inv,O` | 2 | `B_prev`: the monomial `x_M·x₂inv` | `LemniscateIntegralMu4.w_sq` |

- Then `τ_p = Σ_a (a/p)ζ^a ∈ B` and `z = Σ_a (a/p)·ζ^a·W` is a `Z₂`-combination of the monomials
  `ζ^a·w_O`. That is `z ∈ B_m` with `m = 1 + 3·((p−1)²/16 + (p−1)/2)`. *proved (paper)*;
  *numerical* (relations mod `l`) for 17, 41, 73, 89, 97 and 113.

  | p | k | 4^k | orbits H / E[π] / E[π̄] | m |
  |---|---|---|---|---|
  | 17 | 4 | 256 | 16 / 4 / 4 | 73 |
  | 41 | 10 | 1048576 | 100 / 10 / 10 | 361 |
  | 73 | 9 | 262144 | 324 / 18 / 18 | 1081 |
  | 113 | 14 | 268435456 | 784 / 28 / 28 | 2521 |

- `τ_p² = p` (the Gauss-sum evaluation) is **not** needed, and neither is primitivity of `ζ`.
  `hecke_Sp` needs only `ζ^p = 1`.
- `x_w`, `1/x_w`, `u_w`, `√π` and `√π̄` are **not** needed as generators. The `w`-form (`w_sq`)
  needs only `x_M` and `1/x₂`.
- Degrees are symbolic, so `4^k` is never expanded. `MonomialSpan` takes `d : ℕ → ℕ`.

## 4. Lean plan for C5

**Interface from C1–C3 (`HeckeC5Data`, a structure; about 80–150 lines).** For a fixed `p` it carries:
- a commutative ring `A` (`CxQ`), with `HalfI` and `GaussInvData`;
- `ζ` with `ζ^p = 1`;
- `π = a₀ + b₀i`, `r`, `c` as integers;
- `e : ℕ → ℕ → A`, `X : ℕ → ℕ → A` on `[0,p)²`;
- inverses `s(x,y)` of `X² + 1` as data, with the following hypotheses:
  - (HF), i.e. (K′) pushed through `hecke_Sp` and the index change;
  - (Dpb), (Dp);
  - the cocycle at `u₂`: `e(v) = (1+i)/2 + E(v) + (Y_v − (1−i))·(X_v + i)·s_v`;
  - `E(σv) = −iE(v)`, `X(σv) = −X(v)`, `Y(σv) = iY(v)`;
  - an `InvOrbit` for each `X(v)`, from doubling on coordinates and `2^k ≡ ±1 (mod p)`.

| piece | file (proposed) | statement sketch | reuses | lines |
|---|---|---|---|---|
| C5-1 | `HeckeC5Orbit` | `e(v)+e(σv)+e(σ²v)+e(σ³v) = 2(1+i)(X²−1)s` from the cocycle and `[i]`-action data; `(X−i)⁻¹ = (X+i)s` | `HalfI`, `orbit_sum_eq` | 80–150 |
| C5-2 | `HeckeC5CRT` | bijection `(a,b) ↦ (a+br, a−br)` of `[0,p)²`; `a²+b² ≡ xy`; (HF) in coordinates | `HeckeC4.rsum_perm`, `hecke_Sp` | 100–200 |
| **C5-3** | **`HeckeC5Split`** | **(SPL); `T(χ) = (π̄·leg c − 1)U_π`, `T(1) = (π−1)(π̄−1)e(0,0)` from (Dpb)/(Dp)** | `rsum`, `rsum_swap`, `rsum_perm`, `leg`, `leg_mul` | 250–450 |
| C5-4 | `HeckeC5Mu4` | orbit transversal: `R₁ = {x ∈ [1,p) : x minimal in {x, rx, −x, −rx}}`, `Σ_{x≠0} f = Σ_{x∈R₁} Σ_{j<4} f(rʲx)`; 2-D lift via `y ↦ (−r)ʲy`; `s_H = 2W_H`, `U_π = 2W_π` | C5-1, `rsum_perm` | 200–400 |
| C5-5 | `HeckeC5NT` | `leg r = 1` (`euler_leg`); `p = a₀²+b₀²` with `4 ∣ π − 1`; `leg (2a₀) = 1` | `euler_leg`, `leg_two_mod8`, QR | 100–300 (+QR) |
| C5-6 | `HeckeC5Assembly` | `p·S_p = (1+i)⁷·z` and `InB D g d m z` for the §3 tower; hand-off to V5 (`nakayama_of_tower`) | `MonomialSpan`, `InvOrbit.mapM/shift1/int_x/int_xinv`, `w_sq` | 200–400 |
| — | **total C5** | | | **1.0–2.0 kloc** |
| (Dist) | in the C1/C2 layer | lattice-coset reindexing at fixed `t`, then the `t ↦ t/p` limit (§1.6) | C1/C2 class sums, `fubiniD` | 0.2–0.5 kloc |

**Division and decidability.**
- Inverses used:
  - `1/2` (`HalfI.h`);
  - `1/p` (an odd integer, via `GaussInvData.inv`);
  - `(X_v² + 1)⁻¹`, already derived in `InvOrbit.pinv` from `xinv` and `minv`;
  - `(X_v ± i)⁻¹ = (X_v ∓ i)·s_v`;
  - chord-slope denominators inside C3.

  All of these are data. Inside C5 there are no `≠ 0` hypotheses and no `Field`.
- Divisions by 4 and 16 happen in `ℤ[i]` (exact integer division, `4 ∣ a₀ − 1` and `4 ∣ b₀`), never
  in `A`.
- Case splits are on `ℕ` labels mod `p`: `x = 0`, `leg x = ±1`, and orbit minimality, all decidable.
- As in `InvOrbit`, the only point where apartness matters is in C3: producing `xinv` and `minv` for
  each label from `Apart0`.

**Risks.**
1. **(Dist) provenance** (medium). It is not part of (K′) as currently scoped. If C2 ends up
   formalised without explicit class sums (for example through theta quotients), (Dist) costs more:
   theta distribution relations, or Vélu at about 2–4 kloc and high risk. Mitigation: fix the C2
   statement now as a class-limit statement exposing `L(β)`.
2. **QR for `(a₀/p) = 1`** (low-medium). `Spectral/QuadraticReciprocity.lean` exists (a Rocq port
   using mathlib `Nat.Prime`). Whether it is choice-free is *unverified*; one `#print axioms` settles
   it. Fallbacks:
   - carry `leg p (2a₀) = 1` as a hypothesis, which `decide` settles per `p`;
   - port QR onto `BSD.CF.leg`, using `euler_leg` and the Gauss lemma, about 0.4–0.8 kloc.
3. **Transversal bookkeeping** (C5-4, low-medium). This is the usual hand-rolled-sum pain. The 1-D
   reduction keeps it small.
4. **C3 output shape** (low). C5 needs `e` and `X` on all `p²` labels with an `O`-linear labelling,
   with the `[i]`-action and the cocycle at `u₂`. This is the natural output of C3 plus
   `HeckeC4Cocycle`, but it should be fixed as an interface before C3 is written.

**Single best next Lean step: `Millennium/HeckeC5Split.lean` (C5-3), about 250–450 lines.**

- Statement: for any `CommRing A`, a prime `p` (with `IsPrime p` and `3 ≤ p`), `c` with `p ∤ c`,
  `πA, π̄A : A`, and `e : ℕ → ℕ → A` satisfying, for all `x, y < p`,
  - `rsum (fun y => e x y) p = π̄A * e (c*x % p) 0`, and
  - `rsum (fun x => e x y) p = πA * e 0 (c*y % p)`,

  prove the formula

      Σ_{x,y<p} leg(x)leg(y)e(x,y) = 4·Σ_{H} e − (π̄A − 1)(πA − 1)e(0,0)
                                       − (π̄A·leg c − 1)·U_π − (πA·leg c − 1)·U_π̄.

- It is p-uniform, independent of analysis and of C1–C3, and it is the step the earlier scoping left
  *unverified*. After it, the order is C5-1 and C5-4 (giving `T(χχ′) = 8W` from the orbit hypothesis),
  then C5-5, then C5-6 once V5 exists.

## 5. Corrections to the earlier picture (question 5)

The derivation does not fail. The corrections are these:

- (a) "Reduce to level `π` by distribution relations over `E[π̄]`" (hecke §3 C5) is right, but the
  distribution relations are an **analytic input, not finite algebra**. Add (Dist) to the C1–C3
  deliverables (§1.6).
- (b) The reduction silently uses `(π̄ mod π | p) = 1`, which is quadratic reciprocity. Without it the
  Euler factor `π̄·(c/p) − 1` would have order 1, not 2.
- (c) There is **no 2-part problem**: `[π]u₂ = [π̄]u₂ = u₂` because `π` is primary, so (Dist)
  preserves the `u₂`-shift.
- (d) There are **no extra Euler factors** beyond `(π−1)` and `(π̄−1)`, and `T(1)` is their product
  times `E(u₂)`.
- (e) Bad reduction at 2 (l4 §7.5) is handled entirely by μ₄-averaging. No termwise integrality is
  used.
- (f) `N = p`, not a general odd `N`. The exponent is exactly 7 (§1.5).
- (g) l4 §2.2 (the `Y₁`/`λ_π` form, with `√π`) is not needed. The Hecke-form route avoids `√π`, `√π̄`
  and Kummer theory.

## 6. Scripts (`scripts/explore/c5/`)

Pure Python 3, no numpy or mpmath. The scripts import `l4/probe_modl.py` and `hecke/cusp_modl.py`.

| file | content | usage |
|---|---|---|
| `c5_identity.py` | every step of §1 exactly mod split primes: HF, Dpb, Dp, ORB, WSQ, SPL, NT facts, and the final (C5-out); diagnostics for `p ≡ 5 (8)` | `python3 c5_identity.py 17 41 73 89 97 113` (seconds); `python3 c5_identity.py --range 17 450 --mod8 1` (about 5 min); `--nl K` sets the number of split primes (default 2) |
| `c5_integrality.py` | characteristic polynomials over `ℚ(i)` and Newton slopes of `W_H`, `W_π`, `W_π̄`, `z`, single `w_O` (π-level), and with `--singles` all `(p−1)²/4` orbit units | `python3 c5_integrality.py 17 --singles`; `python3 c5_integrality.py 41 73 89 97 113 137 193 233` (a few minutes) |
| `c5_tower.py` | the §3 tower: `k(p)`, orbit counts, `m`; checks every monic relation mod `l` (`Φ_k` by the `(N, D)` recursion) and rebuilds `z` from generator values | `python3 c5_tower.py 17 41 73 89 97 113` |

## 7. Unverified

- Whether `Spectral/QuadraticReciprocity.lean` is choice-free (`#print axioms`).
- The exact form in which C2 will expose class limits. The (Dist) cost in §4 assumes fixed-`t` class
  sums over `ℤ²`.
- The line estimates.
- The identities of §2 are checked modulo split primes (two primes, both embeddings, per `p`) and over
  `ℚ(i)` by reconstruction. The paper derivation in §1 is complete given (HF), (Dist) and the
  orbit-identity inputs.
