# Consolidation scoping: discharging `PairCong p` from the two halves already in main

**Status (2026-12-06):** design scoping with exact computation. No Lean proofs were written. One scratch
`lake env lean` experiment was run: it checks the axioms of Mathlib's `ℚ` field lemmas, see §4.

**Inputs.** The reduction `S_p ≠ 0 ⇐ PairCong p` (`Millennium/HeckeC3PairCong.lean`) and the two halves
built for it:
- explicit algebra: `HeckeC3TorsorAlg`, `TorsorRoots`, `TorsorApart`, `LocalPC`, `TorBridge`;
- local algebra: `Constructive/EllGoodModel`, `HeckeC3UnramLoc`, `HeckeC3Unram`, `HeckeC3UnramSep`;
- route C's CM layer: `EllMulAlg`, `HeckeC3CxMul`, `HeckeC3Label`, `HeckeC5Relabel`.

Background: `docs/placeat2_scoping.md` and `docs/paircong_classical_scoping.md`.

**Scripts.** `scripts/explore/sp_nonzero/cons_*.py`, plain exact Python run with `python3 -I`. Run lines and
timings are in §9.

Tags: *exact* means checked by exact computation (range stated); *proved (paper)* means argued here; *estimate*.

Notation:
- `D = 1+2i`;
- `x₀` is route C's coordinate on `E : y² = x³ − x`, and `t = x₀²`;
- `X` is the good-model coordinate of `E_D : y² = x³ − Dx`, with `x_D = 2iX + 1` (`EllGoodModel.weier_good`);
- `G = (O/p)^×/μ₄`, of order `n = (p−1)²/4`;
- `F_off` is the off-axis factor.

## 0. Verdict

1. **B1 is confirmed, and it is worse than a failure of `hsep`** (*exact*, p = 17, 41, 73).
   - Every `x₀`-value is `≡ 1 (mod 1+i)`.
   - The (1+i)-adic Newton polygon of `F_x(z + i)` is one segment of slope `3/2`. So **every** p-torsion
     `x₀` satisfies `v_{1+i}(x₀ − i) = 3/2`, a half-integer. Each `x₀(P)` therefore generates a *ramified*
     extension of `ℚ₂(i)`.
   - Consequence: no generator of `K(x₀)` is étale at 2, and `hsep` fails for every presentation in `x₀`.
   - A second failure in the same coordinate: route C's ladder denominators `D_h(x₀)` are never 2-adic
     units. Their valuation is `2d + 3/2`, with `d` up to `2^39`, `2^100`, `2^182` at p = 17, 41, 73. So
     `TorBridge.localWit_of_torAct`'s hypothesis `hden` ("`D_h(T)` a unit in `A`") **cannot be met** at any
     place above 2.
2. **The right generator is `u = (1 − D x₀²)/4 = X² − iX`** (*exact*, *proved (paper)*).
   - It is the `[i]`-invariant of the good model. It equals the scoping note's `y` up to a Möbius map with
     unit determinant `−2+i`.
   - `x₀² = (1−4u)/D` is affine in `u`, with 2-integral coefficients.
   - `F_u` (the p-division polynomial of the good model, descended along `X ↦ X² − iX`) is monic over
     `ℤ₍₂₎[i]` and separable mod `(1+i)` at p = 17, 41, 73.
   - At p = 17 and 41, `F_off` is even monic over `ℤ[i]` (*exact*).
   - `x₀` itself only enters through the **free** quadratic extension `B' = B[S]/(S² − (1−4T)/D)` of the
     final local ring. That extension preserves `2` cancellable and `1 ∉ (1+i)B`, so `RootPoly`, `Eform`,
     `eform_root` and `xv_apart` **stay in `x₀` unchanged**.
3. **B2 collapses, and not only into `hsep`.**
   - In `u`, each `σ_g T` is a polynomial `L_g(T)` with `ℤ₍₂₎[i]` coefficients (*exact*: all g at p = 17
     mod `2^64`; all g mod `(1+i)` and a 6-element sample mod `2^64` at p = 41; p = 73 only reached the axis split, see §3).
   - The good-model ladder's denominators are units mod `(1+i)` at **every** step for **every** g. So the
     "odd resultant" holds.
   - But the design does not need it. **Integrality lemma**: if `Ā` is reduced, any `L ∈ K[T]/F` with
     `F(L) = 0` already lies in `ℤ₍₂₎[i][T]/F`.
   - Route C's own `x₀`-ladder, pushed to `u` and inverted over `ℚ(i)`, has non-unit denominators
     (2-content 2, 6, 16, 8 for β = 1+i, 2, 3, 2+i). Yet it gives exactly the same 2-integral `L_g`
     (*exact*, p = 17).
4. **`hsep` is proved uniformly by a Frobenius argument.** No separability theory, no injectivity of
   reduction and no group law over `F₂` are needed (*proved (paper)*, *exact* checks).
   - On `u`, `[1+i]` is `u ↦ u(u−1+i)/(1−4u)`, which is `u²` mod `(1+i)`. So `σ_{1+i}` reduces to
     Frobenius on `Ā = A/(1+i)A`.
   - `σ_{1+i}^f = id`, with `f` the order of `1+i` in `G` (`f | 2(p−1)`; f = 8, 20, 18 at p = 17, 41, 73).
   - Hence `z^{2^f} ≡ z (mod 1+i)` for every `z ∈ A`. This single identity gives:
     - `hsep`: `F̄ | X^{2^f} − X`;
     - `hdec`: `y` is a unit mod `(1+i)` iff `y^{2^f−1} ≡ 1`;
     - reducedness, and so the integrality lemma of item 3.
   - This replaces the 3–8 kloc "uniform S1" of `placeat2_scoping.md` §8 by about 0.5–1 kloc.
5. **Base ring: `ℤ₍₂₎[i]`** (odd-denominator Gaussian fractions, hand-rolled like `UnramLoc.Loc`). The torsor
   algebra is `A = ℤ₍₂₎[i][T]/F_off`, then `B = A[1/u]` (`TorAct.place`), then `B'`.
   - **`ℤ[i]/2^k` is rejected.** `mod32_of_sq` needs only 2^8-cancellation, but `LocalWit.den_can` must
     cancel `Den²`, whose 2-adic valuation is exponential in `p` (item 1). `TorAct`'s rigidity also uses
     `can2`.
   - `PairCong`, `LocalWit` and `TorAct` need **no** change of interface.
   - Mathlib's `ℚ` field lemmas depend on `Classical.choice` (scratch check), so `ℚ(i)` must be hand-rolled
     too, or avoided by pseudo-division over `ℤ[i]`.
6. **The explicit F.** In `u`:
   - `F_u^full` = the good-model EDS `ψ_p(X)` (x-only, **no division**, `ℤ[i]` coefficients, leading
     coefficient `p`), descended by `X² − iX ↦ u`;
   - `F_off = F_u^full / gcd(F_u^full, Z_r)`, where `Z_r` is the integer-`r` ladder's fixed-point polynomial
     and `r ≡ i (mod π)`. Axis ⟺ `u([r]P) = u(P)`.
   - `RootPoly`'s `x₀`-polynomial is `4^n F_off((1 − D x₀²)/4)`: `ℤ[i]` coefficients, odd leading coefficient
     `(−D)^n p^m`.
   - The `u` form is half the degree and about 2.3× smaller in coefficient size (75 against 169 bits at
     p = 17).
   - **F cannot come from the `emMul` ladder by a gcd.** The two ladder identities `H₁ | H₂` share every
     spurious factor: `deg gcd = 2953` against `(p²−1)/2 = 144` at p = 17.
   - The genuinely new analytic input is the **EDS root statement** `ψ_p(X(z)) = 0` at route C's p-torsion
     points. This is item (Z) of the classical scoping.
7. **Build list** (§8): about **8–14 kloc** in total.
   - The only named hypothesis that remains, as an optional intermediate milestone, is
     `EdsRoot p := ψ_p^E(x₀(P)) = 0` for route C's p-torsion `x₀`.
   - `hsep` and the "odd resultant" become theorems. `RootPoly` and `LocalPC` become theorems.
   - Largest risk: the analytic EDS link (1.5–2.5 kloc, Cx tower).
   - The torsor layer reuses `TorsorAlg`, `TorsorRoots`, `TorsorApart`, `LocalPC` and `Unram` **unchanged**.
     `TorBridge` is replaced by a variant with `den_can` in place of `hden`, and `t := S ∈ B'`.

## 1. What the consumers need (recap, from the Lean sources)

- **`PairCong p`**: for every normalisation, a `PairWit`:
  - `B` with `i² = −1`, `can2` and `nondeg`;
  - `a : ℕ → ℕ → B` with `sig`, `pc`, `res`;
  - `ident`: `(pS)² = (1+i)¹⁴ p Wtot²`.
- **`pairCong_of_localPC`**: `RootPoly (p/2) f lc m ∧ LocalPC p f lc m ⟹ PairCong p`. Here
  `f : ℕ → GaussianInt`, `lc : GaussianInt`, and `F = Σ f_k x^k + lc·x^{m+1}` is in `x₀`.
  - `RootPoly`: the `m+1` transversal `x₀`-values are roots of `F` and pairwise apart.
  - `LocalWit` has these fields:
    - `B` with `can2` and `nondeg`;
    - a root `t ∈ B` of `F`, with `lc` cancellable;
    - `a_h` with `a_h·D_h(t) = N_h(t)`, where `D_h(t)` must be **cancellable**, not a unit;
    - `pc` and `res`.
- **`TorAct D G`**, over `Pres A`:
  - `A` is 2-torsion-free, generated by `T` over the coefficients `Rc`;
  - `σ : G → End A` fixing `i` and `Rc`;
  - `c` semilinear, an involution, with `c σ_g = σ_ḡ c`;
  - `hprod`: `F(X) = (X−T)∏_{g≠1}(X − σ_g T)`;
  - `hsep`: `∏_{g≠1}(T − σ_g T)` a unit mod `(1+i)`;
  - `hnd`: `1 ∉ (1+i)A`;
  - `hdec`: "unit mod `(1+i)`" decidable.
- **`TorBridge.localWit_of_torAct`** additionally asks:
  - `hF`: `F(T) = 0` **in the `x₀`-coordinate**, i.e. `T = x₀`;
  - `hden`: `D_h(T)` a **unit** in `A`.

  Both are impossible at 2 (§2). That bridge is replaced (§8, L3.3).

## 2. B1: route C's `x₀` is ramified at 2 (Q1)

`cons_b1.py`. `F_x = ψ_p/p`, where `ψ_p` is the p-division polynomial of `y² = x³ − x`, of degree
`N = (p²−1)/2` (all of `E[p] − 0` modulo `±`).

| p | N | `F_x mod (1+i)` | Newton polygon of `F_x(z+i)` | `v_2 Ψ_β(x₀)` on route C's ladder, `a,b < p` | units |
|---|---|---|---|---|---|
| 17 | 144 | `(x+1)^144` | one slope 3/2, `v(F_x(i)) = 216 = 3N/2` | max `7.0·10^11 ≈ 2^39` at `(16,16)` | only β = 1, i |
| 41 | 840 | `(x+1)^840` | one slope 3/2, `v = 1260` | max `1.7·10^30 ≈ 2^100` | only β = 1, i |
| 73 | 2664 | `(x+1)^2664` | one slope 3/2, `v = 3996` | max `5.2·10^54 ≈ 2^182` | only β = 1, i |

How to read it:
- **All `x₀`-values are congruent mod `(1+i)`.** That is B1 as stated.
- **Each `x₀` is ramified.** The single slope `3/2` means `v_{1+i}(x₀ − i) = 3/2` at every root, a
  half-integer, so `e ≥ 2` at every place. This is Lemma A seen from `x₀`: `v(x₀² + 1) = 3/2` in 2-units,
  and `x₀ − i`, `x₀ + i` have equal valuation. Then:
  - `K(x₀(P))/K` is ramified at 2;
  - **no** polynomial presentation of the `x₀`-algebra is étale;
  - `hsep` (which implies étale) fails for `x₀` and for every generator of `K(x₀)`.
- **Why the twist explains it.** `K(t)` is unramified (twist `t ↦ Dt`, `placeat2_scoping` §3.2), but
  `K(x₀) = K(t)(√t)` is the "third" quadratic subextension of `K(x_D, √D)/K(t)`. Here `K(x_D)/K(t)` is
  unramified and `K(√D)` is ramified. `1+2i` is not a square mod 8 in `ℤ[i]`, and `E` has additive
  reduction, so `K(√D)/K` must be ramified.
- **Ladder valuations** (column 5). The recursion is exact. Along `EllMulAlg.emMul` at a p-torsion `x₀`
  (unit, `v(x²−1) = 1`, `v(x_P ∓ x_Q) = v(x_Px_Q+1) = 1`):
  - `emDbl` sends `d ↦ 4d+3`;
  - `em1i` sends `d ↦ 2d+1`;
  - `emDA` sends `(d_P,d_Q,d_M) ↦ 2(d_P+d_Q+1)+d_M`.

  So `D_h(x₀) = Ψ²(t'+1)` has `v_2 = 2d + 3/2 > 0`. `TorBridge.hden` is unsatisfiable, and `den_can` holds
  only because `B` is 2-torsion-free.

**The good coordinate** (`cons_formulas.py` F1–F5, `cons_b1.py` U1–U4).
- `u := (1 − D x₀²)/4 = X² − iX`. Indeed `x_D² = (2iX+1)² = 1 − 4u = D x₀²`.
- Route C's orbit unit is `w = −(2u + i)/(1 − (1−i)u)`. This is `EllGoodModel.w_dn` with
  `Dn = 1 − (1−i)u ≡ 1`.
- `y = (w−1)/(1+i) = −(u+1)/(1−(1−i)u)`: a Möbius map with determinant `−2+i`, a 2-adic unit.

| p | `deg F_u` (full) | `ψ_p^good` lc | `F_X mod (1+i) = ψ̄_p(Ȳ)` | `F_X = F_u(X²−iX)` | `F_u mod (1+i)` separable | E-route `(−D/4)^n F_t((1−4u)/D)` = good-model `F_u` |
|---|---|---|---|---|---|---|
| 17 | 72 | 17 | yes | yes | **yes** | yes (mod `2^64`) |
| 41 | 420 | 41 | yes | yes | **yes** | yes (mod `2^64`) |
| 73 | 1332 | 73 | yes | yes | **yes** | (skipped, slow) |

Points to note:
- **No division by powers of 2.** The good-model EDS needs none (`ψ₂² = 4X³ + b₂X² + 2b₄X + b₆`, no halving).
  So `F_u` is computed mod `2^64` directly. On `E` itself it needs `4^{n−k}`-divisibility of the shifted
  coefficients, which is the integrality statement.
- **The `X`-algebra.** `ℤ₍₂₎[i][X]/F_X` is also étale: the discriminant of `X² − iX − u` is `4u − 1`, a unit.
  But complex conjugation does not act on it `K`-semilinearly. `c(E_D) = E_{D̄}`, and the ratio of
  `x`-coordinates is `D̄/√5 ∉ K`. So **`u`, not `X`, is the torsor generator.** On `u`, `c` acts affinely:
  `c(u) = (i + D̄u)/D` (F5).

## 3. B2: `σ_g T` is a polynomial over `ℤ₍₂₎[i]` (Q2)

`cons_b2.py`. `A = (ℤ[i]/2^K)[T]/F_off`, with `F_off` obtained as follows:
- the mod-`(1+i)` split of `F_u` via the reduced integer-`r` ladder: axis ⟺ `X̄([r]P) = X̄ + 1`;
- then a Hensel lift to `2^K`.

| p | `\|G\|` | split degrees | `σ_{1+i} = T(T−1+i)/(1−4T)`: `F_off(σT) = 0`, `σ^f = id`, `F̄ \| X^{2^f} − X` | good-ladder denominators that are **non-units** mod `(1+i)`, all g, all steps | `hprod` | `hsep` | residue-fixed `τ_a = σ_a c` | 2^64 sample: `L_g` polynomial, `F(L_g)=0`, `L_g∘L_h = L_gh`, `c` axioms |
|---|---|---|---|---|---|---|---|---|
| 17 | 64 | 8 · 64 | yes, f = 8 | **0** of all | yes (mod `2^64`) | yes | 4 of 64, all `aā = 1`, exactly the class of `e_ι = r = 4`, class of 1 excluded | all 64 g: yes |
| 41 | 400 | 20 · 400 | yes, f = 20 | **0** of all | yes (mod `(1+i)`) | yes | 10 of 400, all `aā = 1`, exactly the class of `e_ι = r = 9`, class of 1 excluded | 6-element sample: yes (`hprod` mod `2^64` not run) |
| 73 | 1296 | 36 · 1296 (`F_u = F_ax·F_off`, Hensel-lifted to `2^372`, 1414 s) | stopped at the cap: S1 did not finish within a further ~35 min | not run | | (`hsep` holds: `F_u` separable mod `(1+i)`, `cons_b1.py` U3) | | |

Reading the table:
- **The denominators** (column 5): `[i]` and `[1+i]` have denominators `D` and `D(D+2iN)`. Doubling has
  `≡ D⁴`. Differential addition has `Δ²(D_M + 2iN_M)` (F6). Since the count is 0, every ladder denominator is
  a unit in `A`. Hence:
  - it is invertible mod `(F, 2^k)` for every `k`;
  - its norm (the resultant with `F_off`) is odd.

  That is the "odd resultant", and here it holds. Mathematically it is implied by: X-integrality of the
  nonzero p-torsion of `E_D`, plus the group law of `Ȳ` (a ladder point `(a'+b'i)P` with `a'+b'i ≢ 0` does
  not reduce to `O`). It is **not** needed by the design below.
- **`L_g` is a polynomial.** `u' = X'² − iX'` has zero `X`-part in `A[X]/(X² − iX − T)`. So `σ_g T = L_g(T)`
  with `ℤ[i]/2^64` coefficients for all g (p = 17), and these coefficients come from `ℤ₍₂₎[i]`.
- **The torsor data hold.** `hprod`, `σ_mul`, `c(cT) = T`, `F_off^c(cT) = 0` and `c σ_g = σ_ḡ c` all hold
  mod `2^64`. These are the `TorAct` fields, checked on the actual algebra.
- **The residue-fixed places agree with `TorAct.exists_inertia`.** The set
  `{a : τ_a T − T non-unit mod (1+i)}` is exactly one class `{g e ḡ⁻¹}` of norm-one elements. It is the class
  of `e_ι = (1,−1)` in CRT coordinates (`e ≡ −ri ≡ r` mod `μ₄`). The class of 1 is excluded, as
  `not_rfix_class_one` predicts.

**The integrality lemma** makes the good ladder unnecessary (*proved (paper)*; `cons_b2.py` S5 *exact* at
p = 17).
- **Lemma.** Let `A = R[T]/F`, with `R = ℤ₍₂₎[i]` and `F` monic over `R`. Assume `z^{2^f} − z ∈ (1+i)A` for
  all `z ∈ A`. If `V ∈ A` and `0 ≠ c ∈ ℤ[i]` satisfy `Σ_k f_k V^k c^{n−k} = 0`, i.e. `F(V/c) = 0`, then
  `V ∈ cA`.
- **Proof.** Drop the odd part of `c`, which is a unit of `R`. If `c = (1+i)c'`, then mod `(1+i)` we get
  `V̄^n = 0`, so `V̄ = V̄^{2^{fk}} = 0`. Write `V = (1+i)V'` and cancel `(1+i)^n`, using that `A` is
  2-torsion-free. Induct on `v(c)`.
- **Applying it.** Route C's ladder gives `(Φ_β, Ψ_β) = emMul i (x₀,1) a b`. These have opposite definite
  parity (F7), so `Φ², Ψ²` are polynomials in `t`. Then
  `L_β := (Ψ² − DΦ²)/(4Ψ²)` evaluated at `t = (1−4T)/D`.
  - Pseudo-division over `ℤ[i]` gives `V, c` with `4Ψ²(t(T))·V ≡ c (mod F_off)`.
  - `c ≠ 0`, because the values `Ψ_β(x₀(O))` are invertible in `CxQ` (`xmul_tors`) and `F_off` has `n` apart
    roots.
  - The lemma then shows `L_β ∈ A`.
- At p = 17, for β = 1+i, 2, 3, 2+i, this exact `ℚ(i)` computation gives:
  - `Ψ²(t(T))` has 2-content `2, 6, 16, 8` (a non-unit);
  - `L_β` has odd denominators only;
  - `L_β` equals the good-ladder `L_β` mod `2^64`.
- So **Lean needs no new analytic compatibility.** `HeckeC3Label.wlab_relabel` and `HeckeC3CxMul.xmul_tors`
  already give the values.

**Answers to Q2.**
1. Yes, `σ_g T = L_g(T)` with `ℤ₍₂₎[i]` coefficients. Hence the coefficients also lie in `ℤ[i]/2^k` for
   every `k`.
2. In the good coordinate, `Ψ_γ` is invertible mod `(F, 2^k)`. The odd resultant holds, and it follows from
   reduction being nondegenerate on `E_D[p]`.
3. In the recommended design it is **not needed**. The integrality lemma plus reducedness of `Ā` (§7)
   replaces it, so B2 collapses into the same Frobenius identity that proves `hsep`.

## 4. Base ring (Q3)

Options considered:
- **`ℤ[i]/2^k`.**
  - `mod32_of_sq` cancels at most `2^8`. So it *could* be restated with "`2^j x = 2^j y ⟹ x ≡ y mod 2^{k−j}`"
    for `k ≥ 10`.
  - But `LocalWit.den_can` is used by the transport (`pairCong_of_localPC`) to cancel `Den² = ∏ D_h(t)²`, of
    2-adic valuation `≥ Σ_h (4d_h + 3)`, with `d_h` up to `2^39` / `2^100` / `2^182` (§2). `lc_can` and
    `TorAct`'s rigidity (`u·(τz − z) ∈ 2A`, then `Loc.can2`) need `can2` as well.
  - So `k` would have to exceed an exponential-in-`p` bound. Every interface would have to be rewritten
    with valuation bookkeeping.
  - The only reason to consider it was to make `σ_g T` polynomial (Newton lifting of inverses), and §3 gets
    that over `ℤ₍₂₎[i]` anyway. **Rejected.**
- **`ℤ₍₂₎[i]`** (Gaussian fractions with odd denominator). **Recommended.**
  - It embeds in `CxQ` (odd integers are invertible there), so the value-transport works (`TorsorAlg`'s
    Vandermonde).
  - It is 2-torsion-free, with `1 ∉ (1+i)R`, and conjugation is `≡ id mod 2` on it (`TorAct.c_R`).
  - Equality and `(1+i)`-divisibility are decidable.
  - All existing interfaces apply verbatim: `PairWit.can2`, `LocalWit.can2/lc_can/den_can`, `Pres.can2`.
  - Build it as `UnramLoc.Loc` generalised from powers of one element to the multiplicative predicate
    "odd". Mathlib's `ℚ` is not usable: in the scratch check, `mul_inv_cancel₀`, `ring` and `decide` on `ℚ`
    report `[propext, Classical.choice, Quot.sound]`.
  - `K = ℚ(i)` is never needed as a type. Inverses are produced by pseudo-division over `ℤ[i]` (§3).
- **`ℤ[i][1/M]`** for an explicit odd `M`. Not uniform: `M` would collect the resultants of all
  denominators. Rejected in favour of `ℤ₍₂₎[i]`.

**The chain of rings:**
- `R = ℤ₍₂₎[i]`;
- `A = R[T]/F_off` (free, with basis `T^k`);
- `B = A[1/u]` (`TorAct.place`, `UnramLoc.Loc`);
- `B' = B[S]/(S² − (1−4T)/D)`, free of rank 2, so `can2` and `nondeg` transfer (`(1+i)(a+bS) = 1` forces
  `(1+i)a = 1`);
- the `LocalWit` root is `t := S`.

## 5. The explicit F (Q4)

`cons_f.py`, `cons_b2.py` S0.

| p | `ψ_p^good` (in X) | `p·F_u^full` (in u) | `F_off` (in u) | `F_ax` | `RootPoly`'s F (in `t = x₀²`) |
|---|---|---|---|---|---|
| 17 | deg 144, lc 17, 127 bits | deg 72, lc 17, 84 bits | **monic over `ℤ[i]`**, deg 64, 75 bits | `17·F_ax ∈ ℤ[i][u]`, deg 8 | `4^64 F_off((1−Dt)/4)`, deg 64 in t (128 in x₀), lc `(−D)^64` odd, 169 bits, no 2-content |
| 41 | deg 840, lc 41, 755 bits | deg 420, lc 41, 500 bits | **monic over `ℤ[i]`**, deg 400, 476 bits | `41·F_ax ∈ ℤ[i][u]`, deg 20 | `4^400 F_off((1−Dt)/4)`, deg 400 in t (800 in x₀), lc `(−D)^400` odd, 1061 bits, no 2-content |

**Construction for Lean.**
1. **`ψ_n` by the x-only EDS of a general Weierstrass model, with no division.** For odd `n`, `ψ_n = f_n`;
   for even `n`, `ψ_n = ψ₂ f_n`; and `B = ψ₂²`. Then:
   - `f_{2m+1} = B² f_{m+2} f_m³ − f_{m−1} f_{m+1}³` for `m` even, and the swapped form for `m` odd;
   - `f_{2m} = f_m(f_{m+2} f_{m−1}² − f_{m−2} f_{m+1}²)`.

   This is `UnramSep`'s recursion before reduction. Coefficients lie in `ℤ[a_i][X]`, degree is
   `(n²−1)/2` and the leading coefficient is `n`.
   - Instantiate at the good model `(a₁..a₆) = (1−i, −i, 1−2i, 2i, 1+i)`.
   - Descend along `X² − iX ↦ u`. The descent is exact because `ψ_p^good` is invariant under
     `X ↦ i − X`, the `[i]`-action.
2. **Axis factor:** `F_ax := gcd(F_u^full, Z_r)`.
   - `Z_r` is the `u`-numerator of `u([r]P) − u(P)` for the integer `r ≡ i (mod π)`, from the integer ladder
     `emN`. Axis ⟺ `[r]P = ±[i]P` ⟺ `u([r]P) = u(P)`.
   - Then `F_off := F_u^full / F_ax`, by exact pseudo-division.
   - Degrees `(p−1)/2` and `(p−1)²/4` follow from the root counts and Vandermonde.
   - `F_off` is monic over `R` by the Gauss lemma at `(1+i)`, since `F̄₂[X]` is a domain.
3. **`RootPoly`'s data:** `f, lc` are the coefficients of `4^n F_off((1−D x²)/4)`, even in `x`, cleared
   of odd denominators.
   - `RootPoly` reduces (`TorsorApart.rootPoly_of_vanish`) to "`ψ_p^E(x₀(P)) = 0` at the transversal". The
     twist and change-of-variables identity relates the good-model EDS to `E`'s: `ψ_n^{E_D}(λx) =
     λ^{(n²−1)/2} ψ_n^E(x)` with `λ² = D`, and `(n²−1)/2` is divisible by 4.
   - Add `F_ax(u_j) ≠ 0` at off-axis labels: `Z_r(u_j)` is invertible by label arithmetic.
4. **Not from the `emMul` ladder.**
   - `xroot_tors` gives `H₁ = Φ_{P+1}Ψ_P − Φ_PΨ_{P+1}`, with every p-torsion `x₀` as a root, but its degree
     is exponential: `deg H₁ = 2953` at p = 17, against `(p²−1)/2 = 144`.
   - Over `F_q`, `gcd(H₁, H₂)` with `H₂ = Φ_{P+2}Ψ_{P−1} − Φ_{P−1}Ψ_{P+2}` has degree 2953, i.e. `H₁ | H₂`.
     The spurious factors (common zeros of the ladder pairs) are shared.
   - So no gcd of ladder identities isolates `E[p]`. The algebraic link `emN = (s_nφ_n, s_nψ_n²)` with
     `s_{n+3} = s_{n+2}² s_{n+1} ψ_{n+1}² φ_{n+1}` (*proved (paper)*) shows why: `s_n` is nonzero at p-torsion
     but vanishes at smaller torsion and at `x([k]P) = 0`.
5. **Cost in `u` against `x₀`.**
   - In `u`: half the degree, about 2.3× smaller coefficients, and the 2-integrality is visible (monic).
   - In `x₀`: `F_x = G(x₀²)` has no étale structure, and its integrality at 2 is hidden behind the `4^n`
     scaling.
   - Compute and prove in `u`. Transport to `x₀` only for `RootPoly`, by the affine substitution in `t`.

**Do `eform_root` and `xv_apart` transfer?**
- They need no transfer. They stay in `x₀`, because `pairCong_of_localPC` takes `F` in `x₀` and the `x₀`-root
  `t = S` lives in `B'`.
- The change of variable runs only one way polynomially with 2-integral data: `x₀² = (1−4u)/D`.
  `u = (1−Dx₀²)/4` has a 4 in the denominator, and `x₀` is not rational in `u`.
- What the torsor needs from the `x₀` side is:
  - `D_h(S) = D̃_h((1−4T)/D) ∈ B`, using F7 parity, so `val` is an identity in `A`, proved from values by
    Vandermonde;
  - `den_can`: an element of `A` whose values are all invertible is cancellable in `A`, hence in `B` and `B'`;
  - apartness of the `u`-values: `u_O − u_{O'} = −D(x_O − x_{O'})(x_O + x_{O'})/4`, which is `xv_apart`
    applied to `(O, O')` and `(O, i·O')`.

## 6. Answers on `hsep` (Q5, last part)

- **What `hsep` means in `u`.** `hsep` ⟺ `F̄_off` is separable ⟺ distinct off-axis `μ₄`-orbits of `E_D[p]`
  have distinct `ū = X̄² + X̄`.
  - This is slightly weaker than "reduction is injective on `E_D[p]`".
  - Given X-integrality, it is equivalent to injectivity of reduction on off-axis points modulo `μ₄`.
  - Full injectivity implies it.
- **Best uniform proof: Frobenius, not injectivity** (*proved (paper)*, checked exactly at p = 17 and 41; at p = 73 only separability of `F̄_u` was checked):
  1. `σ_{1+i}T = T(T−1+i)(1−4T)^{-1}`. This is a ring endomorphism of `A`: `F_off(σT) = 0` holds at all
     values, then Vandermonde. It satisfies `σ_{1+i}T − T² = ((i−1)T + 4T³)(1−4T)^{-1} ∈ (1+i)A`.
  2. Hence `σ(z) ≡ z² (mod (1+i)A)` for **all** `z`. This uses `r² ≡ r (mod 1+i)` on `R` and
     `(a+b)² ≡ a²+b² (mod 2)`.
  3. `σ^f = id`, where `f` is the order of `1+i` in `G`: `(1+i)^f ∈ μ₄ (mod p)`, and `f | 2(p−1)` because
     `(1+i)^{2(p−1)} = (2i)^{p−1} ≡ 1`. On values, `u([(1+i)^f]P) = u(ζP) = u(P)`. So
     `z^{2^f} ≡ z (mod 1+i)` for all `z ∈ A`.
  4. **`hsep`.**
     - Divide `X^{2^f} − X = F_off(X)Q(X) + Rem(X)` over `R`. Then `Rem(T) = T^{2^f} − T ∈ (1+i)A`, so
       `Rem ≡ 0`.
     - With `hprod`, `F_off = (X−T)P(X)`, and `X^{2^f} − X − (T^{2^f} − T) = (X−T)E(X)`.
     - Cancelling the monic `X − T` mod `(1+i)` gives `P(X)Q(X) ≡ E(X)`.
     - At `X = T`: `P(T)Q(T) ≡ 2^f T^{2^f−1} − 1 ≡ −1`. So `P(T) = ∏_{g≠1}(T − σ_gT)` is a unit mod `(1+i)`.
  5. **`hdec`**: `y` is a unit mod `(1+i)A` ⟺ `y^{2^f−1} − 1 ∈ (1+i)A`, which is decidable coefficientwise.
     The forward direction: `ȳb̄ = 1` and `ȳ^{2^f} = ȳ` give `ȳ^{2^f−1} = 1`.
  6. **Reducedness**: `z̄^k = 0` forces `z̄ = 0`. This feeds the integrality lemma of §3.
- **Geometric meaning.** `[1+i]` is purely inseparable of degree 2 on the supersingular reduction `Ȳ`
  (`X ↦ X²+1`, F6). So `Frob = σ_{1+i}`, up to the automorphism `ι: X ↦ X+1`, which is invisible on `u`.
- **Why it is cheaper.** It needs no discriminant formula, no `#Ȳ[n] = n²`, no reduction map on points and
  no group law over `F̄₂`. `UnramSep`'s per-`p` certificates become a sanity anchor only.
- The `[2]`-map works the same way (`u ↦ …/((1−4u)(i+2u)²) ≡ u⁴`, F4), but `[1+i]` is simpler and already
  has its analytic compatibility (`HeckeC3CxMul.mult_1i`).

## 7. Summary of the mechanism

```
route C values x₀(O) ∈ CxQ ──(u = (1 − D x₀²)/4, no √D)──▶ u_O ∈ CxQ, n pairwise apart (xv_apart)
EDS ψ_p^good (ℤ[i], lc p) ─descend─▶ F_u^full ─gcd with Z_r─▶ F_off monic over R = ℤ₍₂₎[i]
A = R[T]/F_off ⊂ CxQ^n (values; Vandermonde = injective)
  σ_{1+i}: T ↦ T(T−1+i)/(1−4T)  ≡ Frobenius  ⇒  z^{2^f} ≡ z  ⇒  hsep, hdec, Ā reduced
  σ_g T := L_g = route C ladder pushed to u, pseudo-inverted, integral by Ā reduced
  c: coefficients conj, T ↦ (i + D̄T)/D ;  hprod, σ_mul, c_σ: values + Vandermonde
TorAct ⇒ τ_e fixes a place ⇒ B = A[1/u] (UnramLoc) with PC, Res  (HeckeC3Unram.localPC)
B' = B[S]/(S² − (1−4T)/D):  t = S root of RootPoly's F;  a_h = φ(w(L_h)),  w(u) = −(2u+i)/(1−(1−i)u)
LocalWit ⇒ pairCong_of_localPC (with RootPoly from EDS + xv_apart) ⇒ PairCong p ⇒ S_p ≠ 0
```

## 8. Build list (Q5)

New files only; names are tentative. "Values" means: prove an identity in `A` by evaluating at the `n` roots
in `CxQ` and applying `TorsorAlg.lagrange`.

| id | file / statements (outline) | reuses | *estimate* (kloc) | risk |
|---|---|---|---|---|
| L0.1 | `HeckeC3OddLoc`: `R := ℤ₍₂₎[i]` (quotient of `ℤ[i] × odd ℕ`), `CommRing`, `DecidableEq`, `gi : ℤ[i] →+* R`, `toCxQ : R →+* CxQ` injective, `conj`, `R.dvd1i_dec`, `odd_isUnit`, `conj_sub_mem_two` | `UnramLoc` pattern | 0.4–0.6 | low |
| L0.2 | `HeckeC3PolyQuot`: for monic `F` over `R` with `n` apart roots in `CxQ`, `AF := R[T]/F` (reduced coefficient vectors or `Quot` by `red (P−Q) = 0`), `CommRing` via the injective value map, `Pres AF` (`gen`, `can2`), `mem1i_iff_coeff` ((1+i)A coefficientwise), `dec_mem1i`, `hnd` | `TorsorAlg.red/lagrange/vev_red`, `Unram.Pres` | 0.8–1.2 | medium (performance of elaboration; keep `n` abstract) |
| L0.3 | `HeckeC3PseudoDiv`: pseudo-division and pseudo-Euclid over `ℤ[i]`/`R`; `pinv_of_values`: values of `z` invertible at the roots ⇒ `∃ V c, c ≠ 0 ∧ z V ≡ c (mod F)`; `unit_of_unit1i`; exact division `F = G·H` from roots; Gauss lemma at `(1+i)` | L0.2 | 0.6–1.0 | low–medium |
| L1.1 | `HeckeC3GoodU`: ring identities in `u`: `x² = (1−4u)/D`, `w = −(2u+i)/Dn`, `y`, `[1+i]` in `u` from `em1i`, `[2]` (optional), `c(u) = (i+D̄u)/D` and the `u`-form of N1 `w^c(c u) = −i w(u)`; the `CxQ` instances (`u_O := (1 − D x₀(O)²)/4`, `mult_1i`, `HeckeC3Conj`) | `EllGoodModel`, `CxMul.mult_1i` | 0.3–0.5 | low |
| L1.2 | `HeckeC3Frob`: `frob_of_sq` (`σT ≡ T²` ⇒ `σz ≡ z²`), `pow_two_pow_cong` (`σ^f = id` ⇒ `z^{2^f} ≡ z`), `hsep_of_frob` (with `hprod`), `hdec_of_frob`, `reduced_of_frob`, `integral_of_root` (§3 lemma) | L0.2, L0.3 | 0.4–0.7 | low |
| L2.1 | `HeckeC3EDS`: x-only EDS for Weierstrass `a`-invariants on coefficient lists (no division), degree and lc for odd `n`, change of variables and twist identity (formal `λ`, `λ² = D`), good-model instance, descent `X² − iX ↦ u` | `UnramSep` recursion (lifted from `F₂`) | 0.8–1.2 | medium |
| L2.2 | `HeckeC3EDSRoot` (**analytic**, item (Z)): `ψ_n(X(z)) · θ₁(z)^{n²} = c_n θ₁(nz)·(θ-constants)`, i.e. the EDS recurrence for `θ₁(nz)/θ₁(z)^{n²}`, from `T1`/`T3` (`xadd_N/xadd_D`: `ψ_{m+n}ψ_{m−n} = ψ_m²ψ_n²(X(nz) − X(mz))`). Hence `ψ_p(x₀(P)) = 0` at every p-torsion label. Fallback: the algebraic link `emN = (s_nφ_n, s_nψ_n²)` with `xroot_tors` | `CxEllWr`, `CxMul` §1, `xmul_tors` | 1.5–2.5 | **high** (Cx tower) |
| L2.3 | `HeckeC3FOff`: `Z_r`, `F_ax := gcd`, `F_off := F_u^full / F_ax`, degrees, monic over `R`, roots exactly the off-axis `u_O`; the `x₀`-level `f, lc` (odd lc); **`rootPoly_of_eds`** via `TorsorApart.rootPoly_of_vanish` | L0.3, L2.1, L2.2, `TorsorApart` | 0.6–1.0 | medium |
| L3.0 | the group `G = (O/p)^×/μ₄` as a `CommGroup` with `DecidableEq` (CRT coordinates `(g₁, g₂)` of `HeckeC5Relabel` modulo `⟨(r, −r)⟩`), `bar`, enumeration `gl` of `g ≠ 1`, simple transitivity on off-axis orbits | `HeckeC3Label`, `C5Relabel` | 0.3–0.5 | medium (quotient plumbing) |
| L3.1 | `HeckeC3TorU`: `A := AF F_off`. `σ_g T := L_g` (route C ladder pushed to `u`, pseudo-inverse, `integral_of_root`); ring endomorphisms (values); `σ_one`, `σ_mul` (`mult_same`); `σ_i`, `σ_R`; `c` (conj coefficients, `T ↦ (i+D̄T)/D`), `c_c`, `c_σ` (values, N1); `hprod` (values + L3.0); `hsep`, `hnd`, `hdec` (L1.2). **`torAct_u : TorAct (presU p) G`** | L0–L2, `Unram.TorAct` | 1.5–2.5 | medium |
| L3.2 | consumer arithmetic: from `exists_inertia` (`α ᾱ = 1`) pick `g` with `g α ḡ⁻¹ = e_ι`; exclude the class of 1 by `no_fixed_label` at the conj-fixed label `(x, x)` (`c w = −i w` there; a variant of `not_rfix_class_one` without `hσ`) | `Unram` | 0.3–0.6 | low (S4 confirms the class) |
| L3.3 | `HeckeC3TorBridgeU`: `B' = B[S]/(S² − (1−4T)/D)` (free rank 2: `can2`, `nondeg`); **`localWit_of_torAct_u`**: `t := S`, `a_h := φ(w(L_h))` (axis labels via `L_γ` for non-unit `γ`, integral by the same lemma), `val` (values), `den_can` (values invertible ⇒ cancellable), `root` (`4^n F_off(T) = 0`), `lc_can` (odd), `pc`/`res` from `TorAct.localPC` with `hpair` (L1.1 + `c_σ`) | `TorBridge` (pattern), `Unram.localPC`, `LocalPC` | 0.6–1.0 | low–medium |
| L3.4 | assembly: `localPC_family : LocalPC p f lc m`, `pairCong_family : IsPrime p → p % 8 = 1 → PairCong p`, `S_ne_family` (choice-free `S_p ≠ 0` on the family), and the BSD bridge | `pairCong_of_localPC`, `S_ne_of_pairCong`, `Audit/BridgeBSDp1Place` | 0.2–0.4 | low |
| | **total** | | **8.3–13.7** | |

**Reused unchanged:**
- `TorsorAlg` (`red`, `lagrange`, `transport_PS`);
- `TorsorRoots` (`Eform`, `eform_root`, `sigP_root`), in `x₀`;
- `TorsorApart` (`xv_apart`, `rootPoly_of_vanish`);
- `LocalPC` (`RootPoly`, `LocalWit`, `pairCong_of_localPC`);
- `Unram` (`Pres`, `TorAct`, `exists_inertia`, `localPC`), instantiated with `Rc` = the image of `R`;
- `UnramLoc`;
- `EllGoodModel` (identities);
- `EllMulAlg`, `CxMul`, `Label`, `C5Relabel`.

**Superseded:**
- `TorBridge.localWit_of_torAct`: its `hden` (a unit) is unsatisfiable at 2, and its `hF` is in `x₀`. It is
  replaced by L3.3.
- `UnramSep`: the per-`p` separability certificates are superseded by L1.2. Keep it as a sanity anchor.

**Named hypotheses that remain.**
- **None** in the final form.
- If an earlier milestone is wanted, build L2.2 last and state `EdsRoot p` ("`ψ_p^E` vanishes at route C's
  p-torsion `x₀`") as the single named analytic hypothesis. Everything else (L0, L1, L2.1, L2.3, L3) can
  proceed against it, and the conditional theorem `EdsRoot p → PairCong p` lands first (about 6.5–11 kloc).
- `hsep` and the "odd resultant" are **theorems** (L1.2), not hypotheses.

**Order.** L0.1, L0.2, L0.3 → L1.1, L1.2 → L2.1 → L3.0, L3.1, L3.2, L3.3 (against `EdsRoot`) → L2.3 → L3.4
→ L2.2.

**Risks:**
1. L2.2, the analytic EDS link. It is the classical scoping's (Z), and the only analytic item left.
2. L0.2/L3.1: elaboration cost of a ring structure on `R[T]/F` with abstract `n`. Keep everything generic in
   `F` and `n`; never unfold `F`.
3. The quotient group `G` in Lean (L3.0).
4. Choice leaks: avoid Mathlib `Polynomial`, `ℚ`, `ZMod` field lemmas. Guard every file with
   `#print axioms`.

## 9. Scripts and timings

| script | content | run |
|---|---|---|
| `cons_common.py` | `ℤ[i]/2^K` polynomials (Kronecker, Barrett mod monic), `F₂[X]` (spread Kronecker, Barrett), exact multivariate `MP`, good-model x-only EDS without division, descent `X² − iX ↦ u` | library |
| `cons_b1.py` | Q1: `x₀` side (mod `(1+i)`, Newton polygon, ladder valuations) and good side (U1–U4) | `python3 -I cons_b1.py 17 41 73`: 0.2 s / 7 s / 43 s |
| `cons_formulas.py` | F1–F7: `u`-identities, `[1+i]`, `[2]`, `c`, N1 in `u`, good-model `X`-formulas with exact divisions, `emMul` parity | `python3 -I cons_formulas.py`: 0.1 s |
| `cons_b2.py` | Q2/Q5: axis split and Hensel; `σ_{1+i}` and Frobenius; all-g good ladders mod `(1+i)` (denominators, `L̄_g`, `hprod`, `hsep`, residue-fixed `τ_a`); 2^64 sample (polynomial `L_g`, `F(L_g)=0`, multiplicativity, `c` axioms, `hprod` at p = 17); S5 integrality at p = 17 | `python3 -I cons_b2.py 17`: 77 s (the all-g 2^64 pass is p = 17 only); 41: 1212 s (cumulative: S0 50 s, S1 104 s, S2–S4 261 s, 2^64 sample 797 s); 73: S0 alone took 1414 s, and the run was stopped about 35 min later, still inside S1 (σ iteration at `2^372`) |
| `cons_f.py` | Q4: exact `ψ_p^good`, `F_u^full`, exact `F_off` and `F_ax` (Hensel plus reconstruction, checked by exact product), `RootPoly`'s F; E4 `emMul` gcd test over `F_q` | `python3 -I cons_f.py 17`: 13 s; 41: 45 min (E1 440 s, E2 exact reconstruction 2286 s; E4 is run at p = 17 only) |
