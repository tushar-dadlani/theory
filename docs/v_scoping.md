# V scoping: from Lemma A to `16 | S_p` with no valuation, choice-free

**Status (2026-12-04):** scoping note. Math design, a repo survey and exact Python checks. No Lean was
written and no Lean was run. Tags as in `docs/l4_scoping.md`: *proved (paper)*, *numerical* (with range),
*unverified*. Script: `scripts/explore/v2/phi_check.py` (§6).

Context: `docs/hecke_scoping.md` §3, row V; `docs/l4_scoping.md` §7.3 and §7.6;
`Millennium/LemniscateOddTorsion.lean`.

## 0. Summary

- **Recommendation: drop valuations and use integrality plus a determinant-free local Nakayama step,
  working directly in (a quotient of) `Cx`.**
  - Lemma A has an *integrality* form that is easier than the valuation form. Write `x_j` for the
    doubling orbit of an odd-order point. Then `x_0` is a root of the explicit polynomial
    `Φ_k = N_k − X·D_k ∈ ℤ[X]`, whose leading coefficient is `1 − 4ᵏ` (odd) and whose constant term
    is `1`.
  - So `1/x` is an **algebraic integer** and `x` is integral over `ℤ[1/odd]`. No division
    polynomials are involved, and no field is needed.
  - The `μ₄`-orbit sum factors as `2·x·x_M·u`, with all three factors integral (§2.2).
- **Combining the terms.** A `ℚ(i)`-number in a finitely generated `ℤ_(2)[i]`-subring of `Cx` lies in
  `ℤ_(2)[i]`. The proof is an elimination argument (Nakayama over the *local* ring `ℤ_(2)[i]`). It uses
  no determinants, no permutations and no linear independence (§3).
- **Size: about 1.2–2.4 kloc, risk low-medium.** That is below the 2–5 kloc at high risk recorded for
  V in hecke_scoping §3. No new mathematics is needed.
- **The existing valuation file is not on the critical path.** From `LemniscateOddTorsion` only the
  orbit structure and the commutation identity are reused.
- **The other routes:**
  - The finite-field route cannot see 2-adic information. Per prime it is pointless, because `S_p` is
    computed by `decide` anyway. It is useful only as a test oracle.
  - A concrete 2-adic field with a valuation costs 5–10 kloc at high risk, and still needs the same
    integrality argument to combine the orbits.
- **Complex numbers are needed only for (K′),** which is analytic (route C). Everything in V is
  ring-agnostic: it is stated for any commutative ring `A` with `i`, inverses of odd integers, and a
  map `ℚ(i) → A` that reflects zero. `Cx` is the one instance. A purely algebraic identification of
  `S_p` would need route F's reciprocity F3, which is open.

## 1. The interface V must serve

C5 (the averaging, with the `χ_π`/`χ_π̄` distribution relations) is outside this note. V needs the
following from C4/C5.

**(C5-out).** In `A = Cx/≈` there is an identity

    N · S_p = (1+i)⁷ · z,      z = a ℤ_(2)[i]-polynomial expression in "generators" g_1, …, g_m,

where:

- `N` is odd;
- each generator is a root of a monic polynomial whose coefficients are `ℤ_(2)[i]`-polynomials in
  earlier generators.

The generators are `x_w`, `1/x_w`, `x_{(1+i)w}`, `u_w`, `ζ_p`, `√π` and `√π̄` (Zhao form), the
`(Nβ/p)`, and `τ_p` (Hecke form).

- The exponent 7 is `ord₂ ≥ 7/2` (l4 §7.3: `ord Y₁ ≥ 7/2`, and the Euler terms have `ord ≥ 4`), written
  as a power of `(1+i)`.
- *unverified:* that C5 really delivers this shape. The float check of l4 §2.2 says so, and every
  ingredient there is a sum of products of these generators.

**(V-out).** `16 ∣ S_p`. Since `S_p ∈ ℤ` (see below), `(1+i)⁷ ∣ S_p` in `ℤ_(2)[i]` forces
`v₂(S_p) ≥ 4`.

**`Im S_p = 0` for `p ≡ 1 (4)`.**

- This follows from `KM8.kappa_conj` (`κ(4(p−a)/p) = conj κ(4a/p)`) together with `(p−a | p) = (a | p)`.
- It is about 30–80 lines. *unverified* whether it is already stated for general `p ≡ 1 (4)`;
  `BSDnBirchSum` has the `pq` analogue.

## 2. Lemma A in integrality form (piece V2)

### 2.1 The doubling-period polynomial (*proved (paper)*, *numerical* k ≤ 4)

Use homogeneous doubling on `y² = x³ − x`:

    N_0 = X,  D_0 = 1,   N_{j+1} = (N_j² + D_j²)²,   D_{j+1} = 4·N_j·D_j·(N_j² − D_j²).

**Division-free orbit identity.** If `x_{j+1}·4x_j(x_j²−1) = (x_j²+1)²` (this is `LemnOrbit.step`), then
`N_j(x_0) = x_j·D_j(x_0)` for all `j`.

- It holds in any commutative ring. The proof is induction: `N_{j+1}(x_0) = D_j⁴(x_j²+1)²` and
  `D_{j+1}(x_0) = D_j⁴·4x_j(x_j²−1)`.
- With `x_k = x_0` this gives **`Φ_k(x_0) = 0`**, where `Φ_k := N_k − X·D_k`.

**Coefficients.**

- `N_k` is monic of degree `4ᵏ`, and `N_k(0) = 1`.
- `D_k = 4·(⋯)` has degree `4ᵏ − 1` and `D_k(0) = 0`.
- Hence `deg Φ_k = 4ᵏ`, `lc Φ_k = 1 − 4ᵏ`, and `Φ_k(0) = 1`.
- For the Lean proof only these three facts are needed:
  - `N_k` is monic of degree `4ᵏ`;
  - `deg D_k ≤ 4ᵏ − 1` and `D_k ≡ 0 (mod 4)`, so `lc Φ_k` is odd without computing it exactly;
  - `N_k(0) = 1`.

**Consequences.** Let `x` have a periodic doubling orbit, and suppose `x` is invertible.

- `1/x` is a root of the **monic** reversed polynomial, so it is an algebraic integer.
- `x` is a root of `Φ_k/(1 − 4ᵏ)`, which is monic over `ℤ[1/odd]`.
- In particular every `x(P)` and every `1/x(P)` with `P` of odd order is integral over `ℤ_(2)`.

This is the integrality counterpart of `lemnA_v_x`. *Remark:* `∏ roots = ±1/(4ᵏ−1)`. So `x(P)` is not
integral at the odd primes dividing `4ᵏ − 1`, as expected from the formal group at `p`.

### 2.2 The `μ₄`-orbit sum (*proved (paper)*, *numerical*)

Write `x_M = x((1+i)P) = (x²−1)/(2ix)` and `x_2 = x(2P)`. Set `u = (1+i)³/(x²+1)`.

    u² = −1/(x²·x_M·x_2),          Σ_{ζ∈μ₄} E(u₂ + [ζ]P) = 2(1+i)(x²−1)/(x²+1) = 2·x·x_M·u.

- `(1+i)P` and `2P` again have periodic doubling orbits; `LemnOrbit.mapM` is the template.
- By §2.1, `x`, `x_M`, `1/x`, `1/x_M` and `1/x_2` are integral, so `u` is integral.
- Therefore **orbit sum = 2 × (integral)**, and this replaces `lemnA_mu4_sum`.
- Equivalently, `w := (1+i)(x²−1)/(x²+1)` satisfies `w² = −x_M/x_2`.

**What V2 does not need:** division polynomials, the fact that every root of `ψ_p` is an `x(P)`, or any
field structure. Invertibility of `x_j` and `x_j² + 1` comes as `Apart0` data (a `Type` in `CxZero`,
so no choice). It must be supplied by C3/C4 anyway, because `E` is defined through chord slopes.

## 3. The combining step: local Nakayama by elimination (pieces V3 and V4)

Let `Z₂ := ℤ_(2)[i] = {a/d : a ∈ ℤ[i], d odd}`.

- Its units are exactly the `a/d` with `N(a)` odd: the inverse is `d·ā/N(a)`.
- So `1 + (1+i)Z₂ ⊆ Z₂ˣ`. This is the only "local ring" fact used.

**V3 (finite subring).** Let `B = Z₂`-span of the monomials `∏ g_l^{e_l}` with `e_l < d_l`.

- `B` contains `1` and is closed under multiplication by each `g_l`. To see this, reduce `g_l^{d_l}`
  by its monic relation; its coefficients are polynomials in earlier generators, which lie in `B` by
  induction.
- Hence `B` is closed under multiplication, and `z ∈ B`.
- Membership is a Prop-level `∃` of coefficient lists. That is fine, because the goal is `False` or a
  divisibility, so no data is extracted.

**V4 (Nakayama, no determinant).** *proved (paper), standard.*

- Suppose `16 ∤ S_p`. Write `S_p = 2ᵉ·o` with `e ≤ 3` and `o` odd.
- Then `r := N·S_p/(1+i)⁷ ∈ ℚ(i)` has `t := 1/r = (1+i)^{7−2e}·(unit) ∈ (1+i)Z₂`.
- In `A` we have `r = z ∈ B`, so `r·b_j = Σ_k a_{jk} b_k` with `a_{jk} ∈ Z₂`, that is,
  `b_j = t·Σ_k a_{jk} b_k`.
- **Eliminate.** `(1 − t·a_{nn})·b_n = t·Σ_{k<n} a_{nk} b_k`, and `1 − t·a_{nn}` is a unit of `Z₂`.
  So `b_n = t·Σ_{k<n} a′_{nk} b_k`. Substituting into the rows `j < n` keeps the same shape, with
  `n − 1` generators and coefficients still in `Z₂`.
- By induction, all `b_j = 0`, so `1 = 0` in `A`. That is false in `Cx` (the reflection lemma, V1).
- So `16 ∣ S_p`.

This replaces the "determinant trick" proposed in hecke_scoping §3 V. The determinant trick would need
`det`/`adjugate` for matrices of symbolic size. Mathlib has `Matrix.adjugate_mul`, but
`GroupTheory/Perm/Sign.lean` uses `Classical.not_not` in lemmas on the `det` path. So it is very
likely **not** choice-free (*unverified*; one `#print axioms Matrix.adjugate_mul` would settle it). A
hand-rolled `det` for a setoid ring would cost 0.8–1.5 kloc. The elimination needs neither.

**A note on "trace/norm" arguments.** "The trace of a 2-integral element is 2-integral" needs Galois
conjugates, and so a Galois or embedding theory that `Cx` cannot supply choice-free. The argument
"a Gaussian rational that is integral over `Z₂` lies in `Z₂`" is exactly V4. So there is no slicker
route than V3 + V4.

## 4. The routes compared

| route | what must be formalised | reuses | size | risk | verdict |
|---|---|---|---|---|---|
| **1/4: integrality + elimination (recommended)** | V1 `CxQ := Cx/≈` as a mathlib `CommRing` (`Quot.sound` is allowed), plus `ℚ(i) → CxQ` reflects 0, plus `ℤ_(2)[i]` scalars; V2 `Φ_k` (monic, odd lc, `Φ_k(0) = 1`), the orbit identity, integrality of `x^{±1}`, and `u² = −1/(x²x_Mx_2)`; V3 the monomial span closed under ×; V4 elimination over `Z₂`; V5 assembly, `Im S_p = 0`, `16 ∣ S_p` | `Cx` ring laws (`Constructive/Complex.lean`); `Apart0`, `Cx.inv` (`CxZero`); `LemnOrbit`, `lemn_comm_step`; `KM8.kappa_conj`; Gauss sum `G² = q e₀ − N` in `GRP q` (`BSDpRecip`) for `τ_p² = p`; optionally `PureReal.CR` + `cring` (setoid rings, axiom-free) and `PPoly` for the polynomial degree lemmas | V1 0.2–0.4, V2 0.3–0.6, V3 0.3–0.6, V4 0.3–0.5, V5 0.1–0.3: **1.2–2.4 kloc** | low-medium (bookkeeping of symbolic monomial lists; whether C5 delivers the (C5-out) shape) | **do this** |
| 1 as originally proposed (division polynomials) | `ψ_n` for `y² = x³ − x`, the fact that its roots are the `x(P)`, the determinant trick | none (no division polynomials or `det` in the tower) | 2.5–5 kloc | medium-high | superseded: `Φ_k` replaces `ψ_p`, and elimination replaces `det` |
| 2: finite fields `𝔽_ℓ` | — | the probes (`l4/probe_modl.py`) | — | — | **no.** In odd characteristic `v₂` is invisible. A CRT/rational-reconstruction certificate of the characteristic polynomial (what the probe does) works per prime `p`, never uniformly, and per `p` it is dominated by `decide` on `K41.S p`. Test oracle only |
| 3: concrete 2-adic field | `ℚ(i)(x(E[p]), ζ_p, √π)` as an explicit field with decidable `≠ 0` (for `LemnField.inv`) and a multiplicative `v` with `v(2) > 0` | `LemnField`/`LemnVal` | 5–10 kloc | high | **no.** Gauss-norm or Newton-polygon valuations on `ℚ(i)[X]/(f)` are multiplicative only when `f` is irreducible over the completion: this is not uniform in `p` and needs Hensel/Krasner. The minimum over embeddings is only sub-multiplicative. Even a per-orbit field only gives "each `w_O` is a unit", and summing the orbits still needs V3 + V4 |
| 4 alone (Lemma A as integrality) | = V2 | — | — | — | the core of the recommended route |

**Why not instantiate `LemnField` on `Cx` or on `CxQ`?** `LemnField.inv` must be total, with
`a ≠ 0 → a·inv a = 1`. In `Cx`, `≠ 0` does not give `Apart0`, so no constructive inverse exists for it.
For the same reason `LemnOrbit.mapM` must be restated with explicit inverses. That is a few lines,
because `lemn_comm_step` is a ring identity.

## 5. Single best next concrete Lean step

**`Millennium/LocalNakayama.lean` (V4 + the units of `Z₂`), about 0.3–0.5 kloc.** Statement, for any
mathlib `CommRing A` with a ring map from `ℤ[i]` and inverses of odd integers:

> if `b : List A` spans a `Z₂`-submodule containing `1`, `t ∈ (1+i)·Z₂`, and every `b_j = t·Σ_k a_jk b_k`
> with `a_jk ∈ Z₂`, then `(1 : A) = 0`.

- It is independent of `p`, of analysis and of C5.
- It is the only step that replaces a piece the repo would otherwise need a determinant for.
- It settles the main risk of V.
- Then V2 (`LemniscateIntegral.lean`: `Φ_k`, orbit identity, the integral `u`), then V3 and V1.

Everything is checkable by `#print axioms` against `[propext, Quot.sound]`.

## 6. Script

`scripts/explore/v2/phi_check.py`. Usage: `python3 phi_check.py [KMAX] [P ...]`.

- **Part 1:** `Φ_k` for `k ≤ 4` exactly. The degree is `4ᵏ`, the leading coefficient `1 − 4ᵏ` (that is,
  −3, −15, −63, −255), and `Φ_k(0) = 1`. All OK.
- **Parts 2–3:** for every point of order `p ∈ {3, 5, 13, 17, 41}` (8 to 1680 points, mod a split
  prime `ℓ`), the following all hold:
  - the division-free orbit identity `N_j(x) = x_j D_j(x)`;
  - `Φ_k(x) = 0`, with `k` minimal such that `2ᵏ ≡ ±1 (mod p)`;
  - `x((1+i)w) = (x²−1)/(2ix)`, computed by the group law;
  - `w² = −x_M/x_{2P}` for the §2.2 `w = (1+i)(x²−1)/(x²+1)`.
- It reuses `l4/probe_modl.py` for the curve arithmetic.

## 7. Unverified

- That C5 outputs the (C5-out) shape (§1).
- Whether mathlib's `det`/`adjugate` is choice-free. It is no longer needed.
- Whether `Im S_p = 0` for `p ≡ 1 (4)` is already in the repo.
- The kloc estimates.
