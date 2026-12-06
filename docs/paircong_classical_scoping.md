# Scoping: discharging route C+'s place datum (`PairCong` / `PlaceAt2`) in the classical Audit tier

**Status (2026-12-06):** scoping note. No Lean was written. Mathlib was inspected at the repo's pinned
version (`lean/lake-manifest.json`: mathlib `v4.29.0-rc6`, sources in
`/shared/repos/theory/lean/.lake/packages/mathlib`). Every mathlib name cited below was found by grep, and
the load-bearing ones were also checked with `#check` in a scratch file.

**Question.** How much does it cost to discharge the route C+ hypothesis in `lean/TDLean/Audit/`, where
`Classical.choice` and all of mathlib are allowed? Compare with the choice-free elementary route of
`docs/placeat2_scoping.md`: 9–16 kloc, plus 3–8 kloc for a uniform S1. A classical discharge would give, as
an earlier milestone, *BSD for `E_p : y² = x³ − p²x`, `p ≡ 1 (8)`, `p ≠ x² + 32y²`, unconditional, with a
classical step*.

**The interface.** `Millennium/HeckeC3PairCong.lean` and `Millennium/HeckeC5Relabel.lean` are **not on
main** yet: the last commit read was `387a1330`. So this note uses `PairCong` as described in
`placeat2_scoping.md` §1.2:
- one ring map `φ : A → B`;
- the pairing congruence `pc` and the residue condition `res`;
- the squared identity `(pS)² = (1+i)¹⁴·p·W²` in `A`.

It also uses the existing `HeckeC3Place.Place2` / `PlaceAt2`, which the current Audit bridge
`Audit/BridgeBSDp1Place.BSD_Ep1_of_PlaceAt2` consumes.

Tags: *proved (paper)*, *mathlib* (present at the pinned version, path given), *absent* (grep finds
nothing), *estimate*.

## 0. Verdict

1. **P0 does disappear classically. It costs about 0.3–0.5 kloc** (§3.1, §4.1).
   - `Audit/BridgeCxProto.toC : Cx → ℂ` already exists. It respects `+`, `·`, `−`, and
     `cx_eqv_iff : Cx.Eqv z w ↔ toC z = toC w`. So it descends to an **injective ring map
     `CxQ →+* ℂ`**, about 0.1 kloc.
   - Route C's values are then complex numbers that are algebraic, which is cheap to show (§3.2). Take `F`
     to be the number field they generate inside `ℂ`, take a prime `𝔓 | 2` of `𝓞 F`, and let `B` be the
     localisation at `𝔓`, as a **subring of `ℂ`**.
   - `PlaceHom.f z := if toC z ∈ B then ⟨toC z, _⟩ else 0`. This needs `Classical.dec` and nothing more.
     `Lp := toC⁻¹(B)` is automatically a `SubR`.
   - No kernel, no `[L:K] = |G|`, no Vandermonde transport.
2. **What P0's removal saves is small**, because P0 was not the expensive part of the elementary route.
   - The elementary route spends 4–7 kloc on the torsor algebra, the Vandermonde transport, the counting
     argument and the local ring.
   - Classically, these become mathlib's Hilbert ramification theory plus glue: 2–4 kloc. Mathlib provides
     transitivity on primes, `|inertia| = e`, and the different ideal. The glue covers the number field
     inside `ℂ`, the inertia element `τ` with `τ(i) = −i`, and a local-structure lemma, needed because
     `τz − z ∈ 2B` does not come for free (§4.1, C4).
3. **The two critical-path items are not provided by mathlib in any form**, and their classical versions
   cost about as much:
   - **(R)/(Z)**: the CM action on route C's labels, and the fact that route C's values are the *whole*
     root set of a polynomial over `K = ℚ(i)`. Classically this is 2.5–5 kloc, against 3–6 elementary.
     Mathlib's group law, `Point.map` and the degree of `preΨ_n` help. The analytic-to-algebraic matching
     does not get cheaper.
   - **S1** (unramified at 2) is 3–6 kloc classically, against 3–8 elementary. The core fact, "reduction of
     the good model `E_D` is injective on odd torsion", is the same in both. Mathlib has the *predicate*
     `IsGoodReduction` but no reduction map on points, no formal groups, no Néron–Ogg–Shafarevich, and no
     discriminant of division polynomials.
   - Mathlib has **no class field theory** and **no complex multiplication** at all.
4. **Totals** (§5):
   - classical route **8–17 kloc**, against **12–24 kloc** for the elementary route with uniform S1;
   - most of the classical cost can be **shared** with the elementary route: (R)/(Z) built choice-free in
     `CxQ` and moved to `ℂ` through `toC`; the S1 core lemma stated over an abstract valuation; and
     `c5_out_relabel`;
   - the **classical-only** layer is **3–7 kloc**. It replaces an elementary-only layer of 4–7 kloc.
5. **Recommendation** (§6): **do not start a separate classical discharge now.** The savings are marginal,
   about 1–3 kloc net and possibly zero after mathlib API friction. They also sit off the critical path.
   - Build the shared pieces first, choice-free: `c5_out_relabel`, `PairCong`, (R)/(Z), and the S1 core
     over an abstract valuation.
   - Then choose between the torsor/counting layer (elementary) and the 3–7 kloc Audit layer (classical).
     The classical layer is a sound **fallback**, if the torsor counting or the `B_j` local rings turn out
     harder than estimated. It reaches the same milestone with lower mathematical risk in that layer.

## 1. What a classical discharge must produce

`Audit/BridgeBSDp1Place.BSD_Ep1_of_PlaceAt2` already turns `PlaceAt2 p` into BSD for `E_p` on the family.
`HeckeC3PlaceFinal.S_ne_of_placeAt2'` is choice-free; the bridge adds Barrucand–Cohn and
`BSD_Ep1_of_S`. So a classical milestone needs a theorem `placeAt2_classical : IsPrime p → p % 8 = 1 →
PlaceAt2 p`, or the corresponding `PairCong` theorem once that interface lands, with
`[propext, Classical.choice, Quot.sound]` allowed.

**`PlaceAt2` versus `PairCong`: this matters classically.**
- `Place2` has an `S2` field: `ψ(w(x, y)) = φ(w(x, −y))`. Together with `inert`, it forces the inertia
  involution at `v₀` to act on labels as exactly `σ_e c`, with `e = (1, −1)`, for route C's **fixed** base
  point `obB P r …`.
- A classical inertia element `τ` at an arbitrary `𝔓 | 2` acts as `σ_γ c` with `γγ̄ ∈ μ₄` (§4.1, C5).
  To reach `γ = e` you must either:
  - move `𝔓` by some `σ_g ∈ Gal(L/K)` with a prescribed `g/ḡ`. That needs **surjectivity**
    `Gal(L/K) ≅ G`, which is the CM main theorem (review G2); or
  - **relabel** the orbit (`c5_out_relabel`, `placeat2_scoping` §5.2) and use a `PairCong`-style interface
    that accepts relabelled data.
- So the classical discharge should target **`PairCong` with relabelling**, not the current `PlaceAt2`.
  Proving `PlaceAt2` itself classically would need surjectivity:
  - via ramification at `π` (Eisenstein / Lubin–Tate), *estimate* 2–5 kloc, high risk;
  - or via CFT, which is absent (§2).

## 2. Mathlib inventory (pinned version; paths relative to `Mathlib/`)

| area | status | where / what | relevance |
|---|---|---|---|
| number fields, `𝓞 K` | **present** | `NumberTheory/NumberField/Basic.lean`, `…/Norm.lean`, `…/Ideal/`, `…/Units/` | the field `F ⊂ ℂ` and its ring of integers |
| Dedekind domains, adic valuations | **present** | `RingTheory/DedekindDomain/{Basic,Dvr,AdicValuation,Factorization,IntegralClosure}.lean` | `𝓞 F` is Dedekind; `𝔓`-adic valuation for Lemma A |
| ramification index, inertia degree, `Σ e f = n` | **present** | `NumberTheory/RamificationInertia/Basic.lean` (`Ideal.ramificationIdx`, `Ideal.inertiaDeg`, `Ideal.sum_ramification_inertia`) | |
| Galois ramification: transitivity, `r·e·f = |G|`, `|I| = e` | **present** | `NumberTheory/RamificationInertia/Galois.lean`: `Ideal.exists_smul_eq_of_isGaloisGroup`, `Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn`, `Ideal.card_inertia_eq_ramificationIdxIn`, `card_stabilizer_eq_card_inertia_mul_finrank` | replaces the elementary counting argument |
| decomposition and inertia groups and fields | **present** | `RingTheory/Ideal/Defs.lean:152` (`Ideal.inertia`), `MulAction.stabilizer`; `NumberTheory/RamificationInertia/HilbertTheory.lean` (decomposition and inertia fields as `IsGaloisGroup` instances); `FieldTheory/Galois/IsGaloisGroup.lean` (new API) | `τ` and the inertia field |
| higher ramification groups (`G₁`), `G₀/G₁ ↪ k^×` | **absent** | — | needed for `τz − z ∈ 𝔓²`; replaced by a local-structure lemma (C4) |
| unramified / étale algebras | **present** | `RingTheory/Unramified/*` (`Algebra.IsUnramifiedAt`, `LocalStructure`), `RingTheory/Etale/*` (`StandardEtale`, `Algebra.Etale`); `NumberTheory/RamificationInertia/Unramified.lean` (`Algebra.isUnramifiedAt_iff_of_isDedekindDomain`: unramified ⟺ `e = 1`) | |
| different ideal | **present** | `RingTheory/DedekindDomain/Different.lean`: `aeval_derivative_mem_differentIdeal` (`L = K[x]` ⟹ `f′(x) ∈ 𝔇`), `not_dvd_differentIdeal_iff` (`𝔓 ∤ 𝔇` ⟺ unramified), transitivity | **this is the classical "étale via separability" step**: `f′(y) ∉ 𝔓` ⟹ `e = 1` |
| discriminants | **present** (polynomial, algebra, number field) / **absent** (division polynomials) | `RingTheory/Discriminant.lean` (`Algebra.discr`), `NumberTheory/NumberField/Discriminant/{Defs,Basic,Different}.lean` (`NumberField.discr`, `absNorm_differentIdeal`), `Polynomial.discr`; nothing on `disc ψ_n` | the formula of `placeat2_scoping` §3.3 would have to be built (5–10 kloc) |
| Kummer–Dedekind | **present** | `NumberTheory/KummerDedekind.lean` (general, conductor coprime); `NumberTheory/NumberField/Ideal/KummerDedekind.lean` (`primesOverSpanEquivMonicFactorsMod`, `ramificationIdx_…_symm_apply`, over `ℤ` only) | stated for `ℤ` and primes `p`, not for `ℤ[i]` and `(1+i)`; the different-ideal route above is simpler |
| Eisenstein | **present** | `RingTheory/Polynomial/Eisenstein/{Basic,IsIntegral}.lean` | local structure `B = B_E[1+i]` (C4); surjectivity via `π` (not recommended) |
| Galois theory, splitting fields, normal closure | **present** | `FieldTheory/Galois/*`, `FieldTheory/SplittingField/*`, `FieldTheory/Normal/*`, `IntermediateField.adjoin`, `IsAlgClosed.lift` | `F` and its Galois closure inside `ℂ` |
| local fields: `ℚ_[2]`, `ℤ_[2]`, `ℚ̄₂`, `ℂ₂` | **partial** | `NumberTheory/Padics/{PadicNumbers,PadicIntegers,Hensel,Complex}.lean` (`PadicAlgCl p`, `PadicComplex p` with the extended norm); `NumberTheory/NumberField/{Completion,FinitePlaces}.lean` | there is a valued field containing the points, but no local Galois or ramification theory and no link from `𝔓`-inertia to local inertia |
| Gaussian integers | **present** | `NumberTheory/Zsqrtd/GaussianInt.lean`, `…/QuadraticReciprocity.lean` | |
| Weierstrass curves, group law, base change | **present** | `AlgebraicGeometry/EllipticCurve/{Weierstrass,Affine/*,Jacobian/*,Projective/*}.lean`; `AddCommGroup` on points over a field; **`Affine.Point.map : (F →ₐ[S] K) → W⟮F⟯ →+ W⟮K⟯`** (`Affine/Point.lean:793`) | Galois equivariance of `[n]`, and of `[β]` once `[i]` is added |
| division polynomials | **partial** | `AlgebraicGeometry/EllipticCurve/DivisionPolynomial/{Basic,Degree}.lean`: definitions via EDS, `natDegree_preΨ` (`(n²−1)/2` for odd `n`), leading coefficients | **no** link `ψ_n(x(P)) = 0 ⟺ nP = 0`, **no** `#E[n] = n²`, **no** discriminant |
| torsion | **absent** beyond 2-torsion | `Weierstrass.lean` (`twoTorsionPolynomial`, `twoTorsionPolynomial_discr`) | |
| minimal models, good reduction | **partial** | `AlgebraicGeometry/EllipticCurve/Reduction.lean` (`IsIntegral`, `IsMinimal`, `reduction` of the *curve*, `IsGoodReduction`, over a DVR's fraction field) | **no** reduction map on points, **no** formal group |
| Weierstrass `℘` | **partial** | `Analysis/SpecialFunctions/Elliptic/Weierstrass.lean` (`PeriodPair.weierstrassP`, periodicity, `derivWeierstrassP_sq`) | **no** addition theorem, **no** uniformisation `ℂ/Λ ≅ E(ℂ)` |
| Jacobi theta | **present** | `NumberTheory/ModularForms/JacobiTheta/*` (`jacobiTheta₂`) | not needed: route C's own thetas move across via `toC` |
| CM (complex multiplication of elliptic curves) | **absent** | `NumberField/CMField.lean` is about CM *fields*, unrelated | (R), surjectivity |
| class field theory | **absent** | grep for ClassField / Artin map / ray class finds nothing | route (c) |
| Serre–Tate / Néron–Ogg–Shafarevich / formal groups | **absent** | grep finds nothing | route (b) must build its core |

## 3. The analytic-to-algebraic bridge

### 3.1 `CxQ → ℂ` exists, up to a 0.1 kloc lift

- `Audit/BridgeCxProto.lean` has:
  - `toC : Cx → ℂ`;
  - `toC_add`, `toC_mul`, `toC_neg`;
  - `cx_eqv_iff : Cx.Eqv z w ↔ toC z = toC w`;
  - a section `ofC`.
- It is used by `BridgeCxRH`, `BridgeCxLim`, `BridgeCxExp`, `BridgeCxHolo` and others (24 Audit files
  mention `toC`). **No file maps `CxQ` itself.**
- `toCQ : CxQ →+* ℂ := Quotient.lift toC (cx_eqv_iff.1)` is well defined by `cx_eqv_iff.1`, and
  **injective** by `.2`.
- So **every `CxQ` identity of route C**, including `c5_out` (`p·S = (1+i)⁷τ_p·W`), `GaussSq`, N1
  (`c(w_v) = −i·w_{v̄}`) and Lemma A's algebraic form, **holds in `ℂ` for free**.

### 3.2 Route C's values are algebraic, and integral at 2. Cheap: 0.5–1.2 kloc

`LemniscateIntegralMu4.InvOrbit R` carries:
- `step : x_{j+1}·4x_j(x_j² − 1) = (x_j² + 1)²` (doubling on `y² = x³ − x`);
- `per : x_k = x_0`;
- the inverses `xinv` and `minv`.

Let `D = N/Δ`, with `N = (x² + 1)²` and `Δ = 4x(x² − 1)`, and iterate:
`N_{j+1} = (N_j² + Δ_j²)²` and `Δ_{j+1} = 4N_jΔ_j(N_j² − Δ_j²)`. Then `x_0` is a root of `N_k − X·Δ_k`.
- `deg N_k = 4^k` with leading coefficient 1, and `deg Δ_k = 4^k − 1` with leading coefficient `4^k`. So
  `N_k − XΔ_k` is nonzero with leading coefficient `1 − 4^k`, which is **odd**.
- Hence every orbit value is **algebraic over `ℚ`** and **integral over `ℤ_(2)`** (*proved (paper)*).
- The inverses make the denominators nonzero along the orbit.
- `w = (1+i)(x² − 1)/(x² + 1)`, `x_M` and `1/x₂` are then algebraic by `IsAlgebraic` closure.
- Define `F := IntermediateField.adjoin ℚ {i, all route-C values}`, which is finite-dimensional, or its
  normal closure inside `ℂ`.
- **`ζ_p` is not needed** under `PairCong`, whose identity is squared, so `τ_p² = p` replaces `ζ`. This
  avoids the fact that the ray class field contains `ℚ(ζ_p)`, which is CM theory. `Place2` *does* require
  `Lp_zeta`; adjoining `ζ_p` is harmless for the place (`p` is odd, so it is unramified at 2), but then
  `F` is a compositum (see C3).

### 3.3 What is *not* cheap: labels and the full root set, (R)/(Z)

The digit argument needs the inertia `τ` to act on labels as `h ↦ γh̄`. That requires two facts.
- **(R) Equivariance under CM multiplication.** `σ(w_{βO₀}) = w_{σ̃(β)·σ(O₀)}`.
  - Classically: identify route C's points with mathlib points `P_β = [β]P₀ ∈ E(ℂ)`. Then
    `Point.map` (a group hom) and `[i](x, y) = (−x, iy)` give `σ([β]P) = [σ(β)]σ(P)`.
  - The identification itself needs route C's analytic `x(u)` to satisfy the **addition law** on
    `(1/p)ℤ[i]`. This means T1 (`Constructive/CxEllWr`), `[1+i]`/`[i]` (`CxEllCM`) and an addition chain.
    This is the same matching the elementary (R) needs. Classically it is somewhat easier: `ℂ` is a
    field, apartness side conditions become `≠ 0`, and associativity comes from mathlib.
- **(Z) Completeness.** `σ(P₀)` must again be one of route C's points, i.e. `E[p] ⊆ ℤ[i]·P₀`.
  - Mathlib has **no `#E[n] ≤ n²`**, and no link from `ψ_n` to `[n]`.
  - Cheapest path: show `ψ_p(x(P_β)) = 0` from route C's theta identities. T1 is the EDS-type relation,
    and `ψ_n` is defined by an EDS. Add distinctness (route C's `CxEllApart*`) and mathlib's
    `natDegree_preΨ = (p²−1)/2`. Then route C's `(p² − 1)/2` x-values are **all** the roots, so the set is
    `Gal(ℚ̄/ℚ)`-stable.
  - The elementary route needs the same fact to know `F_off ∈ K[T]`. `placeat2_scoping` §5 does not cost
    it separately; it is presumably inside its (R) estimate.

*Estimate*: (R) + (Z) is **2.5–5 kloc classically**, against 3–6 elementary. Most of it, the theta-side
identities, can be written once, choice-free in `CxQ`, and transported by `toCQ`.

## 4. The candidate classical routes

### 4.1 Route (a): mathlib Galois and ramification on the explicit data. Recommended form

| piece | content | mathlib support | *estimate* |
|---|---|---|---|
| C0 | `toCQ : CxQ →+* ℂ`, injective | `BridgeCxProto.toC` | 0.1–0.3 |
| C1 | algebraicity and 2-integrality (§3.2); `F ⊂ ℂ`, Galois closure; `𝓞 F` | `IntermediateField.adjoin`, `normalClosure`, `NumberField` | 0.5–1.2 |
| C2 | (R) + (Z) (§3.3): Galois acts on route C's points `ℤ[i]`-semilinearly, `σ(P₀) = [γ_σ]P₀` | `Affine.Point.map`, group law, `natDegree_preΨ` | 2.5–5 (mostly shared) |
| C3 | **S1**: `e(𝔓 | (1+i)) = 1` in `F/K` (two variants below) | `aeval_derivative_mem_differentIdeal`, `not_dvd_differentIdeal_iff`, `isUnramifiedAt_iff_of_isDedekindDomain`, `card_inertia_eq_ramificationIdxIn`, `ramificationIdxIn_mul_ramificationIdxIn` | 3–6 (core shared) |
| C4 | the place: `𝔓 | 2` exists (`exists_ideal_over_maximal_of_isIntegral`); `|I_𝔓| = e(𝔓|2) = 2`, so the nontrivial `τ ∈ I_𝔓` has `τ(i) = −i`; `B := (𝓞 F)_𝔓 ⊂ ℂ`, `can2`, `1 ∉ (1+i)B`; **local structure** `B = B_E ⊕ (1+i)B_E` (`E` the inertia field, `1+i` a root of the Eisenstein `X² − 2X + 2`), hence `τz − z = −2bi ∈ 2B` | `Ideal.inertia`, `HilbertTheory`, Eisenstein `mem_adjoin_of_…_isEisensteinAt` (stated for a `PowerBasis` over a field, so it needs adapting) | 1–2.5 |
| C5 | the label class of `τ`: `τ(w_h) = −i·w_{γh̄}` with `γγ̄ ∈ μ₄` (from C2 and N1 moved to `ℂ`); Step 2's residue argument excludes `γ ∼ (1,1)`; **relabel** by `g` with `γḡ/g = e` (`c5_out_relabel`, shared) | — | 0.3–0.6 (+0.5–1 shared) |
| C6 | `ResA` / Lemma A at `𝔓`: instantiate the existing valuation-style Lemma A (`LemniscateOddTorsion`) with the `𝔓`-adic valuation; `rad` holds since `B/𝔓` is perfect of characteristic 2 | `HeightOneSpectrum.valuation` | 0.3–0.8 |
| C7 | `PlaceHom` by choice (§0.1), the `PairCong` instance, and the bridge to `BSD_Ep1_of_S` | — | 0.3–0.6 |

**C3, two ways to obtain S1** (they share the core lemma *K*: in the good model of `E_D`, `D = 1+2i`, over
a 2-adic DVR, odd-order points have integral `X`, and reduction is injective on them. See
`placeat2_scoping` §3.2 (b)):

- **C3-disc**: *K* gives Lemma B, which gives `v₂ disc F_off = 0` (`DiscOdd`).
  - With (R), `L = K(y_{O₀})`. `minpoly | F_off` and `F_off′(y_{O₀})` is a unit, so `minpoly′(y) ∉ 𝔓`.
    Then `aeval_derivative_mem_differentIdeal` and `not_dvd_differentIdeal_iff` give `e = 1`.
  - Glue about 0.5–1 on top of *K* and the explicit `F_off`.
  - Cheaper than the elementary étale-algebra construction (`ℤ₂[i][T]/F_y` and its factors `B_j`), but it
    still needs `F_off` and its 2-integrality.
- **C3-NOS** (the easy direction of Néron–Ogg–Shafarevich):
  - Let `σ` be in the inertia group of `𝔓′` in `F′ = F(δ, y-coordinates of E_D[p])`, over `K`.
  - `σ` acts trivially on `𝓞/𝔓′` and commutes with reduction, so by *K* it fixes `E_D[p]`. Hence it fixes
    `x_D² = D·x²`, hence it fixes `F`.
  - So `I(F′/K) ⊆ Gal(F′/F)`, and the cardinality and multiplicativity lemmas give `e(F/K) = 1`.
  - Needs a reduction map on points over `(𝓞 F′)_{𝔓′}`, built here, about 1.5–3 kloc, because mathlib
    reduces only the *curve*. It does **not** need `F_off`, Lemma B or any discriminant.

Either variant: **3–6 kloc** for S1 including *K*. *K* alone is about 2–4 kloc, and is shared if it is
stated over an abstract valuation (the `LemnVal` style).

**Does classical logic remove P0? Yes, completely.**
- `B` is a subring of `ℂ`, and `φ` is `toCQ` corestricted, made total by `Classical.dec`.
- The `PairCong` algebra `A` can be `B` itself, or `toCQ⁻¹(B)`.
- The identity `ident` is route C's identity pushed through `toCQ`.
- None of these is needed any more: the torsor algebra `A = K[T]/F_off`, the `K`-rational action
  `T ↦ R_β(T)` *on `A`*, the Vandermonde transport, or the orbit-counting bound.
- What remains of S2: the *label action* (C2, C5), which is a property of honest Galois automorphisms of
  `F`, and the relabelling.

**Route (a) total: about 8–17 kloc**, the sum of C0–C7. Risk: **medium**.
- The main risk is C2 (the analytic-to-algebraic matching), as in the elementary route.
- A secondary risk is mathlib API friction:
  - `𝓞` of an `IntermediateField ℚ ℂ`;
  - `IsGaloisGroup` (a new API) instances for `Gal(F/ℚ)` acting on `𝓞 F` and its localisation;
  - separability of residue extensions, needed by `card_inertia_eq_ramificationIdxIn`; it is automatic for
    finite fields, but has to be supplied.

### 4.2 Route (b): Serre–Tate / Néron–Ogg–Shafarevich in full

- In full generality ("good reduction ⟺ `T_ℓ` unramified", formal groups, Néron models) this is far beyond
  what is needed: 12–25 kloc, the band of `placeat2_scoping` §8. It is high risk, and mathlib has none of
  it.
- The only part worth building is the easy direction for one explicit curve. That is C3-NOS above,
  already inside route (a).
- Serre–Tate gives neither the label action (C2) nor completeness (Z).
- **Not recommended as a separate route.**

### 4.3 Route (c): class field theory

- Mathlib has **no CFT** at the pinned version: no Artin map, no ray class fields, no reciprocity.
- To identify `L = K(x²(E[p]))` with the ray class field mod `p` you also need the CM main theorem
  (Shimura reciprocity), which is absent too.
- *Estimate*: 30+ kloc for CFT-lite, plus CM. Very high risk.
- Its only real gain would be **surjectivity** `Gal(L/K) ≅ G`, i.e. `PlaceAt2` as currently stated. The
  relabelling corollary removes that need for a few hundred lines.
- **Rejected.**

## 5. Cost comparison and sharing

| item | elementary (`placeat2_scoping` §8) | classical route (a) | shareable? |
|---|---|---|---|
| (R) CM maps + `CxQ` compatibility, and (Z) the root set | 3–6 ((Z) implicit) | 2.5–5 | **yes**: theta-side identities choice-free in `CxQ`, moved by `toCQ` |
| S1 core *K* (odd torsion of `E_D` integral; reduction injective) | part of 3–8 | part of 3–6 | **yes**, if stated over an abstract valuation (`LemnVal` style); classical instantiates it with `𝔓`-adic valuations |
| S1 conversion to unramified | étale `ℤ₂[i][T]/F_y`, Lemma B, separability of `ψ̄_p` | C3-disc (different ideal) or C3-NOS (inertia on reduction), 0.5–3 | no |
| P0 | Vandermonde transport, 1–2 | `toCQ` plus choice, 0.3–0.5 | — |
| `c5_out_relabel` | 0.5–1 | 0.5–1 | **yes** (generic ring) |
| place and inertia | torsor `A`, counting (1–2), `B_j = O_U[i]` local rings (2–3) | mathlib Hilbert theory + local structure, C4, 1–2.5 | no |
| algebraicity, number field | not needed | C1, 0.5–1.2 | no |
| Lemma A / `ResA`, glue | 0.8–1.3 | C6 + C7, 0.6–1.4 | partly |
| **total** | **12–24** (9–16 + 3–8) | **8–17** | |
| **tier-specific part** | about 4–7 (torsor, Vandermonde, counting, `B_j`, étale conversion) | about 3–7 (C0, C1, C3 glue, C4, C5 local part, C6, C7) | |

**Reading the table.**
- The classical route is cheaper in total by about 4–7 kloc only if it is built **instead of** the
  elementary one.
- Built **alongside** it, with shared (R)/(Z), *K* and relabelling, the classical-only layer costs 3–7
  kloc. It reaches the milestone **instead of**, not in addition to, the elementary-only layer of 4–7 kloc.
- So the classical milestone arrives earlier by roughly the difference, **0–4 kloc**, and only if the
  mathlib API friction in C1/C4 stays low.
- Both tiers share the critical path, (R)/(Z) and *K*. Classical logic does not shorten it.

## 6. Recommendation

1. **The savings are marginal.** P0 disappears classically, but P0's elementary replacement (Vandermonde
   plus relabelling, 1.5–3 kloc) was never the bottleneck. The bottlenecks are:
   - (R)/(Z), matching route C's analytic values to CM-labelled torsion points;
   - S1's core, reduction of the good model of `y² = x³ − (1+2i)x` being injective on odd torsion.

   Mathlib provides neither: it has no CM, no torsion counting, no point reduction, no formal groups, no
   NOS and no CFT. Classically they cost about the same.
2. **Do not start a separate classical discharge now.** Build, choice-free and usable by both tiers:
   - `c5_out_relabel` and `PairCong` (in progress elsewhere);
   - (R)/(Z) in `CxQ`. This includes showing `ψ_p(x(P_β)) = 0` against mathlib's EDS-defined `preΨ`, so that
     mathlib's `natDegree_preΨ` closes (Z) in both tiers: the definitions are ring-generic and
     choice-free to *state*. Check each lemma used for choice leaks; mathlib's polynomial degree API may
     leak;
   - *K* over an abstract valuation.
3. **Then choose the last layer.**
   - The elementary torsor/counting layer gives the fully choice-free theorem.
   - The classical Audit layer, `Audit/BridgeBSDp1PlaceCl` or similar, 3–7 kloc (C0, C1, C4–C7, plus C3-disc
     glue), gives the milestone "BSD for `E_p`, `p ≡ 1 (8)`, `p ≠ x² + 32y²`, unconditional with a
     classical step".
   - Prefer the classical layer **only if** the torsor counting or the `B_j` local rings prove harder
     than their 3–5 kloc estimate. Its mathematical risk there is lower, because mathlib's
     `card_inertia_eq_ramificationIdxIn` and transitivity on primes are proved theorems.
4. **If an early classical milestone is wanted regardless**, the cheapest honest form keeps S1 as a named
   hypothesis in mathlib vocabulary: `e(𝔓 | (1+i)) = 1` for `F = K(route C's values) ⊂ ℂ`, which is a
   standard textbook fact, much closer to the literature than `PlaceAt2`.
   - Cost: C0–C2 + C4–C7, about **5–11 kloc**, still dominated by (R)/(Z).
   - It is conditional, so it is not the unconditional milestone. It does replace the bespoke `PlaceAt2`
     with a recognisable statement.
5. **Do not pursue** CFT (absent, 30+ kloc, and also needs CM), full Serre–Tate (12–25 kloc, and it does not
   give the label action), or surjectivity of `Gal(L/K) → G` (2–5 kloc, high risk, made unnecessary by
   relabelling).
