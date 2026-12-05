# C3 deep scoping: from C2's analytic `H` to the torsion data C5 consumes, choice-free

**Status (2026-12-05):** scoping note. It contains the math design, a read-only repo survey, and
high-precision checks in pure Python (`decimal`, 60 digits; no numpy/mpmath). No Lean was written and no
Lean build was run. Tags as in `docs/l4_scoping.md`: *proved (paper)*, *numerical* (with range and
precision), *unverified*. Scripts are in `scripts/explore/c3/` (§7).

Context: `docs/c13_scoping.md` §4 (first pass: C3-min = ID2, ID3, ID4, AP; the θ-route; the link
`H = πθ₁′/θ₁(π·) + 2πi·Im z`); `docs/c5_scoping.md` §1.4, §3, §4 (what C5 consumes);
`docs/hecke_scoping.md` §3. C2 is in progress in `Constructive/CxClassLimit{,2,3,4}.lean`.

Notation. `L = ℤ[i]`, `τ = i`, `q = e^{−π}`. `θ_k(x) = θ_k(x | q)` are the Jacobi theta functions in the
elliptic variable `x = πz` (Whittaker–Watson normalisation), and `θ̃_k = θ_k(· | q²)`. Further notation:
- `Z₁ = θ₁′/θ₁` and `P = (θ₃/θ₁)²`;
- `X(z) := P(πz)`;
- `Hs` is the Riemann split series, i.e. C2's closed form:
  `Hs(z) = Σ_γ e^{−π|z+γ|²}/(z+γ) − i Σ_{λ≠0} e^{−π|λ|²} e(Re(λ̄z))/λ`;
- `ζ_H := Hs + πz̄`;
- `z₂ = 1/(2+2i)` (the point `u₂`), `v₀ = (1+i)/2`, `h := H(z₂)`;
- **`ϖ := 2h/(1+i)`** (C5's normalisation, so `e(u₂) = (1+i)/2` by definition).

## 0. Summary

- **ID4 is no longer the main risk.** There is a short proof (route γ, §1). It needs one analytic input: the
  *even part of translation by `u₂`*,

      S(w) := H(z₂+w) + H(z₂−w),      (S(w) − 2h)·(x₀ − X(w)) = d,      x₀ = X(z₂), d = X′(z₂).    (E2)

  (E2) is the derivative in `a` of **one** bilinear θ-identity (T1, below), taken at `a = πz₂`, and
  translated to `H` by the link.
  - Two lattice-symmetric evaluations give the special values with no curve equation and no sign choice:
    `S(v₀) = −2h` and `S(½) = 2ih` yield `x₀ = i` and `d = −4ih`.
  - The CM symmetry `w ↦ iw` then gives, in multiplied form,

        Σ_{ζ∈μ₄} H(z₂+ζw) · (X(w)² + 1) = 4h·(X(w)² − 1),   i.e.   ORB/ϖ = 2(1+i)(X²−1)/(X²+1).    (ID4)

  - This needs no Liouville theorem, no residues, no `℘′`/`y`-coordinate, and no curve equation. It also
    needs no apartness of `X² + 1`. *proved (paper)*.
  - *numerical:* every step holds to ≥ 67 digits at random points and at `p`-torsion points for
    `p = 5, 13, 17` (`c3_id4.py`).
- **The whole of C3-min rests on one series identity, T1.** It is a ring consequence of two ℤ²-shear product
  formulas P1 and P3 (the `lattice_bi` template):

      T1:  θ₃(0)²·θ₁(a+b)θ₁(a−b) = θ₁(a)²θ₃(b)² − θ₃(a)²θ₁(b)².

  - `∂_a T1` gives (E2). `∂_b² T1` at `b = 0` gives the Wronskian `Z₁′ = θ₃″(0)/θ₃(0) − (θ₁′(0)/θ₃(0))²P`,
    which turns `℘ := −ζ_H′` into `ϖ_θ²X`.
  - T1 at `b = π/2, πi/2, πz₂, πiz₂` factorises `X − 1`, `X + 1` and `X ∓ i` into θ₁-products. This gives
    all the apartness bounds (§4).
  - The constant `κ` in `℘ = ϖ_θ²X + κ` is `0`. This comes free from CM at `v₀`, and amounts to the special
    value `θ₃″(0)/θ₃(0) = −1/π`.
- **ID2 and ID3 come from lattice symmetries of `Hs`, transported by the link** (CM `γ ↦ iγ`; the
  `(1+i)`-distribution, exact at fixed split parameter `c ↦ c/2`).
  - Add the single-series half-period law `X(z)X(z+v₀) = −1`.
  - `DUP X(2z)·4X(X²−1) = (X²+1)²` is algebra from ID2 + ID3.
  - The `Φ_k` relations V2/C5 need are then a **division-free induction** on the homogeneous recursion
    `(N, D) ↦ ((N²+D²)², 4ND(N²−D²))`, closed by `2^k w ≡ ±w (mod L)`. Only ID2 + ID3 + periodicity and
    evenness are used (§3).
- **The analytic link** `Hs = πZ₁(π·) + 2πi·Im z` is the one genuinely analytic step. Recommended proof
  ("Fourier–Liouville", §2):
  - `D′ := ζ_H − πz − πZ₁(πz)` is entire, `L`-periodic and odd.
  - `rect_cauchy` makes its Fourier coefficients `a_n` independent of `y`. Periodicity in `y` forces
    `a_n(1 − e^{2πn}) = 0`. Fejér gives `D′ ≡ a₀`, and oddness gives `a₀ = 0`.
  - Inputs:
    - `ζ_H` holomorphic on `ℂ∖L`, and `ζ_H − 1/z` holomorphic near 0. This is a 2-D second-order
      remainder estimate plus the 2-D Gaussian Poisson identity at a real shift.
    - The local form of `πZ₁(πz) − 1/z` at 0, from explicit entire series.
  - No removable-singularity theorem and no general Liouville theorem are needed. A termwise
    (q-expansion) identification without holomorphy is *not* cheaper (§2.4).
- **Apartness (§4).** On `|Im z| ≤ ½`, `|θ₁(πz) − 2q^{1/4}sin πz| ≤ δ·|2q^{1/4} sin πz|` with
  `δ = q²(1 + 2cosh π) + … = 0.04517` (*proved (paper)*; the observed sup is `0.04516`).
  - Hence `|θ₁(πz)| ≥ c₀·dist(z, L)` for **all** `z`, with `c₀ = 4q^{1/4}(1−δ) = 1.741`.
  - With the T1 factorisations, at `p`-torsion: `|X| ≥ 4.4·10⁻⁵·(5/p)²`, `|X ± 1| ≥ 1.4·10⁻³·(5/p)²`,
    `|X² + 1| ≥ 1.9·10⁻⁶·(5/p)⁴`. These are explicit and crude, but enough for `Apart0`.
- **Lean estimate for C3-min: 2.6–4.6 kloc, central about 3.5** (c13: 2.8–5). The risk now sits in the
  link (holomorphy of `ζ_H`, Fourier–Liouville), not in ID4 (§5).
- **Single best next Lean step:** `Constructive/CxEllProd.lean`, together with the minimal θ definitions
  (`CxEllTheta`). It proves P1, P3 and T1 for complex arguments. It is pure series, low risk and
  independent of C2, and everything downstream depends on T1. In parallel, a generic spike on the
  Fourier–Liouville lemma (`CxEllLiouville`) de-risks the link.

## 1. ID4

### 1.1 Recommended proof: route (γ), the even part of translation by `u₂`

All identities are between functions defined off the relevant lattice translates. "Link" means
`H(z) = πZ₁(πz) + 2πi·Im z` (§2).

**Step 0 (θ-side input, T1).** *proved (paper)*.
- P3: `θ₃(x)θ₃(y) = θ̃₃(x+y)θ̃₃(x−y) + θ̃₂(x+y)θ̃₂(x−y)`. Proof: shear `(m, n) ↦ (m+n, m−n)` in
  `Σ q^{m²+n²}e^{2i(mx+ny)}`, then split by parity. This is the `lattice_bi` proof shape.
- P1: `θ₁(x)θ₁(y) = θ̃₃(x+y)θ̃₂(x−y) − θ̃₂(x+y)θ̃₃(x−y)`. Same shear on `ℤ+½`, with `s = m+n+1`,
  `d = m−n` of opposite parity.
- With `A_x = θ̃₃(2x)`, `B_x = θ̃₂(2x)`, `α = θ̃₃(0)`, `β = θ̃₂(0)`:
  - P1 and P3 at `y = x` give `θ₁(x)² = βA_x − αB_x` and `θ₃(x)² = αA_x + βB_x`;
  - P1 at `(a+b, a−b)` gives `θ₁(a+b)θ₁(a−b) = A_aB_b − B_aA_b`;
  - and `θ₃(0)² = α² + β²`.
- Then T1 is the ring identity
  `(βA_a − αB_a)(αA_b + βB_b) − (αA_a + βB_a)(βA_b − αB_b) = (α² + β²)(A_aB_b − B_aA_b)`.
- *numerical:* P1, P3 and T1 hold to ≥ 68.5 digits at random complex arguments.

**Step 1 (∂_a T1, the ζ-addition in multiplied form).** *proved (paper)*.
- Differentiate T1 in `a` (termwise; derivative uniqueness `deriv_resp`).
- Divide by `θ₁(a)²θ₁(b)²·θ₁(a+b)θ₁(a−b)`, which needs apartness at the points used (§4).
- Reuse T1 to replace `θ₃(0)²θ₁(a+b)θ₁(a−b)`. The result is

      [Z₁(a+b) + Z₁(a−b) − 2Z₁(a)]·(P(a) − P(b)) = P′(a).                    (A4)

- *numerical:* ≥ 68 digits at random `a, b`, and at `a = πz₂`.

**Step 2 (to `H`).** At `a = πz₂`, `b = πw`, the link gives `S(w) − 2h = π[Z₁(a+b) + Z₁(a−b) − 2Z₁(a)]`,
because the `2πi·Im` parts cancel: `Im(z₂+w) + Im(z₂−w) = 2·Im z₂`. So (E2) holds with `x₀ = X(z₂)` and
`d = πP′(πz₂)`. *numerical:* ≥ 67 digits.

**Step 3 (two symmetric evaluations; lattice reindexing only).** *proved (paper)*.
- `z₂ + v₀ ≡ −z₂` and `z₂ − v₀ ≡ −z₂ (mod L)`, so **`S(v₀) = −2h`**.
- `z₂ ± ½ ≡ −iz₂`, and CM gives `H(−iz) = iH(z)`, so **`S(½) = 2ih`**.
- Also `X(v₀) = 0`, since `θ₃(π(1+τ)/2) = 0` by the shift `θ₃(x + π(1+τ)/2) = iq^{−1/4}e^{−ix}θ₁(x)`.
- `ε := X(½) = θ₄(0)²/θ₂(0)²` is a positive real. ID3 at `z = ½` reads `0 = ε² − 1`, so `ε = 1`.
  Alternatively, `θ₂(0|i) = θ₄(0|i)` follows from the real θ₃ transformation `theta_u`.
- (E2) at `w = v₀`: `−4h·x₀ = d`. (E2) at `w = ½`: `2(i−1)h·(x₀ − 1) = d`.
- Subtracting gives `h·((1+i)x₀ − (i−1)) = 0`. With `h` apart from 0 (§4) this gives **`x₀ = i`** and
  **`d = −4ih`**. In particular `X(z₂) = i` (ID0) and `X′(z₂) = 2(1−i)ϖ`.
- *numerical:* each to ≥ 68 digits.

**Step 4 (CM in `w`).** ID2 gives `X(iw) = −X(w)`. So (E2) at `w` and at `iw` reads `(S(w) − 2h)(i − X) = d`
and `(S(iw) − 2h)(i + X) = d`.
- Multiply the first by `(i + X)` and the second by `(i − X)`, then add:
  `(ORB − 4h)·(−(X² + 1)) = 2id = 8h`. That is, **`ORB·(X² + 1) = 4h(X² − 1)`**.
- With `s = (X² + 1)⁻¹` (data, §4) this is C5's (ORB): `ORB/ϖ = 2(1+i)(X² − 1)s`.
- *numerical:* ≥ 67 digits at random `w`, and at `p`-torsion for `p = 5, 13, 17`.

**What it uses:**
- T1 (with one `∂_a`);
- the link;
- `Hs`-symmetries: periodicity, oddness, CM;
- ID2 (hence the Wronskian, from `∂_b² T1`);
- ID3 at the single point `z = ½`, or `θ₂(0) = θ₄(0)`;
- `h` apart from 0, which C5 needs anyway to divide by `ϖ`;
- apartness of `θ₁` at the evaluation points.

It does **not** use: Liouville, residues, `℘′`, the curve `y² = x³ − x`, `g₂`, or a numerical sign
determination.

**By-products** (*numerical*, `c3_routes.py` R3):
- closed forms `S(w) = (1+i)ϖ·(X+i)/(X−i)` and `H(z₂+w) − H(z₂−w) = (1+i)H(½ + (1+i)w)`;
- the second is the `(1+i)`-distribution, a fixed-`t` lattice identity;
- these are the even and odd parts of `E(u₂ + w)`, with the `y`-dependence entirely in the odd part. This
  is the analytic counterpart of c5 §1.4's proof of (ORB).

### 1.2 Route (α) of c13 (CM to half periods, chain of θ identities)

- The half-period form holds with **no** additive constant (c13 wrote "+ const"). For `v = w + z₂`:

      ORB = H(v) − iH(v+½) − H(v+v₀) + iH(v+i/2) = π[(Z₁ − Z₃) − i(Z₂ − Z₄)](πv),

  since `H(v + h_k) = πZ_k(πv) + 2πi·Im v` for each half period. The `e^{−ix}` factors of the shifts
  cancel the jump of `2πi·Im`.
  - The derivative identities are `Z₁ − Z₃ = θ₃(0)²·θ₂θ₄/(θ₁θ₃)` and
    `Z₂ − Z₄ = −θ₃(0)²·θ₁θ₃/(θ₂θ₄)`.
  - *numerical:* 68 digits.
- **But the transfer `v ↔ w = v − z₂` is not a Möbius map in `X`.** The cross-ratios of `X(wⱼ)` and
  `X(wⱼ + z₂)` differ (R2): `z₂` is 4-torsion, and translation by it involves `y`.
  - So route (α) has to supply an addition formula with `u₂` anyway. Done economically, that formula is
    exactly (E2).
  - **Verdict:** route (α) collapses into route (γ). The chain "6–10 θ identities with a sign fixed at one
    point" is replaced by one identity (A4) and two exact evaluations.

### 1.3 Route (β) (Liouville plus residue matching)

- `ORB/ϖ − RHS` is elliptic in `w` with at most simple poles at `±z₂, ±iz₂`. The residues match:
  `1/ϖ = −2(1+i)/(X(z₂)X′(z₂))` (*numerical*, R4).
- This route needs:
  - (i) a Liouville theorem;
  - (ii) local expansions of `H` and of the rational function of `X` at four poles (a removable-singularity
    step, or a constructive factor theorem `f(w) − f(w₀) = (w−w₀)g(w)` via `cif_holo`);
  - (iii) the special values `X(z₂) = i` and **`X′(z₂) = 2(1−i)ϖ`**. The latter needs the curve equation
    `X′² = 4ϖ²X(X²−1)` (series-provable, see below) **plus** a numerical sign choice, or the Laurent
    normalisation of `℘` at 0.
- **Liouville in the repo:** none. Grep of `Constructive/` and `Millennium/` for "Liouville" or "bounded
  entire" finds only prose.
  - A constructive Liouville *for doubly periodic entire functions* is within reach, about 0.3–0.5 kloc. It
    is the same Fourier–Liouville lemma §2 needs for the link:
    - `rect_cauchy` (`CxRectCauchy:312`) gives `y`-independence of Fourier coefficients;
    - Fejér (`CxFejer:436`, `fejer_pt`, used as a uniqueness tool in `CxPoisson4`) gives reconstruction.
  - A general Liouville for bounded entire functions (via `rect_cif` on growing squares) is not needed.
- The expensive part of (β) is (ii)+(iii): about 0.6–1.0 kloc on top of the Liouville lemma.
- **Verdict:** (β) is feasible but strictly costlier than (γ). It needs the same Liouville lemma plus pole
  calculus, and (γ) needs neither the pole calculus nor the curve.
- The curve equation itself would be series-only:
  - `(θ₁/θ₃)′ = Cθ₂θ₄/θ₃²` with `C = θ₁′(0)θ₃(0)/(θ₂θ₄(0))`. Its constant is fixed at `x = 0`, so no Jacobi
    `θ₁′ = θ₂θ₃θ₄` is needed;
  - plus the squares relations from P1/P3;
  - this gives `X′² = 4ϖ_θ²X(X²−1)`.
  - It is off the critical path.

### 1.4 Other alternatives

- **ID4 at fixed `t` (class-sum side) before the limit:** impossible.
  - ID4 is nonlinear in `H`: `X = ℘/ϖ_θ²` with `℘ = −ζ_H′`, and `ϖ ∝ H(z₂)`.
  - The linear lattice relations do not even fix `H` up to scale (c13 §4.1(c), `c3_linear.py`).
  - Only the *odd part* `H(z₂+w) − H(z₂−w) = (1+i)H(½ + (1+i)w)` is a fixed-`t` lattice identity. It is the
    `(1+i)`-distribution with `t ↦ t/2`, and exact at fixed split parameter (`c3_id4.py` B3, 46 digits,
    limited by truncation).
- **From ID3 + algebra alone:** impossible for the same reason. Some identity linking `H`-values at two
  points to `X` is needed, and (E2) is the minimal one: one point `u₂`, even part only.
- **θ-side CM and distribution via theta uniqueness:** possible but not needed (R5, *numerical*):
  - `θ₁(ix) = i·e^{x²/π}θ₁(x)`;
  - `θ₁((1+i)x) = ((1+i)/θ₃(0))·e^{(1−i)x²/π}θ₁(x)θ₃(x)`, where the degree-2 odd subspace is
    1-dimensional.

  On the recommended route both come from `Hs` reindexing plus the link, which is cheaper.

## 2. The analytic link `Hs = H_θ := πZ₁(π·) + 2πi·Im z`

### 2.1 Recommended: Fourier–Liouville on `D′ := ζ_H(z) − πz − πZ₁(πz)` (= `Hs − H_θ`)

*proved (paper)*; *numerical* `Hs = H_θ` to 68 digits (C1).

1. **`D′` is `L`-periodic and odd.**
   - `Hs` is periodic and odd by reindexing (B2).
   - For `H_θ`: `Z₁(x+π) = Z₁(x)` and `Z₁(x+πτ) = Z₁(x) − 2i` (the θ₁ factors, one-series reindex
     `n ↦ n+1`), so `πZ₁(π(z+i)) = πZ₁(πz) − 2πi`, which compensates `2πi·Im`.
2. **`ζ_H` is holomorphic on `ℂ∖L`.**
   - Each term of `Hs` is smooth with explicit second derivatives. Summing termwise second-order Taylor
     remainders (the `CxThetaCx.tm_rem1` pattern, 2-D) gives
     `Hs(z+k) − Hs(z) = A(z)k + B(z)k̄ + O(|k|²)` uniformly on compacts off `L`.
   - `B = ∂_z̄Hs = −π[Σ_γ e^{−π|z+γ|²} − Σ_{λ≠0} e^{−π|λ|²}e(⟨λ,z⟩)] = −π`, by the **2-D Gaussian Poisson
     at a real shift** (B4, 68 digits).
   - So `ζ_H = Hs + πz̄` satisfies `HasDerivOn` with derivative `A`.
   - **`ζ_H − 1/z` is holomorphic near 0.** Write `ζ_H − 1/z = (e^{−π|z|²} − 1)/z + πz̄ + (rest)`. The first
     term is `−πz̄·Σ(−π|z|²)^k/(k+1)!`, which is smooth. The same remainder estimate then applies across
     `z = 0`, where the total `∂̄` is `−π + π = 0`. No removable-singularity theorem is needed.
3. **`πZ₁(πz)` is holomorphic off `L`.**
   - Use `holo_inv` (`CxHoloCalc:83`) with `θ₁(πz)` apart from 0 (§4).
   - **Local form at 0:** `πZ₁(πz) − 1/z = z·G(z)/E(z)`, where:
     - `E(z) = θ₁(πz)/z = 2Σ(−1)^n q^{(n+½)²}·sin((2n+1)πz)/z` is entire, with `E(0) = πθ₁′(0)` apart
       from 0;
     - `G(z) = (πzθ₁′(πz) − θ₁(πz))/z³` is entire, termwise from the entire functions `sin(u)/u` and
       `(u cos u − sin u)/u³`.

     Both are explicit power series (`psum`/`ExpCoeffs`, `CxExpSeries`).
4. **So `D′` is entire** (holomorphic on every rectangle, with moduli), `L`-periodic and odd.
5. **Fourier–Liouville lemma (U₀).** Let `f` be entire with `f(z+1) = f(z+i) = f(z)`.
   - Put `a_n(y) := ∫₀¹ f(x+iy)·e^{−2πin(x+iy)} dx`.
   - (a) `rect_cauchy` on `[0,1]×[y₁,y₂]`: the vertical sides cancel because the integrand is 1-periodic.
     So `a_n(y₁) = a_n(y₂) =: a_n`.
   - (b) `f(z+i) = f(z)` gives `a_n = e^{2πn}a_n`. So `a_n = 0` for `n ≠ 0`, since `|e^{2πn} − 1| ≥ 1` is
     explicit.
   - (c) For fixed `y`, `x ↦ f(x+iy) − a₀` is continuous, 1-periodic, and has all Fourier coefficients 0.
     Fejér (`fejer_pt`, shifted to the point `x`) gives `f ≡ a₀`.

   Apply this to `D′`: `D′ ≡ a₀`, and oddness gives `a₀ = −a₀`, so `D′ = 0`.
   - *numerical sanity* (R6): `a_n(y)e^{2πny}` is constant in `y` to 36+ digits for `H_θ` on `0 < y < 1`.

**Constructive inputs.**
- Moduli: `UCS`/`HasDerivOn` moduli of `ζ_H` and `πZ₁(π·)` on rectangles. These come from Gaussian
  tails, with `R` boxes as in `CxClassLimit2`.
- Apartness: `θ₁(πz)` on the rectangle minus small discs at `L`, from §4's bound. Inside the discs use the
  local forms.
- Integrals: `rint` (`CxRectInt:253`) and the `[0,1]` integrals of `CxFejer` (`UC01`).
- No choice: all case splits are on explicit rational boxes (a point lies within `1/8` of a lattice point,
  or at distance `≥ 1/16`; overlapping covers, as in `rect_cif`'s `Far`/`PBox`).

### 2.2 Variant (U₁): theta uniqueness on `D = θ₁(πz)(ζ_H − πz) − πθ₁′(πz)` (c13's version)

- `D` is entire with no division by θ₁. Near 0, `θ₁(πz)ζ_H = E(z)·(1 + z(ζ_H − 1/z))`.
- It has θ₁'s factors: `D(z+1) = −D(z)` and `D(z+i) = −q⁻¹e^{−2πiz}D(z)`. It is even.
- Fourier coefficients `a_n = ∫₀¹ D(x+iy)e^{−πi(2n+1)(x+iy)}dx` are `y`-independent (rect_cauchy; the
  vertical sides cancel because antiperiodicity times `e^{−πi(2n+1)} = −1`).
- The second factor gives `a_{n+1} = −q^{2n+2}a_n`, so `D = a₀·θ₁(π·)` by Fejér plus summation of the
  resulting series.
- Evenness at one point with `θ₁(πz₀)` apart from 0 gives `a₀ = 0`.
- Same cost as (U₀) within ±0.1 kloc. It avoids the local form of `Z₁` at 0, but needs the extra
  identification of the Fourier series with θ₁.
- Downstream, `Z₁` is needed at torsion points anyway, so division by θ₁ happens regardless. (U₀) is
  preferred because the same lemma is a reusable "elliptic Liouville".

### 2.3 What the link needs from C2

- C2 currently provides fixed-`t` class sums and their theta integrand at rational points (`Cls1`, `Th1`,
  `cg_poisson`, `Cls1_int`).
- Its remaining items include "the closed form of `Lg` via the dual series" (`CxClassLimit4` docstring).
- **Interface request:**
  - state that closed form as `Lg g β = conj(Hs(β/g))/ḡ` with `Hs` the continuous-`z` split series;
  - put `Hs` in a small shared module, e.g. `CxSplitH`, imported by both C2 and C3;
  - otherwise a reindexing lemma (classes mod `M = 4n` ↔ `α = g(z+γ)`, about 0.1–0.2 kloc) is needed.
- The 2-D Gaussian Poisson at a *real* shift (needed for `∂̄Hs = −π` and for `c`-independence) follows
  from C2's rational-shift transforms (`Ecl41_transform`/`Ocl41_transform`, generic modulus) by continuity
  in the shift. Alternatively, run Fejér at a shifted point instead of at 0 (`CxPoisson4.gPer_zero`).
  About 0.1–0.2 kloc.

### 2.4 Defining `H` by theta quotients and matching termwise (question 2): not cheaper

- The Gaussian split and the Lambert/θ expansion do not match term by term.
- Doing it row by row (1-D Poisson in `m`) needs the Fourier transform of `e^{−πt(u²+v²)}/(u+iv)`
  (erfc-type), which the repo does not have.
- The `2πi·Im z` term arises only in the `k = 0` mode as the limit
  `Σ_n sgn(y+n)e^{−πt(y+n)²} → 1 − 2y`, a genuinely analytic, non-reindexing identity.
- A variant: compute `Hs`'s `x`-Fourier coefficients from the ODE `c_k′ = −2πk·c_k + 2πiδ_{k0}` on
  `0 < y < 1` plus the jump `−2πi` across `y = 0` forced by the pole. This avoids holomorphy of `H_θ` near
  `L`, but needs a distributional jump computation.
- *unverified* as cheaper; not recommended.

## 3. Duplication and the `Φ_k` relations (question 3)

**What V2/C5 need.**
- C5's `InvOrbit` (`LemniscateIntegralMu4:47`) asks for `xs j = X(2^j u)` with:
  - `step: xs(j+1)·4xs_j(xs_j² − 1) = (xs_j² + 1)²` (DUP at `2^j u`);
  - `per: xs k = xs 0`;
  - inverses of `xs_j` and `xs_j² − 1`.
- The tower (c5 §3) needs `Φ_k(x_M) = 0` and the reversed `Φ_k(1/x₂) = 0`, for `x_M = X((1+i)P_O)` and
  `x₂ = X(2P_O)`.

**Analytic identities that suffice** (*proved (paper)*; *numerical* `c3_dup.py`):
1. **DUP from ID3 twice and ID2.**
   - ID2 plus evenness give `X((1−i)z) = X(−i(1+i)z) = −X((1+i)z)`.
   - ID3 at `z′ = (1−i)z`, with `(1+i)z′ = 2z`, gives `X(2z)·(−2iY) = Y² − 1` with `Y = X((1+i)z)`.
   - Substituting `Y·2iX = X² − 1` gives `X(2z)·4X(X²−1) = (X²+1)²`.
   - Exact check over `ℚ(i)`: OK.
2. **Homogeneous recursion without division.** Put `N₀ = x`, `D₀ = 1`, `N_{j+1} = (N_j² + D_j²)²`,
   `D_{j+1} = 4N_jD_j(N_j² − D_j²)`.
   - Multiplying DUP by `D_j⁴` gives the ring implication `X(u)D_j = N_j ⇒ X(2u)D_{j+1} = N_{j+1}`.
   - By induction `X(2^j w)·D_j(x) = N_j(x)` with **no apartness**.
3. **Closing the orbit.** For `w ∈ (1/p)L∖0` and `k` least with `2^k ≡ ±1 (mod p)`: `2^k w ∓ w ∈ L`, so
   `X(2^k w) = X(w)` (`L`-periodicity and evenness of `X`, both trivial on the θ side). Hence
   `Φ_k(x) := N_k(x) − x·D_k(x) = 0`.
   - The same argument applied to `(1+i)w` and `2w` gives `x_M` and `1/x₂`. The reversed relation is the
     same recursion read in `y = 1/x`.
   - *numerical:* `p = 5, 13, 17, 29` (`k = 2, 6, 4, 14`), 6 points each:
     - each orbit step to ≥ 64 digits;
     - `Φ_k(X(w)) = 0`, `Φ_k(x_M) = 0` and reversed `Φ_k(1/x₂) = 0` to ≥ 64 digits.

**Answer.** ID3 + ID2 suffice, together with:
- `X` even and `L`-periodic (θ-side reindexing);
- AP, only to *produce* the inverses `xinv`, `minv` and `s` that `InvOrbit` and (ORB) carry as data.

The monicity and leading-coefficient facts are V2's algebra and need nothing analytic.

## 4. Apartness (question 4)

**Basic bound** (*proved (paper)*; *numerical* `c3_apart.py`).
- `θ₁(v) = 2q^{1/4}·sin v·[1 + Σ_{n≥1}(−1)^n q^{n(n+1)}·sin((2n+1)v)/sin v]`.
- Here `sin(mv)/sin v = Σ_j e^{i(m−1−2j)v}`, so `|·| ≤ Σ_j e^{(m−1−2j)|Im v|}`.
- On `|Im v| ≤ π/2`: `δ ≤ q²(1 + 2cosh π) + q⁶(1 + 2cosh π + 2cosh 2π) + … = 0.04517`.
- `|sin πz|² = sin²πx + sinh²πy ≥ 4|z|²` on the box `|x|, |y| ≤ ½`.
- Hence

      |θ₁(πz)| ≥ c₀·|z|  on the box,   c₀ = 4q^{1/4}(1 − δ) = 1.7414     (observed min 1.8272).

- **Off the box:** `|θ₁(π(z + m + ni))| = e^{πn² + 2πn·Im z}·|θ₁(πz)| ≥ |θ₁(πz)|` for `|Im z| ≤ ½`.
  So `|θ₁(πz)| ≥ c₀·dist(z, L)` for every `z`.
- **Upper bound on the box:** `|θ₁(πz)| ≤ 2Σ q^{(n+½)²}cosh((2n+1)π/2) = 2.3829`.

**Factorisations** (T1 at special `b`; *numerical* to `2·10⁻¹⁴` in floats):
- `θ₃(πw) = i·q^{−1/4}·e^{−i(πw − πv₀)}·θ₁(π(w − v₀))`, so `|θ₃(πw)| ≥ e^{−3π/4}·c₀·dist(w − v₀, L)`;
- `X − 1 = θ₃(0)²θ₁(π(w+½))²/(θ₂(0)²θ₁(πw)²)`;
- `X + 1 = −θ₃(0)²θ₁(π(w + i/2))θ₁(π(w − i/2))/(θ₁(πw)²θ₁(πi/2)²)`;
- `X ∓ i = −θ₃(0)²θ₁(π(w+u))θ₁(π(w−u))/(θ₁(πw)²θ₁(πu)²)`, with `u = z₂` resp. `iz₂` (uses `X(z₂) = i`,
  §1.1).

**Torsion lower bounds.** For `w ∈ (1/p)L∖0`, `p` odd, the shifted points `w`, `w − v₀`, `w ± ½`,
`w ± i/2` and `w ± z₂` are nonzero torsion of order dividing `p`, `2p` or `4p`, so their distances to `L`
are `≥ 1/p`, `1/(2p)`, `1/(4p)`. With `θ₃(0)² = 1.180341`, `θ₂(0)² = 0.834627`,
`|θ₁(πi/2)|² = 4.014954` and `|θ₁(πz₂)|² = 1.039398`:

| p | min `|θ₁(πw)|` (bound) | min `|X|` (bound) | min `|X ± 1|` (bound) | min `|X²+1|` (bound) |
|---|---|---|---|---|
| 5 | 0.534 (0.33) | 0.138 (4.4e−5) | 0.148 (1.4e−3) | 0.981 (1.9e−6) |
| 17 | 0.167 (0.098) | 0.0119 (3.8e−6) | 0.0120 (1.2e−4) | 0.362 (1.4e−8) |
| 41 | 0.0694 (0.041) | 0.00205 (6.5e−7) | 0.00205 (2.1e−5) | 0.137 (4.2e−10) |

- The bounds scale as `p⁻¹`, `p⁻²`, `p⁻²` and `p⁻⁴`.
- In Lean each is an explicit `R.ofQ` lower bound. `Apart0` (`CxZero:60`) then gives the inverses.
- **`h` apart from 0:** `h = 1.311028777…·(1+i)`. A crude enclosure of a truncated `Hs(z₂)` suffices:
  - the dominant term `e^{−π/8}/z₂ ≈ 1.35(1+i)` has modulus `1.910`;
  - every other term of both series, in absolute value, sums to `0.572` (float check);
  - so `|h| ≥ 1.33`.

  This is needed both for Step 3 and for C5's division by `ϖ`.
- `ϖ` real: `H(z̄) = conj H(z)` and `z̄₂ = iz₂` give `h ∈ (1+i)ℝ`. *numerical:* `|Im ϖ| < 10⁻⁶⁸`.

## 5. Lean plan

All modules are new, in `Constructive/` (choice-free; conventions of `CxClassLimit*`: `bzs`/`BZD` ℤ-sums,
`dLim`, `HasDerivOn`, `CE.eqv`/`cering` for ring identities).

| # | module | statement sketch | reuse (file:line) | kloc |
|---|---|---|---|---|
| 0 | `CxEllTheta` | `thE k s x` for `k = 1..4`, nome `e^{−πs}` (`s = 1, 2`), `x : Cx` with `\|Im x\| ≤ B` (`bzs` of `gq s (n²)·exp(i m x)`); termwise derivatives up to order 2 (`thE'`, `thE''`); quasi-periodicity and the half-period shifts A6 (one-series reindex `n ↦ n+1`, `bzs_shift`) | `gq`, `zd_gE`/`zd_gO` (`CxClassLimit2:95,105`), `bzs_shift` (`CxBSDTh2:202`), `series_hasDeriv` (`CxTermwise:171`), `CxTrig` | 0.35–0.6 |
| 1 | `CxEllProd` | P1, P3 (complex arguments); **T1** by `CE.eqv` | `lattice_bi` (`CxBSDTh6:111`), `bzs_fubini` (`CxBSDTh2:355`), `bzs_parity` (`:227`) | 0.25–0.45 |
| 2 | `CxEllDeriv` | A4 (`∂_a T1`, multiplied ζ-addition); A5 (Wronskian via `∂_b²` at 0) | `deriv_resp` (`CxIdentity2:23`), C3-0 derivatives | 0.25–0.4 |
| 3 | `CxSplitH` | `Hs z` (continuous `z` off `L`; shared with C2); B1 `c`-independence, B2 symmetries (reindex), B3 `(1+i)`-distribution (`c ↦ c/2`); 2-D Gaussian Poisson at real shift; `ζ_H` `HasDerivOn` off `L` and `ζ_H − 1/z` near 0 (2-D second-order remainders) | `CxClassLimit*` (`cg_poisson:219`, `Ecl41/Ocl41_transform` `CxBSD41Cls6:218,229`), `fubiniD` (`CxBSDTh1:76`), `CxThetaCx.tm_rem1:243` pattern | 0.6–1.0 |
| 4 | `CxEllLiouville` + `CxEllLink` | (U₀): entire `L`-periodic ⇒ constant; `H_θ` holomorphy and local form at 0; **link** `Hs ≈ πZ₁(π·) + 2πi·Im` | `rect_cauchy` (`CxRectCauchy:312`), `rint` (`CxRectInt:253`), `fejer_pt` (`CxFejer:436`), `holo_inv` (`CxHoloCalc:83`), `psum`/`ExpCoeffs` (`CxExpSeries`) | 0.4–0.7 |
| 5 | `CxEllX` | `X`, `℘ = ϖ_θ²X` (`κ = 0` from CM at `v₀`), ID2, ID3 (multiplied), `X(v₀) = 0`, `ε = 1`, DUP | C3-2, 3, 4 | 0.2–0.35 |
| 6 | `CxEllOrb` | (E2), `S(v₀)`, `S(½)`, `x₀ = i`, `d = −4ih`, **ID4** `ORB·(X²+1) = 4h(X²−1)` | C3-2, 4, 5 | 0.2–0.35 |
| 7 | `CxEllApart` | `\|θ₁(πz)\| ≥ c₀·dist(z,L)`; T1 factorisations; explicit `Apart0` for `θ₁`, `X`, `X²−1`, `X²+1` at `p`-torsion, and for `h`; `InvOrbit` data for doubling orbits (via `CxQ`) | `Apart0` (`CxZero:60`), `InvOrbit` (`LemniscateIntegralMu4:47`) | 0.3–0.5 |
| 8 | `HeckeC3Data` | package for C5's `HeckeC5Data`: `e(β) = conj(Lg)/…` conventions, `X` on labels, `σ`-action, (ORB), `InvOrbit`s | C2 `Lg`, C5 interface (c5 §4) | 0.1–0.25 |
| — | **total** | | | **2.65–4.6 (central about 3.5)** |

**Comparison with c13.**
- c13 estimated 2.8–5 kloc: link 1.2–2.2, θ bilinear 0.5–0.8, ID2/3 0.3–0.6, ID4 1–2, AP 0.3–0.5.
- ID4 drops from 1–2 to about 0.2–0.35, with low risk.
- The link is re-estimated at about 1.0–1.7 (C3-3 holomorphy part plus C3-4), with the Poisson-at-real-shift
  and `Hs`-sharing items made explicit.
- The θ layer is about 0.85–1.45 (C3-0 to C3-2). It is larger than c13's 0.5–0.8 because complex-argument
  theta with derivatives is included here.

**Order:**
1. C3-0 + C3-1 (next step);
2. C3-2;
3. C3-4's generic Liouville lemma (parallel spike);
4. C3-3 (after or with C2's closed form; agree on the shared `Hs`);
5. C3-4 link;
6. C3-5;
7. C3-6;
8. C3-7;
9. C3-8.

C3-0 to C3-2 and the Liouville lemma do not depend on C2.

**Single best next Lean step: `CxEllTheta` (minimal) + `CxEllProd`.**
- Define `θ₁, θ₂, θ₃` at complex argument for nomes `q` and `q²`.
- Prove P1 and P3 by the `lattice_bi` shear and parity split, and T1 by `CE.eqv`.
- About 0.5–0.8 kloc, low risk: the template exists, and the only change is a complex phase `exp(imx)`
  under the existing Gaussian domination.
- Everything in C3-min downstream (E2, Wronskian, ID2/3/4, AP factorisations) is a consequence of T1.

**Risks.**
1. **(medium) Holomorphy of `ζ_H` (C3-3).** The 2-D second-order remainder bound for the two Gaussian
   lattice series, including the modified `γ = 0` term at `z = 0`, is analogous to `CxThetaCx`
   (`tm_rem1`, about 100 lines) but 2-D. Moduli must match `rect_cauchy`'s `UCS`/`HasDerivOn` hypotheses.
2. **(medium) Fourier–Liouville (C3-4).** `fejer_pt` is stated at the point 0 for functions on `[0,1]`.
   It must be shifted to an arbitrary point, and `rint` on `[0,1]×[y₁,y₂]` must be related to the 1-D
   integrals of `CxFejer`. Generic, so it can be done early.
3. **(low-medium) Interface with C2.** `Hs` must be literally C2's closed form, or a reindexing lemma is
   needed. Conjugation conventions: `Lg = conj(Hs(β/g))/ḡ` and C5's `e(x,y)`.
4. **(low) Derivatives of identities** (`∂_a T1`, `∂_b² T1`): uniqueness of Bishop derivatives
   (`deriv_resp`), and second derivatives of θ series (termwise twice).
5. **(low) Name clashes and choice leaks.** Use `CE.eqv`, avoid `Field` inverses (`Apart0` data instead),
   and use hand-rolled sums (memory notes).
6. **(low) `whnf` timeouts** with large `bzs` domination constants. State intermediate types explicitly.

## 6. Verification summary

All in `scripts/explore/c3/`, 60-digit `decimal` arithmetic. "Digits" are relative.

| check | content | result |
|---|---|---|
| A1–A3 | P3, P1, T1 at random complex arguments | ≥ 68.5 digits |
| A4 | `[Z₁(a+b)+Z₁(a−b)−2Z₁(a)](P(a)−P(b)) = P′(a)`, random and at `a = πz₂` | ≥ 60 (exact to working precision) |
| A5 | Wronskian `Z₁′ = θ₃″(0)/θ₃(0) − (θ₁′(0)/θ₃(0))²P` | 68.5 |
| A6, A7 | half-period shifts; `X(z)X(z+v₀) = −1` | ≥ 60; 68.3 |
| B1–B4 | `c`-independence; periodicity, oddness, CM, conjugation; `(1+i)`-distribution (also at fixed `c = 3 ↦ 3/2`: 45.8, truncation-limited); 2-D Gaussian Poisson at a real shift | ≥ 60 |
| B5 | `ζ_H` holomorphic (difference quotients along `1`, `i`, step `10⁻²⁵`) | 23.7 (step-limited, as expected) |
| C1–C3 | link `Hs = H_θ`; `θ₃″(0)/θ₃(0) = −1/π`; `−ζ_H′ = ϖ_θ²X` | ≥ 68.3 |
| D1–D4 | ID2, ID3, `X + X(·+v₀) = 2iX((1+i)·)`, DUP | ≥ 67.8 |
| E1–E12 | the route-γ chain: (E2), `S(v₀) = −2h`, `S(½) = 2ih`, `X(v₀) = 0`, `ε = 1`, `x₀ = i`, `d = −4ih`, ORB decomposition, **ID4**, `ϖ` real, `ϖ = ϖ_θ` (not needed) | ≥ 67.3 |
| F | ID4 at `p`-torsion, `p = 5, 13, 17` (8 points each) | ≥ 67.9 |
| R1–R6 | route (α) half-period form (constant 0), non-Möbius transfer, `S(w)` closed form, route (β) residue, θ-side CM/`(1+i)` via uniqueness, Fourier–Liouville sanity | see §1.2–1.4, §2.1 |
| dup | DUP from ID3+ID2 (exact `ℚ(i)`), homogeneous step (exact), `Φ_k` at `p = 5, 13, 17, 29` | OK; ≥ 64 digits |
| apart | `δ`, `c₀`, factorisations, torsion minima against the bounds, `p ≤ 41` | all bounds hold |

Values: `h = 1.31102877714606…·(1+i)`, `ϖ = 2.62205755429212…` (equal to `ϖ_θ = πθ₁′(0)/θ₃(0)`, not
needed), `X(z₂) = i`, `X′(z₂) = 2(1−i)ϖ`.

## 7. Scripts (`scripts/explore/c3/`)

| file | content | run |
|---|---|---|
| `mpc.py` | `decimal` complex class, `exp`/`sin`/`cos`, θ functions (any nome, derivatives), `Hs` (split parameter `c`), `H_θ`, `X`, constants | imported |
| `c3_id4.py` | sections A–F: every identity of the route-γ proof and its inputs, ID2/ID3/DUP, ID4 at random and `p`-torsion points | `python3 c3_id4.py [NPTS] [P …]` (default 6 points, `p = 5 13 17`; about 25 s) |
| `c3_routes.py` | R1–R6: routes (α)/(β) data, `S(w)` closed form, θ-side uniqueness alternatives, Fourier–Liouville sanity | `python3 c3_routes.py` (about 10 s) |
| `c3_dup.py` | DUP algebra (exact over `ℚ(i)`), the homogeneous doubling recursion, `Φ_k(X(w))`, `Φ_k(x_M)`, reversed `Φ_k(1/x₂)` | `python3 c3_dup.py [P …]` (default `5 13 17 29`; a few seconds) |
| `c3_apart.py` | `δ`, `c₀`, upper bound, the T1 factorisations, torsion minima against the explicit bounds | `python3 c3_apart.py [P …]` (floats, under 1 s) |

## 8. Unverified / open

- Line estimates (§5).
- The exact shape of C2's closed form and whether `Hs` can be shared literally (§2.3).
- The cost of shifting `fejer_pt` to arbitrary points and of relating `rint` to `CxFejer`'s 1-D integrals.
- Whether the 2-D remainder estimate for `ζ_H` can reuse `CxThetaCx` lemmas directly, or needs a fresh
  2-D version.
- The `h`-enclosure is a crude numeric bound, *unverified* in Lean form: `1.910 − 0.572` with tails
  (§4).
