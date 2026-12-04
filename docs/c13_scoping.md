# C1–C3 scoping: from `cuspP` to Hecke's termwise identity (K′), choice-free

**Status (2026-12-04):** scoping note. It contains a repo survey (read-only), the math design, and float
checks in pure Python. No Lean was written and no Lean build was run. Tags are those of
`docs/l4_scoping.md`: *proved (paper)*, *numerical* (with range), *unverified*. Scripts are in
`scripts/explore/c13/` (§6).

Context: `docs/hecke_scoping.md` §3 (route C, rows C1–C3); `docs/c5_scoping.md` (merged on main; it adds
the interface requirement (Dist)); `docs/v_scoping.md` §1–2; `docs/l4_scoping.md` §7.1.

## 0. Summary

- **C1 + C2 give (K) in "class-limit form" with no elliptic-function theory at all.** Take the Gaussian
  modulus `g = (2+2i)n` (`n` odd) and the class limits

      L_g(β) := lim_{t→0} Σ_{α ≡ β (g)} e^{−tNα}/ᾱ = conj(H(β/g))/ḡ,                      β ≡ 1 (2+2i).

  Then `cuspP` gives

      κ(4a/n)·Φ̂ = Σ_{β mod g, β ≡ 1 (2+2i)} e(a·Nβ/n)·L_g(β),        Φ̂ = L_{2+2i}(1).        (Kg)

  The sum has `n²` labels, the labels of (K′).
  - Here `H(z)` is an **explicit, Gaussian-fast series** (Riemann's theta splitting, §3.1):

        H(z) = Σ_{γ∈ℤ[i]} e^{−π|z+γ|²}/(z+γ) − i·Σ_{λ≠0} e^{−π|λ|²}·e(Re(λ̄z))/λ.

    It is `E₁*(z) = ζ(z) − πz̄`.
  - The limit converges **exponentially**: `|H_t − H| ≤ 4e^{−π/t}(1+o(1))` (§3.1). No conditionally
    convergent sum is involved.
  - *numerical:* (Kg) holds for all odd `n ≤ 21` and every `a`, with error ≤ `7·10⁻¹²`. The C1 split is
    exact at fixed `t` (error `10⁻¹³`).
- **(Dist), the input C5 needs, is cheap in this shape: 0.2–0.5 kloc, low risk.** The statement is
  `Σ_{γ<p} L_g(β + (2+2i)πγ) = π·L_g(π̄β)`.
  - It holds already at fixed `t`, with `t ↦ t/p` on the right. The proof is the lattice bijection
    `α ↦ π̄α`.
  - *numerical:* exact at fixed `t` and in the limit, for `p = 5, 13, 17` (error ≤ `10⁻¹⁴`).
  - **So C2 must be stated, and exported, as class limits `L_g(β)` and fixed-`t` class sums at the single
    modulus `g = (2+2i)n`**, not via theta quotients (§3.3).
- **C3 shrinks.** C5 and V never need the algebraic `E`, the general addition law, or cocycle uniqueness.
  Every `E`-value at an odd-order point cancels in μ₄-orbits (c5_scoping §1.7).
  - With the labels `e(β)` *defined* as the analytic class limits, the minimal identification
    ("C3-min", §4.2) is four identities about `X(z) := ℘(z)/ϖ²` with `ϖ := 2H(z₂)/(1+i)`, `z₂ = 1/(2+2i)`:
    - **ID2 (CM):** `X(iz) = −X(z)`;
    - **ID3 ((1+i)-map):** `X((1+i)z)·2iX(z) = X(z)² − 1`. With ID2 this gives the doubling step of V2,
      by algebra;
    - **ID4 (orbit sum):** `Σ_{ζ∈μ₄} H(z₂+ζw)/ϖ = 2(1+i)(X(w)²−1)/(X(w)²+1)`;
    - **apartness:** `X`, `X² ± 1` and `ϖ` are apart from 0.
  - The curve equation, the slopes and the `y`-coordinate are not needed. (C5's `w_O² = −x_M/x₂` is
    algebra from ID3 and doubling.)
  - *numerical:* all four hold to `10⁻¹⁴` (`c3_min.py`).
- **C3 survey verdict.** The repo has a lot of constructive complex analysis: Cauchy's theorem and the
  Cauchy integral formula for rectangles, holomorphy calculus, the identity principle, winding numbers,
  Rouché, Fejér, and 1-D Poisson with residue-class twists. It has **no** Liouville theorem, no
  removable-singularity theorem, no `℘`/`ζ`/`σ`, no complex-argument `θ₁`, and no Jacobi triple product.
- **Recommended C3 route ("θ-route, series-first"), *proved (paper)* modulo routine estimates:**
  - **(a) Series-only.** Every *bilinear* theta identity needed is a shear/parity reindexing of a ℤ² sum,
    exactly the template of the existing `Cx.lattice_bi`. This covers the product formula
    `θ₁(x+y)θ₁(x−y) = θ₃(2x|q²)θ₂(2y|q²) − θ₂(2x|q²)θ₃(2y|q²)`, the Wronskian
    `θ₁′² − θ₁θ₁″ ∈ span{θ₃(2v|q²), θ₂(2v|q²)}`, and hence `X(z) = (θ₃(πz)/θ₁(πz))²` (constant exactly 1
    at `τ = i`, *numerical*) and the half-period law `X(z)X(z+v₀) = −1`.
  - **(b) Link: `H = πθ₁′/θ₁(π·) + 2πi·Im z`.** One analytic step: `D = θ₁(πz)(ζ_H − πz) − πθ₁′(πz)` is
    entire, even, and has θ₁'s automorphy factors. The space of such functions is `ℂθ₁`, which is odd,
    so `D = 0`. That is a **theta uniqueness lemma** (Fourier coefficients via `rect_cauchy` plus Fejér
    uniqueness), not Liouville.
  - **(c) What comes free once linked.** ID2 is lattice reindexing on the `H` side. ID3 is the lattice
    distribution of `℘` over `(1+i)⁻¹L/L` plus the half-period law.
  - **(d) ID4 is the one genuinely elliptic identity left.** Two routes exist (§4.2). It is the main risk.
- **Estimates (Lean, choice-free):**
  - C1: 0.6–1.2 kloc;
  - C2: 1.5–2.5 kloc;
  - (Dist): 0.2–0.5 kloc;
  - C3-min: 2.8–5 kloc;
  - **total 5–9 kloc.**

  Full C3 (addition law, curve, algebraic `E` via `HeckeC4Cocycle`) would add about 1–2 kloc. C3-min
  removes the removable-singularity and curve-equation calculus from the critical path.
- **Single best next Lean step:** `Constructive/CxClassLimit.lean`, part 1 of C2. It proves the exact
  fixed-`t` splitting `H_t(z) = H(z) + i·Σ_{λ≠0} e^{−π|λ|²/t}e(⟨λ,z⟩)/λ` at rational `z = β/g`, from the
  existing 1-D class transforms (`Ecl41_transform`, `Ocl41_transform`, generic modulus) and termwise
  integration. See §5.

## 1. Survey: what exists (read-only, file:line)

### 1.1 The cusp side (C1 input)

| item | where | content |
|---|---|---|
| `cuspP` | `Millennium/BSDpZeroCx4.lean:118` | `‖R(t − 4ai/n) − κ(4a/n)Φ̂‖ ≤ 1/(e+1)` for `1/(k+1) ≤ t ≤ 1/(T+1)`. `R = RZ41 (CF.aN CF.W32) aN_W32_bd k`, `Φ̂ = gZ41 … * PhZ41`. Explicit moduli; proved by the shift/Fricke cocycle (`cuspZ41`, `BSD41ZeroCx9d.lean:203`), **not** by lattice sums |
| `RZ41` | `BSD41ZeroCx1.lean:125` | `R(w) = Σ_m a(m+1)/(m+1)·e^{−π(m+1)w/2}`, clamped to `Re w ≥ 1/(k+1)` (`dLim`). At `w = t − 4ai/n` the phase is `e(aN/n)` |
| `PhZ41` | `BSD41ZeroCx2.lean:725` | `Φ̂ = β·2P(0)` |
| holomorphy of `R` | `BSD41ZeroCx6` | termwise, with second-order remainders |
| `aN_W32_eq` | `BSDThetaCoeff.lean:744` | `a_n(W32) = thetaCoeff n` |
| `thetaCoeff_eq_tcP` | `BSDThetaCoeff.lean:564` | `c_n = Σ Re α` over primary `α` (`y` even, `x+y ≡ 1 mod 4` ⟺ `α ≡ 1 (2+2i)`) with `Nα = n`. Since the set is conjugation-closed, `a_N/N = Σ_{Nα=N} 1/ᾱ` |
| `theta_qseries` | `BSDThetaRegCx.lean:367` | `Ψ_B + 2Ψ_AΨ_B = Σ c_n qⁿ` for **real** `λ` (one-dimensional factors, sparse reindexing `dLim_sparse` at `CxSparse:80`, Cauchy product `cmul_lim` at `CxCauchyMul:169`). Not directly usable at the complex cusp phase. C1 should go through the lattice form instead |
| lattice coefficient / lattice sums | `CxBSDpDefs.lean:43` (`cPL`), `:53` (`LatP`) | `Σ_{(a,b)∈ℤ²} U(a,b)·a·e^{−π(a²+b²)eᵗ}` as a finite sum over classes mod `4p` of `Ocl·Ecl`: the exact C1 template with weight `α` |
| `κ` | `BSD41Kappa.lean` (`K41.kapO`), `kappa_specP` (`BSDpZeroCx4:104`), `kappa_conj` (`BSDpKappaMod4:409`) | — |

### 1.2 Theta / Poisson / Fubini (C2 tools); mathlib's `JacobiTheta` and `PoissonSummation` are banned in the tower (`LEDGER.md:28`)

| item | where | content |
|---|---|---|
| `Ecl41_transform`, `Ocl41_transform` | `CxBSD41Cls6.lean:218`, `:229` | 1-D theta transformation of residue-class sums `Σ_{n≡c (N)} e^{−πn²e^{−u}/N}` and `Σ n·(…)`, **generic modulus `N = P+1`**, Mellin variable. These are exactly the 1-D factors of the shifted 2-D Poisson needed in C2 |
| `ratE41`, `realE41` | `CxBSD41Cls3:133`, `CxBSD41Cls2:41` | twisted Poisson at rational points, and the passage to real points |
| `LatP_transform` | `CxBSDpFt.lean:138` | the 2-D product transform of the lattice sum, uniform in `p`: the template for "2-D Poisson = product of 1-D class transforms" |
| `fubiniD`, `bzs_fubini`, `bzs_shift`, `bzs_parity`, `lattice_bi`, `lattice_tw` | `CxBSDTh1:76`, `CxBSDTh2:355,202,227`, `CxBSDTh6:111`, `CxBSD800Lat:234` | dominated double series: swap, shear, parity split over ℤ. `lattice_bi` is a product formula of 1-D theta series proved by shear plus parity, **the template for the theta identities of §4** |
| `thO_transform` | `Millennium/BSDTheta.lean:290` | classical (ℝ, mathlib, choice). Not usable in the tower; listed only for completeness |
| Gaussian Poisson, Fejér | `CxPoisson4` (`gPer_zero:40`), `CxFejer` (`fejer_geom:114`, `FKr_le:140`) | 1-D Poisson for the Gaussian via Fejér at 0 |
| `theta_u`, `theta_cx` | `CxTheta3:72`, `CxThetaE:361` | the θ₃ transformation at real `u`; complex `u` near the axis (identity theorem) |
| half-line integrals | `CxLine:163` (`LocUC`), `:211` (`HInt`), `HInt_tsum` (`CxLineSeries:325`), `Tint_rec` (`CxRSGam:281`) | termwise integration of `Σ` over `[0,∞)`; `∫ e^{u−λeᵘ} = e^{−λ}/λ` |

### 1.3 Constructive complex analysis (C3 tools)

| item | where |
|---|---|
| `Cx.exp`, `ee t = e^{2πit}` (`CxCircle:174`), `Cx.log` on half-planes (`CxLogHolo`), arg on paths (`CxExpLog`, `CxArgPrin`) | exist |
| complex derivative with modulus `Cx.HasDerivOn` (`CxDeriv`); rules (`CxRules`, `CxDerivRulesD`); `HoloOn`/`HoloFam`, closed under `+ − · 1/F` (`CxHoloCalc`, `CxHoloFam`) | exist |
| termwise differentiation `series_hasDeriv` (`CxTermwise:171`); theta at complex argument for `ψ(eᵘ)` (`CxThetaCx`, `psiC_hasDeriv:395`) | exist; **no θ₁(v) in the elliptic variable** |
| `rect_cauchy` (`CxRectCauchy:312`), `rect_cif` (`CxRectCIF:370`), `cif_holo` (`CxCIFHolo:73`), `circ` integrals (`CxCircle`) | exist |
| identity principle `ident_zero` (`CxIdentity:199`), `chain_spread` (`CxIdentity2:80`), `deriv_resp` (`:23`), `const_of_deriv_zero` (`CxExpSeries:163`) | exist |
| winding numbers, argument principle, Rouché (`CxWindF`, `CxWindNonneg:419`, `CxRouche`), maximum principle for polynomials (`CxMaxPrinc`) | exist |
| Fubini on rectangles `fubini_rect` (`CxFubini:269`) | exists |
| **Liouville; removable singularities; Laurent expansions; ℘, ζ, σ; θ₁ in the elliptic variable; Jacobi triple product; Eisenstein series of weight 1** | **absent** (grep over `Constructive/`, `Millennium/`) |

### 1.4 Algebraic side already in Lean

- `HeckeC4Cocycle` (`cocycle_unique_exact:110`, `cocycle_unique:155`) and `HeckeC4` (`gauss_twist:202`,
  `hecke_Sp:237`).
- `LemniscateOddTorsion` and `LemniscateIntegralMu4` (`orbit_sum_eq:124`, `w_sq`); `MonomialSpan`; `CxQ`.
- `hecke_Sp` takes an abstract (K′)-shaped `κ`. So it applies to the analytic labels of (Kg) directly
  (§4.2).

## 2. C1: the cusp series as a finite sum of class sums

**Statement sketch.**

    -- n = q+1 odd, g = (2+2i)n, labels Bq n := {β mod g, β ≡ 1 (2+2i)} (n² of them, Finset-free list)
    theorem R_classes (q a : Nat) (t : R) (ht : 1/(k+1) ≤ t) :
      RZ41 (CF.aN CF.W32) aN_W32_bd k ⟨t, −4a/n⟩
        ≈ Σ_{β ∈ Bq n} e(a·Nβ/n) · Cls g β t
    -- Cls g β t := Σ_{α ≡ β (g)} e^{−πtNα/2} / conj α    (a dLim over ℤ², product-dominated)

The class sum mod `g` is the sum of the two classes mod `4n` that it contains. Those are products of 1-D
classes, which is the shape the existing `Ocl41`/`Ecl41` handle.

**Route** (*proved (paper)*; *numerical*, exact at fixed `t`, `c12_split.py` part B):
1. `a_N/N = Σ_{Nα=N, α primary} 1/ᾱ`, from `thetaCoeff_eq_tcP` and conjugation symmetry.
2. Turn `Σ_N` into the ℤ² lattice sum. Copy the `cPL`/`LatP` pattern of `CxBSDpDefs`, with weight
   `α/Nα` in place of `α`.
3. Split the lattice into classes mod `4n`, then group by mod `g`. This is finite regrouping
   (`esum_fiber`, `CxGaussSum`), and the phase `e(aNα/n)` is constant on classes.
4. Dominations: `|1/ᾱ| ≤ 1` and Gaussian decay at `t ≥ 1/(k+1)`, using `gq_le_pt2` (`CxBSDTh3`).

- **Reuse:** `CxBSDpDefs`, `CxBSD41Defs` (classes), `CxBSDTh1–3`, `dLim_sparse`.
- **Missing:** the weight `1/ᾱ`, which is not a polynomial and therefore not of product form. C1 itself
  needs only domination, not a product; the product structure is needed in C2, after differentiating in
  `t`.
- **Estimate:** 0.6–1.2 kloc, low risk.
- **Export for C5:** the fixed-`t` class sums `Cls g β t`, not only their weighted sum.

## 3. C2: the class limit and (Dist)

### 3.1 The split form (Riemann's method; no conditional convergence)

For `z ∉ ℤ[i]` and `s > 0`, let `H_s(z) := Σ_γ e^{−πs|z+γ|²}/(z+γ)`. The derivation is *proved (paper)*:

1. **Derivative in `s`.** `d/ds H_s(z) = −π Σ_γ conj(z+γ) e^{−πs|z+γ|²}`, termwise. The weight
   `conj(w)·e^{−π s|w|²} = x₁e·e − i·e·x₂e` is a sum of **products of 1-D odd/even Gaussians**.
2. **2-D Poisson on the shifted lattice.**

       Σ_γ conj(z+γ) e^{−πs|z+γ|²} = −i·s^{−2}·Σ_λ λ̄·e^{−π|λ|²/s}·e(⟨λ,z⟩),

   where `⟨λ,z⟩ = Re(λ̄z)`. The `λ = 0` term vanishes. At `z = β/g` this is the product of
   `Ocl41`/`Ecl41_transform` at the modulus `M = 4n` (rational, so the 2-D class is a product of 1-D
   classes).
3. **Integrate over `s ∈ [t, c]`.** Use `∫ s^{−2}e^{−πa/s} ds = [e^{−πa/s}/(πa)]`; in the Mellin variable
   `s = eᵘ` this is `Tint_rec`. The result is, for every `t > 0`,

       H_t(z) = H(z) + i·Σ_{λ≠0} e^{−π|λ|²/t}·e(⟨λ,z⟩)/λ,
       H(z) = Σ_γ e^{−π|z+γ|²}/(z+γ) − i·Σ_{λ≠0} e^{−π|λ|²}·e(⟨λ,z⟩)/λ.

   `H` does not depend on the split point `c` (*numerical*).
4. **Tail bound.** `|H_t − H| ≤ Σ_{λ≠0} e^{−π|λ|²/t} ≤ 4e^{−π/t}(1 + o(1))`. *numerical:* it is
   `5.8·10⁻¹⁴` at `t = 0.1`, against the bound `9.1·10⁻¹⁴`.

*numerical* (`c12_split.py` part A, 40 random `z`):
- `|H − E₁*(θ-formula)| ≤ 7·10⁻¹⁵`;
- independence of the split point: `10⁻¹⁴`;
- the exact fixed-`t` identity: `2·10⁻¹⁴`.

### 3.2 Statement sketches

    def Hs (z : Cx) : Cx := <the two Gaussian series of §3.1>          -- total, choice-free
    theorem cls_split (g β) (t) : Cls g β t ≈ conj(Hs(β/g))/conj g + Tail g β t,
                                   ‖Tail g β t‖ ≤ C·e^{−c/t}
    def Lg (g β) : Cx := conj(Hs(β/g))/conj g                          -- the class limit
    theorem Kg (q a : Nat) : gZ41 (κ(4a/n)) * PhZ41 ≈ Σ_{β ∈ Bq n} e(aNβ/n) · Lg g β
    theorem Phihat_eq : PhZ41 ≈ Lg (2+2i) 1   -- (n = 1 case; also gives Φ̂ = 0.6555… > 0)

`Kg` follows from C1, `cls_split`, and `cuspP` by uniqueness of limits: both sides are within `ε` of
`R(t − 4ai/n)` for small `t`.

- *numerical:* (Kg) for all odd `n ≤ 21` and every `a`, 121 cases, max error `7·10⁻¹²`. It was checked
  at modulus `4n` (`c12_split.py`) and at the Gaussian modulus `g` with `n²` labels (`c2_dist.py`,
  `n ≤ 9`).
- *numerical:* `R(t − 4ai/n)` from the `N`-series at `t = 0.2/M²` matches `κΦ̂` to `10⁻¹³`.
- **Estimate:** 1.5–2.5 kloc, low-medium risk.
  - The 2-D Poisson is a product of existing 1-D transforms.
  - The new parts are the `s`-integration, with the dual series as `HInt` of a `tsumF`, and the
    bookkeeping of the conjugations.
  - **Risk:** the exponential-tail modulus has to be matched to `cuspP`'s `(T, k)` moduli, and `Tint_rec`
    is in the Mellin variable. Both are bookkeeping.

### 3.3 (Dist) in this shape (reply to the C5 interface request)

**Statement.** Let `p = ππ̄ ≡ 1 (4)` with `π` primary, `g = (2+2i)p`, and `g′ = (2+2i)π`. For every
`β ≡ 1 (2+2i)` and every `t > 0`:

    Σ_{γ<p} Cls g (β + g′γ) t  =  π · Cls g (π̄β) (t/p)        (Dist-t, exact)
    Σ_{γ<p} Lg g (β + g′γ)     =  π · Lg g (π̄β)                (Dist)

**Proof** (*proved (paper)*, c5_scoping §1.6):
- `β + g′O` is the disjoint union of the classes `β + g′γ + gO`, for `γ < p` (representatives of
  `O/π̄`, using `π̄ ∤ g′`).
- `α ↦ π̄α` is a bijection `β + g′O → π̄β + gO`, and `e^{−tNα}/ᾱ = π·e^{−(t/p)N(π̄α)}/conj(π̄α)`.
- So (Dist-t) is a reindexing of absolutely convergent ℤ² series by an explicit `ℤ`-linear bijection.
  Then let `t → 0`, with the same tail bound at `t/p`.
- In C5's CRT coordinates this is (Dpb); (Dp) follows by conjugate symmetry.

*numerical* (`c2_dist.py`): `p = 5, 13, 17`, 12 labels each, both forms, error ≤ `1.1·10⁻¹⁴`.

- **Estimate:** 0.2–0.5 kloc, low risk, *if* C1/C2 export `Cls` and `Lg` at the single modulus `g`.
- **Lean requirement:** a lattice-bijection rearrangement lemma for product-dominated ℤ² `dLim`s (the
  linear map `(a,b) ↦ coordinates of π̄(a+bi)`). `bzs_shift` and `fubiniD` are the templates.
- A theta-quotient statement of C2 would push (Dist) into Vélu territory (2–4 kloc, high risk, c5 §1.6).
  **So the class-limit shape is mandatory.**

## 4. C3: identifying analytic values with algebraic torsion data

### 4.1 Candidate routes (question 2)

| route | idea | needs | verdict |
|---|---|---|---|
| (a) Liouville | elliptic and pole-free implies constant, applied to `ζ(u+v) − ζ(u) − ζ(v) − slope` | Liouville (from `rect_cif`, 0.5–1 kloc: `F(p) − F(q) = (p−q)/2πi ∮ F/((z−p)(z−q))` on growing rectangles), **plus removable singularities and Laurent data at 3–4 poles per identity** | feasible; the pole calculus is the expensive and risky part |
| (b) series only | theta identities by reindexing ℤ² sums | bilinear identities: **yes, cheap** (`lattice_bi` template), *numerical* §4.3. The link to `H` needs a JTP-strength fact (`θ₁′ = θ₁·Lambert`) or one uniqueness argument | best for everything *except* the link |
| (b′) Kronecker/Fay | `F(z,w) = θ₁′(0)θ₁(z+w)/(θ₁(z)θ₁(w)) = −2iΣₙ xⁿ/(1−yq²ⁿ)`; Fay's identity; the Laurent expansion in `w` gives `H` | the Kronecker identity is itself JTP-strength; a partial-fraction proof of Fay hits divergent "−1" terms | *numerical* OK (§4.3), proof route *unverified*, risk high |
| (c) finite characterisation | pin `E` by linear lattice identities (oddness, CM, distribution) | — | **impossible:** the solution space has dimension 2–32 at levels `M = 3…15` (`c3_linear.py`). Some nonlinear elliptic input is unavoidable. Cocycle uniqueness pins `E` only given the slopes, i.e. `℘` |
| (d) θ-route, series first + one uniqueness lemma | (b) for the algebra; the link `H = πZ(π·) + 2πi·Im` via a level-1 theta uniqueness lemma; lattice symmetries on the `H` side | §4.2 | **recommended** |

**Why (c) fails, precisely.** *numerical, exact over `ℚ(i)`.* The `ℚ(i)`-linear relations (oddness,
`f(iβ) = −if(β)`, and every Gaussian distribution relation `Σ_{v∈d⁻¹L/L} f(u+v) = d·f(du)` for `d | M`)
leave a solution space of dimension:

| level `M` | 3 | 4 | 5 | 6 | 8 | 9 | 12 | 15 |
|---|---|---|---|---|---|---|---|---|
| dimension | 2 | 2 | 4 | 4 | 8 | 18 | 16 | 32 |

The true values satisfy all relations (error ≤ `2·10⁻¹⁴`). So E₁* at torsion is not determined, even up
to the single scale `ϖ`, by lattice-sum linear identities.

### 4.2 What C5 + V actually need: C3-min

From c5_scoping §1.4–1.7 and v_scoping §2:
- the labels `e(β)`;
- (Dist) (§3.3);
- the orbit identity (ORB), with the `[i]`-action on labels;
- `w_O` integral via the doubling orbit of `x_w`;
- `E(u₂) = (1+i)/2`.

`hecke_Sp` takes an abstract `κ`-shape. So **define** `e(β) := ḡ·Lg g β/ϖ = conj(H(β/g))/ϖ` (after the
conjugation bookkeeping of hecke §1). Then (HF), (SPL) and (Dist) need nothing from C3. Normalise by
`ϖ := 2H(z₂)/(1+i)`, so `e(0,0) = E(u₂) = (1+i)/2` holds by definition.

What remains (all *numerical* to `≤ 2·10⁻¹⁴`, `c3_min.py`):

| id | statement (`X := ℘/ϖ²`, `v₀ = (1+i)/2`) | consumer | proof route |
|---|---|---|---|
| ID0 | `ϖ` real, `> 0`; `X(1/2) = 1`, `X(v₀) = 0`, `X(z₂) = i` | normalisation, apartness | numerics plus θ-form |
| ID2 | `X(iz) = −X(z)`, `H(iz) = −iH(z)`, `H(z̄) = conj H(z)` | σ-action in C5, doubling | **lattice reindexing** of the split series (free) |
| ID3 | `X((1+i)z)·2iX(z) = X(z)² − 1` | V2 doubling (`x_{2w}` with ID2: `X(2z)·4X(X²−1) = (X²+1)²` is algebra, checked), `x_M`, `w_O² = −x_M/x₂` (algebra) | (i) `℘(z) + ℘(z+v₀) = 2i·℘((1+i)z)` with `℘(v₀) = 0` (distribution of `℘` over `(1+i)⁻¹L/L`: **lattice**), plus (ii) the half-period law `X(z)X(z+v₀) = −1` (**θ-series**: `X = (θ₃/θ₁)²(π·)`, and `θ₁ ↔ θ₃` under `v ↦ v + π(1+τ)/2` is a trivial reindex) |
| ID4 | `Σ_{ζ∈μ₄} H(z₂+ζw)/ϖ = 2(1+i)(X(w)²−1)/(X(w)²+1)` | (ORB) | the one elliptic identity left; see below |
| AP | `X(w)`, `X(w)² ± 1`, `ϖ` apart from 0 at odd-order torsion `w` | `InvOrbit`, `HalfI` data | from `X = (θ₃/θ₁)²` and an explicit lower bound `|θ₁(πu)| ≥ 2q^{1/4}·|sin πu|·(1 − 0.06)` on the reduced box (*proved (paper)*: `|q²(3 − 4sin²v)| ≤ 0.053`), similarly for `θ₃`; `X² + 1 = (θ₃⁴ + θ₁⁴)/θ₁⁴` and `X² − 1` via `θ₂⁴`, `θ₄⁴` (Jacobi quartic, bilinear twice) |

**Not needed for C5/V:**
- the curve equation;
- `℘′` and `y`-coordinates;
- the general addition law;
- the existence of an algebraic `E`;
- `cocycle_unique` (`HeckeC4Cocycle` becomes off-path).

C4's `hecke_Sp`/`gauss_twist` are used as is.

**The link (needed by ID3(i)+(ii) together, and by ID4).** ID3(i) is about `℘_H` (the lattice side);
ID3(ii) is about `θ`. They meet through
`H(z) = πθ₁′(πz)/θ₁(πz) + 2πi·Im z` (*numerical* `10⁻¹⁵`).

Proof (*proved (paper)*):
1. `ζ_H := H + πz̄` is holomorphic. From the split series, termwise
   `∂_z̄ H = −π[Σ_γ e^{−π|z+γ|²} − Σ_{λ≠0} e^{−π|λ|²}e(⟨λ,z⟩)] = −π`, by the 2-D Gaussian Poisson. Turn
   this into a Bishop derivative via Cauchy–Riemann with second-order remainders, as in `CxThetaCx`.
2. `D := θ₁(πz)(ζ_H(z) − πz) − πθ₁′(πz)` is entire. Near lattice points `θ₁(πz)/z` is an explicit entire
   series, and `H − 1/z` is smooth.
3. `D(z+1) = −D(z)` and `D(z+i) = −q⁻¹e^{−2πiz}D(z)`, by the quasi-periodicity of `θ₁` and lattice
   periodicity of `H` (*proved (paper)*, a two-line computation). `D` is even.
4. **Theta uniqueness lemma.** An entire `f` with these factors has Fourier coefficients
   `aₙ = ∫₀¹ f(x+iy)e^{−iπ(2n+1)(x+iy)}dx`, independent of `y` (by `rect_cauchy`, since the vertical
   sides cancel by periodicity). The second factor gives `a_{n+1} = −q^{2n+2}aₙ`, so `f = a₀θ₁`. Evenness
   forces `a₀ = 0`, and Fejér uniqueness for continuous periodic functions (`CxFejer`) gives `f = 0`.
   About 0.6–1.0 kloc.

**ID4 routes:**
- **(α)** Reduce by CM to half-periods, *numerical* `8·10⁻¹⁵`: with `v = w + z₂`,

      ORB = H(v) − iH(v−½) − H(v−v₀) + iH(v+i/2)
          = π[(Z₁ − Z₃) − i(Z₂ − Z₄)](πv) + const,        Z_k = θ_k′/θ_k.

  Then `Z₁ − Z₃ = −½(log X)′` and so on. The derivative identities `(θ₃/θ₁)′ ∝ θ₂θ₄/θ₁²` are bilinear,
  hence series-only. The right side must be moved from `w` to `v = w + z₂` (a quarter period), using
  ID3, doubling and the 2-torsion translation `X(z+½) = (X+1)/(X−1)`. A sign has to be fixed at one
  point. Estimate 1–2 kloc, medium risk; the chain of 6–10 theta identities is *unverified* in detail.
- **(β)** Liouville on `ORB − RHS`: it is elliptic in `w`, with simple poles at the 4 points `X = ±i`
  whose residues must cancel. This needs local expansions and a Liouville lemma from `rect_cif`.
  Estimate 1–1.5 kloc plus 0.5–1 kloc, medium-high risk.

**C3-min estimate:**
- link 1.2–2.2 (including the uniqueness lemma and complex-argument `θ₁` with derivative moduli);
- θ bilinear identities plus `X = (θ₃/θ₁)²` and the half-period law, 0.5–0.8;
- ID2 and ID3, 0.3–0.6;
- ID4, 1–2;
- AP, 0.3–0.5.

**Total 2.8–5 kloc (central about 4), medium risk, concentrated in ID4.**

**Full C3 for comparison** (addition law, curve, algebraic `E` via `cocycle_unique`, (K′) literally):
- series-only σ-form `θ₁′(0)²θ₁(a+b)θ₁(a−b)/(θ₁(a)θ₁(b))² = P(b) − P(a)`. It follows from the Wronskian
  identity by linear algebra in the 2-dimensional span, with no Taylor limit;
- the addition law by differentiating it (`deriv_resp`);
- the curve via Jacobi derivative formulas;
- about 1–2 kloc more.

Worth doing only if (K′) itself, rather than (Kg) plus C3-min, is wanted as a headline.

### 4.3 Identity checks (`c3_identities.py`, float, `τ = i`, `q = e^{−π}`)

All of the following hold to `≤ 10⁻¹⁴` (relative where marked), each on 20–30 random points:

1. The Lambert form `H = π cot πz + 4πΣ q^{2n}/(1−q^{2n}) sin 2πnz + 2πi·Im z`.
2. The Eisenstein order `H = Σₙ π cot π(z+ni) + 2πi·Im z`.
3. The addition law.
4. `℘′² = 4℘³ − g₂℘` with `g₂ = 189.0727… = Γ(¼)⁸/(16π²)`, `g₃ = 0` (relative `10⁻¹⁰`, limited by
   finite differences); CM.
5. `ϖ = 2.6220575542921…`, `4ϖ⁴ = g₂`, `(X,Y)(u₂) = (i, 1−i)`, `E(u₂) = (1+i)/2`; `(X,Y)` lies on
   `y² = x³ − x`; `H/ϖ` is a chord cocycle.
6. The product formula.
7. The three-term identity and the σ-form.
8. Kronecker `F = −2iΣₙxⁿ/(1−yq²ⁿ)` for `q² < |x| < 1`; Fay; Laurent `π(F(πz,w) − 1/w) + 2πi·Im z → H`.
9. Frobenius–Stickelberger.
10. ORB.
11. The distributions `d = 2, 3, 1+i, 2+i, 3+2i`.

## 5. Question 3 (cheaper overall?), order, estimate, next step

- **Bypassing `E₁*`: yes, for the analytic half.** (Kg) and (Dist) need no elliptic functions. The
  Hecke form (HF) and C5's (SPL) apply to the analytic labels directly.
- **The irreducible algebraic content** is C3-min: integrality needs `x_w` with monic relations (V2), and
  ORB needs `x_w` against `H`-values.
  - No cheaper identification exists. Linear lattice identities cannot do it (§4.1(c)).
  - Route F's reciprocity is still open (hecke §4).
- **Order:**
  1. C2 part 1 (`cls_split`);
  2. C1;
  3. (Kg);
  4. (Dist).
  These four make a self-contained milestone: "Hecke's formula with analytic labels".
  5. C3 link (complex `θ₁`, uniqueness lemma);
  6. θ bilinear identities and the half-period law;
  7. ID2 and ID3;
  8. AP;
  9. ID4.
  C5 proper (`HeckeC5Split`, independent of all of this) and V can run in parallel.
- **Total C1–C3 (+Dist): 5–9 kloc**, low risk for C1/C2/Dist and medium for C3-min.
- **Next Lean step: `Constructive/CxClassLimit.lean`.**
  - Define `Hs` (the split series at `z = β/g` with `g = (2+2i)n`, written over classes mod `4n` as
    finite sums of products of 1-D class sums).
  - Prove `Cls_t − Cls_c = ∫_t^c (product of Ocl/Ecl class sums)` by termwise FTC.
  - Prove the Poisson identity for that integrand from `Ocl41_transform`/`Ecl41_transform`.
  - Conclude `cls_split` with the explicit tail `≤ C·e^{−c/t}`.
  - It needs nothing from C3, and it is what C5's (Dist) consumes.

## 6. Scripts (`scripts/explore/c13/`)

| file | content | run |
|---|---|---|
| `c13lib.py` | shared helpers: θ functions at `τ = i`, `E₁*` (θ-form), split series `Hsplit`, class sums `Hclass`, `℘` (θ-form and direct lattice sum), `κ` recursion, primary test | imported |
| `c12_split.py` | C2: split form = `E₁*`, exact fixed-`t` identity, tail rates; C1 + (Kg) at modulus `4n` | `python3 c12_split.py [NMAX]` (default 15; 21 takes about 15 s) |
| `c2_dist.py` | (Kg) at the Gaussian modulus `g = (2+2i)n` with `n²` labels; (Dist) at fixed `t` and in the limit | `python3 c2_dist.py [NMAX] [P …]` |
| `c3_identities.py` | the identities 1–11 of §4.3 | `python3 c3_identities.py` |
| `c3_linear.py` | exact `ℚ(i)` rank of the linear lattice relations (route (c) fails) | `python3 c3_linear.py 3 5 6 9 12 15` |
| `c3_min.py` | ID0–ID4, half-period law, `X = (θ₃/θ₁)²`, duplication | `python3 c3_min.py` |

## 7. Unverified / risks

- The detailed θ-identity chain for ID4 route (α), including the quarter-period transfer and the sign.
- The constructive Cauchy–Riemann step "`∂_z̄ H = −π` termwise implies a Bishop derivative of `ζ_H`" with
  explicit moduli. It is analogous to `CxThetaCx`, but on a 2-D Gaussian series.
- Whether `Tint_rec` (Mellin variable) fits the `s^{−2}e^{−a/s}` integrals directly, or a substitution
  lemma is needed.
- Matching the exponential tail modulus with `cuspP`'s moduli (bookkeeping).
- The conjugation conventions between `Lg`, `E` and C5's `e(x,y)`. The numerics fix them (`c2_dist.py`,
  `cusp_float.py`), but the Lean statement must carry them consistently.
- Literature status of the termwise (K) (as in hecke_scoping).
