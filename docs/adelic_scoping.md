# Scoping: an "adelic-lite" local/global layer for Hecke functional equations (class number 1, choice-free)

**Status (2026-12-08):** a design note with numerics only. No Lean was written. The script is
`scripts/explore/adelic/local_global.py`; it uses `cmring.py` and `hecke.py` from the same directory. Its last full
output is committed as `local_global.out` (51 s, one core, `python3 -I`). Everything is pure Python, with exact
integers wherever possible.

Tags, as in `docs/cubesum_scoping.md`:
- *exact*: integer computation;
- *numerical*: floating point, with the precision stated;
- *proved (paper)*: argued here;
- *cited, unchecked*: a literature claim not verified here;
- *estimate*.

## 0. Verdict

1. **The idea works. The repo's FE chains are already Tate's thesis in coordinates.**
   - The tables are factorisable Schwartz–Bruhat functions.
   - `crt_dft` / `crt_prodK` + `eQ_splitN` are the restricted product.
   - `locGauss`, `lamO_gauss` and `dftW_one`'s two parts are local ε-factors.
   - `PhiU_feq` / `PhiS_feq` are adelic Poisson summation for these functions.

   Every finished FE chain re-proves the same gluing by hand. The gluing has one exact global form, verified here
   on 346 curves (§2.3, §6):

   > For `λ = ψ/id` (the finite part of the Hecke character, `lamC` in the repo), a box modulus `Q = ∏ q_ℓ`,
   > conductor `𝔣 = (f)` and `κ = Q/f`:
   > **`Σ_{β mod Q} λ(β) e((βγ)₂/Q) = [κ ∣ γ] · N(κ) · conj λ(γ/κ) · ε · f̄`**,
   > with `N_E = |d_K| N(f)` and `ε = ±1` the root number.

   The constant on the right is exactly `ε f̄ ∈ O`, an element of the ring. So ε is read off by an exact identity
   in `O`, with no `√N` and no case split.
2. **The constant factors over places, but not naively.**
   - The correct product is `W = ∏_ℓ τ_ℓ · λ_ℓ(f/f_ℓ) = ε f̄`. Here `τ_ℓ` is the local Gauss sum on the
     *conductor* box, and `λ_ℓ(f/f_ℓ)` is a cross term that comes from the CRT multipliers.
   - Dropping the cross terms gives wrong individual factors. For the quartic `D = 5` the box factors are `i` and
     `i`; only their product `−1` is right.
   - The classical, purely local root numbers are
     `ε_ℓ(E) = χ_K(ℓ)^{a_ℓ} · λ_ℓ(δ) · τ_ℓ / f̄_ℓ` (`δ` = generator of the different). This is *numerical*:
     288/288 agreements with Rohrlich's formula at `ℓ ≥ 5`, and the 2- and 3-adic factors forced by
     `ε = −∏ε_ℓ` are functions of the local class of `D` (80/80 classes, §6).
3. **The "special cases" of the existing chains are one local phenomenon.**
   - The dual support `κ ≠ 1` (the box is bigger than the conductor) occurs **only at the ramified prime, and only
     when its conductor exponent is odd**:
     - for ℤ[i]: `a₂ = 3`, `N₂ = 2⁵`. This is the quartic `K = 2` case (`BSDQEps.K2`, `Phi_sparse2`);
     - for ℤ[ω]: `a₃ = 1`, `N₃ = 3²`. This is the cube-sum `p ≡ 2 (mod 9)` case (`κ = √−3`, conductor `9p²`).
   - The `D ≡ 16 (mod 64)` "gap" is *not* a special case: there the place 2 is simply unramified (`q₂ = 1`).
4. **Recommendation.**
   - Build the layer **over ℤ[ω] only**: the glue lemma, the local datum, the self-dual theorem, and a
     λ-parametric version of the `BSDCubeFE1–4` adapter.
   - Do **not** refactor the quartic or the cube `p ≡ 5` chains.
   - Use the layer for the new families: every sextic twist, every cube sum `x³ + y³ = N` (all `N`, all classes,
     both signs of ε). Re-derive `thetaFE_C` as an acceptance test.
   - Cost (*estimate*):
     - generic layer 2–3 kloc;
     - ℤ[ω] place catalogue 1.2–2 kloc;
     - all sextic twists + cube sums on top 1–2 kloc;
     - total 4.5–7 kloc, risk M.

     Family by family, the cost is about 3 kloc per residue-class family (the cube `p ≡ 5` chain was 3.2 kloc), and
     a dozen such families would be needed to cover composite `N`.

## 1. Dictionary: existing Lean objects ↔ adelic objects

`K = ℚ(i)` or `ℚ(ω)`, `O` its ring of integers, `h_K = 1`, `w = #O^×`. Ideles: `𝔸_K^× = K^× · (∏_v O_v^× × ℂ^×)`,
so a Hecke character `ψ` of ∞-type `z` is the same as a finite character `λ = ∏_v λ_v` on `∏_v O_v^×`, with
`∏_v λ_v(u) = ū` for `u ∈ O^×`. Then `ψ((β)) = λ(β)β` (*proved (paper)*, standard).

### 1.1 The global character and its local components

| adelic object | repo object (file: name) | notes |
|---|---|---|
| finite part `λ = ψ/id` on `O` | `BSDCubeTable.lamC` (`λ(β) = conj χ_p(uβ)·u`, `u` makes `uβ` primary) | `lamC_uW`: `λ(εγ) = ε̄λ(γ)` (FE2) is `λ(u) = ū` on units. `lamC_eq`: `λ = η · conj χ_p` is the factorisation into the place-3 factor `η` (`etaC`, `etaF`) and the place-`p` factor `conj χ_p` |
| `λ` for general sextic `D` | `BSDSChar.chiD = qD(Nα) · conj cubD(α)`, `psiS` (on primary `α`) | `chiD` is already a product of local symbols *after* reciprocity (`recipL`, `QRCF.qr`), but grouped by the prime of `D`, not by the place (§3.2) |
| `λ_ℓ` at inert `ℓ ≡ 2 (3)` | `BSDSLocal.chiI` (cubic part) × `(Nα/ℓ)`-type quadratic part (`qD`) | `chiI_cj`: `χ(ᾱ) = conj χ(α)` (Frobenius) |
| `λ_ℓ` at split `ℓ ≡ 1 (3)` | `BSDSLocal.chiS ℓ w = c(ρ_w ·) conj c(ρ_{−1−w} ·)` | already a pair `(λ_π, λ_π̄)`; anticyclotomic |
| `λ_3` (wild) | `BSDSChar.chi3S` (supplement `ω^{2((−Im α) mod 9)/3}`), the primary normalisation `kP` | the place-3 part of `η` in `lamC_eq` |
| `λ_2` (ℤ[ω], wild) | `chiI 2` (cubic at 2) and the `χ₄, χ₈` factors of `qD` | `chiX` (`BSDSXChar`) = `chiD` with this factor removed; unramified case |
| `λ` for quartic `D` | `BSDQGauss4.PD = P₂ · LD` (`PD_dec`), `LD = conj ∏ χ'_ℓ` (`BSDQGauss3.oddNF`, `chiNF_dec`) | already the place-2 / odd-places split. `χ'_ℓ = chiO` is the local symbol, with `(−1/α)₄` moved to place 2 so that `RatT` (trivial on ℤ) holds |
| `λ` restricted to `ℤ` = `χ_K` | `chiD_int`, `RatT`, `lamO_rat` | the central character; the source of the CRT signs `sgn4` (§2.3) |

### 1.2 Fourier analysis, gluing and the theta side

| adelic object | repo object (file: name) | notes |
|---|---|---|
| standard additive character of `O/q` | `e(((βγ)₂)/q)` in `BSDCubeGauss1.dftW`/`phW`; `e((kx+ly)/N)` in `BSDQGauss1.dftG`, `BSDQGauss3.dftM` | `(z)₂ = Tr(z/δ)`, `δ = √−3` resp. `2i`, so `O` is self-dual. The quartic pairing is `(β·iγ̄)₂`, the same up to `γ ↦ iγ̄` |
| local Fourier transform of `λ_v` | `dftW P λ γ` (any `q`), `dftG`/`dftM` | — |
| local functional equation (Tate) | `BSDCubeGauss1.dftW_eq` (`L(γ) = conj λ(γ) L(1)` from `LocW`), `BSDQGauss1.locGauss` (`λ̂(β) = ℓλ(i)λ(β)` from `LocChar`) | the primitivity witness `LocW.wit` / `LocChar` is "χ_v ramified exactly to the box modulus" (`κ_v = 1`) |
| local ε-factor (Gauss sum) | `BSDCubeGauss3.dftW_one` p-part (`S_p = p`, row sums, `QG.tau_alg`), 3-part (kernel, `= 3`); `BSDQGauss2.lamO_gauss`; 2-adic `BSDQFE1.QXz`, `QY_zero` (kernel) | §4 |
| restricted product / CRT | `QG.crt_dft` (BSDQGauss3), `Constructive.crt_prodK`, `eQ_splitN`, `bezK` | the multipliers `a, b` (`p ∣ Ma − 1`) are the local components of `e(x/Q)` |
| `ε = ∏ ε_v` with cross terms | `QG.gaussInd` (induction over odd places, multiplier `c ≡ r⁻¹`), `gaussD`, `BSDQEps.epsD = s(r)·(…)`, `LD_W1` (`W₁ = Λ(1+i)`) | `sgn4 r = χ₋₄(r)` and `W₁` are exactly the cross terms `λ_v(f/f_v)` of §2.3 |
| conductor `N = |d_K| ∏ N(𝔣_v)` | `BSDQEps.ND = 2^{a₂} r²`, `scD_ND`; `BSDCubeFE4.scC_N : 32e^{2ℓ} = 27p²` | — |
| dual support `κ` | `BSDQEps.K2`, `BSDQFE4.Phi_sparse2`; cube `p ≡ 2 (9)`: `L(κ) = 3εpκ` (`cube_fe.py`) | §2.2 |
| Schwartz–Bruhat function `⊗φ_v` (as a ℤ-table) | `BSDSTable.TS`, `BSDSXTable.TG` (indicator form); `BSDCubeTable.TC = [r ≡ s (2)] Re λ(·)` (linear form) | only the *linear* form has a Fourier transform proportional to itself (§2.4) |
| adelic Poisson summation | `BSDQTheta1.PhiU_feq` (`u² + v²`), `BSDSTheta2.PhiS_feq` (`u² + 3v²`, `N = 8M`), both two-table and Gauss-sum-free | the 4, 8, 64 in `Uh_red4`, `PhiS_feq` and `spK 64` are lattice coordinates (`u = 2Re α`, `v = 2Im α/√3`), not conductor |
| infinite place (Mellin, Γ) | `BSDeMellin1.ScaleE`, `BSDeMellin3.ThetaFEPE`, `foldPE`, `LamPE`, `LamP_eqE` | treated as done |
| global FE | `BSDQFE4.thetaFE_self_D`, `LamD_feq`; `BSDCubeFE4.thetaFE_C`, `LamC_feq`; Audit `quartic_FE`, `cube_FE` | — |

## 2. The mathematics (*proved (paper)* unless tagged)

### 2.1 Local datum

At a rational prime `ℓ` take:
- `q_ℓ = ℓ^{n}`, the smallest rational power with `𝔣_ℓ ∣ q_ℓ`;
- `f_ℓ`, a generator of `𝔣_ℓ`, and `κ_ℓ = q_ℓ/f_ℓ ∈ O`;
- `λ_ℓ` on `O/q_ℓ`, a character of `(O/𝔣_ℓ)^×` extended by 0.

Then:

    L_ℓ(γ) := Σ_{x mod q_ℓ} λ_ℓ(x) e((xγ)₂/q_ℓ) = [κ_ℓ ∣ γ] · N(κ_ℓ) · conj λ_ℓ(γ/κ_ℓ) · τ_ℓ,
    τ_ℓ := Σ_{x mod f_ℓ} λ_ℓ(x) e(Tr(x/(δ f_ℓ))),     |τ_ℓ|² = N(f_ℓ).

Proof:
- Sum over `x ≡ x₀ (mod f_ℓ)`. That inner sum vanishes unless `γ ∈ q_ℓ f_ℓ⁻¹ O = κ_ℓO`.
- Then apply the primitive-character argument (`dftW_eq`) on `O/f_ℓ`.

With `κ_ℓ = 1` this is `dftW_eq` + `dftW_one`, or `locGauss`.

### 2.2 Where `κ_ℓ ≠ 1`

Only at the ramified prime, and only for an odd exponent of `ϖ` (`ϖ = √−3` or `1 + i`), because a box `ℓ^n O` is
an even power of `ϖ`. At unramified `ℓ` the conductor is conjugation-stable (`ψ̄ = ψ∘conj` for `E/ℚ`), so it is
`ℓ^a` and `κ_ℓ = 1`.

Observed (*numerical*):
- ℤ[ω] at 3: `a₃ ∈ {1, 2, 4}`, so `(q₃, κ₃) = (3, √−3), (3, 1), (9, 1)`;
- ℤ[i] at 2: `a₂ ∈ {3, 4, 6}`, so `(q₂, κ₂) = (4, 1+i), (4, 1), (8, unit)`.

`N(κ) ∈ {1, 3}` resp. `{1, 2}` is exactly the sparse dual (`Phi_sparse2`; `spK 3` for the cube `p ≡ 2` case).

### 2.3 Gluing: the CRT with cross terms

For coprime boxes, `e(x/Q) = ∏_ℓ e(a_ℓ x/q_ℓ)` with `a_ℓ ≡ (Q/q_ℓ)⁻¹ (mod q_ℓ)`. So `L_Q(∏λ_ℓ, γ) = ∏_ℓ L_ℓ(a_ℓγ)`
(`crt_dft`). Substituting §2.1 and using `conj λ_ℓ(a_ℓ) = λ_ℓ(Q/q_ℓ)` and
`conj λ_ℓ(γ/κ_ℓ) = conj λ_ℓ(γ/κ) · conj λ_ℓ(κ/κ_ℓ)` gives

    L_Q(λ, γ) = [κ ∣ γ] · N(κ) · conj λ(γ/κ) · W,      W = ∏_ℓ τ_ℓ · λ_ℓ(f/f_ℓ),      κ = ∏κ_ℓ, f = ∏ f_ℓ = Q/κ.

The cross term `λ_ℓ(f/f_ℓ)` is the place-ℓ character evaluated at the *other* places' conductor generators:
- at unramified `ℓ` it reduces to `λ_ℓ(ϖ)^{a₀}`, since `λ_ℓ` is trivial on `ℤ_ℓ^×` there. In the quartic chain
  this is `W₁ = Λ(1+i)` (`LD_W1`);
- at the ramified `ℓ₀` it is `χ_{K,ℓ₀}(f/f_{ℓ₀})`. In the quartic chain this is `sgn4 r`.

**Global theorem** (*numerical*: 346/346 curves, §6; *proved (paper)* in outline):
**`W = ε · f̄`** and `N_E = |d_K| · N(f)`. The outline: by Poisson summation (`PhiS_feq`), the dual theta series is
`W/(stuff)` times the primal one, and comparing with the FE `Λ(2 − s) = εΛ(s)` fixes the constant. The theorem
does not depend on the choice of generators. Replacing `f_ℓ` by `u f_ℓ` multiplies the product by
`∏_v λ_v(u) = ū`, and `f̄` by `ū` as well.

Consistency with the finished chains:
- cube `p ≡ 5 (9)`: `κ = 1`, `f = 3p`, `W = 3p`. This is `dftW_one`;
- cube `p ≡ 2 (9)`: `κ = √−3`, `f = 3p/κ`, so `L(κ) = N(κ)·W = 3εpκ`. This is `cube_fe.py`.

### 2.4 Which table

The indicator tables (`TS`, `TG`, used for the continuation) are not eigenfunctions of the box transform. The
*linear* table `TC = [r ≡ s (2)] Re λ((r + s)/2 + sω)` is, because `Re λ` contains only `λ` and `λ̄`. The FE needs
two further properties of `λ` beyond §2.3:
- unit equivariance `λ(uγ) = ūλ(γ)` (`lamC_uW`);
- `λ(γ̄) = conj λ(γ)` (`chiI_cj`; true for every `E/ℚ`).

With these, `BSDCubeFE1.DRe_eq` and `BSDCubeFE2.circ_avg` / `avg_zero` go through for any `λ`.

## 3. Proposed interface (Lean sketches, ℤ[ω] first)

Namespace `TDLean.Millennium.BSD.AD`. Everything is choice-free: finite sums, `decide +kernel` on residue tables,
and existing `Cx` lemmas. There are no Mathlib adeles, Haar measure or Poisson summation. An optional Audit
cross-check could restate `SelfDual ⇒ cube_FE`-style bridges through the existing `BridgeBSDeL.ContE` route. It
needs nothing new.

### 3.1 Local and global data

```lean
/-- Local datum at a rational prime `ℓ`: a character of `(O/𝔣_ℓ)ˣ` on the box `O/q`, `κ = q/f`. -/
structure LocD where
  ℓ : ℕ
  q : ℕ                      -- a power of ℓ
  κ : ZW                     -- κ * f = q, κ a product of primes over ℓ
  f : ZW
  lam : ZW → ZW
  τ : ZW                     -- the local Gauss sum; in O in every case met (§4)
  hκf : κ * f = (q : ZW)
  cong : ∀ z z', WDvd q (z - z') → lam z = lam z'           -- as LocW.cong
  mul : ∀ z w, lam (z * w) = lam z * lam w
  unit : ∀ z, lam z = 0 ∨ ∃ k, k < 6 ∧ lam z = uW k
  zero_iff : ∀ z, lam z = 0 ↔ (ℓ : ℤ) ∣ nW z
  feq_on : ∀ g, Eqv (dftW (q - 1) lam (κ * g)) (ofZ (nW κ) * ofW (cjW (lam g) * τ))
  feq_off : ∀ g, ¬ ZDvd κ g → Eqv (dftW (q - 1) lam g) 0

/-- Global data: local data at distinct primes. -/
structure GlobD where
  locs : List LocD
  nodup : (locs.map (·.ℓ)).Nodup
  prime : ∀ L ∈ locs, IsPrime L.ℓ

def GlobD.lam (G : GlobD) (z : ZW) : ZW := (G.locs.map (fun L => L.lam z)).prod
def GlobD.Q (G : GlobD) : ℕ := (G.locs.map (·.q)).prod
def GlobD.κ (G : GlobD) : ZW := (G.locs.map (·.κ)).prod
def GlobD.f (G : GlobD) : ZW := (G.locs.map (·.f)).prod
/-- `W = ∏ τ_ℓ λ_ℓ(f/f_ℓ)`; `f/f_ℓ` is the product of the other `f`'s. -/
def GlobD.W (G : GlobD) : ZW := …
```

### 3.2 The three generic theorems

```lean
/-- CRT for `dftW`, any coprime periods (from `crt_prodK`, `eQ_splitN`; the ZW analogue of `QG.crt_dft`). -/
theorem crt_dftW {q M : ℕ} (hcop : Nat.Coprime q M) {λ₁ λ₂ : ZW → ZW} (h1 : Per q λ₁) (h2 : Per M λ₂) :
    ∃ a b : ℕ, (q : ℤ) ∣ M * a - 1 ∧ (M : ℤ) ∣ q * b - 1 ∧ ∀ g,
      Eqv (dftW (q * M - 1) (fun z => λ₁ z * λ₂ z) g)
          (dftW (q - 1) λ₁ ((a : ZW) * g) * dftW (M - 1) λ₂ ((b : ZW) * g))

/-- **Glue**: the global box transform from the local identities (induction on `locs`). -/
theorem glue (G : GlobD) :
    (∀ g, Eqv (dftW (G.Q - 1) G.lam (G.κ * g)) (ofZ (nW G.κ) * ofW (cjW (G.lam g) * G.W))) ∧
    (∀ g, ¬ ZDvd G.κ g → Eqv (dftW (G.Q - 1) G.lam g) 0)

/-- The self-dual package consumed by the theta adapter. -/
structure SelfDual (Q : ℕ) (κ f : ZW) (ε : ℤ) (lam : ZW → ZW) : Prop where
  on  : ∀ g, Eqv (dftW (Q - 1) lam (κ * g)) (ofZ (nW κ) * ofW (cjW (lam g) * (ε : ZW) * cjW f))
  off : ∀ g, ¬ ZDvd κ g → Eqv (dftW (Q - 1) lam g) 0
  uEq : ∀ j z, j < 6 → lam (uW j * z) = cjW (uW j) * lam z          -- lamC_uW
  cEq : ∀ z, lam (cjW z) = cjW (lam z)                              -- chiI_cj
  κc  : κ = 1 ∨ κ = ⟨1, 2⟩                                          -- §2.2

theorem selfDual_of_glue (G : GlobD) {ε : ℤ} (hW : G.W = (ε : ZW) * cjW G.f)
    (huE : …) (hcE : …) (hκ : …) : SelfDual G.Q G.κ G.f ε G.lam

/-- **Adapter**: self-dual box identity ⇒ self-dual theta FE at the scale of `N = 3 N(f)`. -/
theorem thetaFE_of_selfDual {Q κ f ε lam} (h : SelfDual Q κ f ε lam) (hQ : …) :
    ThetaFEPE (scN (3 * nW f)) ε (thetaL lam) (thetaL_bd lam)
-- thetaL lam m = Σ_{α primary, Nα = m} Tr(lam(α)⁻¹-weighted α) (= thetaG χ when lam = lamC-form of χ)
```

### 3.3 Which existing lemmas build what

- `crt_dftW`: copy `QG.crt_dft` (60 lines) with `bsumW` in place of `bsum`. It uses `crt_prodK`, `eQ_splitN`,
  `bezK`. The multiplier facts `lam(a) = conj lam(Q/q)` come from `mul` and `cong`.
- `glue`: list induction. `GlobD.W` bookkeeping is pure ℤ[ω] algebra (`ring`, `cjW_mul`).
- `thetaFE_of_selfDual`: the λ-parametric version of the cube chain:
  - `Uh_red4` (already generic in the table), `Uh6_TC` (shear/parity; generic once `TC` is defined from `lam`),
    `DRe_eq` (uses only `on` with `κ = 1` plus `uEq`, `cEq`);
  - `cUK_TC` / `cUK_TC24` via `BSDSXTable.cUK_TG` (generic in a `ChiOK` χ);
  - `cUK_VC` via `circ`, `circ_mul`, `circ_avg`, `avg_zero` (generic once `lamC_uW` is a hypothesis);
  - `cUK_ind_lin`, `PhiS_feq`, `kap_sumC`/`constC` (the constant becomes `128 · N(κ)`-dependent), `PhiKC`;
  - `spK`/`sparse_q` (`Phi_sparse64`; for `κ = √−3` a further `spK 3`, guessed by analogy with `Phi_sparse2`), `thetaFE_C`'s shift, `ScaleE`,
    `ThetaFEPE`, `LamPE`.

  The `κ = √−3` branch is exactly what the running `p ≡ 2 (mod 9)` agent is writing. **Coordinate: ask for it with
  `lamC p` abstracted to a `SelfDual` hypothesis.**
- ε extraction: `G.W` is a concrete element of `O` (all `τ_ℓ ∈ O`, §4). `hW` is then an identity in ℤ[ω], proved
  by evaluating `τ_ℓ` (local lemma) and `λ_ℓ(f/f_ℓ)` (kernel at 2 and 3, Legendre-type at `p`). This replaces
  `epsD`-style casework (`BSDQEps`).

## 4. Local computations catalogue

### 4.1 Values

All values are *numerical* (`local_global.out`; each local identity is checked over all `γ` mod `q ≤ 27`, or 32
random `γ`). "Repo" says what is already proved, implicitly.

**ℤ[ω], ℓ = 2 (inert, wild).**
- Local class: `D ∈ ℚ₂^×/(ℚ₂^×)⁶`, i.e. `(v₂(D) mod 6, D/2^v mod 8)`, 24 classes (22 seen).
- `a₂ ∈ {0, 1, 2, 3}`, `N₂ = 4^{a₂} ∈ {1, 4, 16, 64}`, `q₂ = 2^{a₂}`, `κ₂ = 1`, `τ₂ = f̄₂ = 2^{a₂}`.
- `a₂ = 0` exactly for the class `(4, ±1 mod 8)`, i.e. `D ≡ 16 (mod 64)`, the `BSDSX` gap.
- `ε₂(E)`: `−1` for `a₂ ∈ {1, 2}`; for `a₂ = 3` it is `+1` iff unit `≡ 1 (mod 4)`; `+1` for `a₂ = 0`.
- Repo: nothing. `chiI 2` exists (`BSDSLocal`), but `e(k/8)` needs `ζ₈ ∉ ℤ[ω]`. Use the `X + ζ₈Y`, `Y = 0` kernel
  trick of `BSDQFE3.eQM_val` / `QY_zero`.

**ℤ[ω], ℓ = 3 (ramified, wild).**
- Local class: `(v₃(D) mod 6, D/3^v mod 9)`, 36 classes (26 seen).
- `a₃ ∈ {1, 2, 4}`, `N₃ = 3^{1+a₃} ∈ {9, 27, 243}`; `(q₃, κ₃) = (3, √−3), (3, 1), (9, 1)`;
  `τ₃/f̄₃ ∈ {−1}, {±1}, {±1}` respectively.
- `a₃ = 1` iff the class is `(0 or 3, ±1 mod 9)`. The cube sums `N ≡ ±2 (mod 9)` land there (`D = −432N²`).
- `ε₃(E)` (forced by `ε = −∏ε_ℓ`): the 26-row table in `local_global.out`. It is a function of the class (*exact*
  consistency: one value per class).
- Repo: the cube `p ≡ 5 (9)` 3-part `Σ_{β mod 3} η(β) e(2β₂/3) = 3` (`BSDCubeGauss3`, kernel) is one class with
  `q₃ = 3`. Classes with `q₃ = 9` need `ζ₉ ∉ ℤ[ω]` (same trick, 81 residues).

**ℤ[ω], `ℓ ≥ 5` inert (`ℓ ≡ 2 mod 3`).**
- `λ_ℓ = cubic^{v} × quadratic^{v}`, order dividing 6, trivial on `ℤ_ℓ^×`.
- `a_ℓ = [6 ∤ v_ℓ(D)]`, `N_ℓ = ℓ²`, `q_ℓ = ℓ`, `κ = 1`, and **`τ_ℓ = +ℓ = f̄_ℓ` in all cases met**.
- `ε_ℓ(E) = −λ_ℓ(√−3)`.
- Repo: `BSDCubeGauss3` p-part (`S_p = p`) covers the *cubic* character. Its argument needs `χ_p(ω) ≠ 1`, which
  **fails for `p ≡ 8 (mod 9)`** (`(p² − 1)/3 ≡ 0 mod 3`); there another witness is needed (any `γ` with
  `χ(γ) ≠ 1`, as `LocW.wit`). Characters of order 6 or 2 are not covered.

**ℤ[ω], `ℓ ≥ 5` split (`ℓ ≡ 1 mod 3`).**
- `λ_ℓ = (λ_π, λ_π̄)` on `O/ℓ ≅ 𝔽_ℓ²`, with conductor exponents `a = b = [6 ∤ v]`.
- `q = ℓ`, `κ = 1`, `τ_ℓ = +ℓ`, and `ε_ℓ(E) = +λ_ℓ(√−3)`.
- Repo: nothing for ℤ[ω]. The ℤ[i] analogue `chiL1` is covered by `locGauss`, which is generic in `ℓ` for any
  `LocChar` λ trivial on ℤ. Port it.

**ℤ[i], ℓ = 2 (ramified, wild).**
- Local class: `(v₂(D) mod 4, D/2^v mod 16)`, 32 classes (all 32 seen).
- `a₂ ∈ {3, 4, 6}`, `N₂ ∈ {32, 64, 256}`; `(q₂, κ₂) = (4, 1+i), (4, 1), (8, i)`.
- Agrees with `BSDQEps.a2D` (5 / 6 / 8, with `K2 ⟺ a₂ = 3`).
- `ε₂(E)` (forced): the 32-row table in `local_global.out`.
- Repo: **fully done**, as `P2`, `QXz`, `orbK1`, `orbK2` (kernel, `BSDQFE1`).

**ℤ[i], odd ℓ.**
- `a_ℓ = [4 ∤ v_ℓ(D)]`, `q = ℓ`, `κ = 1`, `τ_ℓ = +ℓ`.
- `ε_ℓ(E) = χ₋₄(ℓ) λ_ℓ(2i)`. Agrees with Rohrlich (`(−2/ℓ)` for `v` odd, `(−1/ℓ)` for `v ≡ 2`).
- Repo: **done** (`lamO_gauss`, both `ℓ ≡ 1, 3 mod 4`, orders 2 and 4 via `v ≤ 3`).

### 4.2 Summary of what exists

| place | ℤ[i] (quartic) | ℤ[ω] (sextic / cubic) |
|---|---|---|
| tame `ℓ ≥ 5` | done, all orders (`lamO_gauss`) | cubic, inert, `p ≢ 8 (9)` only (`dftW_one` p-part); split, order 6 and order 2 missing |
| ramified | done, all 32 classes (kernel) | one class (`q₃ = 3`, cube `p ≡ 5`); `κ = √−3` class in progress (`p ≡ 2` agent); the rest missing |
| 2 (ℤ[ω] only) | — | missing (24 classes; trivial for `D ≡ 16 mod 64`) |
| glue | `gaussInd` (odd places, specialised) | none: `dftW_one` glues 3 · p by hand |

## 5. Coverage: what the generic theorem delivers

| family | delivered by layer + catalogue | still needed |
|---|---|---|
| every sextic twist `y² = x³ + D`, `D` sixth-power-free, both 2-classes | FE with `N = 3N(f)`, ε | regrouping lemma `chiD = ∏ λ_v` (§3.2: move `χ₄`-factors of `qD` to place 2, `chi3S`/`kP` to place 3). The `D ≡ 16 (64)` class uses `chiX` (place 2 trivial). Audit bridge = `BridgeBSDCubeFE` pattern on `WS_minimal` / `WX` |
| cube sums `x³ + y³ = N`, every `N ≠ 0` (composite, `3 ∣ N`, all classes) | specialisation `D = −432N²` reduced mod sixth powers | conductor rule: `N_3 = 9` iff `N ≡ ±2 (9)`, `243` iff `3 ∣ N` non-cube, else `27`. ε is **not** a function of `N mod 9` for composite `N` (`N = 20 ≡ 2`: ε = −1; `N = 50 ≡ 5`: ε = −1). Bridges for `bsdRank_Ecs_iff` exist only for prime `p` (`BridgeBSDCubeRank`); rank-0 BSD instances still need per-curve `Λ(1)` certificates (`BSDCube5Cert` style) and descent |
| cube `p ≡ 2 (9)`, `p ≡ 4, 7, 8 (9)` (ε = −1: `Λ(1) = 0` for free, as `LamP_one_zero_odd`) | yes | — |
| quartic twists as an instance | only with a ℤ[i] copy of the layer | not recommended (done; `BSDQ*` is the template) |
| other CM fields `d = −7, −8, −11, −19, −43, −67, −163` | the layer is field-generic on paper (`O` self-dual for `Tr(xy/δ)`); needs a typeclass or a copy per field and the theta side for that norm form | `a_p = Tr ψ(𝔭)` (elementary for `−7, −8` at high risk; Deuring for the rest: `docs/cm_continuation_scoping.md` §2.4) |

## 6. Numerics

Script: `local_global.py`, which runs `hecke.py` and `cmring.py`. Run with `python3 -I local_global.py`
(51 s on one core), or `local_global.py quick` (15 s).

### 6.1 Method and independence

- `λ(β) = ψ((β))/β` is computed by **factoring β in O**. `ψ` at split primes comes from the classical formulas:
  - sextic: `ψ(P) = −conj((4D/P)₆)·P`, `P ≡ 2 (mod 3)`;
  - quartic: `ψ(P) = conj((D/P)₄)·P`, `P ≡ 1 (mod 2+2i)`.

  These are *cited* (Ireland–Rosen 18.3/18.5) and *checked*: `a_p` against exact point counts, 15 036 checks. At
  inert `p`, `ψ((p)) = −p`.
- Local components come from CRT on generous boxes (`O/16`, `O/27`, `O/p`). Conductor exponents are *found*, not
  assumed.
- No local formula from the repo is used.
- The FE test is `ec.fe_check`: `Φ(−u) = εe^{2u}Φ(u)` at `u = 0.05, 0.13, 0.31`, with `aₙ` from `ψ`.

### 6.2 Families

- **sextic:** 132 curves, all sixth-power-free `|D| ≤ 60` plus `D = 16E`, `E ≡ 1 (4)`, `|E| ≤ 27` (14 curves in
  the `D ≡ 16 mod 64` class);
- **cube sums:** 64 curves, `D = −432N²` for `N = 1…60, 65, 70, 77, 91` (composite, `3 ∣ N`, all residues
  mod 9);
- **quartic:** 150 curves, all fourth-power-free `|D| ≤ 80`.

### 6.3 Check counts (all passed)

| check | count | tag |
|---|---|---|
| `a_p` (character) = point count, good `p ≤ 200` | 15 036 | exact |
| local identity `L_ℓ(γ) = [κ_ℓ∣γ] N(κ_ℓ) conj λ_ℓ(γ/κ_ℓ) τ_ℓ` | 47 631 | numerical, 1e-6 relative |
| `λ(β) = ∏_ℓ λ_ℓ(β)` (random β) | 6 355 | exact |
| global box identity, `λ` by factoring every `β mod Q` (`Q ≤ 150`) | 2 270 | numerical, 1e-6 |
| FE holds at `N = |d_K| N(f)` (defect < 1e-8) | 346 / 346 curves | numerical |
| FE fails at `N·ℓ₀`, `N/ℓ₀` (defect > 1e-4) | 692 | numerical |
| **`W = ∏ τ_ℓ λ_ℓ(f/f_ℓ) = ε_FE · f̄`** | 346 / 346 | numerical, 1e-6 |
| `ε_ℓ(E) = χ_K(ℓ)^{a_ℓ} λ_ℓ(δ) τ_ℓ/f̄_ℓ` vs Rohrlich (cited), `ℓ ≥ 5` | 288 / 288 | numerical vs cited |
| locality: forced `ε_{ℓ₀}` and formula `ε₂` constant on local classes | 80 classes (26 + 22 + 32), 0 non-local | exact on the computed values |

Known values reproduced:
- quartic `ND`, `epsD` for `D = 1, −1, 4, ±2` (`BSDQEps` kernel values);
- sextic `D = 1` (36a), `D = 16` and `−432` (27a), `D = 2` (1728, ε = −1);
- the cube-sum rule `N = 9p²` (`p ≡ 2, 7 mod 9`) / `27p²` and `ε_p` of `cube_fe.py`;
- `x³ + y³ = 6, 7, 9, 13, 20, 22` with ε = −1 (known rank 1); `19` with ε = +1 (rank 2, cubesum §3).

## 7. Surprises and points needing care

1. **Cross terms.** The per-table Gauss sums `τ_ℓ` are *not* the local root numbers. The global constant needs the
   CRT cross terms `λ_ℓ(f/f_ℓ)`. Classical `ε_ℓ(E)` needs `λ_ℓ(δ)` and `χ_K(ℓ)^{a_ℓ}`: the value of the local
   character at a uniformiser, which the unit tables cannot see. The Lean layer should never state "ε = ∏ε_v" for
   table data. It should state `W = ∏ τ_ℓ λ_ℓ(f/f_ℓ)` and then `W = ε f̄`.
2. **Tame `τ_ℓ` is always `+f̄_ℓ`** (`ℓ ≥ 5`, both fields, 288+ cases), and so is `τ₂` for ℤ[ω] even though 2 is
   wild. All the sign information at tame places sits in the cross terms. This makes the tame local lemma cheap:
   `τ = ℓ` by row sums, as in `tau_alg`.
3. **κ = √−3 and quartic K = 2 are the same thing** (odd ramified exponent). Treat it once in the adapter, with
   `N(κ) ∈ {1, 3}`.
4. **`p ≡ 8 (mod 9)`.** The existing p-part proof uses `χ_p(ω) ≠ 1`, which is false there.
5. **Roots of unity outside O.** The place-2 box `O/8` and the place-3 box `O/9` need `e(1/8)` and `e(1/9)`, which
   are not in ℤ[ω]. Use the `X + ζY` decomposition with a kernel check that the `ζ` part vanishes
   (`BSDQFE3.eQM_val`, `BSDQFE1.QY_zero`). This is the main kernel-cost risk.
6. **Generic box size.** For local tables obtained by CRT from a global λ, `|β| ~ Q`. Composite `D` gives norms of
   about `10¹⁰` (the script needed primes to 1.2·10⁵). In Lean the local λ_ℓ are *defined* locally, so there is no
   such cost there.
7. **Not checked:** `c₃`/`c₂` Tamagawa data; the classes `(4, ±1 mod 8)` at 2 and the 10 unseen classes at 3 (no
   `D` in range); ℤ[i] or ℤ[ω] with `|D| > 80` / `60`.

## 8. Cost estimates and plan

Extrapolated from:
- the cube `p ≡ 5` chain: `BSDCubeChar/Table/Gauss1–3/FE1–4`, 3.2 kloc;
- the quartic FE chain: `BSDQGauss1–4/Eps/FE1–4`, 3.7 kloc;
- the bridges: 165–212 lines each.

| item | content | kloc | risk |
|---|---|---|---|
| G1 | `crt_dftW`, `LocD`, `GlobD`, `glue`, W bookkeeping | 0.4–0.7 | L |
| G2 | adapter `thetaFE_of_selfDual` (λ-parametric `BSDCubeFE1–4`, both `κ`), `LamS_feq` from `LamPE` | 1.4–2.0 | M (coordinate with the `p ≡ 2` agent) |
| G3 | acceptance test: re-derive `thetaFE_C` from G1 + G2 + the two existing local parts | 0.1–0.2 | L |
| P1 | ℤ[ω] tame places, inert and split, orders 2, 3, 6 (port `locGauss`/`LocChar`; `τ = ℓ` by `tau_alg`) | 0.4–0.6 | L–M |
| P2 | ℤ[ω] place 3: 36 classes on `O/9` (and `O/3`), `ζ₉` decomposition, kernel | 0.4–0.7 | M |
| P3 | ℤ[ω] place 2: 24 classes on `O/8`, `ζ₈` decomposition, kernel | 0.3–0.6 | M |
| F1 | regrouping `chiD = ∏_v λ_v` (and `chiX`), `uEq`, `cEq` for `λ_D`; `W = ε f̄` per class | 0.4–0.7 | M |
| F2 | **every sextic twist**: `sextic_FE` (choice-free) + Audit bridge (as `cube_FE`) | 0.3–0.5 | L |
| F3 | **every cube sum `x³ + y³ = N`**: corollary of F2, conductor/ε formula, bridge | 0.2–0.4 | L |
| — | refactor quartic onto the layer (needs a ℤ[i] copy of G1–G2) | 2–3 | M; **not recommended** |
| — | refactor cube `p ≡ 5` onto the layer | 0 (G3 is the test) | — |
| total (G + P + F) | | **4.5–7** | M |

Without the layer (*estimate*), each further residue-class family costs about 2–3 kloc. Examples: the cube
`p ≡ 2 (9)` now; `p ≡ 4, 7, 8`; `N = 2p`, `N = pq`, `3 ∣ N`; the sextic classes by `D mod 64` and `D mod 9`. The
layer pays for itself after about two families. It is the only realistic route to "every `D`" and "every `N`".

**Plan, in order.**
1. G1, then G3 against the existing `dftW_one` parts. This de-risks the glue.
2. G2. Coordinate with the `p ≡ 2 (mod 9)` agent so that its `κ = √−3` work is written against `SelfDual`.
3. P1, then P2 and P3. Do these as kernel tables generated by a script; read footprints from a build (finding
   M23).
4. F1, then F2. This gives `ContinuationHyp` *with FE* for every sextic twist.
5. F3, plus BSD instances for small composite or `p ≡ 2` cube sums via `BSDCube5Cert`-style certificates.
6. Only then consider ℤ[i] unification or other CM fields. The latter need Deuring for `a_p = Tr ψ(𝔭)` in most
   cases.
