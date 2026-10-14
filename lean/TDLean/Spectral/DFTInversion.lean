/-
  TDLean.Spectral.DFTInversion

  ORACLE: spectral-theory/DFTInversion.v

  WHAT IS PROVED. All thirty Rocq results and the seven definitions: discrete Fourier
  inversion, twice.
  * Over `ℂ`, with `w N = e^{2πi/N}` and `wc N = conj (w N)`:
    `DFT N f m = Σ_{k<N} f k · wc^{mk}`, `IDFT N g k = N⁻¹ Σ_{m<N} g m · w^{mk}`, and
    `IDFT N (DFT N f) k = f k` for `k < N` (`dft_inversion`). Route (as in Rocq): the two-index
    orthogonality `Σ_{m<N} wc^{ml} w^{mk} = N·[k = l]` (`orthogonality_2`), which for `k ≠ l`
    uses the injectivity of `j ↦ w^j` on `{0, …, N−1}` (`w_pow_neq_of_lt`, `w_pow_inj`, from
    wave 3's `RootsOfUnity.w_primitive`), then finite Fubini and a delta extraction. The toolkit:
    `Cpow_Cmul`, `Cconj_C1`, `Cconj_pow`, `Cnorm2_w`, `wc_w_1`, `wc_pow_N`, `Csum_zero`,
    `Csum_add`, `Csum_scale_l`, `Csum_scale_r`, `Csum_ext_bounded`, `Csum_swap`, `Csum_delta`.
  * Over the cyclotomic quotient `ℚ[x]/(Φ_N)` (setoid `req N`, wave 13 `QPolyQuot`) with the
    algebraic root `ζ` and inverse root `wcz = ζ^{N−1}`: `dft_inversion_R`, via the
    `rsum` toolkit (`rsum_zero`, `rsum_add`, `rsum_scale_l`, `rsum_scale_r`, `rsum_ext_bounded`,
    `rsum_swap`, `rsum_delta`), periodicity `ζ^{a+Nt} ≡ ζ^a` (`zeta_pow_periodic`), the
    geometric sum `Σ_{m<N} ζ^{mE} ≡ N·[N ∣ E]` (`zeta_geom_sum`, from wave 13's
    `CycloOrthogonality.r_orthogonality`), `E_mod_iff`, `orthogonality_2_R`, `invN_spec`.

  MATHLIB IDENTIFICATIONS. `Cpow`, `Csum`, `Cconj`, `Cnorm2`, `RtoC (INR N)`, `Cinv` are `^`,
  `∑ k ∈ range N`, `starRingEnd ℂ`, `Complex.normSq`, `(N : ℂ)`, `⁻¹`; `w N = exp (2πi/N)`
  (`RootsOfUnity.w_eq_exp`) and `wc N = exp (−2πi/N)` (`wc_eq_exp`).
  * `DFT_eq_dft`, `IDFT_eq_invDFT`: for `N ≠ 0` the Rocq transforms are mathlib's
    `ZMod.dft` (`𝓕`) and its inverse `ZMod.dft.symm` (`𝓕⁻`) on `ZMod N → ℂ`, reading
    `f : ℕ → ℂ` through `ZMod.val` (same sign convention: `𝓕 Φ k = Σ_j e^{−2πijk/N} Φ j`).
    So `dft_inversion` is mathlib's `LinearEquiv.symm_apply_apply` for `ZMod.dft`
    (`dft_inversion_mathlib`, a second proof).
  * The setoid `req N` is equality in `AdjoinRoot (cyclotomic N ℚ)` (`QPolyQuot.req_iff_mk_eq`);
    `dft_inversion_adjoinRoot` is `dft_inversion_R` there:
    `N⁻¹ Σ_{m<N} (Σ_{l<N} f l · ζ^{(N−1)ml}) ζ^{mk} = f k` for `f : ℕ → ℚ[x]/(Φ_N)`.
  * Both inversions are instances of one ring lemma (`inversion_of_orth`): in a commutative
    ring, two-index orthogonality and `c · N = 1` give inversion.

  FINDINGS. All true as stated, none vacuous. `E_mod_iff` is a Boolean equation in Rocq
  (`=?`), stated here as the equivalent `↔`; Rocq's `Nat.eqb k l` tests in `Csum_delta`,
  `orthogonality_2`, `rsum_delta` are `k = l` here. The section hypothesis `1 ≤ Nn` is needed
  only by `zeta_pow_periodic`, `zeta_geom_sum`, `orthogonality_2_R`, `invN_spec`,
  `dft_inversion_R` (the `rsum` toolkit and `E_mod_iff` hold for every `Nn`). Rocq's claim that
  `dft_inversion_R` is "closed under the global context" has no Lean counterpart (the standard
  three axioms, LEDGER §2). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CycloOrthogonality
import TDLean.Spectral.RootsOfUnity
import Mathlib.Analysis.Fourier.ZMod

namespace TDLean.Spectral.DFTInversion

open Complex Finset Polynomial
open TDLean.Spectral.RootsOfUnity (w w_eq_exp w_pow_N w_primitive sum_pow_eq_1 sum_pow_eq_0)

/-! ## The common ring lemma -/

/-- In a commutative ring, two-index orthogonality `Σ_{m<N} ζ'^{ml} ζ^{mk} = N·[k = l]` and
`c · N = 1` give `c Σ_{m<N} (Σ_{l<N} f l ζ'^{ml}) ζ^{mk} = f k` for `k < N`. -/
theorem inversion_of_orth {K : Type*} [CommRing K] (N : ℕ) (ζ ζ' c : K) (hc : c * N = 1)
    (horth : ∀ k l, k < N → l < N →
      ∑ m ∈ range N, ζ' ^ (m * l) * ζ ^ (m * k) = if k = l then (N : K) else 0)
    (f : ℕ → K) (k : ℕ) (hk : k < N) :
    c * ∑ m ∈ range N, (∑ l ∈ range N, f l * ζ' ^ (m * l)) * ζ ^ (m * k) = f k := by
  simp_rw [sum_mul]
  rw [sum_comm]
  have h : ∀ l ∈ range N, ∑ m ∈ range N, f l * ζ' ^ (m * l) * ζ ^ (m * k)
      = if k = l then f l * N else 0 := by
    intro l hl
    simp_rw [mul_assoc]
    rw [← mul_sum, horth k l hk (mem_range.1 hl)]
    split_ifs <;> simp
  rw [sum_congr rfl h, sum_ite_eq, if_pos (mem_range.2 hk), mul_left_comm, hc, mul_one]

/-! ## Ring lemmas for `Cpow` / `Cconj` -/

/-- ORACLE: spectral-theory/DFTInversion.v : Cpow_Cmul. -/
theorem Cpow_Cmul (x y : ℂ) (n : ℕ) : (x * y) ^ n = x ^ n * y ^ n := mul_pow x y n

/-- ORACLE: spectral-theory/DFTInversion.v : Cconj_C1. -/
theorem Cconj_C1 : (starRingEnd ℂ) 1 = 1 := map_one _

/-- ORACLE: spectral-theory/DFTInversion.v : Cconj_pow. -/
theorem Cconj_pow (a : ℂ) (n : ℕ) : (starRingEnd ℂ a) ^ n = starRingEnd ℂ (a ^ n) :=
  (map_pow _ a n).symm

/-! ## The conjugate root -/

/-- ORACLE: spectral-theory/DFTInversion.v : wc. The conjugate (= inverse) root. -/
noncomputable def wc (N : ℕ) : ℂ := starRingEnd ℂ (w N)

/-- ORACLE: spectral-theory/DFTInversion.v : Cnorm2_w. -/
theorem Cnorm2_w (N : ℕ) : normSq (w N) = 1 := by
  rw [w, normSq_mk]; nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi / N)]

/-- ORACLE: spectral-theory/DFTInversion.v : wc_w_1. -/
theorem wc_w_1 (N : ℕ) : wc N * w N = 1 := by
  rw [wc, ← normSq_eq_conj_mul_self, Cnorm2_w, ofReal_one]

/-- ORACLE: spectral-theory/DFTInversion.v : wc_pow_N. -/
theorem wc_pow_N (N : ℕ) (hN : 0 < N) : wc N ^ N = 1 := by
  rw [wc, Cconj_pow, w_pow_N N hN, map_one]

/-- `wc N = exp (−2πi/N)`. -/
theorem wc_eq_exp (N : ℕ) : wc N = exp (-(2 * Real.pi * I / N)) := by
  rw [wc, w_eq_exp, ← exp_conj]
  congr 1
  simp only [map_div₀, map_mul, conj_ofReal, conj_I, map_natCast, map_ofNat]
  ring

/-! ## Injectivity of `j ↦ w^j` on `{0, …, N−1}` -/

/-- ORACLE: spectral-theory/DFTInversion.v : w_pow_neq_of_lt. -/
theorem w_pow_neq_of_lt (N a b : ℕ) (hab : a < b) (hb : b < N) : w N ^ b ≠ w N ^ a := by
  intro h
  apply w_primitive N (b - a) ⟨by omega, by omega⟩
  have hw : w N ≠ 0 := fun h0 => by simpa [h0] using wc_w_1 N
  have e : w N ^ b = w N ^ a * w N ^ (b - a) := by rw [← pow_add]; congr 1; omega
  rw [e] at h
  exact mul_left_cancel₀ (pow_ne_zero a hw) (h.trans (mul_one _).symm)

/-- ORACLE: spectral-theory/DFTInversion.v : w_pow_inj. -/
theorem w_pow_inj (N k l : ℕ) (hk : k < N) (hl : l < N) (h : w N ^ k = w N ^ l) : k = l := by
  rcases lt_trichotomy k l with hkl | hkl | hkl
  · exact absurd h.symm (w_pow_neq_of_lt N k l hkl hl)
  · exact hkl
  · exact absurd h (w_pow_neq_of_lt N l k hkl hk)

/-! ## Finite-sum plumbing (`Csum f N = ∑ k ∈ range N, f k`) -/

/-- ORACLE: spectral-theory/DFTInversion.v : Csum_zero. -/
theorem Csum_zero (N : ℕ) : ∑ _i ∈ range N, (0 : ℂ) = 0 := sum_const_zero

/-- ORACLE: spectral-theory/DFTInversion.v : Csum_add. -/
theorem Csum_add (g h : ℕ → ℂ) (N : ℕ) :
    ∑ i ∈ range N, (g i + h i) = ∑ i ∈ range N, g i + ∑ i ∈ range N, h i := sum_add_distrib

/-- ORACLE: spectral-theory/DFTInversion.v : Csum_scale_l. -/
theorem Csum_scale_l (c : ℂ) (f : ℕ → ℂ) (N : ℕ) :
    c * ∑ i ∈ range N, f i = ∑ i ∈ range N, c * f i := mul_sum _ _ _

/-- ORACLE: spectral-theory/DFTInversion.v : Csum_scale_r. -/
theorem Csum_scale_r (c : ℂ) (f : ℕ → ℂ) (N : ℕ) :
    (∑ i ∈ range N, f i) * c = ∑ i ∈ range N, f i * c := sum_mul _ _ _

/-- ORACLE: spectral-theory/DFTInversion.v : Csum_ext_bounded. -/
theorem Csum_ext_bounded (f g : ℕ → ℂ) (N : ℕ) (h : ∀ i, i < N → f i = g i) :
    ∑ i ∈ range N, f i = ∑ i ∈ range N, g i :=
  sum_congr rfl fun i hi => h i (mem_range.1 hi)

/-- ORACLE: spectral-theory/DFTInversion.v : Csum_swap. Finite Fubini. -/
theorem Csum_swap (F : ℕ → ℕ → ℂ) (N M : ℕ) :
    ∑ m ∈ range N, ∑ l ∈ range M, F m l = ∑ l ∈ range M, ∑ m ∈ range N, F m l := sum_comm

/-- ORACLE: spectral-theory/DFTInversion.v : Csum_delta. -/
theorem Csum_delta (v : ℕ → ℂ) (N k : ℕ) :
    ∑ l ∈ range N, (if k = l then v l else 0) = if k < N then v k else 0 := by
  rw [sum_ite_eq]; simp only [mem_range]

/-! ## Two-index orthogonality -/

/-- ORACLE: spectral-theory/DFTInversion.v : orthogonality_2.
`Σ_{m<N} wc^{ml} w^{mk} = N` if `k = l`, else `0` (for `k, l < N`). -/
theorem orthogonality_2 (N k l : ℕ) (hk : k < N) (hl : l < N) :
    ∑ m ∈ range N, wc N ^ (m * l) * w N ^ (m * k) = if k = l then (N : ℂ) else 0 := by
  have hN : 0 < N := by omega
  have e : ∀ m, wc N ^ (m * l) * w N ^ (m * k) = (wc N ^ l * w N ^ k) ^ m := fun m => by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm l m, mul_comm k m]
  simp_rw [e]
  have hwcw : wc N ^ l * w N ^ l = 1 := by rw [← mul_pow, wc_w_1, one_pow]
  split_ifs with hkl
  · subst hkl; exact sum_pow_eq_1 _ N hwcw
  · refine sum_pow_eq_0 _ N (fun ha => hkl (w_pow_inj N k l hk hl ?_)) ?_
    · calc w N ^ k = (wc N ^ l * w N ^ k) * w N ^ l := by
            rw [mul_comm (wc N ^ l), mul_assoc, hwcw, mul_one]
        _ = w N ^ l := by rw [ha, one_mul]
    · rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm l N, mul_comm k N, pow_mul, pow_mul,
        wc_pow_N N hN, w_pow_N N hN, one_pow, one_pow, one_mul]

/-! ## The DFT, its inverse, and the inversion theorem -/

/-- ORACLE: spectral-theory/DFTInversion.v : DFT. `DFT N f m = Σ_{k<N} f k · wc^{mk}`. -/
noncomputable def DFT (N : ℕ) (f : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ k ∈ range N, f k * wc N ^ (m * k)

/-- ORACLE: spectral-theory/DFTInversion.v : IDFT. `IDFT N g k = N⁻¹ Σ_{m<N} g m · w^{mk}`. -/
noncomputable def IDFT (N : ℕ) (g : ℕ → ℂ) (k : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ m ∈ range N, g m * w N ^ (m * k)

/-- ORACLE: spectral-theory/DFTInversion.v : dft_inversion.
`IDFT N (DFT N f) k = f k` for `0 < N`, `k < N`. -/
theorem dft_inversion (N : ℕ) (f : ℕ → ℂ) (k : ℕ) (hN : 0 < N) (hk : k < N) :
    IDFT N (DFT N f) k = f k :=
  inversion_of_orth N (w N) (wc N) _ (inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN.ne'))
    (fun k l hk hl => orthogonality_2 N k l hk hl) f k hk

/-! ## The algebraic DFT over `ℚ[x]/(Φ_N)` -/

section RDFT

open TDLean.Spectral.QPoly (qpoly qadd qmul qconst toPoly toPoly_qadd toPoly_qmul)
open TDLean.Spectral.QPolyQuot (req zeta rpow req_iff_mk_eq mk_rpow_zeta toPoly_rpow
  isPrimitiveRoot_root)
open TDLean.Spectral.CycloOrthogonality (rsum ofnatR mk_rsum mk_ofnatR r_orthogonality_adjoinRoot)
open TDLean.Spectral.QPolyCoeffPIT (qnat)

variable (Nn : ℕ)

local notation "K" => AdjoinRoot (cyclotomic Nn ℚ)
local notation "μ" => AdjoinRoot.mk (cyclotomic Nn ℚ)

theorem mk_qadd (a b : qpoly) : μ (toPoly (qadd a b)) = μ (toPoly a) + μ (toPoly b) := by
  rw [toPoly_qadd, map_add]

theorem mk_qmul (a b : qpoly) : μ (toPoly (qmul a b)) = μ (toPoly a) * μ (toPoly b) := by
  rw [toPoly_qmul, map_mul]

theorem mk_zeta : μ (toPoly zeta) = AdjoinRoot.root (cyclotomic Nn ℚ) := by
  rw [QPolyQuot.toPoly_zeta, AdjoinRoot.mk_X]

theorem mk_nil : μ (toPoly ([] : qpoly)) = 0 := by simp [toPoly]

theorem mk_rpow (a : qpoly) (k : ℕ) : μ (toPoly (rpow a k)) = μ (toPoly a) ^ k := by
  rw [toPoly_rpow, map_pow]

theorem mk_qconst (c : ℚ) : μ (toPoly (qconst c)) = algebraMap ℚ K c := by
  simp [qconst, toPoly, AdjoinRoot.algebraMap_eq]

theorem mk_ite (p : Prop) [Decidable p] (a b : qpoly) :
    μ (toPoly (if p then a else b)) = if p then μ (toPoly a) else μ (toPoly b) := by
  split_ifs <;> rfl

/-- ORACLE: spectral-theory/DFTInversion.v : rsum_zero. -/
theorem rsum_zero (n : ℕ) : req Nn (rsum (fun _ => []) n) [] := by
  rw [req_iff_mk_eq, mk_rsum]; simp [mk_nil]

/-- ORACLE: spectral-theory/DFTInversion.v : rsum_add. -/
theorem rsum_add (g h : ℕ → qpoly) (n : ℕ) :
    req Nn (rsum (fun i => qadd (g i) (h i)) n) (qadd (rsum g n) (rsum h n)) := by
  rw [req_iff_mk_eq, mk_qadd, mk_rsum, mk_rsum, mk_rsum]
  simp only [mk_qadd, sum_add_distrib]

/-- ORACLE: spectral-theory/DFTInversion.v : rsum_scale_l. -/
theorem rsum_scale_l (c : qpoly) (f : ℕ → qpoly) (n : ℕ) :
    req Nn (qmul c (rsum f n)) (rsum (fun i => qmul c (f i)) n) := by
  rw [req_iff_mk_eq, mk_qmul, mk_rsum, mk_rsum]
  simp only [mk_qmul, mul_sum]

/-- ORACLE: spectral-theory/DFTInversion.v : rsum_scale_r. -/
theorem rsum_scale_r (c : qpoly) (f : ℕ → qpoly) (n : ℕ) :
    req Nn (qmul (rsum f n) c) (rsum (fun i => qmul (f i) c) n) := by
  rw [req_iff_mk_eq, mk_qmul, mk_rsum, mk_rsum]
  simp only [mk_qmul, sum_mul]

/-- ORACLE: spectral-theory/DFTInversion.v : rsum_ext_bounded. -/
theorem rsum_ext_bounded (f g : ℕ → qpoly) (n : ℕ) (H : ∀ i, i < n → req Nn (f i) (g i)) :
    req Nn (rsum f n) (rsum g n) := by
  rw [req_iff_mk_eq, mk_rsum, mk_rsum]
  exact sum_congr rfl fun i hi => (req_iff_mk_eq _ _ _).1 (H i (mem_range.1 hi))

/-- ORACLE: spectral-theory/DFTInversion.v : rsum_swap. -/
theorem rsum_swap (F : ℕ → ℕ → qpoly) (n M : ℕ) :
    req Nn (rsum (fun m => rsum (fun l => F m l) M) n)
      (rsum (fun l => rsum (fun m => F m l) n) M) := by
  rw [req_iff_mk_eq, mk_rsum, mk_rsum]
  simp only [mk_rsum]
  exact sum_comm

/-- ORACLE: spectral-theory/DFTInversion.v : rsum_delta. -/
theorem rsum_delta (v : ℕ → qpoly) (n k : ℕ) :
    req Nn (rsum (fun l => if k = l then v l else []) n) (if k < n then v k else []) := by
  rw [req_iff_mk_eq, mk_rsum, mk_ite]
  simp only [mk_ite, mk_nil]
  rw [sum_ite_eq]; simp only [mem_range]

variable {Nn}

/-- ORACLE: spectral-theory/DFTInversion.v : zeta_pow_periodic. `ζ^{a+Nt} ≡ ζ^a`. -/
theorem zeta_pow_periodic (HN : 1 ≤ Nn) (a t : ℕ) :
    req Nn (rpow zeta (a + Nn * t)) (rpow zeta a) := by
  rw [req_iff_mk_eq, mk_rpow_zeta, mk_rpow_zeta, pow_add, pow_mul,
    (isPrimitiveRoot_root Nn HN).pow_eq_one, one_pow, mul_one]

/-- ORACLE: spectral-theory/DFTInversion.v : zeta_geom_sum.
`Σ_{m<N} ζ^{mE} ≡ N` if `N ∣ E`, else `0`. -/
theorem zeta_geom_sum (HN : 1 ≤ Nn) (E : ℕ) :
    req Nn (rsum (fun m => rpow zeta (m * E)) Nn)
      (if E % Nn = 0 then ofnatR Nn else []) := by
  rw [req_iff_mk_eq, mk_rsum, mk_ite, mk_ofnatR, mk_nil]
  have hp : ∀ m, μ (toPoly (rpow zeta (m * E))) = AdjoinRoot.root (cyclotomic Nn ℚ)
      ^ (m * (E % Nn)) := by
    intro m
    rw [← mk_rpow_zeta, ← req_iff_mk_eq]
    have e : m * E = m * (E % Nn) + Nn * (m * (E / Nn)) := by
      have := Nat.div_add_mod E Nn
      calc m * E = m * (Nn * (E / Nn) + E % Nn) := by rw [this]
        _ = _ := by ring
    rw [e]; exact zeta_pow_periodic HN _ _
  simp only [hp]
  exact r_orthogonality_adjoinRoot HN _ (Nat.mod_lt _ (by omega))

/-- ORACLE: spectral-theory/DFTInversion.v : E_mod_iff.
For `k, l < N`: `N ∣ (N−1)l + k ↔ k = l` (Rocq: the Boolean form). -/
theorem E_mod_iff (k l : ℕ) (hk : k < Nn) (hl : l < Nn) :
    ((Nn - 1) * l + k) % Nn = 0 ↔ k = l := by
  have HE : (Nn - 1) * l + k + l = k + Nn * l := by
    cases Nn with
    | zero => omega
    | succ n => simp only [Nat.add_sub_cancel]; ring
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h
    rw [hc] at HE
    have h1 : (Nn * c + l) % Nn = l := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
    have h2 : (k + Nn * l) % Nn = k := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
    rw [HE, h2] at h1
    exact h1
  · rintro rfl
    have : (Nn - 1) * k + k = Nn * k := by
      cases Nn with
      | zero => omega
      | succ n => simp only [Nat.add_sub_cancel]; ring
    rw [this, Nat.mul_mod_right]

/-- ORACLE: spectral-theory/DFTInversion.v : orthogonality_2_R.
`Σ_{m<N} (ζ^{N−1})^{ml} ζ^{mk} ≡ N·[k = l]` for `k, l < N`. -/
theorem orthogonality_2_R (HN : 1 ≤ Nn) (k l : ℕ) (hk : k < Nn) (hl : l < Nn) :
    req Nn (rsum (fun m => qmul (rpow (rpow zeta (Nn - 1)) (m * l)) (rpow zeta (m * k))) Nn)
      (if k = l then ofnatR Nn else []) := by
  have h := zeta_geom_sum HN ((Nn - 1) * l + k)
  rw [req_iff_mk_eq] at h ⊢
  have e : (fun m => μ (toPoly (qmul (rpow (rpow zeta (Nn - 1)) (m * l)) (rpow zeta (m * k)))))
      = fun m => μ (toPoly (rpow zeta (m * ((Nn - 1) * l + k)))) := by
    funext m
    rw [mk_qmul, mk_rpow, mk_rpow_zeta, mk_rpow_zeta, mk_rpow_zeta, ← pow_mul, ← pow_add]
    ring_nf
  rw [mk_rsum, e, ← mk_rsum, h]
  simp only [mk_ite, E_mod_iff k l hk hl]

/-- ORACLE: spectral-theory/DFTInversion.v : wcz. The inverse root `ζ^{N−1}`. -/
def wcz (Nn : ℕ) : qpoly := rpow zeta (Nn - 1)

/-- ORACLE: spectral-theory/DFTInversion.v : invN. The scalar `1/N`. -/
def invN (Nn : ℕ) : qpoly := qconst (qnat Nn)⁻¹

/-- ORACLE: spectral-theory/DFTInversion.v : invN_spec. `(1/N)·N ≡ 1`. -/
theorem invN_spec (HN : 1 ≤ Nn) : req Nn (qmul (invN Nn) (ofnatR Nn)) [1] := by
  rw [req_iff_mk_eq, mk_qmul, mk_ofnatR, invN, mk_qconst, QPolyQuot.mk_one, qnat,
    ← map_natCast (algebraMap ℚ K), ← map_mul, inv_mul_cancel₀ (by exact_mod_cast (by omega :
      Nn ≠ 0)), map_one]

/-- ORACLE: spectral-theory/DFTInversion.v : DFT_R. -/
def DFT_R (Nn : ℕ) (f : ℕ → qpoly) (m : ℕ) : qpoly :=
  rsum (fun k => qmul (f k) (rpow (wcz Nn) (m * k))) Nn

/-- ORACLE: spectral-theory/DFTInversion.v : IDFT_R. -/
def IDFT_R (Nn : ℕ) (g : ℕ → qpoly) (k : ℕ) : qpoly :=
  qmul (invN Nn) (rsum (fun m => qmul (g m) (rpow zeta (m * k))) Nn)

/-- The two-index orthogonality in `AdjoinRoot (cyclotomic N ℚ)`. -/
theorem orthogonality_2_adjoinRoot (HN : 1 ≤ Nn) (k l : ℕ) (hk : k < Nn) (hl : l < Nn) :
    ∑ m ∈ range Nn, (AdjoinRoot.root (cyclotomic Nn ℚ) ^ (Nn - 1)) ^ (m * l)
        * AdjoinRoot.root (cyclotomic Nn ℚ) ^ (m * k) = if k = l then (Nn : K) else 0 := by
  have h := (req_iff_mk_eq _ _ _).1 (orthogonality_2_R HN k l hk hl)
  rw [mk_rsum, mk_ite, mk_ofnatR, mk_nil] at h
  simpa only [mk_qmul, mk_rpow, mk_zeta] using h

/-- `dft_inversion_R` in `AdjoinRoot (cyclotomic N ℚ)`:
`N⁻¹ Σ_{m<N} (Σ_{l<N} f l ζ^{(N−1)ml}) ζ^{mk} = f k`. -/
theorem dft_inversion_adjoinRoot (HN : 1 ≤ Nn) (f : ℕ → K) (k : ℕ) (hk : k < Nn) :
    algebraMap ℚ K (Nn : ℚ)⁻¹ * ∑ m ∈ range Nn,
        (∑ l ∈ range Nn, f l * (AdjoinRoot.root (cyclotomic Nn ℚ) ^ (Nn - 1)) ^ (m * l))
          * AdjoinRoot.root (cyclotomic Nn ℚ) ^ (m * k) = f k := by
  refine inversion_of_orth Nn _ _ _ ?_ (orthogonality_2_adjoinRoot HN) f k hk
  rw [← map_natCast (algebraMap ℚ K), ← map_mul, inv_mul_cancel₀ (by exact_mod_cast (by omega :
    Nn ≠ 0)), map_one]

/-- ORACLE: spectral-theory/DFTInversion.v : dft_inversion_R.
The algebraic DFT over `ℚ[x]/(Φ_N)` is inverted by `IDFT_R`. -/
theorem dft_inversion_R (HN : 1 ≤ Nn) (f : ℕ → qpoly) (k : ℕ) (hk : k < Nn) :
    req Nn (IDFT_R Nn (DFT_R Nn f) k) (f k) := by
  rw [req_iff_mk_eq, IDFT_R, mk_qmul, invN, mk_qconst, qnat, mk_rsum]
  simp only [mk_qmul, DFT_R, mk_rsum, mk_rpow, wcz, mk_zeta]
  exact dft_inversion_adjoinRoot HN (fun l => μ (toPoly (f l))) k hk

end RDFT

/-! ## mathlib's `ZMod.dft` -/

section ZModDFT

variable (N : ℕ) [NeZero N]

theorem stdAddChar_natCast_mul (j k : ℕ) :
    (ZMod.stdAddChar ((j : ZMod N) * (k : ZMod N)) : ℂ) = w N ^ (j * k) := by
  rw [show ((j : ZMod N) * (k : ZMod N)) = (((j * k : ℕ) : ℤ) : ZMod N) by push_cast; ring,
    ZMod.stdAddChar_coe, w_eq_exp, ← exp_nat_mul]
  congr 1; push_cast; ring

theorem stdAddChar_neg_natCast_mul (j k : ℕ) :
    (ZMod.stdAddChar (-((j : ZMod N) * (k : ZMod N))) : ℂ) = wc N ^ (k * j) := by
  rw [show -((j : ZMod N) * (k : ZMod N)) = ((-((j * k : ℕ) : ℤ) : ℤ) : ZMod N) by push_cast; ring,
    ZMod.stdAddChar_coe, wc_eq_exp, ← exp_nat_mul]
  congr 1; push_cast; ring

/-- Sums over `range N` are sums over `ZMod N` (through `ZMod.val`). -/
theorem sum_range_eq_sum_zmod (g : ℕ → ℂ) :
    ∑ k ∈ range N, g k = ∑ j : ZMod N, g j.val := by
  refine sum_nbij' (fun k => (k : ZMod N)) (fun j => j.val) (fun _ _ => mem_univ _)
    (fun j _ => mem_range.2 (ZMod.val_lt j)) (fun k hk => ZMod.val_cast_of_lt (mem_range.1 hk))
    (fun j _ => ZMod.natCast_zmod_val j) (fun k hk => ?_)
  rw [ZMod.val_cast_of_lt (mem_range.1 hk)]

/-- The Rocq `DFT` is mathlib's `ZMod.dft` (`𝓕`) of `f ∘ ZMod.val`. -/
theorem DFT_eq_dft (f : ℕ → ℂ) (m : ℕ) :
    DFT N f m = ZMod.dft (fun j : ZMod N => f j.val) (m : ZMod N) := by
  rw [DFT, ZMod.dft_apply, sum_range_eq_sum_zmod N]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← ZMod.natCast_zmod_val j]
  rw [stdAddChar_neg_natCast_mul, smul_eq_mul, ZMod.val_natCast_of_lt (ZMod.val_lt j),
    mul_comm]

/-- The Rocq `IDFT` is mathlib's inverse `ZMod.dft.symm` (`𝓕⁻`) of `g ∘ ZMod.val`. -/
theorem IDFT_eq_invDFT (g : ℕ → ℂ) (k : ℕ) :
    IDFT N g k = ZMod.dft.symm (fun j : ZMod N => g j.val) (k : ZMod N) := by
  rw [IDFT, ZMod.invDFT_apply, sum_range_eq_sum_zmod N, smul_eq_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← ZMod.natCast_zmod_val j]
  rw [stdAddChar_natCast_mul, smul_eq_mul, ZMod.val_natCast_of_lt (ZMod.val_lt j), mul_comm]

/-- `dft_inversion` from mathlib's `ZMod.dft` (`LinearEquiv.symm_apply_apply`). -/
theorem dft_inversion_mathlib (f : ℕ → ℂ) (k : ℕ) (hk : k < N) :
    IDFT N (DFT N f) k = f k := by
  rw [IDFT_eq_invDFT]
  have : (fun j : ZMod N => DFT N f j.val) = ZMod.dft (fun j : ZMod N => f j.val) := by
    funext j; rw [DFT_eq_dft, ZMod.natCast_zmod_val]
  rw [this, LinearEquiv.symm_apply_apply, ZMod.val_natCast_of_lt hk]

end ZModDFT

end TDLean.Spectral.DFTInversion
