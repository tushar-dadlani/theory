import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Convex
import TDLean.Millennium.BSDTheta
import TDLean.Zeta.RayIdentity

/-!
# The Eichler integral of `32a2` on the upper half-plane (classical)

For the `32a2` newform in lattice form `f(τ) = Σ_{(a,c) ∈ ℤ²} tc(a,c) e^{2πi (a² + 4c²) τ}`
(`tc(a,c) = (−1)^c a` for `a ≡ 1 (4)`, else `0`; `Theta.tc`, `Theta.nrm`) and its Eichler
integral `E(τ) = Σ tc/(2πi·nrm) e^{2πi·nrm·τ}`:

* `hasDerivAt_E41`: `E′ = f` on `ℍ`;
* `E41_shift`: `E(τ + 1/4) = i E(τ)` (all exponents are `≡ 1 (mod 4)`);
* `f41_fricke`: `f(−1/(32τ)) = −32 τ² f(τ)` on `ℍ` (the imaginary-axis `Theta.F_transform`
  extended by the identity theorem);
* `E41_fricke`: `E(−1/(32τ)) = −E(τ) + Φ` on `ℍ`, `Φ = E(i/32) + E(i)` (zero derivative on the
  connected `ℍ`);
* `norm_E41_le`, `E41_small`: `‖E(τ)‖ ≤ B(Im τ) → 0` as `Im τ → ∞`.
-/

namespace TDLean.Millennium.BSD.E41

open Complex Set Filter Topology
open scoped Real
open TDLean.Millennium.BSD.Theta (tc nrm tc_zero_or summable_tc hasSum_F F_transform nrm_nonneg)

/-- The upper half-plane as a subset of `ℂ`. -/
def UH : Set ℂ := {z | 0 < z.im}

/-- `{Im z > c}`. -/
def UHc (c : ℝ) : Set ℂ := {z | c < z.im}

lemma isOpen_UHc (c : ℝ) : IsOpen (UHc c) := isOpen_lt continuous_const Complex.continuous_im

lemma isOpen_UH : IsOpen UH := isOpen_lt continuous_const Complex.continuous_im

lemma isPreconnected_UH : IsPreconnected UH := (convex_halfSpace_im_gt 0).isPreconnected

/-- The real norm `a² + 4c²`. -/
noncomputable def nR (x : ℤ × ℤ) : ℝ := ((nrm x : ℤ) : ℝ)

lemma nR_nonneg (x : ℤ × ℤ) : 0 ≤ nR x := by unfold nR; exact_mod_cast nrm_nonneg x

/-- `e^{2πi n τ}` at `n = nrm x`. -/
noncomputable def ex (x : ℤ × ℤ) (τ : ℂ) : ℂ := cexp (2 * π * I * (nR x : ℂ) * τ)

/-- A term of `f`. -/
noncomputable def fT (x : ℤ × ℤ) (τ : ℂ) : ℂ := (tc x : ℂ) * ex x τ

/-- A term of the Eichler integral. -/
noncomputable def ET (x : ℤ × ℤ) (τ : ℂ) : ℂ := (tc x : ℂ) / (2 * π * I * (nR x : ℂ)) * ex x τ

/-- The `32a2` newform `f(τ) = Σ tc e^{2πi·nrm·τ}`. -/
noncomputable def f41 (τ : ℂ) : ℂ := ∑' x, fT x τ

/-- Its Eichler integral `E(τ) = Σ tc/(2πi·nrm) e^{2πi·nrm·τ}`, so `E′ = f`. -/
noncomputable def E41 (τ : ℂ) : ℂ := ∑' x, ET x τ

/-- The majorant `|tc| e^{−2π·nrm·c}`. -/
noncomputable def u41 (c : ℝ) (x : ℤ × ℤ) : ℝ := |tc x| * Real.exp (-2 * π * nR x * c)

lemma norm_ex (x : ℤ × ℤ) (τ : ℂ) : ‖ex x τ‖ = Real.exp (-2 * π * nR x * τ.im) := by
  rw [ex, Complex.norm_exp]; congr 1
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat]; ring

lemma sq_mul_exp_neg_le {t : ℝ} (ht : 0 ≤ t) : t ^ 2 * Real.exp (-t) ≤ 2 := by
  have h := Real.pow_div_factorial_le_exp t ht 2
  simp only [Nat.factorial, Nat.succ_eq_add_one, Nat.cast_ofNat] at h
  norm_num at h
  rw [Real.exp_neg]
  rw [mul_inv_le_iff₀ (Real.exp_pos t)]; linarith

lemma summable_u41 {c : ℝ} (hc : 0 < c) : Summable (u41 c) := by
  have hs := (summable_tc (σ := 2) (by norm_num)).mul_left (2 / (2 * π * c) ^ 2)
  refine hs.of_nonneg_of_le (fun x => by unfold u41; positivity) fun x => ?_
  rcases tc_zero_or x with h | ⟨_, _, h3⟩
  · simp [u41, h]
  · have hn : (1 : ℝ) ≤ nR x := h3
    have hn0 : 0 < nR x := by linarith
    have e2 : ((nrm x : ℤ) : ℝ) ^ (2 : ℝ) = nR x ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; rfl
    rw [e2]
    have hk := sq_mul_exp_neg_le (t := 2 * π * nR x * c) (by positivity)
    have hp : 0 < 2 * π * c := by positivity
    unfold u41
    rw [show -2 * π * nR x * c = -(2 * π * nR x * c) by ring]
    have : Real.exp (-(2 * π * nR x * c)) ≤ 2 / (2 * π * c) ^ 2 / nR x ^ 2 := by
      rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
      calc Real.exp (-(2 * π * nR x * c)) * nR x ^ 2 * (2 * π * c) ^ 2
          = (2 * π * nR x * c) ^ 2 * Real.exp (-(2 * π * nR x * c)) := by ring
        _ ≤ 2 := hk
    calc |tc x| * Real.exp (-(2 * π * nR x * c)) ≤ |tc x| * (2 / (2 * π * c) ^ 2 / nR x ^ 2) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = 2 / (2 * π * c) ^ 2 * (|tc x| / nR x ^ 2) := by ring

lemma exp_mono_im (x : ℤ × ℤ) {c : ℝ} {τ : ℂ} (h : c ≤ τ.im) :
    Real.exp (-2 * π * nR x * τ.im) ≤ Real.exp (-2 * π * nR x * c) := by
  apply Real.exp_le_exp.mpr
  have := nR_nonneg x
  have : 0 ≤ 2 * π * nR x := by positivity
  nlinarith

lemma norm_fT_le (x : ℤ × ℤ) {c : ℝ} {τ : ℂ} (h : c ≤ τ.im) : ‖fT x τ‖ ≤ u41 c x := by
  rw [fT, norm_mul, norm_ex, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (exp_mono_im x h) (abs_nonneg _)

lemma norm_coef_le (x : ℤ × ℤ) : ‖(tc x : ℂ) / (2 * π * I * (nR x : ℂ))‖ ≤ |tc x| := by
  rcases tc_zero_or x with h | ⟨_, _, h3⟩
  · simp [h]
  · have hn : (1 : ℝ) ≤ nR x := h3
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    have : ‖2 * π * I * (nR x : ℂ)‖ = 2 * π * nR x := by
      have h0 : 0 ≤ nR x := by linarith
      simp [Complex.norm_I, abs_of_pos Real.pi_pos, abs_of_nonneg h0]
    rw [this, div_le_iff₀ (by positivity)]
    have : 1 ≤ 2 * π * nR x := by nlinarith [Real.two_le_pi]
    nlinarith [abs_nonneg (tc x)]

lemma norm_ET_le (x : ℤ × ℤ) {c : ℝ} {τ : ℂ} (h : c ≤ τ.im) : ‖ET x τ‖ ≤ u41 c x := by
  rw [ET, norm_mul, norm_ex]
  exact mul_le_mul (norm_coef_le x) (exp_mono_im x h) (Real.exp_pos _).le (abs_nonneg _)

lemma differentiable_ex (x : ℤ × ℤ) : Differentiable ℂ (ex x) := by
  unfold ex; fun_prop

lemma hasDerivAt_ET (x : ℤ × ℤ) (τ : ℂ) : HasDerivAt (ET x) (fT x τ) τ := by
  have h1 : HasDerivAt (fun τ => 2 * π * I * (nR x : ℂ) * τ) (2 * π * I * (nR x : ℂ)) τ := by
    simpa using (hasDerivAt_id τ).const_mul (2 * π * I * (nR x : ℂ))
  have h2 := (h1.cexp).const_mul ((tc x : ℂ) / (2 * π * I * (nR x : ℂ)))
  convert h2 using 1
  rcases tc_zero_or x with h | ⟨_, _, h3⟩
  · simp [fT, h]
  · have hn : (nR x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by have : (1 : ℝ) ≤ nR x := h3; linarith)
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [fT, ex]; field_simp

lemma differentiableOn_f41 (c : ℝ) (hc : 0 < c) : DifferentiableOn ℂ f41 (UHc c) :=
  differentiableOn_tsum_of_summable_norm (summable_u41 hc)
    (fun x => ((differentiable_ex x).const_mul _).differentiableOn) (isOpen_UHc c)
    (fun x τ hτ => norm_fT_le x (le_of_lt hτ))

lemma differentiableOn_E41 (c : ℝ) (hc : 0 < c) : DifferentiableOn ℂ E41 (UHc c) :=
  differentiableOn_tsum_of_summable_norm (summable_u41 hc)
    (fun x => ((differentiable_ex x).const_mul _).differentiableOn) (isOpen_UHc c)
    (fun x τ hτ => norm_ET_le x (le_of_lt hτ))

lemma half_mem {τ : ℂ} (hτ : τ ∈ UH) : τ ∈ UHc (τ.im / 2) := by
  show τ.im / 2 < τ.im; have : 0 < τ.im := hτ; linarith

lemma differentiableAt_f41 {τ : ℂ} (hτ : τ ∈ UH) : DifferentiableAt ℂ f41 τ := by
  have h0 : 0 < τ.im / 2 := by have : 0 < τ.im := hτ; linarith
  exact (differentiableOn_f41 _ h0).differentiableAt ((isOpen_UHc _).mem_nhds (half_mem hτ))

lemma differentiableOn_f41_UH : DifferentiableOn ℂ f41 UH := fun _ hτ =>
  (differentiableAt_f41 hτ).differentiableWithinAt

/-- **`E′ = f` on `ℍ`.** -/
theorem hasDerivAt_E41 {τ : ℂ} (hτ : τ ∈ UH) : HasDerivAt E41 (f41 τ) τ := by
  have h0 : 0 < τ.im / 2 := by have : 0 < τ.im := hτ; linarith
  have hmem := half_mem hτ
  have hd : DifferentiableAt ℂ E41 τ :=
    (differentiableOn_E41 _ h0).differentiableAt ((isOpen_UHc _).mem_nhds hmem)
  have hs := hasSum_deriv_of_summable_norm (summable_u41 h0)
    (fun x => ((differentiable_ex x).const_mul _).differentiableOn) (isOpen_UHc _)
    (fun x τ hτ => norm_ET_le x (le_of_lt hτ)) hmem
  have he : deriv E41 τ = f41 τ := by
    have : (fun x => deriv (ET x) τ) = fun x => fT x τ := funext fun x => (hasDerivAt_ET x τ).deriv
    have hs' : HasSum (fun x => deriv (ET x) τ) (deriv E41 τ) := hs
    rw [this] at hs'
    exact hs'.tsum_eq.symm
  rw [← he]; exact hd.hasDerivAt

lemma differentiableOn_E41_UH : DifferentiableOn ℂ E41 UH := fun _ hτ =>
  (hasDerivAt_E41 hτ).differentiableAt.differentiableWithinAt

/-! ## The CM shift `E(τ + 1/4) = i E(τ)` -/

lemma nrm_mod4 {x : ℤ × ℤ} (h : x.1 % 4 = 1) : ∃ m : ℤ, nrm x = 4 * m + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, x.1 = 4 * k + 1 := ⟨x.1 / 4, by omega⟩
  exact ⟨4 * k ^ 2 + 2 * k + x.2 ^ 2, by simp only [nrm, hk]; ring⟩

lemma ex_shift (x : ℤ × ℤ) (hx : tc x ≠ 0) (τ : ℂ) : ex x (τ + 1 / 4) = I * ex x τ := by
  have h1 : x.1 % 4 = 1 := by
    by_contra h; exact hx (by simp [tc, h])
  obtain ⟨m, hm⟩ := nrm_mod4 h1
  have hR : (nR x : ℂ) = 4 * (m : ℂ) + 1 := by
    simp only [nR, hm]; push_cast; ring
  rw [ex, ex, hR]
  have e : 2 * π * I * (4 * (m : ℂ) + 1) * (τ + 1 / 4) =
      (m : ℂ) * (2 * π * I) + (π / 2 * I) + 2 * π * I * (4 * (m : ℂ) + 1) * τ := by ring
  rw [e, Complex.exp_add, Complex.exp_add, exp_int_mul_two_pi_mul_I, exp_pi_div_two_mul_I, one_mul]

/-- **The CM shift.** `E(τ + 1/4) = i E(τ)` for every `τ ∈ ℂ` (as `tsum`s). -/
theorem E41_shift (τ : ℂ) : E41 (τ + 1 / 4) = I * E41 τ := by
  rw [E41, E41, ← tsum_mul_left]
  congr 1; funext x
  by_cases hx : tc x = 0
  · simp [ET, hx]
  · rw [ET, ET, ex_shift x hx]; ring

/-! ## The Fricke equation on `ℍ` -/

lemma ex_I (x : ℤ × ℤ) (y : ℝ) : ex x (I * y) = (Real.exp (-2 * π * nR x * y) : ℂ) := by
  rw [ex, Complex.ofReal_exp]; congr 1
  push_cast
  have : I * I = -1 := Complex.I_mul_I
  linear_combination (2 * π * (nR x : ℂ) * y) * this

/-- `f(iy) = F(y)` (`Theta.F`, the real theta function). -/
theorem f41_I {y : ℝ} (hy : 0 < y) : f41 (I * y) = (Theta.F y : ℂ) := by
  have h := Complex.hasSum_ofReal.mpr (hasSum_F hy)
  refine (h.congr_fun fun x => ?_).tsum_eq
  simp only [fT, ex_I, Theta.term, nR]; push_cast; ring_nf

/-- `W(τ) = −1/(32τ)`. -/
noncomputable def W (τ : ℂ) : ℂ := -1 / (32 * τ)

lemma W_im (τ : ℂ) : (W τ).im = τ.im / (32 * Complex.normSq τ) := by
  rw [W, div_eq_mul_inv, neg_one_mul, Complex.neg_im, Complex.inv_im]
  simp only [Complex.normSq_mul, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]
  rw [show Complex.normSq (32 : ℂ) = 32 ^ 2 by rw [Complex.normSq_apply]; norm_num]
  have : Complex.normSq τ ≠ 0 ∨ Complex.normSq τ = 0 := by tauto
  rcases this with h | h
  · field_simp
  · simp [h]

lemma ne_zero_of_UH {τ : ℂ} (hτ : τ ∈ UH) : τ ≠ 0 := by
  intro h; have : 0 < τ.im := hτ; simp [h] at this

lemma W_mem {τ : ℂ} (hτ : τ ∈ UH) : W τ ∈ UH := by
  show 0 < (W τ).im
  rw [W_im]
  have : 0 < Complex.normSq τ := Complex.normSq_pos.mpr (ne_zero_of_UH hτ)
  have : 0 < τ.im := hτ
  positivity

lemma hasDerivAt_W {τ : ℂ} (hτ : τ ≠ 0) : HasDerivAt W (1 / (32 * τ ^ 2)) τ := by
  have h := ((hasDerivAt_id τ).const_mul (32 : ℂ)).inv (by simpa using hτ)
  have h2 := h.neg
  unfold W
  convert h2 using 1
  · funext z; simp [div_eq_mul_inv]
  · simp; field_simp

/-- The rotated half-plane `{Re s > 0}` (`s ↦ i s` maps it onto `ℍ`). -/
def RH : Set ℂ := {s | 0 < s.re}

lemma mem_UH_of_RH {s : ℂ} (hs : s ∈ RH) : I * s ∈ UH := by
  show 0 < (I * s).im; simpa using hs

/-- **The Fricke equation on `ℍ`:** `f(−1/(32τ)) = −32 τ² f(τ)`. -/
theorem f41_fricke {τ : ℂ} (hτ : τ ∈ UH) : f41 (W τ) = -32 * τ ^ 2 * f41 τ := by
  have hRo : IsOpen RH := isOpen_lt continuous_const Complex.continuous_re
  have hRc : IsPreconnected RH := (convex_halfSpace_re_gt 0).isPreconnected
  have hd1 : DifferentiableOn ℂ (fun s => f41 (W (I * s))) RH := by
    intro s hs
    have hm := mem_UH_of_RH hs
    have hW : DifferentiableAt ℂ W (I * s) := (hasDerivAt_W (ne_zero_of_UH hm)).differentiableAt
    have h3 : DifferentiableAt ℂ (fun s => W (I * s)) s := hW.comp s (by fun_prop)
    exact ((differentiableAt_f41 (W_mem hm)).comp (x := s) h3).differentiableWithinAt
  have hd2 : DifferentiableOn ℂ (fun s => -32 * (I * s) ^ 2 * f41 (I * s)) RH := by
    intro s hs
    have hm := mem_UH_of_RH hs
    exact ((by fun_prop : DifferentiableAt ℂ (fun s : ℂ => -32 * (I * s) ^ 2) s).mul
      ((differentiableAt_f41 hm).comp _ (by fun_prop))).differentiableWithinAt
  have heq := TDLean.Zeta.eqOn_of_eqOn_realRay (hd1.analyticOnNhd hRo) (hd2.analyticOnNhd hRo) hRc
    (a := 0) (x₀ := 1) (by norm_num) (show (0 : ℝ) < ((1 : ℝ) : ℂ).re by simp) (fun y hy => by
      have e : W (I * (y : ℂ)) = I * ((1 / (32 * y) : ℝ) : ℂ) := by
        rw [W]; push_cast
        have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
        field_simp
        rw [Complex.I_sq]
      rw [e, f41_I (by positivity), f41_I hy, F_transform hy]
      push_cast
      rw [mul_pow, Complex.I_sq]; ring)
  have hs : -I * τ ∈ RH := by show 0 < (-I * τ).re; simpa using (show 0 < τ.im from hτ)
  have := heq hs
  simp only at this
  rwa [show I * (-I * τ) = τ by rw [← mul_assoc, show I * -I = 1 by rw [mul_neg, Complex.I_mul_I]; ring,
    one_mul]] at this

/-- The constant `Φ = E(i/32) + E(i)` (`= 2E(i/√32)`, `= E(0)` as a cusp value). -/
noncomputable def Phi41 : ℂ := E41 (W I) + E41 I

/-- **The Fricke rule for the Eichler integral:** `E(−1/(32τ)) = −E(τ) + Φ` on `ℍ`. -/
theorem E41_fricke {τ : ℂ} (hτ : τ ∈ UH) : E41 (W τ) = -E41 τ + Phi41 := by
  have hD : ∀ z ∈ UH, HasDerivAt (fun z => E41 (W z) + E41 z) 0 z := by
    intro z hz
    have h1 := (hasDerivAt_E41 (W_mem hz)).comp z (hasDerivAt_W (ne_zero_of_UH hz))
    have h2 := h1.add (hasDerivAt_E41 hz)
    convert h2 using 1
    rw [f41_fricke hz]
    have : z ≠ 0 := ne_zero_of_UH hz
    field_simp; ring
  have hI : I ∈ UH := by show (0 : ℝ) < I.im; simp
  have hc := isOpen_UH.is_const_of_deriv_eq_zero isPreconnected_UH
    (fun z hz => (hD z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hD z hz).deriv) hτ hI
  simp only at hc
  rw [Phi41, ← hc]; ring

/-! ## Decay at `i∞` -/

/-- `B(y) = Σ |tc| e^{−2π·nrm·y}`. -/
noncomputable def B41 (y : ℝ) : ℝ := ∑' x, u41 y x

lemma norm_E41_le {τ : ℂ} (hτ : τ ∈ UH) : ‖E41 τ‖ ≤ B41 τ.im :=
  tsum_of_norm_bounded (summable_u41 hτ).hasSum fun x => norm_ET_le x le_rfl

lemma u41_le (x : ℤ × ℤ) {y : ℝ} (hy : 1 ≤ y) : u41 y x ≤ u41 1 x * Real.exp (-2 * π * (y - 1)) := by
  rcases tc_zero_or x with h | ⟨_, _, h3⟩
  · simp [u41, h]
  · have hn : (1 : ℝ) ≤ nR x := h3
    unfold u41
    rw [mul_assoc (|tc x|), ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply Real.exp_le_exp.mpr
    have : 0 ≤ (nR x - 1) * (y - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith [Real.pi_pos]

lemma B41_le {y : ℝ} (hy : 1 ≤ y) : B41 y ≤ B41 1 * Real.exp (-2 * π * (y - 1)) := by
  rw [B41, B41, ← tsum_mul_right]
  exact Summable.tsum_le_tsum (fun x => u41_le x hy) (summable_u41 (by linarith))
    ((summable_u41 one_pos).mul_right _)

/-- **`E(τ) → 0` as `Im τ → ∞`.** -/
theorem E41_small {ε : ℝ} (hε : 0 < ε) : ∃ Y : ℝ, ∀ τ : ℂ, Y < τ.im → ‖E41 τ‖ < ε := by
  have hB : 0 ≤ B41 1 := tsum_nonneg fun x => by unfold u41; positivity
  have ht : Tendsto (fun y : ℝ => B41 1 * Real.exp (-2 * π * (y - 1))) atTop (𝓝 (B41 1 * 0)) := by
    refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
    refine tendsto_atBot_add_const_right _ _ ?_ |>.congr (fun y => by ring : ∀ y : ℝ,
      -2 * π * y + 2 * π = -2 * π * (y - 1))
    exact tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos])
  rw [mul_zero] at ht
  obtain ⟨Y, hY⟩ := (ht.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨max Y 1, fun τ hτ => ?_⟩
  have h1 : 1 ≤ τ.im := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hτ)
  have hm : τ ∈ UH := show 0 < τ.im by linarith
  exact lt_of_le_of_lt ((norm_E41_le hm).trans (B41_le h1)) (hY _ (le_of_lt
    (lt_of_le_of_lt (le_max_left _ _) hτ)))

end TDLean.Millennium.BSD.E41
