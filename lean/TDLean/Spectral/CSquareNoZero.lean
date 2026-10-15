/-
  TDLean.Spectral.CSquareNoZero

  ORACLE: spectral-theory/CSquareNoZero.v

  WHAT THE ROCQ FILE PROVES. Helpers `abs_le_inv`, `Cmod_Ci` (`|i| = 1`), `Cderiv_rot`
  (`(i·u)' = i`), `rot_pt` (`i·(u − x i) = x + u i`); the vertical mean-value bound
  `vert_mvt` (`|f(x + a i) − f(x + b i)| ≤ 2(a − b)M`, by rotating `CHorizMVT.horiz_mvt`); for
  the closed square `inbox` of half-side `r` about `z₀` with `f' = fd`, `|fd| ≤ M` there:
  `box_mvt` (`|f z − f z₀| ≤ 4Mr`, along an L-shaped path) and `square_no_zero`
  (`4Mr < |f z₀|` ⟹ `f` has no zero in the square). All 9 results and `inbox` are ported.

  MATHLIB IDENTIFICATIONS. `inbox z₀ r = re⁻¹'[Re z₀ − r, Re z₀ + r] ∩ im⁻¹'[…]` is convex
  (`convex_inbox`), so mathlib's mean-value inequality on convex sets
  (`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`) gives `|f z − f z₀| ≤ M |z − z₀|`
  (`box_mvt_lipschitz`).

  FINDINGS. All true as stated. The constant `4` is far from sharp: `|f z − f z₀| ≤ √2·M·r`
  (`box_mvt_sharp`, from `‖z‖ ≤ √2 max(|Re z|, |Im z|)`), hence `√2·M·r < |f z₀|` already
  clears the square (`square_no_zero_sharp`). The factor `2` in `vert_mvt` is likewise an
  artifact (`vert_mvt_sharp`: `(a − b)M`, as `CHorizMVT.horiz_mvt_sharp`). The section
  hypothesis `0 < r` is not used. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CHorizMVT
import TDLean.Spectral.CHoloCalculus
import Mathlib.Analysis.Convex.Basic

namespace TDLean.Spectral.CSquareNoZero

open Complex Set TDLean.Spectral.CHorizMVT

/-! ## Part A: the vertical mean-value bound, by rotation -/

/-- ORACLE: spectral-theory/CSquareNoZero.v : abs_le_inv. -/
theorem abs_le_inv (x b : ℝ) (h : |x| ≤ b) : -b ≤ x ∧ x ≤ b := abs_le.1 h

/-- ORACLE: spectral-theory/CSquareNoZero.v : Cmod_Ci. `|i| = 1`. -/
theorem Cmod_Ci : ‖I‖ = 1 := norm_I

/-- ORACLE: spectral-theory/CSquareNoZero.v : Cderiv_rot. `(i·u)' = i`. -/
theorem Cderiv_rot (z : ℂ) : HasDerivAt (fun u => I * u) I z := by
  simpa using (hasDerivAt_id z).const_mul I

/-- ORACLE: spectral-theory/CSquareNoZero.v : rot_pt. `i·(u − x i) = x + u i`. -/
theorem rot_pt (x u : ℝ) : I * (⟨u, -x⟩ : ℂ) = ⟨x, u⟩ := by
  apply Complex.ext <;> simp

/-- ORACLE: spectral-theory/CSquareNoZero.v : vert_mvt.
`|f(x + a i) − f(x + b i)| ≤ 2(a − b)M` when `|f'| ≤ M` on the vertical segment. -/
theorem vert_mvt (f fd : ℂ → ℂ) (b a x M : ℝ) (hba : b ≤ a) (hM : 0 ≤ M)
    (hder : ∀ y, b ≤ y ∧ y ≤ a → HasDerivAt f (fd ⟨x, y⟩) ⟨x, y⟩)
    (hbd : ∀ y, b ≤ y ∧ y ≤ a → ‖fd ⟨x, y⟩‖ ≤ M) :
    ‖f ⟨x, a⟩ - f ⟨x, b⟩‖ ≤ 2 * (a - b) * M := by
  have hgd : ∀ u, b ≤ u ∧ u ≤ a → HasDerivAt (fun w => f (I * w))
      ((fun w => fd (I * w) * I) ⟨u, -x⟩) ⟨u, -x⟩ := by
    intro u hu
    have h1 : HasDerivAt f (fd (I * ⟨u, -x⟩)) (I * ⟨u, -x⟩) := by
      rw [rot_pt]; exact hder u hu
    exact h1.comp (⟨u, -x⟩ : ℂ) (Cderiv_rot _)
  have hgb : ∀ u, b ≤ u ∧ u ≤ a → ‖(fun w => fd (I * w) * I) ⟨u, -x⟩‖ ≤ M := by
    intro u hu
    simp only [norm_mul, Cmod_Ci, mul_one]
    rw [rot_pt]; exact hbd u hu
  have := horiz_mvt (fun w => f (I * w)) (fun w => fd (I * w) * I) b a (-x) M hba hM hgd hgb
  simpa only [rot_pt] using this

/-- Sharp vertical bound (beyond Rocq): `|f(x + a i) − f(x + b i)| ≤ (a − b)M`. -/
theorem vert_mvt_sharp (f fd : ℂ → ℂ) (b a x M : ℝ) (hba : b ≤ a)
    (hder : ∀ y, b ≤ y ∧ y ≤ a → HasDerivAt f (fd ⟨x, y⟩) ⟨x, y⟩)
    (hbd : ∀ y, b ≤ y ∧ y ≤ a → ‖fd ⟨x, y⟩‖ ≤ M) :
    ‖f ⟨x, a⟩ - f ⟨x, b⟩‖ ≤ (a - b) * M := by
  have hgd : ∀ u, b ≤ u ∧ u ≤ a → HasDerivAt (fun w => f (I * w))
      ((fun w => fd (I * w) * I) ⟨u, -x⟩) ⟨u, -x⟩ := by
    intro u hu
    have h1 : HasDerivAt f (fd (I * ⟨u, -x⟩)) (I * ⟨u, -x⟩) := by
      rw [rot_pt]; exact hder u hu
    exact h1.comp (⟨u, -x⟩ : ℂ) (Cderiv_rot _)
  have hgb : ∀ u, b ≤ u ∧ u ≤ a → ‖(fun w => fd (I * w) * I) ⟨u, -x⟩‖ ≤ M := by
    intro u hu
    simp only [norm_mul, Cmod_Ci, mul_one]
    rw [rot_pt]; exact hbd u hu
  have := horiz_mvt_sharp (fun w => f (I * w)) (fun w => fd (I * w) * I) b a (-x) M hba hgd hgb
  simpa only [rot_pt] using this

/-! ## Part B: across a square -/

section Square

variable (z0 : ℂ) (r : ℝ)

/-- ORACLE (definition): spectral-theory/CSquareNoZero.v : inbox.
The closed square `|Re u − Re z₀| ≤ r`, `|Im u − Im z₀| ≤ r`. -/
def inbox (u : ℂ) : Prop := |u.re - z0.re| ≤ r ∧ |u.im - z0.im| ≤ r

/-- ORACLE: spectral-theory/CSquareNoZero.v : inbox_mk. -/
theorem inbox_mk (x y : ℝ) (hx : |x - z0.re| ≤ r) (hy : |y - z0.im| ≤ r) :
    inbox z0 r ⟨x, y⟩ := ⟨hx, hy⟩

/-- The square as a product of intervals in the real and imaginary parts. -/
theorem setOf_inbox : {u | inbox z0 r u} =
    reLm ⁻¹' Icc (z0.re - r) (z0.re + r) ∩ imLm ⁻¹' Icc (z0.im - r) (z0.im + r) := by
  ext u
  simp only [mem_setOf_eq, inbox, abs_le, mem_inter_iff, mem_preimage, reLm_coe, imLm_coe,
    mem_Icc]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The square is convex. -/
theorem convex_inbox : Convex ℝ {u | inbox z0 r u} := by
  rw [setOf_inbox]
  exact ((convex_Icc _ _).linear_preimage reLm).inter ((convex_Icc _ _).linear_preimage imLm)

variable {z0 r} {f fd : ℂ → ℂ} {M : ℝ}

/-- mathlib's mean-value inequality on the convex square: `|f z − f z₀| ≤ M |z − z₀|`. -/
theorem box_mvt_lipschitz (hr : 0 ≤ r) (Hder : ∀ u, inbox z0 r u → HasDerivAt f (fd u) u)
    (Hbd : ∀ u, inbox z0 r u → ‖fd u‖ ≤ M) (z : ℂ) (hz : inbox z0 r z) :
    ‖f z - f z0‖ ≤ M * ‖z - z0‖ := by
  have hz0 : inbox z0 r z0 := by simp [inbox, hr]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := {u | inbox z0 r u})
    (fun u hu => (Hder u hu).hasDerivWithinAt) Hbd (convex_inbox z0 r) hz0 hz

/-- Sharp bound (beyond Rocq): `|f z − f z₀| ≤ √2·M·r` on the square. -/
theorem box_mvt_sharp (hr : 0 ≤ r) (HM : 0 ≤ M)
    (Hder : ∀ u, inbox z0 r u → HasDerivAt f (fd u) u)
    (Hbd : ∀ u, inbox z0 r u → ‖fd u‖ ≤ M) (z : ℂ) (hz : inbox z0 r z) :
    ‖f z - f z0‖ ≤ √2 * M * r := by
  have h1 := box_mvt_lipschitz hr Hder Hbd z hz
  have h2 : ‖z - z0‖ ≤ √2 * r := by
    refine (norm_le_sqrt_two_mul_max _).trans ?_
    gcongr
    simp only [sub_re, sub_im]
    exact max_le hz.1 hz.2
  calc ‖f z - f z0‖ ≤ M * ‖z - z0‖ := h1
    _ ≤ M * (√2 * r) := by gcongr
    _ = √2 * M * r := by ring

/-- ORACLE: spectral-theory/CSquareNoZero.v : box_mvt.
`|f z − f z₀| ≤ 4Mr` on the square (L-shaped path; sharp form `box_mvt_sharp`). -/
theorem box_mvt (HM : 0 ≤ M) (Hder : ∀ u, inbox z0 r u → HasDerivAt f (fd u) u)
    (Hbd : ∀ u, inbox z0 r u → ‖fd u‖ ≤ M) (z : ℂ) (hz : inbox z0 r z) :
    ‖f z - f z0‖ ≤ 4 * M * r := by
  obtain ⟨hx, hy⟩ := hz
  have hx' := abs_le_inv _ _ hx
  have hy' := abs_le_inv _ _ hy
  set c : ℂ := ⟨z.re, z0.im⟩
  have hz_eq : z = ⟨z.re, z.im⟩ := rfl
  have hz0_eq : z0 = ⟨z0.re, z0.im⟩ := rfl
  have hin : ∀ x y, |x - z0.re| ≤ r → |y - z0.im| ≤ r → inbox z0 r ⟨x, y⟩ :=
    fun x y hx hy => inbox_mk z0 r x y hx hy
  have hr0 : |z0.im - z0.im| ≤ r := by rw [sub_self, abs_zero]; linarith [abs_nonneg (z.re - z0.re)]
  -- leg 1: horizontal from z₀ to c
  have hleg1 : ‖f c - f z0‖ ≤ 2 * r * M := by
    rcases le_total z0.re z.re with hle | hle
    · have H := horiz_mvt f fd z0.re z.re z0.im M hle HM
        (fun x hx => Hder _ (hin _ _ (abs_le.2 ⟨by linarith, by linarith⟩) hr0))
        (fun x hx => Hbd _ (hin _ _ (abs_le.2 ⟨by linarith, by linarith⟩) hr0))
      rw [← hz0_eq] at H
      nlinarith
    · have H := horiz_mvt f fd z.re z0.re z0.im M hle HM
        (fun x hx => Hder _ (hin _ _ (abs_le.2 ⟨by linarith, by linarith⟩) hr0))
        (fun x hx => Hbd _ (hin _ _ (abs_le.2 ⟨by linarith, by linarith⟩) hr0))
      rw [← hz0_eq, ← norm_neg, neg_sub] at H
      nlinarith
  -- leg 2: vertical from c to z
  have hleg2 : ‖f z - f c‖ ≤ 2 * r * M := by
    rcases le_total z0.im z.im with hle | hle
    · have H := vert_mvt f fd z0.im z.im z.re M hle HM
        (fun y hy => Hder _ (hin _ _ hx (abs_le.2 ⟨by linarith, by linarith⟩)))
        (fun y hy => Hbd _ (hin _ _ hx (abs_le.2 ⟨by linarith, by linarith⟩)))
      rw [← hz_eq] at H
      nlinarith
    · have H := vert_mvt f fd z.im z0.im z.re M hle HM
        (fun y hy => Hder _ (hin _ _ hx (abs_le.2 ⟨by linarith, by linarith⟩)))
        (fun y hy => Hbd _ (hin _ _ hx (abs_le.2 ⟨by linarith, by linarith⟩)))
      rw [← hz_eq, ← norm_neg, neg_sub] at H
      nlinarith
  calc ‖f z - f z0‖ = ‖(f z - f c) + (f c - f z0)‖ := by ring_nf
    _ ≤ ‖f z - f c‖ + ‖f c - f z0‖ := norm_add_le _ _
    _ ≤ 4 * M * r := by linarith

/-- ORACLE: spectral-theory/CSquareNoZero.v : square_no_zero.
`4Mr < |f z₀|` ⟹ `f` has no zero in the square. -/
theorem square_no_zero (HM : 0 ≤ M) (Hder : ∀ u, inbox z0 r u → HasDerivAt f (fd u) u)
    (Hbd : ∀ u, inbox z0 r u → ‖fd u‖ ≤ M) (Hgap : 4 * M * r < ‖f z0‖) (z : ℂ)
    (hz : inbox z0 r z) : f z ≠ 0 := by
  intro hc
  have hb := box_mvt HM Hder Hbd z hz
  rw [hc, zero_sub, norm_neg] at hb
  linarith

/-- Sharp form (beyond Rocq): `√2·M·r < |f z₀|` already clears the square. -/
theorem square_no_zero_sharp (hr : 0 ≤ r) (HM : 0 ≤ M)
    (Hder : ∀ u, inbox z0 r u → HasDerivAt f (fd u) u)
    (Hbd : ∀ u, inbox z0 r u → ‖fd u‖ ≤ M) (Hgap : √2 * M * r < ‖f z0‖) (z : ℂ)
    (hz : inbox z0 r z) : f z ≠ 0 := by
  intro hc
  have hb := box_mvt_sharp hr HM Hder Hbd z hz
  rw [hc, zero_sub, norm_neg] at hb
  linarith

end Square

end TDLean.Spectral.CSquareNoZero
