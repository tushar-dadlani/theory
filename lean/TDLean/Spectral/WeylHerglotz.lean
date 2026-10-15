/-
  TDLean.Spectral.WeylHerglotz

  ORACLE: spectral-theory/WeylHerglotz.v

  WHAT THE ROCQ FILE PROVES. Mapping properties of the Cayley map
  `cayley z = (z − i)/(z + i)` (`SelfAdjointExtension.cayley`, `normSq = Cnorm2`):
  `z + i ≠ 0` when `Im z ≠ −1` (`z_plus_i_ne`); `Im z > 0 → |cayley z|² < 1`
  (`cayley_herglotz`); `Im z < 0`, `Im z ≠ −1 → |cayley z|² > 1` (`cayley_herglotz_lower`);
  `icayley ∘ cayley = id` on `ℝ` (`icayley_cayley`) and `cayley ∘ icayley = id` on `U1 \ {1}`
  (`cayley_icayley`); `cayley` is injective on `ℝ` (`cayley_RtoC_inj`), onto `U1 \ {1}` with
  real preimage `ext_point u` (`cayley_surj_unit`), packaged as `phase_ordinate_bijection`.
  All 8 Rocq results are ported with their names.

  WHAT IT DOES NOT PROVE. No Herglotz (Nevanlinna) function and no Weyl function of an operator
  appear: the "Herglotz dichotomy" is the classical fact that the Cayley map sends the upper
  half-plane into the unit disc, the real line onto the circle minus `1`, and the lower
  half-plane (minus the pole) outside the disc. Nothing here concerns `ζ` or `Ξ`.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `icayley_cayley` and the bijection are `SelfAdjointExtension.icayley_cayley` and
    `SelfAdjointExtension.cayleyEquiv : ℝ ≃ {u // U1 u ∧ u ≠ 1}` (`cayleyEquiv_apply`).
  * `upperDiscEquiv : {z : ℂ // 0 < z.im} ≃ Metric.ball (0 : ℂ) 1`: the Cayley map is a
    bijection of the upper half-plane onto the open unit disc, inverse `icayley`
    (`icayley_im_pos`: `Im icayley u > 0` for `|u| < 1`).
  * `cayley_herglotz_norm`: the same as `‖cayley z‖ < 1`.

  FINDINGS.
  * `cayley_herglotz_lower`'s hypothesis `Im z ≠ −1` is stronger than needed: only the pole
    `z = −i` must be excluded (`cayley_herglotz_lower'`). At `z = −i` the claim is false
    (`cayley (−i) = 0` since `0⁻¹ = 0`; `cayley_neg_I`).
  * `cayley_icayley`'s hypothesis `U1 u` is unnecessary (`u ≠ 1` suffices).
  * The names ("Herglotz", "Weyl") describe an interpretation; the content is Möbius algebra.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SelfAdjointExtension

namespace TDLean.Spectral.WeylHerglotz

open Complex
open TDLean.Spectral.SelfAdjointExtension (cayley icayley U1 ext_point cayley_maps_unit
  cayley_ne_one icayley_is_real_point cayleyEquiv ofReal_add_I_ne_zero)

/-! ## A. Herglotz / Nevanlinna dichotomy of the Cayley map -/

/-- ORACLE: spectral-theory/WeylHerglotz.v : z_plus_i_ne. `Im z ≠ −1 → z + i ≠ 0`. -/
theorem z_plus_i_ne (z : ℂ) (hz : z.im ≠ -1) : z + I ≠ 0 := by
  intro h; apply hz
  have := congrArg Complex.im h; simp at this; linarith

/-- `normSq (z − i) = normSq (z + i) − 4 Im z`. -/
theorem normSq_sub_I (z : ℂ) : normSq (z - I) = normSq (z + I) - 4 * z.im := by
  simp only [normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im]; ring

/-- `normSq (cayley z) = (normSq (z + i) − 4 Im z) / normSq (z + i)`. -/
theorem normSq_cayley (z : ℂ) :
    normSq (cayley z) = (normSq (z + I) - 4 * z.im) / normSq (z + I) := by
  rw [cayley, normSq_div, normSq_sub_I]

/-- ORACLE: spectral-theory/WeylHerglotz.v : cayley_herglotz.
`Im z > 0 → |cayley z|² < 1` (upper half-plane into the unit disc). -/
theorem cayley_herglotz (z : ℂ) (hz : 0 < z.im) : normSq (cayley z) < 1 := by
  have hzi : z + I ≠ 0 := z_plus_i_ne z (by linarith)
  have hpos : 0 < normSq (z + I) := normSq_pos.2 hzi
  rw [normSq_cayley z, div_lt_one hpos]; linarith

/-- `cayley_herglotz` with the norm: `‖cayley z‖ < 1`. -/
theorem cayley_herglotz_norm (z : ℂ) (hz : 0 < z.im) : ‖cayley z‖ < 1 := by
  have h := cayley_herglotz z hz
  rw [← Complex.sq_norm] at h
  nlinarith [norm_nonneg (cayley z)]

/-- **Honest form.** `Im z < 0`, `z ≠ −i → |cayley z|² > 1`. -/
theorem cayley_herglotz_lower' (z : ℂ) (hz : z.im < 0) (hne : z ≠ -I) :
    1 < normSq (cayley z) := by
  have hzi : z + I ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_left h)
  have hpos : 0 < normSq (z + I) := normSq_pos.2 hzi
  rw [normSq_cayley z, one_lt_div hpos]; linarith

/-- ORACLE: spectral-theory/WeylHerglotz.v : cayley_herglotz_lower.
`Im z < 0`, `Im z ≠ −1 → |cayley z|² > 1` (lower half-plane outside the disc). The hypothesis
`Im z ≠ −1` is stronger than needed (`cayley_herglotz_lower'`). -/
theorem cayley_herglotz_lower (z : ℂ) (hz : z.im < 0) (hz1 : z.im ≠ -1) :
    1 < normSq (cayley z) :=
  cayley_herglotz_lower' z hz fun h => hz1 (by rw [h]; simp)

/-- At the pole `z = −i`, `cayley (−i) = 0` (`0⁻¹ = 0`): the lower-half-plane claim fails
there, so some exclusion is needed. -/
theorem cayley_neg_I : cayley (-I) = 0 := by simp [cayley]

/-! ## B. Round-trips -/

/-- ORACLE: spectral-theory/WeylHerglotz.v : icayley_cayley.
`icayley (cayley t) = t` on `ℝ` (= `SelfAdjointExtension.icayley_cayley`). -/
theorem icayley_cayley (t : ℝ) : icayley (cayley t) = t :=
  SelfAdjointExtension.icayley_cayley t

/-- ORACLE: spectral-theory/WeylHerglotz.v : cayley_icayley.
`cayley (icayley u) = u` on `U1 \ {1}`; the hypothesis `U1 u` is unused. -/
theorem cayley_icayley (u : ℂ) (_hU : U1 u) (hne : u ≠ 1) : cayley (icayley u) = u :=
  SelfAdjointExtension.cayley_icayley u hne

/-! ## C. Bijection `ℝ ↔ U1 \ {1}` -/

/-- ORACLE: spectral-theory/WeylHerglotz.v : cayley_RtoC_inj. -/
theorem cayley_RtoC_inj (t1 t2 : ℝ) (h : cayley t1 = cayley t2) : t1 = t2 := by
  have := congrArg icayley h
  rw [icayley_cayley, icayley_cayley] at this
  exact_mod_cast this

/-- ORACLE: spectral-theory/WeylHerglotz.v : cayley_surj_unit.
Every `u ∈ U1 \ {1}` is `cayley (ext_point u)`. -/
theorem cayley_surj_unit (u : ℂ) (hU : U1 u) (hne : u ≠ 1) : cayley (ext_point u) = u := by
  rw [← icayley_is_real_point u hU hne]; exact cayley_icayley u hU hne

/-- ORACLE: spectral-theory/WeylHerglotz.v : phase_ordinate_bijection. -/
theorem phase_ordinate_bijection (u : ℂ) (hU : U1 u) (hne : u ≠ 1) :
    cayley (ext_point u) = u ∧ ∀ t : ℝ, cayley t = u → t = ext_point u :=
  ⟨cayley_surj_unit u hU hne, fun t ht =>
    cayley_RtoC_inj _ _ (by rw [ht, cayley_surj_unit u hU hne])⟩

/-- The packaged bijection is `SelfAdjointExtension.cayleyEquiv`. -/
theorem cayleyEquiv_apply (t : ℝ) : (cayleyEquiv t : ℂ) = cayley t := rfl

/-! ## D. Beyond Rocq: upper half-plane ≃ open unit disc -/

/-- `Im (icayley u) = (1 − |u|²)/|1 − u|²`. -/
theorem icayley_im (u : ℂ) : (icayley u).im = (1 - normSq u) / normSq (1 - u) := by
  rw [icayley, div_im]
  simp only [mul_re, mul_im, I_re, I_im, add_re, add_im, one_re, one_im, sub_re, sub_im]
  rw [normSq_apply u, normSq_apply (1 - u)]
  simp only [sub_re, sub_im, one_re, one_im]
  rw [div_sub_div_same]; congr 1; ring

/-- For `|u| < 1`, `Im (icayley u) > 0`. -/
theorem icayley_im_pos (u : ℂ) (hu : normSq u < 1) : 0 < (icayley u).im := by
  have hne : 1 - u ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [← h] at hu; simp at hu
  rw [icayley_im]; exact div_pos (by linarith) (normSq_pos.2 hne)

theorem normSq_lt_one_iff (u : ℂ) : normSq u < 1 ↔ u ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, ← Complex.sq_norm]
  constructor
  · intro h; nlinarith [norm_nonneg u]
  · intro h; nlinarith [norm_nonneg u]

/-- **Beyond Rocq.** The Cayley map is a bijection of the upper half-plane onto the open unit
disc, with inverse `icayley`. -/
noncomputable def upperDiscEquiv : {z : ℂ // 0 < z.im} ≃ Metric.ball (0 : ℂ) 1 where
  toFun z := ⟨cayley z.1, (normSq_lt_one_iff _).1 (cayley_herglotz z.1 z.2)⟩
  invFun u := ⟨icayley u.1, icayley_im_pos u.1 ((normSq_lt_one_iff _).2 u.2)⟩
  left_inv z := by
    obtain ⟨z, hz⟩ := z
    apply Subtype.ext
    have hzi : z + I ≠ 0 := z_plus_i_ne z (by linarith)
    change icayley (cayley z) = z
    unfold icayley cayley
    have h1 : 1 - (z - I) / (z + I) = 2 * I / (z + I) := by field_simp; ring
    have h2 : 1 + (z - I) / (z + I) = 2 * z / (z + I) := by field_simp; ring
    rw [h1, h2]; field_simp
  right_inv u := by
    obtain ⟨u, hu⟩ := u
    apply Subtype.ext
    have hu' := (normSq_lt_one_iff u).2 hu
    have hne : u ≠ 1 := by rintro rfl; simp at hu'
    exact SelfAdjointExtension.cayley_icayley u hne

end TDLean.Spectral.WeylHerglotz
