/-
  TDLean.Spectral.SelfAdjointExtension

  ORACLE: spectral-theory/SelfAdjointExtension.v

  WHAT THE ROCQ FILE PROVES. Möbius algebra in `ℂ` (Rocq's record `C`, here mathlib's `ℂ`:
  `Ci = I`, `Cnorm2 = Complex.normSq`). `normSq I = 1`, `normSq` is multiplicative and inverts
  under `⁻¹` (`Ci_norm2`, `Cnorm2_mul`, `Cnorm2_inv`). The Cayley map
  `cayley z = (z − i)/(z + i)` sends `ℝ` into the unit circle `U1` (`cayley_maps_unit`); its
  inverse `icayley u = i(1 + u)/(1 − u)` is real on `U1 \ {1}` (`one_minus_u_norm`,
  `icayley_real`, `icayley_is_real_point`, `extension_spectrum_real`). For a phase sequence
  `u`, `zord_of_phase u n = Re (icayley (u n))`; `Hdil (zord_of_phase u)` is diagonal
  (`Hdil_phase_eigen`, an instance of `BerryKeatingDilation.Hdil_eigen`), and on unit phases
  `≠ 1` `icayley (u n) = zord_of_phase u n` (`zord_of_phase_derived_real`). It defines
  `hp_target_via_extension : Prop` (kept as a `def`; not proved). All 11 Rocq results are
  ported with their names.

  WHAT IT DOES NOT PROVE. No operator is constructed whose self-adjoint extensions, deficiency
  indices or boundary triple appear: "self-adjoint extension" names a unit complex number,
  and "its real spectral point" is the inverse Cayley transform of that number. Nothing is
  proved about the zeros of `ξ`.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `cayleyEquiv : ℝ ≃ {u : ℂ // U1 u ∧ u ≠ 1}`: Cayley is a bijection of `ℝ` onto the
    punctured unit circle, with inverse `ext_point` (`ext_point_cayley`, `cayley_icayley`).
  * `hp_target_via_extension_iff`: `hp_target_via_extension ↔ BerryKeatingDilation.
    hilbert_polya_target ↔ ∃ t, xir t = 0`. Every real sequence is `zord_of_phase` of unit
    phases `≠ 1` (namely `cayley ∘ zord`), so the "extension" layer adds no constraint.

  FINDINGS.
  * `Cnorm2_inv`'s hypothesis `b ≠ 0` is unnecessary (`Complex.normSq_inv`); so is
    `icayley_real`'s `u ≠ 1` (`icayley 1 = 0`, since `(0 : ℂ)⁻¹ = 0`).
  * `extension_spectrum_real` and `zord_of_phase_derived_real` ("reality DERIVED, not
    inserted") are the elementary fact `icayley (U1 \ {1}) ⊆ ℝ`; since `cayley` maps `ℝ` onto
    `U1 \ {1}`, choosing a unit phase is the same as choosing a real number. Reality is not
    derived from any operator.
  * `hp_target_via_extension` is not a Hilbert–Pólya statement: it is equivalent to the
    existence of one real zero of `Ξ` (`hp_target_via_extension_iff`), which is not proved
    here (it is kept as a `def … : Prop`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.BerryKeatingDilation

namespace TDLean.Spectral.SelfAdjointExtension

open Complex
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.CoherenceSingularity (crit xir)
open TDLean.Spectral.BerryKeatingDilation (Hdil spec Bxi hilbert_polya_target)
open TDLean.Spectral.Ell2Basis (e)

/-- ORACLE (definition): spectral-theory/SelfAdjointExtension.v : Ci. The imaginary unit. -/
abbrev Ci : ℂ := I

/-- ORACLE: spectral-theory/SelfAdjointExtension.v : Ci_norm2. `normSq i = 1`. -/
theorem Ci_norm2 : normSq Ci = 1 := normSq_I

/-- ORACLE: spectral-theory/SelfAdjointExtension.v : Cnorm2_mul. -/
theorem Cnorm2_mul (a b : ℂ) : normSq (a * b) = normSq a * normSq b := normSq_mul a b

/-- ORACLE: spectral-theory/SelfAdjointExtension.v : Cnorm2_inv. The hypothesis `b ≠ 0` is
unused (`Cnorm2_inv'`). -/
theorem Cnorm2_inv (b : ℂ) (_hb : b ≠ 0) : normSq b⁻¹ = (normSq b)⁻¹ := normSq_inv b

/-- `Cnorm2_inv` without hypothesis (`(0 : ℂ)⁻¹ = 0`). -/
theorem Cnorm2_inv' (b : ℂ) : normSq b⁻¹ = (normSq b)⁻¹ := normSq_inv b

/-! ## A. The Cayley transform -/

/-- ORACLE (definition): spectral-theory/SelfAdjointExtension.v : cayley.
`c(z) = (z − i)/(z + i)`. -/
noncomputable def cayley (z : ℂ) : ℂ := (z - I) / (z + I)

/-- ORACLE (definition): spectral-theory/SelfAdjointExtension.v : U1.
The unit circle `normSq u = 1`. -/
def U1 (u : ℂ) : Prop := normSq u = 1

theorem U1_iff (u : ℂ) : U1 u ↔ ‖u‖ = 1 := by
  rw [U1, ← Complex.sq_norm, pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero]

theorem ofReal_add_I_ne_zero (x : ℝ) : (x : ℂ) + I ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this

/-- ORACLE: spectral-theory/SelfAdjointExtension.v : cayley_maps_unit.
`|c(x)| = 1` for real `x`. -/
theorem cayley_maps_unit (x : ℝ) : U1 (cayley x) := by
  have hd := ofReal_add_I_ne_zero x
  unfold U1 cayley
  rw [normSq_div, div_eq_one_iff_eq (normSq_eq_zero.not.2 hd)]
  simp [normSq_apply]

/-- `c(x) ≠ 1` for real `x`. -/
theorem cayley_ne_one (x : ℝ) : cayley x ≠ 1 := by
  have hd := ofReal_add_I_ne_zero x
  unfold cayley; rw [Ne, div_eq_one_iff_eq hd]
  intro h; have := congrArg Complex.im h; simp at this; norm_num at this

/-! ## B. The inverse Cayley transform -/

/-- ORACLE (definition): spectral-theory/SelfAdjointExtension.v : icayley.
`i(1 + u)/(1 − u)`. -/
noncomputable def icayley (u : ℂ) : ℂ := I * (1 + u) / (1 - u)

/-- ORACLE: spectral-theory/SelfAdjointExtension.v : one_minus_u_norm.
On `U1`, `|1 − u|² ≠ 0` unless `u = 1`. -/
theorem one_minus_u_norm (u : ℂ) (_hU : U1 u) (hne : u ≠ 1) :
    (1 - u.re) * (1 - u.re) + (0 - u.im) * (0 - u.im) ≠ 0 := by
  intro h
  apply hne
  have h1 : u.re = 1 := by nlinarith
  have h2 : u.im = 0 := by nlinarith
  exact Complex.ext h1 h2

/-- ORACLE: spectral-theory/SelfAdjointExtension.v : icayley_real.
`Im (icayley u) = 0` for `|u| = 1`, `u ≠ 1`. The hypothesis `u ≠ 1` is unused: `icayley 1 = 0`
since `(0 : ℂ)⁻¹ = 0` (as for Rocq's `Cinv`). -/
theorem icayley_real (u : ℂ) (hU : U1 u) (_hne : u ≠ 1) : (icayley u).im = 0 := by
  unfold U1 at hU
  rw [normSq_apply] at hU
  unfold icayley
  rw [Complex.div_im]
  simp only [mul_re, mul_im, I_re, I_im, add_re, add_im, one_re, one_im, sub_re, sub_im]
  rw [normSq_apply]
  simp only [sub_re, sub_im, one_re, one_im]
  rw [div_sub_div_same]
  rw [div_eq_zero_iff]; left
  linear_combination (-1 : ℝ) * hU

/-- ORACLE (definition): spectral-theory/SelfAdjointExtension.v : ext_point.
`Re (icayley u)`. -/
noncomputable def ext_point (u : ℂ) : ℝ := (icayley u).re

/-- ORACLE: spectral-theory/SelfAdjointExtension.v : icayley_is_real_point.
On `U1 \ {1}`, `icayley u = ext_point u` (a real number). -/
theorem icayley_is_real_point (u : ℂ) (hU : U1 u) (hne : u ≠ 1) :
    icayley u = (ext_point u : ℂ) :=
  Complex.ext (by simp [ext_point]) (by simp [icayley_real u hU hne])

/-- ORACLE: spectral-theory/SelfAdjointExtension.v : extension_spectrum_real.
On `U1 \ {1}`, `icayley u` is real. (Möbius algebra; no operator is involved.) -/
theorem extension_spectrum_real (u : ℂ) (hU : U1 u) (hne : u ≠ 1) :
    ∃ r : ℝ, icayley u = (r : ℂ) :=
  ⟨ext_point u, icayley_is_real_point u hU hne⟩

/-- **Beyond Rocq.** `icayley ∘ cayley = id` on `ℝ`. -/
theorem icayley_cayley (x : ℝ) : icayley (cayley x) = x := by
  have hd := ofReal_add_I_ne_zero x
  unfold icayley cayley
  have h1 : 1 - ((x : ℂ) - I) / ((x : ℂ) + I) = 2 * I / ((x : ℂ) + I) := by
    field_simp; ring
  have h2 : 1 + ((x : ℂ) - I) / ((x : ℂ) + I) = 2 * x / ((x : ℂ) + I) := by
    field_simp; ring
  rw [h1, h2]
  field_simp

/-- **Beyond Rocq.** `ext_point (cayley x) = x`. -/
theorem ext_point_cayley (x : ℝ) : ext_point (cayley x) = x := by
  simp [ext_point, icayley_cayley]

/-- **Beyond Rocq.** `cayley ∘ icayley = id` off `u = 1`. -/
theorem cayley_icayley (u : ℂ) (hne : u ≠ 1) : cayley (icayley u) = u := by
  have h1 : (1 : ℂ) - u ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  unfold cayley icayley
  have hn : I * (1 + u) / (1 - u) - I = 2 * I * u / (1 - u) := by field_simp; ring
  have hd : I * (1 + u) / (1 - u) + I = 2 * I / (1 - u) := by field_simp; ring
  rw [hn, hd]
  field_simp

/-- **Beyond Rocq.** The Cayley transform is a bijection `ℝ ≃ U1 \ {1}`, inverse `ext_point`. -/
noncomputable def cayleyEquiv : ℝ ≃ {u : ℂ // U1 u ∧ u ≠ 1} where
  toFun x := ⟨cayley x, cayley_maps_unit x, cayley_ne_one x⟩
  invFun u := ext_point u.1
  left_inv x := ext_point_cayley x
  right_inv u := by
    obtain ⟨u, hU, hne⟩ := u
    apply Subtype.ext
    change cayley (ext_point u : ℂ) = u
    rw [← icayley_is_real_point u hU hne, cayley_icayley u hne]

/-! ## C. Extension-derived ordinates -/

/-- ORACLE (definition): spectral-theory/SelfAdjointExtension.v : zord_of_phase. -/
noncomputable def zord_of_phase (u : ℕ → ℂ) (n : ℕ) : ℝ := ext_point (u n)

/-- ORACLE: spectral-theory/SelfAdjointExtension.v : Hdil_phase_eigen.
`Hdil (zord_of_phase u) (e n) = zord_of_phase u n · e n` (true for every `zord`). -/
theorem Hdil_phase_eigen (u : ℕ → ℂ) (n m : ℕ) :
    Hdil (zord_of_phase u) (e n) m = zord_of_phase u n * e n m :=
  BerryKeatingDilation.Hdil_eigen _ n m

/-- ORACLE: spectral-theory/SelfAdjointExtension.v : zord_of_phase_derived_real. -/
theorem zord_of_phase_derived_real (u : ℕ → ℂ) (hU : ∀ n, U1 (u n)) (hne : ∀ n, u n ≠ 1)
    (n : ℕ) : icayley (u n) = (zord_of_phase u n : ℂ) :=
  icayley_is_real_point (u n) (hU n) (hne n)

/-- **Beyond Rocq.** Every real sequence is `zord_of_phase` of unit phases `≠ 1`. -/
theorem zord_of_phase_surj (zord : ℕ → ℝ) :
    zord_of_phase (fun n => cayley (zord n)) = zord ∧
      (∀ n, U1 (cayley (zord n))) ∧ ∀ n, cayley (zord n) ≠ 1 :=
  ⟨funext fun n => ext_point_cayley (zord n), fun _ => cayley_maps_unit _,
    fun _ => cayley_ne_one _⟩

/-! ## D. The "Hilbert–Pólya target via extension" -/

/-- ORACLE (definition): spectral-theory/SelfAdjointExtension.v : hp_target_via_extension.
Unit phases `≠ 1` whose ordinates are real zeros of `Ξ` reaching every zero of `XiC` on
`Re z = ½`. Not proved; equivalent to `∃ t, xir t = 0` (`hp_target_via_extension_iff`). -/
def hp_target_via_extension : Prop :=
  ∃ u : ℕ → ℂ, (∀ n, U1 (u n)) ∧ (∀ n, u n ≠ 1) ∧
    (∀ n, spec Bxi (zord_of_phase u n)) ∧
    ∀ z : ℂ, XiC z = 0 → z.re = 2⁻¹ → ∃ n, z = crit (zord_of_phase u n)

/-- **Beyond Rocq.** `hp_target_via_extension` is exactly `BerryKeatingDilation`'s
`hilbert_polya_target`: the phase layer adds nothing. -/
theorem hp_target_via_extension_iff_hilbert_polya_target :
    hp_target_via_extension ↔ hilbert_polya_target := by
  constructor
  · rintro ⟨u, -, -, hs, hz⟩
    exact ⟨zord_of_phase u, hs, hz⟩
  · rintro ⟨zord, hs, hz⟩
    obtain ⟨he, hU, hne⟩ := zord_of_phase_surj zord
    exact ⟨fun n => cayley (zord n), hU, hne, by rw [he]; exact hs, by rw [he]; exact hz⟩

/-- **Beyond Rocq.** `hp_target_via_extension ↔ ∃ t, Ξ(t) = 0` (one real zero of `Ξ`). -/
theorem hp_target_via_extension_iff : hp_target_via_extension ↔ ∃ t : ℝ, xir t = 0 :=
  hp_target_via_extension_iff_hilbert_polya_target.trans
    BerryKeatingDilation.hilbert_polya_target_iff

end TDLean.Spectral.SelfAdjointExtension
