/-
  TDLean.Spectral.Holomorphic

  ORACLE: spectral-theory/Holomorphic.v

  What the Rocq file proves. It defines the complex derivative in o(h) form,
      `is_Cderiv F z d := ∀ eps > 0, ∃ del > 0, ∀ h, Cmod h < del →
                            Cmod (F (z+h) - F z - d*h) ≤ eps * Cmod h`,
  and `HolomorphicOn F U := ∀ z, U z → ∃ d, is_Cderiv F z d`, and proves the closure
  rules: constants, identity, `+`, `-`, negation, precomposition with an affine map
  `w ↦ a w + b`, and the product of an affine factor with a differentiable factor.

  mathlib identification.
  * `is_CderivC` is the literal transcription over the record `C`; `is_CderivC_iff` moves it
    to `ℂ` through `toComplex` (the transcription `is_Cderiv` over `ℂ`).
  * `is_Cderiv_iff_hasDerivAt : is_Cderiv F z d ↔ HasDerivAt F d z` -- **exact**. The Coq
    predicate is precisely the ε-δ unfolding of `(fun h ↦ F (z+h) - F z - h•d) =o[𝓝 0] id`
    (`hasDerivAt_iff_isLittleO_nhds_zero`), with `≤ eps·|h|` matching `isLittleO_iff`.
  * `HolomorphicOn_iff : HolomorphicOn F U ↔ ∀ z ∈ U, DifferentiableAt ℂ F z` -- exact.
    It is *not* mathlib's `DifferentiableOn` (a derivative *within* `U`); the two agree
    when `U` is open (`HolomorphicOn_iff_differentiableOn`). For non-open `U` the Coq
    notion is stronger (it demands a full two-sided complex derivative at every point).
  The rules are restated with `HasDerivAt` (the mathlib object) and proved from mathlib's
  calculus.

  Findings. None. The derivative is genuinely the complex (two-dimensional) derivative,
  not a derivative along real directions.
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.Cmodulus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

namespace TDLean.Spectral.Holomorphic

open TDLean.Spectral.ComplexField TDLean.Spectral.Cmodulus Filter Topology

/-- ORACLE: spectral-theory/Holomorphic.v : is_Cderiv. Literal transcription over `C`. -/
def is_CderivC (F : C → C) (z d : C) : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ del : ℝ, 0 < del ∧ ∀ h, Cmod h < del →
    Cmod (Cminus (Cminus (F (Cadd z h)) (F z)) (Cmul d h)) ≤ eps * Cmod h

/-- `is_Cderiv` transcribed over `ℂ` (`Cmod ↦ ‖·‖`, `Cadd ↦ +`, …). -/
def is_Cderiv (F : ℂ → ℂ) (z d : ℂ) : Prop :=
  ∀ eps : ℝ, 0 < eps → ∃ del : ℝ, 0 < del ∧ ∀ h : ℂ, ‖h‖ < del →
    ‖F (z + h) - F z - d * h‖ ≤ eps * ‖h‖

/-- The function on `ℂ` induced by `F : C → C` through `toComplex`. -/
noncomputable def lift (F : C → C) : ℂ → ℂ := fun w => toComplex (F (toComplex.symm w))

/-- Bridge `C → ℂ`: the record transcription is the `ℂ` transcription of the lift. Exact. -/
theorem is_CderivC_iff (F : C → C) (z d : C) :
    is_CderivC F z d ↔ is_Cderiv (lift F) (toComplex z) (toComplex d) := by
  unfold is_CderivC is_Cderiv lift
  refine forall_congr' fun eps => imp_congr_right fun _ => exists_congr fun del =>
    and_congr_right fun _ => ?_
  rw [toComplex.surjective.forall]
  refine forall_congr' fun h => ?_
  simp only [Cmod_eq_norm, toComplex_Cminus, toComplex_Cmul, RingEquiv.symm_apply_apply,
    ← map_add, Cadd_eq]

/-- Bridge `ℂ → mathlib`: `is_Cderiv F z d ↔ HasDerivAt F d z`. Exact. -/
theorem is_Cderiv_iff_hasDerivAt (F : ℂ → ℂ) (z d : ℂ) :
    is_Cderiv F z d ↔ HasDerivAt F d z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  unfold is_Cderiv
  refine forall_congr' fun eps => imp_congr_right fun _ => ?_
  rw [Metric.eventually_nhds_iff]
  simp only [dist_zero_right, smul_eq_mul, mul_comm d]

/-- Bridge for the record transcription, end to end. -/
theorem is_CderivC_iff_hasDerivAt (F : C → C) (z d : C) :
    is_CderivC F z d ↔ HasDerivAt (lift F) (toComplex d) (toComplex z) := by
  rw [is_CderivC_iff, is_Cderiv_iff_hasDerivAt]

/-- ORACLE: spectral-theory/Holomorphic.v : HolomorphicOn. Transcribed over `ℂ`. -/
def HolomorphicOn (F : ℂ → ℂ) (U : ℂ → Prop) : Prop := ∀ z, U z → ∃ d, is_Cderiv F z d

/-- Bridge: `HolomorphicOn` is pointwise complex differentiability on `U`. Exact. -/
theorem HolomorphicOn_iff (F : ℂ → ℂ) (U : ℂ → Prop) :
    HolomorphicOn F U ↔ ∀ z, U z → DifferentiableAt ℂ F z := by
  simp only [HolomorphicOn, is_Cderiv_iff_hasDerivAt]
  exact forall₂_congr fun z _ => ⟨fun ⟨d, hd⟩ => hd.differentiableAt,
    fun h => ⟨_, h.hasDerivAt⟩⟩

/-- Bridge: on an open set, `HolomorphicOn` is mathlib's `DifferentiableOn`. -/
theorem HolomorphicOn_iff_differentiableOn (F : ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U) :
    HolomorphicOn F (· ∈ U) ↔ DifferentiableOn ℂ F U := by
  rw [HolomorphicOn_iff]
  exact ⟨fun h z hz => (h z hz).differentiableWithinAt,
    fun h z hz => h.differentiableAt (hU.mem_nhds hz)⟩

/-- ORACLE: spectral-theory/Holomorphic.v : Cmod_C0. -/
theorem Cmod_C0 : ‖(0 : ℂ)‖ = 0 := norm_zero

/-- ORACLE: spectral-theory/Holomorphic.v : Cderiv_const. -/
theorem Cderiv_const (c z : ℂ) : HasDerivAt (fun _ => c) 0 z := hasDerivAt_const z c

/-- ORACLE: spectral-theory/Holomorphic.v : Cderiv_id. -/
theorem Cderiv_id (z : ℂ) : HasDerivAt (fun w => w) 1 z := hasDerivAt_id' z

/-- ORACLE: spectral-theory/Holomorphic.v : Cderiv_add. -/
theorem Cderiv_add {F G : ℂ → ℂ} {z dF dG : ℂ} (hF : HasDerivAt F dF z)
    (hG : HasDerivAt G dG z) : HasDerivAt (fun w => F w + G w) (dF + dG) z := hF.add hG

/-- ORACLE: spectral-theory/Holomorphic.v : Cderiv_opp. -/
theorem Cderiv_opp {F : ℂ → ℂ} {z dF : ℂ} (hF : HasDerivAt F dF z) :
    HasDerivAt (fun w => -F w) (-dF) z := hF.neg

/-- ORACLE: spectral-theory/Holomorphic.v : Cderiv_minus. -/
theorem Cderiv_minus {F G : ℂ → ℂ} {z dF dG : ℂ} (hF : HasDerivAt F dF z)
    (hG : HasDerivAt G dG z) : HasDerivAt (fun w => F w - G w) (dF - dG) z := hF.sub hG

/-- The affine map `w ↦ a w + b` has derivative `a`. -/
theorem hasDerivAt_affine (a b z : ℂ) : HasDerivAt (fun w => a * w + b) a z := by
  simpa using ((hasDerivAt_id z).const_mul a).add_const b

/-- ORACLE: spectral-theory/Holomorphic.v : Cderiv_comp_affine. -/
theorem Cderiv_comp_affine {F : ℂ → ℂ} {a b z d : ℂ} (hF : HasDerivAt F d (a * z + b)) :
    HasDerivAt (fun w => F (a * w + b)) (a * d) z := by
  have := hF.comp z (hasDerivAt_affine a b z)
  simpa [mul_comm] using this

/-- ORACLE: spectral-theory/Holomorphic.v : Cderiv_mul_affine. -/
theorem Cderiv_mul_affine {G : ℂ → ℂ} {a b z dG : ℂ} (hG : HasDerivAt G dG z) :
    HasDerivAt (fun w => (a * w + b) * G w) (a * G z + (a * z + b) * dG) z :=
  (hasDerivAt_affine a b z).mul hG

end TDLean.Spectral.Holomorphic
