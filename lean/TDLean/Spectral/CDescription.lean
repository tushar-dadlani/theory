/-
  TDLean.Spectral.CDescription

  ORACLE: spectral-theory/CDescription.v

  What is proved. Every proposition is decidable into `Type` (`prop_dec`); a predicate on `ℝ`
  (resp. `ℂ`) with a point and at most one point yields that point as data
  (`R_definite_description`, `C_definite_description`); hence a function `ℂ → ℂ` that has a
  complex derivative everywhere has a derivative FUNCTION `Cderiv_fun F H` with
  `HasDerivAt F (Cderiv_fun F H z) z` (`Cderiv_fun_spec`), and for `F w = w²` it is `z + z`
  (`Cderiv_fun_on_sq`).

  Transcription. `is_Cderiv F z d` is `HasDerivAt F d z` (`Holomorphic.is_Cderiv_iff_hasDerivAt`),
  `C` is `ℂ` (`ComplexField.toComplex`), Coq's `{P} + {~P}` is `Decidable P`, `{x | P x}` is the
  subtype `{x // P x}`. `R_definite_description` is built, as in Rocq, from the supremum
  (mathlib's `sSup` on `ℝ`), and `C_definite_description` componentwise, as in Rocq.

  mathlib identification. The described derivative is mathlib's `deriv`:
  `Cderiv_fun F H = deriv F` (`Cderiv_fun_eq_deriv`). `R_definite_description` returns
  `sSup {x | P x}` (`R_definite_description_val`).

  Findings. The Rocq file's point is an axiom budget: description is obtained from
  `ClassicalDedekindReals.sig_forall_dec/sig_not_dec` and `classic`, without a choice axiom.
  That point does not transfer: Lean's `Classical.choice` is one of the three standard
  axioms (LEDGER §2), and in Lean both `prop_dec` (`Classical.propDecidable`) and `sSup` on
  `ℝ` use it. The mathematical content (uniqueness turns a pointwise existential into a
  function, via the supremum) is proved as stated. No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CDeriv
import TDLean.Spectral.CDerivUnique
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Real.Archimedean

namespace TDLean.Spectral.CDescription

open TDLean.Spectral.CDerivUnique

/-- ORACLE: spectral-theory/CDescription.v : prop_dec.
Every `Prop` is decidable (into `Type`); in Lean this is `Classical.propDecidable`. -/
noncomputable def prop_dec (P : Prop) : Decidable P := Classical.propDecidable P

/-- A predicate holding at `x` and at most one point is bounded above, with supremum `x`. -/
theorem sSup_of_unique {P : ℝ → Prop} {x : ℝ} (hx : P x)
    (huniq : ∀ y z, P y → P z → y = z) : sSup {y | P y} = x := by
  have : {y | P y} = {x} := by
    ext y; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    exact ⟨fun hy => huniq y x hy hx, fun h => h ▸ hx⟩
  rw [this, csSup_singleton]

/-- ORACLE: spectral-theory/CDescription.v : R_definite_description.
The witness is the supremum `sSup {x | P x}`, as in Rocq (`completeness`). -/
noncomputable def R_definite_description (P : ℝ → Prop) (hex : ∃ x, P x)
    (huniq : ∀ y z, P y → P z → y = z) : {x : ℝ // P x} :=
  ⟨sSup {y | P y}, by
    obtain ⟨x, hx⟩ := hex
    rw [sSup_of_unique hx huniq]; exact hx⟩

/-- The described real is the supremum of the predicate. -/
theorem R_definite_description_val (P : ℝ → Prop) (hex : ∃ x, P x)
    (huniq : ∀ y z, P y → P z → y = z) :
    (R_definite_description P hex huniq).1 = sSup {y | P y} := rfl

/-- ORACLE: spectral-theory/CDescription.v : C_definite_description.
Componentwise, as in Rocq: the real and imaginary parts are described separately. -/
noncomputable def C_definite_description (P : ℂ → Prop) (hex : ∃ w, P w)
    (huniq : ∀ y z, P y → P z → y = z) : {w : ℂ // P w} :=
  let hRe := R_definite_description (fun x => ∃ w, P w ∧ w.re = x)
    (by obtain ⟨w, hw⟩ := hex; exact ⟨w.re, w, hw, rfl⟩)
    (by rintro _ _ ⟨wy, hwy, rfl⟩ ⟨wz, hwz, rfl⟩; rw [huniq wy wz hwy hwz])
  let hIm := R_definite_description (fun x => ∃ w, P w ∧ w.im = x)
    (by obtain ⟨w, hw⟩ := hex; exact ⟨w.im, w, hw, rfl⟩)
    (by rintro _ _ ⟨wy, hwy, rfl⟩ ⟨wz, hwz, rfl⟩; rw [huniq wy wz hwy hwz])
  ⟨⟨hRe.1, hIm.1⟩, by
    obtain ⟨wx, hwx, hxe⟩ := hRe.2
    obtain ⟨wy, hwy, hye⟩ := hIm.2
    have : wy = wx := huniq wy wx hwy hwx
    subst this
    have : (⟨hRe.1, hIm.1⟩ : ℂ) = wy := Complex.ext (by simp [← hxe]) (by simp [← hye])
    rw [this]; exact hwy⟩

/-- ORACLE: spectral-theory/CDescription.v : Cderiv_sig.
Uniqueness of derivatives (`CDerivUnique.is_Cderiv_unique`) makes this a description. -/
noncomputable def Cderiv_sig (F : ℂ → ℂ) (H : ∀ z, ∃ d, HasDerivAt F d z) (z : ℂ) :
    {d : ℂ // HasDerivAt F d z} :=
  C_definite_description _ (H z) fun _ _ hy hw => is_Cderiv_unique hy hw

/-- ORACLE: spectral-theory/CDescription.v : Cderiv_fun. -/
noncomputable def Cderiv_fun (F : ℂ → ℂ) (H : ∀ z, ∃ d, HasDerivAt F d z) : ℂ → ℂ :=
  fun z => (Cderiv_sig F H z).1

/-- ORACLE: spectral-theory/CDescription.v : Cderiv_fun_spec. -/
theorem Cderiv_fun_spec (F : ℂ → ℂ) (H : ∀ z, ∃ d, HasDerivAt F d z) (z : ℂ) :
    HasDerivAt F (Cderiv_fun F H z) z :=
  (Cderiv_sig F H z).2

/-- The described derivative function is mathlib's `deriv`. -/
theorem Cderiv_fun_eq_deriv (F : ℂ → ℂ) (H : ∀ z, ∃ d, HasDerivAt F d z) :
    Cderiv_fun F H = deriv F :=
  funext fun z => (Cderiv_fun_spec F H z).deriv.symm

/-- ORACLE: spectral-theory/CDescription.v : sq_deriv. -/
theorem sq_deriv (z : ℂ) : HasDerivAt (fun w => w * w) (z + z) z := by
  simpa [add_comm] using (hasDerivAt_id' z).mul (hasDerivAt_id' z)

/-- ORACLE: spectral-theory/CDescription.v : sq_holo. -/
theorem sq_holo (z : ℂ) : ∃ d, HasDerivAt (fun w : ℂ => w * w) d z := ⟨z + z, sq_deriv z⟩

/-- ORACLE: spectral-theory/CDescription.v : Cderiv_fun_on_sq. -/
theorem Cderiv_fun_on_sq (z : ℂ) : Cderiv_fun (fun w => w * w) sq_holo z = z + z :=
  is_Cderiv_unique (Cderiv_fun_spec _ sq_holo z) (sq_deriv z)

end TDLean.Spectral.CDescription
