/-
  TDLean.Spectral.QPolyCoeffPIT

  ORACLE: spectral-theory/QPolyCoeffPIT.v

  WHAT IS PROVED. The coefficient form of the polynomial identity theorem over `ℚ`: a
  coefficient list that vanishes as a function at every rational normalizes to the empty
  list (`qeval_zero_norm : (∀ x, qeval p x = 0) → qnorm p = []`). Helpers: the embedding
  `qnat k = (k : ℚ)` is injective (`qnat_inj`), `qnat 0 = 0`, `qnat (k+1) ≠ 0`, and a list
  map injective on the list preserves `Nodup` (`NoDup_map_inj`). All 5 Rocq results ported.

  MATHLIB IDENTIFICATIONS. With `QPoly.toPoly : List ℚ → ℚ[X]`, `qnorm p = [] ↔ toPoly p = 0`
  (`QPolyDeg.qnorm_eq_nil_iff`), so `qeval_zero_norm` is `Polynomial.funext` on the infinite
  field `ℚ` (`toPoly_eq_zero_of_forall_eval`); the converse holds too
  (`qeval_zero_norm_iff`). `qnat` is `Nat.cast` (`qnat_eq`), its injectivity
  `Nat.cast_injective`; `NoDup_map_inj` is `List.Nodup.map_on`.

  FINDINGS. All true as stated, none vacuous. Rocq's `Qc` (canonical rationals) is Lean's
  `ℚ`. The Rocq proof (constant term, then `deg + 1` nonzero points through
  `QPolyPIT.poly_roots_eval`) is replaced by the mathlib identity; the Rocq argument also
  goes through and is not needed. Rocq: axiom-free; Lean `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.QPolyPIT

namespace TDLean.Spectral.QPolyCoeffPIT

open scoped Polynomial
open Polynomial TDLean.Spectral.QPoly TDLean.Spectral.QPolyDeg

/-- Rocq `qnat k`: the natural `k` as a rational. -/
def qnat (k : ℕ) : ℚ := (k : ℚ)

theorem qnat_eq (k : ℕ) : qnat k = (k : ℚ) := rfl

/-- ORACLE: spectral-theory/QPolyCoeffPIT.v : qnat_inj. (`Nat.cast_injective`.) -/
theorem qnat_inj (i j : ℕ) (h : qnat i = qnat j) : i = j := Nat.cast_injective h

/-- ORACLE: spectral-theory/QPolyCoeffPIT.v : qnat_0. -/
theorem qnat_0 : qnat 0 = 0 := Nat.cast_zero

/-- ORACLE: spectral-theory/QPolyCoeffPIT.v : qnat_Sk_nz. -/
theorem qnat_Sk_nz (k : ℕ) : qnat (k + 1) ≠ 0 := by
  rw [qnat, Nat.cast_add]; exact Nat.cast_add_one_ne_zero k

/-- ORACLE: spectral-theory/QPolyCoeffPIT.v : NoDup_map_inj. (`List.Nodup.map_on`.) -/
theorem NoDup_map_inj {A B : Type*} (f : A → B) (l : List A)
    (hinj : ∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) (hl : l.Nodup) : (l.map f).Nodup :=
  hl.map_on fun x hx y hy => hinj x y hx hy

/-- `Polynomial.funext` for `toPoly`: vanishing at every rational is the zero polynomial. -/
theorem toPoly_eq_zero_of_forall_eval (p : qpoly) (h : ∀ x, qeval p x = 0) : toPoly p = 0 :=
  Polynomial.funext fun x => by rw [← qeval_eq_eval, h, eval_zero]

/-- ORACLE: spectral-theory/QPolyCoeffPIT.v : qeval_zero_norm.
    A coefficient list vanishing at every rational normalizes to `[]`. -/
theorem qeval_zero_norm (p : qpoly) (h : ∀ x, qeval p x = 0) : qnorm p = [] :=
  (qnorm_eq_nil_iff p).mpr (toPoly_eq_zero_of_forall_eval p h)

/-- The converse also holds: `qnorm p = []` iff `p` vanishes at every rational. -/
theorem qeval_zero_norm_iff (p : qpoly) : (∀ x, qeval p x = 0) ↔ qnorm p = [] := by
  refine ⟨qeval_zero_norm p, fun h x => ?_⟩
  rw [qeval_eq_eval, (qnorm_eq_nil_iff p).mp h, eval_zero]

end TDLean.Spectral.QPolyCoeffPIT
