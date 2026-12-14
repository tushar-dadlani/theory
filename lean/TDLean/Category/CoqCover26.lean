/-
  TDLean.Category.CoqCover26 -- the unnamed results of `category-topos/NIF_UniversalFunctor.v`
  (phase 2 of the Coq migration).

  The "universal functor" `F`, "domain" `N` and "codomain" `I` with `field_op` form the
  multiplicative monoid `{0, -1, 1}` of `ℤ`: `F ↦ 0`, `N ↦ -1`, `I ↦ 1` is an injective
  monoid homomorphism (`toInt_mul`, absent in Rocq). So `F` absorbing, `I` neutral,
  `N² = I` and the uniqueness statements are facts about `0`, `1`, `-1`. The table is
  COMMUTATIVE (`fieldOp_comm`), although the conjunction named `table_not_commutative`
  (which itself only lists `N·N = I, N·I = N, I·N = N`) suggests otherwise. Nothing here is
  a functor or a category; `MillenniumProblem`/`problem_role` is a seven-row lookup table
  (checked), and `F_is_terminal` (`∃ f, f a = F ∧ ∀ x, f x = F`: the constant map) is
  recorded NOT-PORTED.

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer), as `CategoryWave1`.
-/
import Mathlib.Tactic.DeriveFintype
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Category.CoqCover26

/-- `NIF_UniversalFunctor.v : Sym3`. -/
inductive Sym3 | F | N | I
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym3 :=
  ⟨Sym3.enumList, fun x => List.mem_of_getElem? (Sym3.enumList_getElem?_ctorIdx_eq x)⟩

/-- `NIF_UniversalFunctor.v : field_op` (first match wins). -/
def fieldOp : Sym3 → Sym3 → Sym3
  | .I, x => x
  | x, .I => x
  | .N, .N => .I
  | .F, _ => .F
  | _, .F => .F

/-- `F ↦ 0`, `N ↦ -1`, `I ↦ 1`. -/
def toInt : Sym3 → ℤ
  | .F => 0 | .N => -1 | .I => 1

/-- **`({F, N, I}, field_op)` is the monoid `({0, -1, 1}, ·)`** (absent in Rocq). -/
theorem toInt_mul : (∀ a b, toInt (fieldOp a b) = toInt a * toInt b) ∧ Function.Injective toInt := by
  refine ⟨by decide, fun a b h => ?_⟩
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The table is commutative and associative.
  ORACLE: category-topos/NIF_UniversalFunctor.v : table_not_commutative -/
theorem fieldOp_comm : (∀ a b, fieldOp a b = fieldOp b a) ∧
    ∀ a b c, fieldOp (fieldOp a b) c = fieldOp a (fieldOp b c) := by decide

/-- The table facts of `NIF_UniversalFunctor.v`.
  ORACLE: category-topos/NIF_UniversalFunctor.v : F_absorbs_left F_absorbs_right F_idempotent F_unique_absorber N_squared_is_I N_not_idempotent N_self_inverse domain_generates_codomain N_period_two I_identity_left I_identity_right I_idempotent I_unique_identity composition_table table_not_commutative maps_to_F F_characterization field_equations_as_category_laws -/
theorem nif_table :
    (∀ x, fieldOp .F x = .F) ∧ (∀ x, fieldOp x .F = .F) ∧ fieldOp .F .F = .F ∧
    (∀ a, (∀ x, fieldOp a x = a) → a = .F) ∧ fieldOp .N .N = .I ∧ fieldOp .N .N ≠ .N ∧
    fieldOp (fieldOp .N .N) .N = .N ∧ (∀ x, fieldOp .I x = x) ∧ (∀ x, fieldOp x .I = x) ∧
    fieldOp .I .I = .I ∧ (∀ e, (∀ x, fieldOp e x = x) → e = .I) ∧
    (fieldOp .F .N = .F ∧ fieldOp .F .I = .F ∧ fieldOp .N .F = .F ∧ fieldOp .N .I = .N ∧
      fieldOp .I .F = .F ∧ fieldOp .I .N = .N) ∧
    (Sym3.F ≠ .N ∧ Sym3.F ≠ .I) := by decide

/-- `NIF_UniversalFunctor.v : MillenniumProblem`. -/
inductive MillenniumProblem | yangMills | riemann | navierStokes | poincare | pvsNP | hodge | bsd
  deriving DecidableEq, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum MillenniumProblem :=
  ⟨MillenniumProblem.enumList,
    fun x => List.mem_of_getElem? (MillenniumProblem.enumList_getElem?_ctorIdx_eq x)⟩

/-- `NIF_UniversalFunctor.v : problem_role` (roles as `Sym3`). -/
def problemRole : MillenniumProblem → Sym3
  | .yangMills | .riemann | .navierStokes => .N
  | .poincare => .F
  | .pvsNP | .hodge | .bsd => .I

/-- The lookup table `problem_role` and the capstone `NIF_universal_functor`.
  ORACLE: category-topos/NIF_UniversalFunctor.v : poincare_is_functor three_domain_problems three_codomain_problems seven_structure NIF_universal_functor -/
theorem nif_roles :
    problemRole .poincare = .F ∧ (∀ p, problemRole p = .F → p = .poincare) ∧
    (problemRole .yangMills = .N ∧ problemRole .riemann = .N ∧ problemRole .navierStokes = .N) ∧
    (problemRole .pvsNP = .I ∧ problemRole .hodge = .I ∧ problemRole .bsd = .I) ∧
    3 + 1 + 3 = 7 ∧ fieldOp .N (fieldOp .N .I) = .I ∧ fieldOp (fieldOp .N .N) .N = .N := by
  decide

end TDLean.Category.CoqCover26
