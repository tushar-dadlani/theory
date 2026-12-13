/-
  TDLean.Category.CoqCover25 -- the unnamed results of `category-topos/ParallelTypeDeriver.v`
  (phase 2 of the Coq migration).

  Definitions transcribed verbatim. The "type deriver" folds the three-letter table
  `field_op` over a string's residues and reads off one of nine labels; every result is a
  case split or a definitional unfolding, and all are true. Two remarks: `unicode_position cp
  = 2cp + (cp mod 2)`, so `position_to_rank` recovers `cp` for any choice of the "info bit";
  and `recurse_step s = s ⋆ s` is idempotent after one step because `I ⋆ I = I`,
  `N ⋆ N = I`, `F ⋆ F = F`. Nothing about types or parallelism is proved.

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer), as `CategoryWave1`.
-/
import Mathlib.Data.List.Basic

namespace TDLean.Category.CoqCover25

/-- `ParallelTypeDeriver.v : unicode_position`. -/
def unicodePosition (cp : ℕ) : ℕ := 2 * cp + (if cp % 2 = 0 then 0 else 1)

/-- `ParallelTypeDeriver.v : Sym3`. -/
inductive Sym3 | I | N | F
  deriving DecidableEq

/-- `ParallelTypeDeriver.v : field_classify`. -/
def fieldClassify (pos : ℕ) : Sym3 :=
  if pos % 3 = 0 then .F else if pos % 2 = 0 then .I else .N

/-- `ParallelTypeDeriver.v : field_op` (first match wins). -/
def fieldOp : Sym3 → Sym3 → Sym3
  | .I, x => x
  | .N, .I => .N
  | .F, .I => .F
  | .N, .N => .I
  | .F, _ => .F
  | .N, .F => .F

/-- `ParallelTypeDeriver.v : fold_string`. -/
def foldString (cps : List ℕ) : Sym3 :=
  (cps.map fun cp => fieldClassify (unicodePosition cp)).foldl fieldOp .I

/-- `ParallelTypeDeriver.v : StringType`. -/
inductive StringType | identity | iff | implies | negation | neq | absurd | exists_ | forallEq
  | forallFn
  deriving DecidableEq

/-- `ParallelTypeDeriver.v : derive_string_type`. -/
def deriveStringType (cps : List ℕ) : StringType :=
  match foldString cps with
  | .I => if cps.length ≤ 2 then .identity else if cps.length % 2 = 0 then .iff else .implies
  | .N => if cps.length ≤ 2 then .negation else if cps.length % 2 = 0 then .neq else .absurd
  | .F => if cps.length ≤ 3 then .exists_ else if cps.length % 2 = 0 then .forallEq
    else .forallFn

/-- `ParallelTypeDeriver.v : string_type_axis`. -/
def stringTypeAxis : StringType → Sym3
  | .identity | .iff | .implies => .I
  | .negation | .neq | .absurd => .N
  | .exists_ | .forallEq | .forallFn => .F

/-- `ParallelTypeDeriver.v : recurse_step`. -/
def recurseStep (s : Sym3) : Sym3 := fieldOp s s

theorem axis_from_diagonal (cps : List ℕ) :
    stringTypeAxis (deriveStringType cps) = foldString cps := by
  cases h : foldString cps <;> simp only [deriveStringType, h] <;> split_ifs <;> rfl

/-- `PARALLEL_TYPE_DERIVER` and all of its parts. (`pr_composed (parallel_derive A B)` is
  `field_op` of the two axes by definition; `th_fixpoint h = recurse_step (th_composed h)` by
  definition; the traces are `map`s.)
  ORACLE: category-topos/ParallelTypeDeriver.v : unicode_roundtrip string_type_total axis_from_diagonal parallel_composition_determined N_collapses I_stable F_stable convergence_in_1 hierarchy_stabilizes hierarchy_fixpoint_valid hierarchy_consistent trace_lengths PARALLEL_TYPE_DERIVER -/
theorem parallel_type_deriver :
    (∀ cp, unicodePosition cp / 2 = cp) ∧
    (∀ pos, fieldClassify pos = .I ∨ fieldClassify pos = .N ∨ fieldClassify pos = .F) ∧
    (∀ cps, deriveStringType cps ∈ [.identity, .iff, .implies, .negation, .neq, .absurd,
      .exists_, .forallEq, .forallFn]) ∧
    (∀ cps, stringTypeAxis (deriveStringType cps) = foldString cps) ∧
    (∀ A B, fieldOp (stringTypeAxis (deriveStringType A)) (stringTypeAxis (deriveStringType B))
      = fieldOp (foldString A) (foldString B)) ∧
    recurseStep .N = .I ∧ recurseStep .I = .I ∧ recurseStep .F = .F ∧
    (∀ s, recurseStep (recurseStep s) = recurseStep s) ∧
    (∀ s, recurseStep s = .I ∨ recurseStep s = .F) ∧
    (∀ A B : List ℕ, (A.map fun cp => fieldClassify (unicodePosition cp)).length = A.length ∧
      (B.map fun cp => fieldClassify (unicodePosition cp)).length = B.length) := by
  refine ⟨fun cp => ?_, fun pos => ?_, fun cps => ?_, axis_from_diagonal, fun A B => by
    rw [axis_from_diagonal, axis_from_diagonal], rfl, rfl, rfl, fun s => by cases s <;> rfl,
    fun s => by cases s <;> decide, fun A B => ⟨List.length_map _, List.length_map _⟩⟩
  · unfold unicodePosition; split_ifs <;> omega
  · unfold fieldClassify; split_ifs <;> simp
  · cases deriveStringType cps <;> simp

end TDLean.Category.CoqCover25
