/-
  TDLean.AIML.ComputerCodeGen -- `ai-ml/CodeGen.v` ("the compiler as universal backend"):
  every "universality" theorem is `∃ c, c = CodeGen L f`, true of any function; what remains
  is the seven-to-four collapse of syntactic forms.

  ORACLE: ai-ml/CodeGen.v

  WHAT THE ROCQ FILE DOES. `GodelSystem` is a record (provable, encode, truth, soundness,
  `truth (encode P) ↔ P`); `TargetLanguage` is a record of seven arbitrary functions into an
  arbitrary type `Construct`; `CodeGen L` dispatches on the seven `SyntaxForm`
  constructors. No Axiom, Parameter or Admitted (the header says so).

  FINDINGS.
  * `codegen_total`, `universal_realization`, `every_target_language_is_universal`,
    `codegen_soundness`, `codegen_natural` and five conjuncts of `compiler_is_universal`
    all have the shape `… → ∃ c, c = CodeGen L f` (or `f₁ = f₂ → CodeGen L f₁ = CodeGen L f₂`),
    provable for any function whatsoever; no target-language semantics is ever stated.
    Not ported (vacuous).
  * `reduce_to_four` is surjective onto the four constructs and not injective
    (`reduce_to_four_surjective`, `reduction_not_injective`): confirmed (strengthened from
    the four `True`-instances to all values).
  * The `GodelSystem` record is inhabited (`godelSystem_nonempty`), so the file is not
    vacuous for that reason.
-/
import Mathlib.Logic.Function.Basic

namespace TDLean.AIML.ComputerCodeGen

/-- `GodelSystem` (`CodeGen.v:38`). -/
structure GodelSystem where
  provable : Nat → Prop
  encode : Prop → Nat
  truth : Nat → Prop
  soundness : ∀ n, provable n → truth n
  encode_truth : ∀ P, truth (encode P) ↔ P

/-- A model: `encode P := if P then 1 else 0`, `truth n := n = 1`, nothing provable. -/
theorem godelSystem_nonempty : Nonempty GodelSystem := by
  classical
  exact ⟨⟨fun _ => False, fun P => if P then 1 else 0, fun n => n = 1, fun _ h => h.elim,
    fun P => by by_cases hP : P <;> simp [hP]⟩⟩

/-- The seven syntactic forms (`CodeGen.v:52`). -/
inductive SyntaxForm where
  | effect : Prop → SyntaxForm
  | cause : Prop → SyntaxForm
  | reflect : Prop → SyntaxForm
  | axiom_ : Prop → SyntaxForm
  | lift : Prop → Prop → SyntaxForm
  | observer : Nat → SyntaxForm
  | unlocated : Prop → SyntaxForm

/-- The four runtime constructs (`CodeGen.v:194`). -/
inductive FourConstructs where
  | compute : Prop → FourConstructs
  | assume : Prop → FourConstructs
  | bridge : Prop → Prop → FourConstructs
  | scope : Nat → FourConstructs

/-- `reduce_to_four` (`CodeGen.v:201`). -/
def reduceToFour : SyntaxForm → FourConstructs
  | .effect P => .compute P
  | .cause P => .assume P
  | .reflect P => .compute P
  | .axiom_ P => .assume P
  | .lift P Q => .bridge P Q
  | .observer d => .scope d
  | .unlocated P => .compute P

/-- **`reduce_to_four` is surjective.**
  ORACLE: ai-ml/CodeGen.v : four_constructs_all_reachable, compiler_is_universal -/
theorem reduce_to_four_surjective : Function.Surjective reduceToFour
  | .compute P => ⟨.effect P, rfl⟩
  | .assume P => ⟨.cause P, rfl⟩
  | .bridge P Q => ⟨.lift P Q, rfl⟩
  | .scope d => ⟨.observer d, rfl⟩

/-- **`reduce_to_four` is not injective.**
  ORACLE: ai-ml/CodeGen.v : reduction_not_injective -/
theorem reduction_not_injective : ¬ Function.Injective reduceToFour := fun h =>
  SyntaxForm.noConfusion (h (a₁ := .effect True) (a₂ := .reflect True) rfl)

end TDLean.AIML.ComputerCodeGen
