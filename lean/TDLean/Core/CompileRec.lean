/-
  TDLean.Core.CompileRec -- **compiled code for `List.rec`**, without Mathlib.

  Lean's code generator does not support recursors, so a `def` whose body is `List.rec …`
  needs compiled code from somewhere. Mathlib supplies it with `compile_inductive% List`; this
  file does the same by hand: a structurally recursive `List.recTD` and a `@[csimp]` lemma
  `@List.rec = @List.recTD`, which the compiler uses to replace one by the other. Proofs and the
  kernel never see the lemma, so no theorem's axioms change.
-/

namespace TDLean.Core

universe u v

/-- `List.rec`, by structural recursion (so the code generator accepts it). -/
def List.recTD {α : Type v} {motive : List α → Sort u} (nil : motive [])
    (cons : (head : α) → (tail : List α) → motive tail → motive (head :: tail)) :
    (t : List α) → motive t
  | [] => nil
  | a :: l => cons a l (List.recTD nil cons l)

@[csimp] theorem List.rec_eq_recTD : @List.rec = @List.recTD := by
  funext α motive nil cons t
  induction t with
  | nil => rfl
  | cons a l ih => exact congrArg (cons a l) ih

end TDLean.Core
