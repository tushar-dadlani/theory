/-
  TDLean.Millennium.BSDCubeDerStage -- **staged kernel evaluation** for the rank-1 certificates (choice-free).

  The tables of `BSDCubeDerM` contain `pwQ r n = (…(1·r)·r…)·r` with `n` up to the head length `N0 + 2`. The
  kernel evaluates that product by native recursion of depth `n`; at `n ≈ 6500` (`BSDCubeDerF1151`, `N0 = 6578`)
  it overflows the stack ("Stack overflow detected. Aborting."), at `n ≤ 6401` it does not.

  `stage_ok`: from `(a && decide P) = true` conclude `P`. The certificates of `der_genM.py --stage=S` prove a
  check `P` by `decide +kernel` on `(decide (0 ≤ pwQ r S) && decide (0 ≤ pwQ r 2S) && … && decide P)`: the kernel
  evaluates the conjunction from the left and caches the values of the shared subterms `pwQ r (j·S)`, so no
  evaluation recurses deeper than `S` steps. The stages only change how the kernel computes; the conclusion is `P`.

  Nothing here uses `Classical.choice` (nor any axiom).
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

/-- **A check behind evaluation stages**: `(a && decide P) = true → P`. -/
theorem stage_ok {a : Bool} {P : Prop} [Decidable P] (h : (a && decide P) = true) : P := by
  cases a with
  | false => exact absurd (h : false = true) Bool.false_ne_true
  | true => exact of_decide_eq_true h

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.stage_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.stage_ok
