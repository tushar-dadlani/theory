/-
  TDLean.Audit.ConstructiveWave632 -- axiom guards for: the folded right side and the zero count of the box below (W632).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRgtFold

/-! ### the folded right side and the zero count of the box below (W632)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.fold_cI_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fold_cI_alg

/-- info: 'TDLean.Constructive.Cx.rRgt_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rRgt_fold

/-- info: 'TDLean.Constructive.Cx.arctan_zero_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arctan_zero_im

/-- info: 'TDLean.Constructive.Cx.bc_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bc_alg

/-- info: 'TDLean.Constructive.Cx.bottom_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bottom_count

