/-
  TDLean.Audit.ConstructiveWave314 -- axiom guards for: Constructive ladder -- W314: explicit formula EF7b, the residue formula for zeta on a tall rectangle.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFStack
import TDLean.Constructive.CxEFStackZ

/-! ### Constructive ladder -- W314: explicit formula EF7b, the residue formula for zeta on a tall rectangle

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rint_vsplit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_vsplit

/-- info: 'TDLean.Constructive.Cx.rint_stack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_stack

/-- info: 'TDLean.Constructive.Cx.wF_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wF_agree

/-- info: 'TDLean.Constructive.Cx.GT_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GT_agree

/-- info: 'TDLean.Constructive.Cx.ucs_FwF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ucs_FwF

/-- info: 'TDLean.Constructive.Cx.boxG_edom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.boxG_edom

/-- info: 'TDLean.Constructive.Cx.fatG_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fatG_box

/-- info: 'TDLean.Constructive.Cx.lines_choose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lines_choose

/-- info: 'TDLean.Constructive.Cx.yS_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.yS_lt

/-- info: 'TDLean.Constructive.Cx.zeta_box_k' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_box_k

/-- info: 'TDLean.Constructive.Cx.zeta_stack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_stack
