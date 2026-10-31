/-
  TDLean.Audit.ConstructiveWave612 -- axiom guards for: The integral of log|zeta| on the lines of zC_line (W612).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaLogInt

/-! ### The integral of log|zeta| on the lines of zC_line (W612)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.logAbsU_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logAbsU_bd

/-- info: 'TDLean.Constructive.Cx.logAbsU_ucOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logAbsU_ucOn

/-- info: 'TDLean.Constructive.Cx.logAbsU_int_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logAbsU_int_bd

/-- info: 'TDLean.Constructive.Cx.zseg_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zseg_uc

/-- info: 'TDLean.Constructive.Cx.zseg_upper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zseg_upper

/-- info: 'TDLean.Constructive.Cx.zHt_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zHt_ge

/-- info: 'TDLean.Constructive.Cx.zHt_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zHt_abs

/-- info: 'TDLean.Constructive.Cx.zeta_logint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_logint

