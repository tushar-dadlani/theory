/-
  TDLean.Audit.ConstructiveWave1400 -- axiom guards for: W1400: the theta integral of Lambda(s, chi_5) for Re w <= 1, certified.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLamCertK

/-! ### W1400: the theta integral of Lambda(s, chi_5) for Re w <= 1, certified

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.e5_ge148' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e5_ge148

/-- info: 'TDLean.Constructive.Cx.tail_exp_mL1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_exp_mL1

/-- info: 'TDLean.Constructive.Cx.tail_exp_uL1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_exp_uL1

/-- info: 'TDLean.Constructive.Cx.IvL_far1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IvL_far1

/-- info: 'TDLean.Constructive.Cx.gL_split1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gL_split1

/-- info: 'TDLean.Constructive.Cx.IvL_trunc1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.IvL_trunc1

/-- info: 'TDLean.Constructive.Cx.gF_bound1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gF_bound1

/-- info: 'TDLean.Constructive.Cx.piece_remK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece_remK

/-- info: 'TDLean.Constructive.Cx.pieceK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pieceK

/-- info: 'TDLean.Constructive.Cx.runEk_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.runEk_int

/-- info: 'TDLean.Constructive.Cx.lamI_runK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamI_runK

/-- info: 'TDLean.Constructive.Cx.datEK_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.datEK_ok

/-- info: 'TDLean.Constructive.Cx.datEK_sum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.datEK_sum

/-- info: 'TDLean.Constructive.Cx.lamI_certK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamI_certK

