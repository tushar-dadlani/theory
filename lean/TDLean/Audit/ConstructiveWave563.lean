/-
  TDLean.Audit.ConstructiveWave563 -- axiom guards for: Selberg G2: PK instantiated.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPKInst

/-! ### Selberg G2: PK instantiated

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.PK_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PK_inst

/-- info: 'TDLean.Constructive.Cx.ellc_par' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellc_par

/-- info: 'TDLean.Constructive.Cx.ellc_eight'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ellc_eight'

/-- info: 'TDLean.Constructive.Cx.intI_re_le_cast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_re_le_cast

/-- info: 'TDLean.Constructive.Cx.HmE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HmE

/-- info: 'TDLean.Constructive.Cx.innE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.innE

/-- info: 'TDLean.Constructive.Cx.pKE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pKE

