/-
  TDLean.Audit.ConstructiveWave744 -- axiom guards for: the sharp A1 for xi on the whole band, and derivative lower bounds at the first zeros as data (W744).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiA1All
import TDLean.Constructive.CxXiDerivLow

/-! ### W744

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.nsq_le_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nsq_le_T

/-- info: 'TDLean.Constructive.Cx.one_le_expmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_le_expmul

/-- info: 'TDLean.Constructive.Cx.xi_sharpRightD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_sharpRightD

/-- info: 'TDLean.Constructive.Cx.xi_sharpLeftD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_sharpLeftD

/-- info: 'TDLean.Constructive.Cx.xi_sharpAllD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_sharpAllD

/-- info: 'TDLean.Constructive.Cx.xi_sharpAllRH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_sharpAllRH

/-- info: 'TDLean.Constructive.Cx.xi_sharpDeltaRH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_sharpDeltaRH

/-- info: 'TDLean.Constructive.Cx.xi_sharpUnifRH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_sharpUnifRH

/-- info: 'TDLean.Constructive.Cx.xid_rho15_lb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_rho15_lb

/-- info: 'TDLean.Constructive.Cx.exists_invSucc_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exists_invSucc_le

/-- info: 'TDLean.Constructive.Cx.simpleData' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.simpleData

/-- info: 'TDLean.Constructive.Cx.simple51D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.simple51D
