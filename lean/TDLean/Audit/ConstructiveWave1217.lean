/-
  TDLean.Audit.ConstructiveWave1217 -- axiom guards for: continuity of the weighted heat series in the weights (hdF_close); Move 20 heat flow

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDBNConv

/-! ### W1217

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dbv_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbv_lin

/-- info: 'TDLean.Constructive.Cx.dbv_lin_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbv_lin_term

/-- info: 'TDLean.Constructive.Cx.dbv_geo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbv_geo

/-- info: 'TDLean.Constructive.Cx.dbv_sum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbv_sum_le

/-- info: 'TDLean.Constructive.Cx.dbd_dsum_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbd_dsum_neg

/-- info: 'TDLean.Constructive.Cx.dbv_G_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbv_G_lin

/-- info: 'TDLean.Constructive.Cx.dbv_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbv_div

/-- info: 'TDLean.Constructive.Cx.dbv_hU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbv_hU

/-- info: 'TDLean.Constructive.Cx.hdF_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hdF_close
