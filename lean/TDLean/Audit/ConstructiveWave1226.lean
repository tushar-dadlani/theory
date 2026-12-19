/-
  TDLean.Audit.ConstructiveWave1226 -- axiom guards for: real monic polynomial models of H_0 with roots in a strip, approximating on discs (dbn_model); Move 20 heat flow

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDBNPar

/-! ### W1226

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dbpa_le_mul_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbpa_le_mul_self

/-- info: 'TDLean.Constructive.Cx.dbpa_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbpa_nat

/-- info: 'TDLean.Constructive.Cx.dbpa_geom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbpa_geom

/-- info: 'TDLean.Constructive.Cx.dbpa_theta_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbpa_theta_nat

/-- info: 'TDLean.Constructive.Cx.dbpa_half' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbpa_half

/-- info: 'TDLean.Constructive.Cx.dbpa_hs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbpa_hs

/-- info: 'TDLean.Constructive.Cx.dbpa_tau' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbpa_tau

/-- info: 'TDLean.Constructive.Cx.dbpa_theta' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbpa_theta

/-- info: 'TDLean.Constructive.Cx.dbpa_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbpa_final

/-- info: 'TDLean.Constructive.Cx.dbn_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_model
