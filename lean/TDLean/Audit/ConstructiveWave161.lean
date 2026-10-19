/-
  TDLean.Audit.ConstructiveWave161 -- axiom guards for: Constructive ladder --
  phi(w+M) asymptotics and the w-independence of A_n

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxStirAsym

/-- info: 'TDLean.Constructive.R.lnat_inc_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.lnat_inc_le

/-- info: 'TDLean.Constructive.Cx.sc_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sc_alg

/-- info: 'TDLean.Constructive.Cx.mu_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mu_alg

/-- info: 'TDLean.Constructive.Cx.lz_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lz_scale

/-- info: 'TDLean.Constructive.Cx.phB_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phB_real

/-- info: 'TDLean.Constructive.Cx.ga_z3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ga_z3

/-- info: 'TDLean.Constructive.Cx.ga_xb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ga_xb

/-- info: 'TDLean.Constructive.Cx.ph_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ph_alg

/-- info: 'TDLean.Constructive.Cx.phk_asym' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phk_asym

/-- info: 'TDLean.Constructive.Cx.ad_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ad_alg

/-- info: 'TDLean.Constructive.Cx.A_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.A_diff
