/-
  TDLean.Audit.ConstructiveWave742 -- axiom guards for: A1 for xi off the line, uniform in T, from the rate data (W742).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiEpsD

/-! ### W742

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.xe_abs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xe_abs_le

/-- info: 'TDLean.Constructive.Cx.fd_of_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fd_of_box

/-- info: 'TDLean.Constructive.Cx.abs_im2_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_im2_le

/-- info: 'TDLean.Constructive.Cx.xiCT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiCT

/-- info: 'TDLean.Constructive.Cx.xi_epsT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_epsT

/-- info: 'TDLean.Constructive.Cx.nsq_Xi_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nsq_Xi_conj

/-- info: 'TDLean.Constructive.Cx.xi_epsT_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_epsT_conj

/-- info: 'TDLean.Constructive.Cx.xi_epsT_mirror' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_epsT_mirror

/-- info: 'TDLean.Constructive.Cx.xi_epsT_mirror_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_epsT_mirror_conj

/-- info: 'TDLean.Constructive.Cx.xi_A1D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_A1D

/-- info: 'TDLean.Constructive.Cx.xiCRH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiCRH

/-- info: 'TDLean.Constructive.Cx.xi_A1RH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_A1RH

/-- info: 'TDLean.Constructive.Cx.xi_epsRHT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_epsRHT
