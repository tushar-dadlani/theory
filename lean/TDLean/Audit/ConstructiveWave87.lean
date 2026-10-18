/-
  TDLean.Audit.ConstructiveWave87 -- axiom guards for: Constructive ladder --
  `−ζ_C'/ζ_C` is differentiable where `ζ_C` is apart from `0`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLogDerivHolo

/-! ### Constructive ladder -- bounds on power series; `(−ζ_C'/ζ_C)'` near any rational point

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.psumN_norm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumN_norm_le

/-- info: 'TDLean.Constructive.Cx.psumRho_norm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumRho_norm_le

/-- info: 'TDLean.Constructive.Cx.hasDerivOnD_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hasDerivOnD_mono

/-- info: 'TDLean.Constructive.Cx.D8_DB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D8_DB

/-- info: 'TDLean.Constructive.Cx.Sdd_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Sdd_bd

/-- info: 'TDLean.Constructive.Cx.inv_zT_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_zT_holo

/-- info: 'TDLean.Constructive.Cx.invB_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.invB_bd

/-- info: 'TDLean.Constructive.Cx.invD_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.invD_bd

/-- info: 'TDLean.Constructive.Cx.logDeriv_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logDeriv_holo
