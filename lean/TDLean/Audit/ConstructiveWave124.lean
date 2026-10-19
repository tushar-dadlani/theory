/-
  TDLean.Audit.ConstructiveWave124 -- axiom guards for: Constructive ladder --
  Gamma(s+1) = s Gamma(s) and Gamma(1) = 1.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGammaRec

/-! ### Constructive ladder -- `Γ(s+1) = sΓ(s)`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gprim_hasDerivR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gprim_hasDerivR

/-- info: 'TDLean.Constructive.Cx.gunit_ibp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gunit_ibp

/-- info: 'TDLean.Constructive.Cx.gR_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gR_rec

/-- info: 'TDLean.Constructive.Cx.gL_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gL_rec

/-- info: 'TDLean.Constructive.Cx.gR_tel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gR_tel

/-- info: 'TDLean.Constructive.Cx.gL_tel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gL_tel

/-- info: 'TDLean.Constructive.Cx.gu_right_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gu_right_bd

/-- info: 'TDLean.Constructive.Cx.gu_left_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gu_left_bd

/-- info: 'TDLean.Constructive.Cx.Gam_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gam_succ

/-- info: 'TDLean.Constructive.Cx.Gam_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gam_one
