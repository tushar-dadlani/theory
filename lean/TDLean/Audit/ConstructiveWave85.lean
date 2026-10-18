/-
  TDLean.Audit.ConstructiveWave85 -- axiom guards for: Constructive ladder --
  `ζ_C'` is differentiable: `ζ_C''` near every point of the continuation's domain.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaHolo

/-! ### Constructive ladder -- `ζ_C` made total on a box; `ζ_C'` has a derivative

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.CDom_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CDom_respects

/-- info: 'TDLean.Constructive.Cx.inv_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_resp

/-- info: 'TDLean.Constructive.Cx.zetaC_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaC_resp

/-- info: 'TDLean.Constructive.Cx.zetaCD_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaCD_resp

/-- info: 'TDLean.Constructive.Cx.zT_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zT_hasDeriv

/-- info: 'TDLean.Constructive.Cx.zT_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zT_resp

/-- info: 'TDLean.Constructive.Cx.zTD_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zTD_resp

/-- info: 'TDLean.Constructive.Cx.zT_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zT_bd

/-- info: 'TDLean.Constructive.Cx.zTD_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zTD_bd

/-- info: 'TDLean.Constructive.Cx.zT_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zT_uc

/-- info: 'TDLean.Constructive.Cx.zetaCD_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaCD_holo
