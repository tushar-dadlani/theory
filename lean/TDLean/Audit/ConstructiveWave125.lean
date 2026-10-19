/-
  TDLean.Audit.ConstructiveWave125 -- axiom guards for: Constructive ladder --
  Gamma is holomorphic.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGammaHolo

/-! ### Constructive ladder -- `Γ` holomorphic

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.series_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.series_hasDeriv

/-- info: 'TDLean.Constructive.Cx.rexp_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rexp_right

/-- info: 'TDLean.Constructive.Cx.rexp_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rexp_left

/-- info: 'TDLean.Constructive.Cx.gu_rem_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gu_rem_pt

/-- info: 'TDLean.Constructive.Cx.gu_rem_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gu_rem_right

/-- info: 'TDLean.Constructive.Cx.gu_rem_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gu_rem_left

/-- info: 'TDLean.Constructive.Cx.gd_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gd_right

/-- info: 'TDLean.Constructive.Cx.gd_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gd_left

/-- info: 'TDLean.Constructive.Cx.gRd_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gRd_bound

/-- info: 'TDLean.Constructive.Cx.gLd_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gLd_bound

/-- info: 'TDLean.Constructive.Cx.piece_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece_rem

/-- info: 'TDLean.Constructive.Cx.dLim_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_bd

/-- info: 'TDLean.Constructive.Cx.Gam_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gam_hasDeriv

/-- info: 'TDLean.Constructive.Cx.Gam_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gam_holo
