/-
  TDLean.Audit.ConstructiveWave1402 -- axiom guards for: W1402: the winding integral from half-plane pieces, counted in quarter turns.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWindLoop

/-! ### W1402: the winding integral from half-plane pieces, counted in quarter turns

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.log_quarter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_quarter

/-- info: 'TDLean.Constructive.Cx.junction_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.junction_up

/-- info: 'TDLean.Constructive.Cx.rot_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rot_succ

/-- info: 'TDLean.Constructive.Cx.junction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.junction

/-- info: 'TDLean.Constructive.Cx.SideOK_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SideOK_end

/-- info: 'TDLean.Constructive.Cx.side_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_half

/-- info: 'TDLean.Constructive.Cx.side_hp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_hp

/-- info: 'TDLean.Constructive.Cx.side_vp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_vp

/-- info: 'TDLean.Constructive.Cx.loop_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.loop_alg

/-- info: 'TDLean.Constructive.Cx.wind_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wind_half

/-- info: 'TDLean.Constructive.Cx.yq_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.yq_count

/-- info: 'TDLean.Constructive.Cx.wind_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wind_count

