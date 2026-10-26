/-
  TDLean.Audit.ConstructiveWave436 -- axiom guards for: W436 Hurwitz exact zero.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHurwitz

/-! ### W436 Hurwitz exact zero

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.hb_win' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hb_win

/-- info: 'TDLean.Constructive.Cx.hb_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hb_bd

/-- info: 'TDLean.Constructive.Cx.hb_rou' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hb_rou

/-- info: 'TDLean.Constructive.Cx.hstep_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hstep_inv

/-- info: 'TDLean.Constructive.Cx.tele' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tele

/-- info: 'TDLean.Constructive.Cx.hseq_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hseq_close

/-- info: 'TDLean.Constructive.Cx.hlim_win' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hlim_win

/-- info: 'TDLean.Constructive.Cx.G_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.G_root

/-- info: 'TDLean.Constructive.Cx.hurwitz_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hurwitz_zero

