/-
  TDLean.Audit.ConstructiveWave149 -- axiom guards for: Constructive ladder --
  Γ continued to the left by the recurrence.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGammaLeft

/-- info: 'TDLean.Constructive.Cx.Pp_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Pp_respects

/-- info: 'TDLean.Constructive.Cx.shN_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shN_succ

/-- info: 'TDLean.Constructive.Cx.shN_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shN_zero

/-- info: 'TDLean.Constructive.Cx.GamL_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GamL_zero

/-- info: 'TDLean.Constructive.Cx.inv_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_step

/-- info: 'TDLean.Constructive.Cx.GamL_succN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GamL_succN

/-- info: 'TDLean.Constructive.Cx.shN_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shN_one

/-- info: 'TDLean.Constructive.Cx.Pp_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Pp_shift

/-- info: 'TDLean.Constructive.Cx.GamL_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GamL_rec

/-- info: 'TDLean.Constructive.Cx.shift_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shift_alg

/-- info: 'TDLean.Constructive.Cx.holo_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_shift

/-- info: 'TDLean.Constructive.Cx.Pp_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Pp_holo

/-- info: 'TDLean.Constructive.Cx.GLD_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GLD_respects

/-- info: 'TDLean.Constructive.Cx.GLD_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GLD_bd

/-- info: 'TDLean.Constructive.Cx.GamL_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GamL_holo

/-- info: 'TDLean.Constructive.Cx.Pp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Pp

/-- info: 'TDLean.Constructive.Cx.GamL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GamL
