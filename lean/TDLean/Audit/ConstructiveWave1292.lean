/-
  TDLean.Audit.ConstructiveWave1292 -- axiom guards for: the prime-side kernel g as a critical-line integral, |g| ≤ g(0) (famG_le, famG_ge); Move 21 family track

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxFamG

/-! ### W1292

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.famE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.famE

/-- info: 'TDLean.Constructive.Cx.famE_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.famE_exp

/-- info: 'TDLean.Constructive.Cx.fam_exp_re_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fam_exp_re_abs

/-- info: 'TDLean.Constructive.Cx.famE_re_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.famE_re_abs

/-- info: 'TDLean.Constructive.Cx.fam_abs0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fam_abs0

/-- info: 'TDLean.Constructive.Cx.famF_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.famF_loc

/-- info: 'TDLean.Constructive.Cx.famF_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.famF_pt

/-- info: 'TDLean.Constructive.Cx.famF_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.famF_dec

/-- info: 'TDLean.Constructive.Cx.famG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.famG

/-- info: 'TDLean.Constructive.Cx.famG_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.famG_congr

/-- info: 'TDLean.Constructive.Cx.famG_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.famG_pt

/-- info: 'TDLean.Constructive.Cx.famG_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.famG_int

/-- info: 'TDLean.Constructive.Cx.famG_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.famG_le

/-- info: 'TDLean.Constructive.Cx.famG_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.famG_ge
