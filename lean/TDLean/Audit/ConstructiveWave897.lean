/-
  TDLean.Audit.ConstructiveWave897 -- axiom guards for: contour shifts for the digamma pieces (pA_shift, JA_pos, JA_neg); Move 10, stage C

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiShiftA

/-! ### W897

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.bk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bk

/-- info: 'TDLean.Constructive.Cx.ab_k' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ab_k

/-- info: 'TDLean.Constructive.Cx.VAk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.VAk

/-- info: 'TDLean.Constructive.Cx.psA_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psA_resp

/-- info: 'TDLean.Constructive.Cx.vs4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vs4

/-- info: 'TDLean.Constructive.Cx.psR_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psR_ucs

/-- info: 'TDLean.Constructive.Cx.psR_rint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psR_rint

/-- info: 'TDLean.Constructive.Cx.psA_vside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psA_vside

/-- info: 'TDLean.Constructive.Cx.pA_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pA_shift

/-- info: 'TDLean.Constructive.Cx.fq4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fq4

/-- info: 'TDLean.Constructive.Cx.fq4'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fq4'

/-- info: 'TDLean.Constructive.Cx.pfar_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pfar_sum

/-- info: 'TDLean.Constructive.Cx.pfar_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pfar_tail

/-- info: 'TDLean.Constructive.Cx.pfar_mid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pfar_mid

/-- info: 'TDLean.Constructive.Cx.pA_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pA_far

/-- info: 'TDLean.Constructive.Cx.JA_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.JA_pos

/-- info: 'TDLean.Constructive.Cx.JA_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.JA_neg
