/-
  TDLean.Audit.ConstructiveWave870 -- axiom guards for: the Weil contour equals the zero sum for certified zero lists (windW_zeros, zerosW_pi); Move 7 stage 3

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilZeros

/-! ### W870

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.windW_zeros' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windW_zeros

/-- info: 'TDLean.Constructive.Cx.zerosW_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zerosW_lim

/-- info: 'TDLean.Constructive.Cx.pi_form_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi_form_alg

/-- info: 'TDLean.Constructive.Cx.cneg_half_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cneg_half_norm

/-- info: 'TDLean.Constructive.Cx.zerosW_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zerosW_pi
