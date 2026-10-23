/-
  TDLean.Audit.ConstructiveWave298 -- axiom guards for: Constructive ladder -- W298: the Perron kernel 1/(s(s+1)) (Cauchy integral formula at 0 and -1, Cauchy's theorem, side bounds).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPerronA
import TDLean.Constructive.CxPerronB
import TDLean.Constructive.CxPerronC
import TDLean.Constructive.CxPerronD

/-! ### Constructive ladder -- W298: the Perron kernel 1/(s(s+1)) (Cauchy integral formula at 0 and -1, Cauchy's theorem, side bounds)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ePow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ePow

/-- info: 'TDLean.Constructive.Cx.holo_ePow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_ePow

/-- info: 'TDLean.Constructive.Cx.cifA0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cifA0

/-- info: 'TDLean.Constructive.Cx.cifA1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cifA1

/-- info: 'TDLean.Constructive.Cx.cauchyB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cauchyB

/-- info: 'TDLean.Constructive.Cx.ePow_ctr0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ePow_ctr0

/-- info: 'TDLean.Constructive.Cx.ePow_ctrm1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ePow_ctrm1

/-- info: 'TDLean.Constructive.Cx.ePow_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ePow_bd

/-- info: 'TDLean.Constructive.Cx.kern_bd_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kern_bd_far

/-- info: 'TDLean.Constructive.Cx.rint_sub_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_sub_right

/-- info: 'TDLean.Constructive.Cx.rint_add_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_add_left

/-- info: 'TDLean.Constructive.Cx.pfrac' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pfrac

/-- info: 'TDLean.Constructive.Cx.pk_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pk_split

/-- info: 'TDLean.Constructive.Cx.pt_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_bd

/-- info: 'TDLean.Constructive.Cx.pfin_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pfin_q

/-- info: 'TDLean.Constructive.Cx.pfin_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pfin_R

/-- info: 'TDLean.Constructive.Cx.perron_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.perron_pos

/-- info: 'TDLean.Constructive.Cx.perron_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.perron_neg

