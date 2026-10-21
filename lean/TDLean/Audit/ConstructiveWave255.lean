/-
  TDLean.Audit.ConstructiveWave255 -- axiom guards for: Constructive ladder --
  Xi(t) = xi(1/2 + it) is real and even

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiConj

/-- info: 'TDLean.Constructive.Cx.cj_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_mul

/-- info: 'TDLean.Constructive.Cx.cj_hpiece' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_hpiece

/-- info: 'TDLean.Constructive.Cx.cj_HInt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_HInt

/-- info: 'TDLean.Constructive.Cx.cj_thT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_thT

/-- info: 'TDLean.Constructive.Cx.cj_Gv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_Gv

/-- info: 'TDLean.Constructive.Cx.cj_Iw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_Iw

/-- info: 'TDLean.Constructive.Cx.cj_hfw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_hfw

/-- info: 'TDLean.Constructive.Cx.cj_Lz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_Lz

/-- info: 'TDLean.Constructive.Cx.cj_Xi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_Xi

/-- info: 'TDLean.Constructive.Cx.eqv_zero_of_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eqv_zero_of_neg

/-- info: 'TDLean.Constructive.Cx.Xi_im_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xi_im_zero

/-- info: 'TDLean.Constructive.Cx.wLine_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wLine_conj

/-- info: 'TDLean.Constructive.Cx.RXi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXi

/-- info: 'TDLean.Constructive.Cx.Xi_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xi_line

/-- info: 'TDLean.Constructive.Cx.RXi_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXi_even

/-- info: 'TDLean.Constructive.Cx.RXi_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXi_respects
