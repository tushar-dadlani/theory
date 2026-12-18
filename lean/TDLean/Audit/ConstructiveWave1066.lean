/-
  TDLean.Audit.ConstructiveWave1066 -- axiom guards for: under RH, Im(2πi·λ_n) is bounded below by explicit small errors (li_contour); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiRHC

/-! ### W1066

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lc_M2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_M2

/-- info: 'TDLean.Constructive.Cx.lc_E01' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_E01

/-- info: 'TDLean.Constructive.Cx.lc_E0b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_E0b

/-- info: 'TDLean.Constructive.Cx.lc_12' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_12

/-- info: 'TDLean.Constructive.Cx.lc_im_lb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_im_lb

/-- info: 'TDLean.Constructive.Cx.lc_prod_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_prod_r

/-- info: 'TDLean.Constructive.Cx.lcBF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lcBF

/-- info: 'TDLean.Constructive.Cx.lcEbot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lcEbot

/-- info: 'TDLean.Constructive.Cx.lcErt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lcErt

/-- info: 'TDLean.Constructive.Cx.lcEB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lcEB

/-- info: 'TDLean.Constructive.Cx.lq_offX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_offX

/-- info: 'TDLean.Constructive.Cx.lc_x2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_x2

/-- info: 'TDLean.Constructive.Cx.li_contour' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_contour
