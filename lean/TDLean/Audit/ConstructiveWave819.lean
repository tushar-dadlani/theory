/-
  TDLean.Audit.ConstructiveWave819 -- axiom guards for: the fundamental theorem of calculus around a rectangle and ∮ K^j = 0 for j = 2, 3, 4 (rint_exact, kern_hasDeriv, rint_K2/3/4); Move 7 stage 2

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRectExact

/-! ### W819

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rxabs_le_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxabs_le_two

/-- info: 'TDLean.Constructive.Cx.rxabs_le_dbl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxabs_le_dbl

/-- info: 'TDLean.Constructive.Cx.rxhline_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxhline_alg

/-- info: 'TDLean.Constructive.Cx.rxline_h_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxline_h_der

/-- info: 'TDLean.Constructive.Cx.rxvline_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxvline_alg

/-- info: 'TDLean.Constructive.Cx.rxvder_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxvder_alg

/-- info: 'TDLean.Constructive.Cx.rxline_v_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxline_v_der

/-- info: 'TDLean.Constructive.Cx.rxnorm_h_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxnorm_h_sub

/-- info: 'TDLean.Constructive.Cx.rxnorm_v_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxnorm_v_sub

/-- info: 'TDLean.Constructive.Cx.rxcorner_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxcorner_alg

/-- info: 'TDLean.Constructive.Cx.rint_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_exact

/-- info: 'TDLean.Constructive.Cx.rxFB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxFB

/-- info: 'TDLean.Constructive.Cx.rxFB_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxFB_respects

/-- info: 'TDLean.Constructive.Cx.rxKK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxKK

/-- info: 'TDLean.Constructive.Cx.rxBK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxBK

/-- info: 'TDLean.Constructive.Cx.rxKK_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxKK_mul

/-- info: 'TDLean.Constructive.Cx.rxkder_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxkder_alg

/-- info: 'TDLean.Constructive.Cx.rxkz_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxkz_alg

/-- info: 'TDLean.Constructive.Cx.kern_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kern_hasDeriv

/-- info: 'TDLean.Constructive.Cx.ucs_cmulC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ucs_cmulC

/-- info: 'TDLean.Constructive.Cx.rx_cancel2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rx_cancel2

/-- info: 'TDLean.Constructive.Cx.rx_cancel3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rx_cancel3

/-- info: 'TDLean.Constructive.Cx.rxBB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxBB

/-- info: 'TDLean.Constructive.Cx.rxabs_le_of_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxabs_le_of_in

/-- info: 'TDLean.Constructive.Cx.rxin_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxin_box

/-- info: 'TDLean.Constructive.Cx.rxucs_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxucs_congr

/-- info: 'TDLean.Constructive.Cx.rxK_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxK_ucs

/-- info: 'TDLean.Constructive.Cx.rxK_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxK_bd

/-- info: 'TDLean.Constructive.Cx.rx_lines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rx_lines

/-- info: 'TDLean.Constructive.Cx.rxk2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxk2_alg

/-- info: 'TDLean.Constructive.Cx.rxk3_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxk3_alg

/-- info: 'TDLean.Constructive.Cx.rxk4_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rxk4_alg

/-- info: 'TDLean.Constructive.Cx.rint_K2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_K2

/-- info: 'TDLean.Constructive.Cx.rint_K3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_K3

/-- info: 'TDLean.Constructive.Cx.rint_K4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_K4
