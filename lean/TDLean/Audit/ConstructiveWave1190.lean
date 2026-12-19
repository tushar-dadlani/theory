/-
  TDLean.Audit.ConstructiveWave1190 -- axiom guards for: Davenport–Heilbronn control: CxDHArch; Move 19 (a function known to violate its own RH; says nothing about ζ)

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDHArch

/-! ### W1190

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pyk3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyk3

/-- info: 'TDLean.Constructive.Cx.eLm3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eLm3

/-- info: 'TDLean.Constructive.Cx.dhzq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhzq

/-- info: 'TDLean.Constructive.Cx.spE3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spE3

/-- info: 'TDLean.Constructive.Cx.spZq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spZq

/-- info: 'TDLean.Constructive.Cx.wfE3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfE3

/-- info: 'TDLean.Constructive.Cx.pyk3_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pyk3_nn

/-- info: 'TDLean.Constructive.Cx.eLm3_arg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eLm3_arg

/-- info: 'TDLean.Constructive.Cx.eLm3_z' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eLm3_z

/-- info: 'TDLean.Constructive.Cx.ez_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ez_zero

/-- info: 'TDLean.Constructive.Cx.ez_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ez_pos

/-- info: 'TDLean.Constructive.Cx.ez_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ez_bd

/-- info: 'TDLean.Constructive.Cx.spE3_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spE3_bd

/-- info: 'TDLean.Constructive.Cx.h3_db' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.h3_db

/-- info: 'TDLean.Constructive.Cx.dbE3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbE3

/-- info: 'TDLean.Constructive.Cx.dhG3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhG3

/-- info: 'TDLean.Constructive.Cx.eLm3_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eLm3_zero

/-- info: 'TDLean.Constructive.Cx.eLm3_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eLm3_succ

/-- info: 'TDLean.Constructive.Cx.ge30I' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge30I

/-- info: 'TDLean.Constructive.Cx.ge3OK1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge3OK1

/-- info: 'TDLean.Constructive.Cx.ge3OK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge3OK

/-- info: 'TDLean.Constructive.Cx.ge3OK1_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge3OK1_spec

/-- info: 'TDLean.Constructive.Cx.ge3Inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge3Inv

/-- info: 'TDLean.Constructive.Cx.ge3Init' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge3Init

/-- info: 'TDLean.Constructive.Cx.ge3Init_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge3Init_inv

/-- info: 'TDLean.Constructive.Cx.ge3Step_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge3Step_inv

/-- info: 'TDLean.Constructive.Cx.geSpE3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geSpE3

/-- info: 'TDLean.Constructive.Cx.ge3SpE_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge3SpE_in

/-- info: 'TDLean.Constructive.Cx.ge3Tm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge3Tm

/-- info: 'TDLean.Constructive.Cx.ge3Rs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge3Rs

/-- info: 'TDLean.Constructive.Cx.ge3TI' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge3TI

/-- info: 'TDLean.Constructive.Cx.ge3Run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge3Run

/-- info: 'TDLean.Constructive.Cx.ge3Run_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge3Run_in

/-- info: 'TDLean.Constructive.Cx.ge3Rs_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge3Rs_snoc

/-- info: 'TDLean.Constructive.Cx.dsum_ge3Rs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_ge3Rs

/-- info: 'TDLean.Constructive.Cx.ge3Sum_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge3Sum_in

/-- info: 'TDLean.Constructive.Cx.eLm3_anti' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eLm3_anti

/-- info: 'TDLean.Constructive.Cx.geTB3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geTB3

/-- info: 'TDLean.Constructive.Cx.geTB3_nn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geTB3_nn

/-- info: 'TDLean.Constructive.Cx.ge3TB_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge3TB_bd

/-- info: 'TDLean.Constructive.Cx.ge3_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge3_tail

/-- info: 'TDLean.Constructive.Cx.dh3_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dh3_tail

/-- info: 'TDLean.Constructive.Cx.dhG3_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhG3_near

/-- info: 'TDLean.Constructive.Cx.ge3GI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge3GI

/-- info: 'TDLean.Constructive.Cx.dhG3_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhG3_in

/-- info: 'TDLean.Constructive.Cx.dhGt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhGt

/-- info: 'TDLean.Constructive.Cx.dhArch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhArch

/-- info: 'TDLean.Constructive.Cx.dig3I' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dig3I

/-- info: 'TDLean.Constructive.Cx.dhz3I' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhz3I

/-- info: 'TDLean.Constructive.Cx.dhz4I' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhz4I

/-- info: 'TDLean.Constructive.Cx.ge3GtI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge3GtI

/-- info: 'TDLean.Constructive.Cx.dhGt_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhGt_in

/-- info: 'TDLean.Constructive.Cx.dhArchI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhArchI

/-- info: 'TDLean.Constructive.Cx.dhArch_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhArch_in

/-- info: 'TDLean.Constructive.Cx.dhLog' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhLog

/-- info: 'TDLean.Constructive.Cx.ln5I' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ln5I

/-- info: 'TDLean.Constructive.Cx.ln5_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ln5_in

/-- info: 'TDLean.Constructive.Cx.dhLogI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhLogI

/-- info: 'TDLean.Constructive.Cx.dhLog_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dhLog_in
