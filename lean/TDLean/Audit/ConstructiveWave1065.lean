/-
  TDLean.Audit.ConstructiveWave1065 -- axiom guards for: rational parameter facts (lq_*, lc_fin); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiRHB

/-! ### W1065

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lq_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_R

/-- info: 'TDLean.Constructive.Cx.lq_1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_1

/-- info: 'TDLean.Constructive.Cx.lq_2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_2

/-- info: 'TDLean.Constructive.Cx.lq_3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_3

/-- info: 'TDLean.Constructive.Cx.lq_4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_4

/-- info: 'TDLean.Constructive.Cx.lq_7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_7

/-- info: 'TDLean.Constructive.Cx.lq_6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_6

/-- info: 'TDLean.Constructive.Cx.lq_xs'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_xs'

/-- info: 'TDLean.Constructive.Cx.lq_abs1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_abs1

/-- info: 'TDLean.Constructive.Cx.lq_abs_hb' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_abs_hb

/-- info: 'TDLean.Constructive.Cx.lq_abs_hb'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_abs_hb'

/-- info: 'TDLean.Constructive.Cx.lq_abs_b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_abs_b

/-- info: 'TDLean.Constructive.Cx.lq_abs_nb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_abs_nb

/-- info: 'TDLean.Constructive.Cx.lq_m1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_m1

/-- info: 'TDLean.Constructive.Cx.lq_m2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_m2

/-- info: 'TDLean.Constructive.Cx.lq_m3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_m3

/-- info: 'TDLean.Constructive.Cx.lq_m4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_m4

/-- info: 'TDLean.Constructive.Cx.lq_off_hb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_off_hb

/-- info: 'TDLean.Constructive.Cx.lq_off_hb'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_off_hb'

/-- info: 'TDLean.Constructive.Cx.lq_off_m' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lq_off_m

/-- info: 'TDLean.Constructive.Cx.lcM' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lcM

/-- info: 'TDLean.Constructive.Cx.lcC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lcC

/-- info: 'TDLean.Constructive.Cx.lcR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lcR

/-- info: 'TDLean.Constructive.Cx.lcR_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lcR_bd

/-- info: 'TDLean.Constructive.Cx.lc_kg1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_kg1

/-- info: 'TDLean.Constructive.Cx.lc_kg2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_kg2

/-- info: 'TDLean.Constructive.Cx.lc_kg7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_kg7

/-- info: 'TDLean.Constructive.Cx.lc_c0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_c0

/-- info: 'TDLean.Constructive.Cx.lc_c0g' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_c0g

/-- info: 'TDLean.Constructive.Cx.lc_E0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_E0

/-- info: 'TDLean.Constructive.Cx.lc_M1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_M1

/-- info: 'TDLean.Constructive.Cx.lc_38' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_38

/-- info: 'TDLean.Constructive.Cx.lc_7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_7

/-- info: 'TDLean.Constructive.Cx.lc_B7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_B7

/-- info: 'TDLean.Constructive.Cx.lc_cX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_cX

/-- info: 'TDLean.Constructive.Cx.lc_hy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_hy

/-- info: 'TDLean.Constructive.Cx.lc_hx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_hx

/-- info: 'TDLean.Constructive.Cx.lc_hin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_hin

/-- info: 'TDLean.Constructive.Cx.lc_prod_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_prod_q

/-- info: 'TDLean.Constructive.Cx.lc_fin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_fin
