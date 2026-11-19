/-
  TDLean.Audit.ConstructiveWave1032 -- axiom guards for: polynomial pieces and their exact integrals for the moments (li_piece); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiPoly

/-! ### W1032

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.liPq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liPq

/-- info: 'TDLean.Constructive.Cx.li_pw_ofQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_pw_ofQ

/-- info: 'TDLean.Constructive.Cx.li_pw_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_pw_le

/-- info: 'TDLean.Constructive.Cx.li_rr3_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_rr3_alg

/-- info: 'TDLean.Constructive.Cx.li_derRM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_derRM

/-- info: 'TDLean.Constructive.Cx.li_mq_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_mq_le

/-- info: 'TDLean.Constructive.Cx.li_nat_b1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_nat_b1

/-- info: 'TDLean.Constructive.Cx.li_nat_b2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_nat_b2

/-- info: 'TDLean.Constructive.Cx.li_nat_b3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_nat_b3

/-- info: 'TDLean.Constructive.Cx.li_nat_b4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_nat_b4

/-- info: 'TDLean.Constructive.Cx.li_abs_add2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_abs_add2

/-- info: 'TDLean.Constructive.Cx.li_pw_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_pw_der

/-- info: 'TDLean.Constructive.Cx.lpoly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lpoly

/-- info: 'TDLean.Constructive.Cx.lanti' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lanti

/-- info: 'TDLean.Constructive.Cx.lantiQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lantiQ

/-- info: 'TDLean.Constructive.Cx.li_lpoly_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_lpoly_uci

/-- info: 'TDLean.Constructive.Cx.li_lanti_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_lanti_der

/-- info: 'TDLean.Constructive.Cx.li_lanti_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_lanti_resp

/-- info: 'TDLean.Constructive.Cx.li_lanti_ofQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_lanti_ofQ

/-- info: 'TDLean.Constructive.Cx.li_lpoly_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_lpoly_int

/-- info: 'TDLean.Constructive.Cx.li_dom4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_dom4

/-- info: 'TDLean.Constructive.Cx.li_uci_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_uci_mul

/-- info: 'TDLean.Constructive.Cx.liT3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liT3

/-- info: 'TDLean.Constructive.Cx.liE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liE

/-- info: 'TDLean.Constructive.Cx.li_T3_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_T3_alg

/-- info: 'TDLean.Constructive.Cx.li_dist_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_dist_alg

/-- info: 'TDLean.Constructive.Cx.li_sub_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_sub_alg

/-- info: 'TDLean.Constructive.Cx.li_piece' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_piece
