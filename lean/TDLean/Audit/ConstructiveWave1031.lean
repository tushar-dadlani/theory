/-
  TDLean.Audit.ConstructiveWave1031 -- axiom guards for: Li coefficients from theta moments by an exact recursion (liMom, xiA, cPhi, liL); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiDef

/-! ### W1031

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.li_prod_sub_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_prod_sub_alg

/-- info: 'TDLean.Constructive.Cx.li_locuc_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_locuc_mul

/-- info: 'TDLean.Constructive.Cx.liPwω' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liPwω

/-- info: 'TDLean.Constructive.Cx.li_ofR_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_ofR_locuc

/-- info: 'TDLean.Constructive.Cx.li_abs_pw_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_abs_pw_le

/-- info: 'TDLean.Constructive.Cx.li_pw_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_pw_bd

/-- info: 'TDLean.Constructive.Cx.li_pw_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_pw_succ

/-- info: 'TDLean.Constructive.Cx.li_pw_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_pw_locuc

/-- info: 'TDLean.Constructive.Cx.liMomF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liMomF

/-- info: 'TDLean.Constructive.Cx.li_GV_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_GV_bd

/-- info: 'TDLean.Constructive.Cx.momF_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.momF_locuc

/-- info: 'TDLean.Constructive.Cx.momF_rdecay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.momF_rdecay

/-- info: 'TDLean.Constructive.Cx.liMom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liMom

/-- info: 'TDLean.Constructive.Cx.liMomH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liMomH

/-- info: 'TDLean.Constructive.Cx.liMom0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liMom0

/-- info: 'TDLean.Constructive.Cx.liD' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liD

/-- info: 'TDLean.Constructive.Cx.liD_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liD_pos

/-- info: 'TDLean.Constructive.Cx.liSg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liSg

/-- info: 'TDLean.Constructive.Cx.xiL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiL

/-- info: 'TDLean.Constructive.Cx.xiA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiA

/-- info: 'TDLean.Constructive.Cx.liSum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liSum

/-- info: 'TDLean.Constructive.Cx.cPhi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cPhi

/-- info: 'TDLean.Constructive.Cx.liStep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liStep

/-- info: 'TDLean.Constructive.Cx.liV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liV

/-- info: 'TDLean.Constructive.Cx.liL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liL

/-- info: 'TDLean.Constructive.Cx.liV_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liV_eq

/-- info: 'TDLean.Constructive.Cx.liSum_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liSum_congr

/-- info: 'TDLean.Constructive.Cx.liL_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liL_succ

/-- info: 'TDLean.Constructive.Cx.liL_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liL_one
