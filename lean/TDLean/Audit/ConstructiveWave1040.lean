/-
  TDLean.Audit.ConstructiveWave1040 -- axiom guards for: soundness of the Li certificate (li_cert_sound); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiSound

/-! ### W1040

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qSum_congrQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qSum_congrQ

/-- info: 'TDLean.Constructive.Cx.li_abs_sub0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_abs_sub0

/-- info: 'TDLean.Constructive.Cx.li_abs_mulQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_abs_mulQ

/-- info: 'TDLean.Constructive.Cx.li_abs_ofQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_abs_ofQ

/-- info: 'TDLean.Constructive.Cx.li_abs_mul_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_abs_mul_le

/-- info: 'TDLean.Constructive.Cx.li_abs_add_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_abs_add_le

/-- info: 'TDLean.Constructive.Cx.li_xiL_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_xiL_bd

/-- info: 'TDLean.Constructive.Cx.li_xiA_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_xiA_bd

/-- info: 'TDLean.Constructive.Cx.li_cPhi_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_cPhi_bd

/-- info: 'TDLean.Constructive.Cx.liGs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liGs

/-- info: 'TDLean.Constructive.Cx.li_conv_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_conv_rec

/-- info: 'TDLean.Constructive.Cx.liDel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liDel

/-- info: 'TDLean.Constructive.Cx.li_conv_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_conv_split

/-- info: 'TDLean.Constructive.Cx.li_ofQ_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_ofQ_mul

/-- info: 'TDLean.Constructive.Cx.li_sigma_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_sigma_bd

/-- info: 'TDLean.Constructive.Cx.liPs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liPs

/-- info: 'TDLean.Constructive.Cx.li_cpsi0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_cpsi0

/-- info: 'TDLean.Constructive.Cx.li_delta_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_delta_eq

/-- info: 'TDLean.Constructive.Cx.li_cpsi_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_cpsi_bd

/-- info: 'TDLean.Constructive.Cx.li_neg_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_neg_abs

/-- info: 'TDLean.Constructive.Cx.li_cert_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_cert_sound
