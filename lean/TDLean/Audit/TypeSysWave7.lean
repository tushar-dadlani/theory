/-
  TDLean.Audit.TypeSysWave7 -- axiom guards for: TypeSys W7: strong normalisation of lambda P2, subject reduction for every PTS, and lambda P2 does not prove 0 = 1.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.TypeSys.Leibniz
import TDLean.TypeSys.SnP2

/-! ### TypeSys W7: strong normalisation of lambda P2, subject reduction for every PTS, and lambda P2 does not prove 0 = 1

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.TypeSys.ip' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ip

/-- info: 'TDLean.TypeSys.ip_kind' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ip_kind

/-- info: 'TDLean.TypeSys.ip_arr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ip_arr

/-- info: 'TDLean.TypeSys.ip_cand' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ip_cand

/-- info: 'TDLean.TypeSys.ip_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ip_lift

/-- info: 'TDLean.TypeSys.ip_lift1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ip_lift1

/-- info: 'TDLean.TypeSys.ip_mask' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ip_mask

/-- info: 'TDLean.TypeSys.ip_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ip_inst

/-- info: 'TDLean.TypeSys.ip_inst_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ip_inst_term

/-- info: 'TDLean.TypeSys.ip_par' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ip_par

/-- info: 'TDLean.TypeSys.ip_star' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ip_star

/-- info: 'TDLean.TypeSys.ip_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ip_conv

/-- info: 'TDLean.TypeSys.AdeqP' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.AdeqP

/-- info: 'TDLean.TypeSys.fundP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.fundP

/-- info: 'TDLean.TypeSys.adeqP_var' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.adeqP_var

/-- info: 'TDLean.TypeSys.lamP2_sn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.lamP2_sn

/-- info: 'TDLean.TypeSys.starpar_conv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.starpar_conv

/-- info: 'TDLean.TypeSys.pi_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.pi_inj

/-- info: 'TDLean.TypeSys.conv_srt_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.conv_srt_pi

/-- info: 'TDLean.TypeSys.conv_pi_vh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.conv_pi_vh

/-- info: 'TDLean.TypeSys.conv_srt_vh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.conv_srt_vh

/-- info: 'TDLean.TypeSys.gen_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.gen_pi

/-- info: 'TDLean.TypeSys.der_ty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.der_ty

/-- info: 'TDLean.TypeSys.CStep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.CStep

/-- info: 'TDLean.TypeSys.subred_ctx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.subred_ctx

/-- info: 'TDLean.TypeSys.subred_pts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.subred_pts

/-- info: 'TDLean.TypeSys.subred_pts_star' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.subred_pts_star

/-- info: 'TDLean.TypeSys.ne_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.ne_head

/-- info: 'TDLean.TypeSys.head_nopi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.head_nopi

/-- info: 'TDLean.TypeSys.head_fam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.head_fam

/-- info: 'TDLean.TypeSys.eqT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.eqT

/-- info: 'TDLean.TypeSys.leibniz_neq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.leibniz_neq

/-- info: 'TDLean.TypeSys.num_neq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.num_neq

/-- info: 'TDLean.TypeSys.zero_ne_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.zero_ne_one

/-- info: 'TDLean.TypeSys.Eq_db' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.Eq_db

