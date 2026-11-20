/-
  TDLean.Audit.ConstructiveWave1083 -- axiom guards for: exact theta identities: Σ(λ−1/4)e^{−λ} = 1/8, Φ̃′(0) = Φ̃‴(0) = 0 (jo_id_n1, jo_id_c1, jo_id_c3); Move 15

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxJgOddB

/-! ### W1083

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.jo_db_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_db_congr

/-- info: 'TDLean.Constructive.Cx.jo_db_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_db_add

/-- info: 'TDLean.Constructive.Cx.jo_db_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_db_cmul

/-- info: 'TDLean.Constructive.Cx.jL0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jL0

/-- info: 'TDLean.Constructive.Cx.jL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jL

/-- info: 'TDLean.Constructive.Cx.jRho' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jRho

/-- info: 'TDLean.Constructive.Cx.jo_lev0_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_lev0_term

/-- info: 'TDLean.Constructive.Cx.jo_lev0_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_lev0_alg

/-- info: 'TDLean.Constructive.Cx.jo_norm_exp_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_norm_exp_half

/-- info: 'TDLean.Constructive.Cx.jo_norm_m2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_norm_m2

/-- info: 'TDLean.Constructive.Cx.jo_lev0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_lev0

/-- info: 'TDLean.Constructive.Cx.jo_lev1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_lev1

/-- info: 'TDLean.Constructive.Cx.jo_lev2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_lev2

/-- info: 'TDLean.Constructive.Cx.jo_lev3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_lev3

/-- info: 'TDLean.Constructive.Cx.jo_lev4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_lev4

/-- info: 'TDLean.Constructive.Cx.jo_lev5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_lev5

/-- info: 'TDLean.Constructive.Cx.joPv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.joPv

/-- info: 'TDLean.Constructive.Cx.jo_arg0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_arg0

/-- info: 'TDLean.Constructive.Cx.jo_B0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_B0

/-- info: 'TDLean.Constructive.Cx.jo_C_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_C_zero

/-- info: 'TDLean.Constructive.Cx.joCo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.joCo

/-- info: 'TDLean.Constructive.Cx.joDegb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.joDegb

/-- info: 'TDLean.Constructive.Cx.joPs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.joPs

/-- info: 'TDLean.Constructive.Cx.jo_Ps_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_Ps_add

/-- info: 'TDLean.Constructive.Cx.jo_Ps_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_Ps_cmul

/-- info: 'TDLean.Constructive.Cx.jo_Ps_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_Ps_congr

/-- info: 'TDLean.Constructive.Cx.jo_Ps_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_Ps_zero

/-- info: 'TDLean.Constructive.Cx.jo_Ps_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_Ps_single

/-- info: 'TDLean.Constructive.Cx.jo_Pv_ps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_Pv_ps

/-- info: 'TDLean.Constructive.Cx.jZ0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jZ0

/-- info: 'TDLean.Constructive.Cx.jo_dom0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_dom0

/-- info: 'TDLean.Constructive.Cx.jo_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_val

/-- info: 'TDLean.Constructive.Cx.jFk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jFk

/-- info: 'TDLean.Constructive.Cx.jo_Fk_ps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_Fk_ps

/-- info: 'TDLean.Constructive.Cx.jo_db1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_db1

/-- info: 'TDLean.Constructive.Cx.jo_db3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_db3

/-- info: 'TDLean.Constructive.Cx.jo_db5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_db5

/-- info: 'TDLean.Constructive.Cx.jo_v1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_v1

/-- info: 'TDLean.Constructive.Cx.jo_v3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_v3

/-- info: 'TDLean.Constructive.Cx.jo_v5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_v5

/-- info: 'TDLean.Constructive.Cx.jo_lin2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_lin2

/-- info: 'TDLean.Constructive.Cx.jo_norm_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_norm_q

/-- info: 'TDLean.Constructive.Cx.jcN1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jcN1

/-- info: 'TDLean.Constructive.Cx.jcC1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jcC1

/-- info: 'TDLean.Constructive.Cx.jcC3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jcC3

/-- info: 'TDLean.Constructive.Cx.jTm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jTm

/-- info: 'TDLean.Constructive.Cx.jo_Tm_n1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_Tm_n1

/-- info: 'TDLean.Constructive.Cx.jo_Tm_c1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_Tm_c1

/-- info: 'TDLean.Constructive.Cx.jo_Tm_c3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_Tm_c3

/-- info: 'TDLean.Constructive.Cx.jo_q_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_q_val

/-- info: 'TDLean.Constructive.Cx.jo_dbc1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_dbc1

/-- info: 'TDLean.Constructive.Cx.jo_dbT_n1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_dbT_n1

/-- info: 'TDLean.Constructive.Cx.jo_id_n1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_id_n1

/-- info: 'TDLean.Constructive.Cx.jo_dbc1a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_dbc1a

/-- info: 'TDLean.Constructive.Cx.jo_dbc1b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_dbc1b

/-- info: 'TDLean.Constructive.Cx.jo_dbT_c1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_dbT_c1

/-- info: 'TDLean.Constructive.Cx.jo_id_c1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_id_c1

/-- info: 'TDLean.Constructive.Cx.jo_dbc3a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_dbc3a

/-- info: 'TDLean.Constructive.Cx.jo_dbc3b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_dbc3b

/-- info: 'TDLean.Constructive.Cx.jo_dbc3c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_dbc3c

/-- info: 'TDLean.Constructive.Cx.jo_dbT_c3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_dbT_c3

/-- info: 'TDLean.Constructive.Cx.jo_id_c3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_id_c3

/-- info: 'TDLean.Constructive.Cx.jo_Ps_n1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_Ps_n1

/-- info: 'TDLean.Constructive.Cx.jo_Ps_c1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jo_Ps_c1
