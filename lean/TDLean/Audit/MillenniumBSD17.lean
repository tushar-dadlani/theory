/-
  TDLean.Audit.MillenniumBSD17 -- axiom guards for the rank-2 certificate at `w = 1` for `y² = x³ − 17x`
  (conductor 9248), choice-free: `Λ(w) = I(w) + I(2 − w)` (sign `+1`, shift `log 17`, generic in the coefficients),
  `Λ' = I'(w) − I'(2 − w)`, `Λ'(1) = 0`, `Λ'' = I''(w) + I''(2 − w)`, and `Re Λ''(1) ≥ 20` from a coefficient table
  (`Millennium/BSD17LTwoCx1`–`5`, `Millennium/BSD17LTwoCx`).
-/
import TDLean.Millennium.BSD17LTwoCx

/-! ### BSD rank 2, conductor 9248: `Λ'(1) = 0`, `Re Λ''(1) ≥ 20`, choice-free

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Millennium.BSD.MCx.HvA_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.HvA_split

/-- info: 'TDLean.Millennium.BSD.MCx.IvA_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvA_congr

/-- info: 'TDLean.Millennium.BSD.MCx.thBA_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.thBA_right

/-- info: 'TDLean.Millennium.BSD.MCx.rem17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.rem17

/-- info: 'TDLean.Millennium.BSD.MCx.HvA_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.HvA_rem

/-- info: 'TDLean.Millennium.BSD.MCx.HvA_rem1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.HvA_rem1

/-- info: 'TDLean.Millennium.BSD.MCx.IvCA_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvCA_hasDeriv

/-- info: 'TDLean.Millennium.BSD.MCx.IvCA'_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvCA'_hasDeriv

/-- info: 'TDLean.Millennium.BSD.MCx.IvCA''_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvCA''_bd

/-- info: 'TDLean.Millennium.BSD.MCx.LamTwo_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamTwo_symm

/-- info: 'TDLean.Millennium.BSD.MCx.LamTwo_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamTwo_hasDeriv

/-- info: 'TDLean.Millennium.BSD.MCx.LamTwo'_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamTwo'_hasDeriv

/-- info: 'TDLean.Millennium.BSD.MCx.LamTwo'_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamTwo'_one

/-- info: 'TDLean.Millennium.BSD.MCx.LamTwo''_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamTwo''_one

/-- info: 'TDLean.Millennium.BSD.MCx.gD2A_tpb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gD2A_tpb

/-- info: 'TDLean.Millennium.BSD.MCx.gD2A_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gD2A_locuc

/-- info: 'TDLean.Millennium.BSD.MCx.gD2A_tsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gD2A_tsum

/-- info: 'TDLean.Millennium.BSD.MCx.IvCA''_tsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvCA''_tsum

/-- info: 'TDLean.Millennium.BSD.MCx.one_add_le_exp'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.one_add_le_exp'

/-- info: 'TDLean.Millennium.BSD.MCx.sq_le_Cexp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sq_le_Cexp

/-- info: 'TDLean.Millennium.BSD.MCx.HInt_re_cmul_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.HInt_re_cmul_le

/-- info: 'TDLean.Millennium.BSD.MCx.HInt_re_shift2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.HInt_re_shift2

/-- info: 'TDLean.Millennium.BSD.MCx.termUB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.termUB

/-- info: 'TDLean.Millennium.BSD.MCx.term0LB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.term0LB

/-- info: 'TDLean.Millennium.BSD.MCx.TT_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.TT_up

/-- info: 'TDLean.Millennium.BSD.MCx.iota0_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.iota0_le

/-- info: 'TDLean.Millennium.BSD.MCx.beta_ge17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.beta_ge17

/-- info: 'TDLean.Millennium.BSD.MCx.einv_le17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.einv_le17

/-- info: 'TDLean.Millennium.BSD.MCx.epsU17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.epsU17

/-- info: 'TDLean.Millennium.BSD.MCx.termQ17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.termQ17

/-- info: 'TDLean.Millennium.BSD.MCx.term0_ge17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.term0_ge17

/-- info: 'TDLean.Millennium.BSD.MCx.head_sum17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.head_sum17

/-- info: 'TDLean.Millennium.BSD.MCx.tail_term17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tail_term17

/-- info: 'TDLean.Millennium.BSD.MCx.tail_sum17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tail_sum17

/-- info: 'TDLean.Millennium.BSD.MCx.IvC17''_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvC17''_one_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamTwo''_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamTwo''_one_ge

/-- info: 'TDLean.Millennium.BSD.MCx.BSD17_LTwo_cf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.BSD17_LTwo_cf
