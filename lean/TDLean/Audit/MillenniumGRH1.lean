/-
  TDLean.Audit.MillenniumGRH1 -- axiom guards for **GRH for `L(E_p, s)`, `E_p : y² = x³ − p²x`, first rungs**
  (`Millennium/GRHpLineG`, `GRHp3TruncG`, `GRHp3EvalG`, `GRHp3CoefG`, `GRHp3CertG`): `Λ_p(1 + it)` real for root
  number `+1` (imaginary for `−1`), the line function and sign-change zeros of `Λ_p`, a certified evaluator of
  `Λ_3(1 + it)` (truncation, third-order midpoint rule with kernel-checked piece errors and values), and seven
  zeros of `L(E_3, s)` on the line `Re s = 1` with heights in `[0, 9.3]`.
-/
import TDLean.Millennium.GRHp3CertG

/-- info: 'TDLean.Millennium.BSD.MCx.cj_IvCPG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cj_IvCPG

/-- info: 'TDLean.Millennium.BSD.MCx.cj_LamPG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cj_LamPG

/-- info: 'TDLean.Millennium.BSD.MCx.LamP_line_cjG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamP_line_cjG

/-- info: 'TDLean.Millennium.BSD.MCx.LamP_line_imG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamP_line_imG

/-- info: 'TDLean.Millennium.BSD.MCx.LamP_line_reG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamP_line_reG

/-- info: 'TDLean.Millennium.BSD.MCx.LamWp_line_imG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamWp_line_imG

/-- info: 'TDLean.Millennium.BSD.MCx.LamWp_line_reG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamWp_line_reG

/-- info: 'TDLean.Millennium.BSD.MCx.lamEntPG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lamEntPG

/-- info: 'TDLean.Millennium.BSD.MCx.lamGEntG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lamGEntG

/-- info: 'TDLean.Millennium.BSD.MCx.lamLinePG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lamLinePG

/-- info: 'TDLean.Millennium.BSD.MCx.lamP_sgn_zeroG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lamP_sgn_zeroG

/-- info: 'TDLean.Millennium.BSD.MCx.lam3_loG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lam3_loG

/-- info: 'TDLean.Millennium.BSD.MCx.lam3_hiG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lam3_hiG

/-- info: 'TDLean.Millennium.BSD.MCx.tailM3G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tailM3G

/-- info: 'TDLean.Millennium.BSD.MCx.tailU3G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tailU3G

/-- info: 'TDLean.Millennium.BSD.MCx.IvP3_truncG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvP3_truncG

/-- info: 'TDLean.Millennium.BSD.MCx.pw_hiG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.pw_hiG

/-- info: 'TDLean.Millennium.BSD.MCx.pw_loG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.pw_loG

/-- info: 'TDLean.Millennium.BSD.MCx.eCk_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.eCk_bounds

/-- info: 'TDLean.Millennium.BSD.MCx.ball_rnd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.ball_rnd

/-- info: 'TDLean.Millennium.BSD.MCx.term_remG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.term_remG

/-- info: 'TDLean.Millennium.BSD.MCx.piece_remG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.piece_remG

/-- info: 'TDLean.Millennium.BSD.MCx.pieceG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.pieceG

/-- info: 'TDLean.Millennium.BSD.MCx.runEG_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.runEG_int

/-- info: 'TDLean.Millennium.BSD.MCx.ball_TG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.ball_TG

/-- info: 'TDLean.Millennium.BSD.MCx.runVG_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.runVG_sum

/-- info: 'TDLean.Millennium.BSD.MCx.rlam_twoG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.rlam_twoG

/-- info: 'TDLean.Millennium.BSD.MCx.lam3_valG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lam3_valG

/-- info: 'TDLean.Millennium.BSD.MCx.cPL3_a' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cPL3_a

/-- info: 'TDLean.Millennium.BSD.MCx.cP3_ct3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cP3_ct3

/-- info: 'TDLean.Millennium.BSD.MCx.datG3E_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.datG3E_ok

/-- info: 'TDLean.Millennium.BSD.MCx.datG3V7_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.datG3V7_ok

/-- info: 'TDLean.Millennium.BSD.MCx.lam3V0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lam3V0

/-- info: 'TDLean.Millennium.BSD.MCx.lam3V7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lam3V7

/-- info: 'TDLean.Millennium.BSD.MCx.lam3StG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lam3StG

/-- info: 'TDLean.Millennium.BSD.MCx.lam3Z6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lam3Z6

/-- info: 'TDLean.Millennium.BSD.MCx.E3_zeros_lineG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.E3_zeros_lineG
