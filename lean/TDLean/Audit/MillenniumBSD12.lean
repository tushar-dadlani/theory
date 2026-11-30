/-
  TDLean.Audit.MillenniumBSD12 -- axiom guards for BSD rank 1 for `y² = x³ − 25x` (Cremona 800), analytic side,
  choice-free: the Dirichlet series is `L(W800, s)`, `Λ(1) = 0`, the derivative `Λ'(w) = I₈'(w) + I₈'(2 − w)`
  and `Re Λ'(1) ≥ 1` (`Millennium/BSD800LOneCx1`–`4`, `Millennium/BSD800Cx`).
-/
import TDLean.Millennium.BSD800Cx

/-! ### BSD rank 1, conductor 800: `Λ'(1) ≠ 0`, choice-free

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Millennium.BSD.MCx.c800_W800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.c800_W800

/-- info: 'TDLean.Millennium.BSD.MCx.LB_W800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LB_W800

/-- info: 'TDLean.Millennium.BSD.MCx.L_W800_cont'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.L_W800_cont'

/-- info: 'TDLean.Millennium.BSD.MCx.Lam800_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Lam800_one

/-- info: 'TDLean.Millennium.BSD.MCx.IvC8'_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvC8'_respects

/-- info: 'TDLean.Millennium.BSD.MCx.Lam800_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Lam800_hasDeriv

/-- info: 'TDLean.Millennium.BSD.MCx.Lam800'_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Lam800'_one

/-- info: 'TDLean.Millennium.BSD.MCx.locuc_mulA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.locuc_mulA

/-- info: 'TDLean.Millennium.BSD.MCx.gD_tpb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gD_tpb

/-- info: 'TDLean.Millennium.BSD.MCx.gD_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gD_locuc

/-- info: 'TDLean.Millennium.BSD.MCx.gD_tsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gD_tsum

/-- info: 'TDLean.Millennium.BSD.MCx.IvC8'_tsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvC8'_tsum

/-- info: 'TDLean.Millennium.BSD.MCx.HInt_re_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.HInt_re_nonneg

/-- info: 'TDLean.Millennium.BSD.MCx.HInt_re_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.HInt_re_mono

/-- info: 'TDLean.Millennium.BSD.MCx.TT_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.TT_rec

/-- info: 'TDLean.Millennium.BSD.MCx.eE_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.eE_real

/-- info: 'TDLean.Millennium.BSD.MCx.gD_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gD_real

/-- info: 'TDLean.Millennium.BSD.MCx.termB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.termB

/-- info: 'TDLean.Millennium.BSD.MCx.term0B' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.term0B

/-- info: 'TDLean.Millennium.BSD.MCx.TT2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.TT2

/-- info: 'TDLean.Millennium.BSD.MCx.TT10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.TT10

/-- info: 'TDLean.Millennium.BSD.MCx.TTm_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.TTm_ge

/-- info: 'TDLean.Millennium.BSD.MCx.c8_mod4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.c8_mod4

/-- info: 'TDLean.Millennium.BSD.MCx.c8_mod5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.c8_mod5

/-- info: 'TDLean.Millennium.BSD.MCx.cA_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cA_le

/-- info: 'TDLean.Millennium.BSD.MCx.c800_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.c800_one

/-- info: 'TDLean.Millennium.BSD.MCx.t2_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.t2_le

/-- info: 'TDLean.Millennium.BSD.MCx.head_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.head_term

/-- info: 'TDLean.Millennium.BSD.MCx.tail_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tail_term

/-- info: 'TDLean.Millennium.BSD.MCx.expLB_le'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.expLB_le'

/-- info: 'TDLean.Millennium.BSD.MCx.term0_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.term0_ge

/-- info: 'TDLean.Millennium.BSD.MCx.head_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.head_sum

/-- info: 'TDLean.Millennium.BSD.MCx.tail_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tail_sum

/-- info: 'TDLean.Millennium.BSD.MCx.C8_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.C8_ge

/-- info: 'TDLean.Millennium.BSD.MCx.IvC8'_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvC8'_one_ge

/-- info: 'TDLean.Millennium.BSD.MCx.Lam800'_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Lam800'_one_ge

/-- info: 'TDLean.Millennium.BSD.MCx.oneB_ball2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.oneB_ball2

/-- info: 'TDLean.Millennium.BSD.MCx.BSD_W800_cf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.BSD_W800_cf
