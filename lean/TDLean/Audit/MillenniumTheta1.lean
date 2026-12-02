/-
  TDLean.Audit.MillenniumTheta1 -- axiom guards for **the square-root identity `S_n = u_n c(n)²`**
  (`Millennium/BSDTheta3h1`, plan in `docs/theta_correspondence_plan.md`): Tunnell's counts and the square root
  `c(n) = (2B − A)/2`, the general vanishing for `n ≡ 5, 7 (mod 8)`, kernel checks of the identity for all odd
  squarefree `n < 120`, and the Fricke symmetry of `κ` for odd `n < 60`.
-/
import TDLean.Millennium.BSDTheta3h1

/-- info: 'TDLean.Millennium.BSD.Th3h.isqrtN_ok_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Th3h.isqrtN_ok_lt

/-- info: 'TDLean.Millennium.BSD.Th3h.cT_samples' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Th3h.cT_samples

/-- info: 'TDLean.Millennium.BSD.Th3h.sgnRep_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Th3h.sgnRep_eq

/-- info: 'TDLean.Millennium.BSD.Th3h.qf_mod8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Th3h.qf_mod8

/-- info: 'TDLean.Millennium.BSD.Th3h.repA_repB_zero_mod8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Th3h.repA_repB_zero_mod8

/-- info: 'TDLean.Millennium.BSD.Th3h.predS_mod8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Th3h.predS_mod8

/-- info: 'TDLean.Millennium.BSD.Th3h.idOk_lt120_a' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Th3h.idOk_lt120_a

/-- info: 'TDLean.Millennium.BSD.Th3h.idOk_lt120_b' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Th3h.idOk_lt120_b

/-- info: 'TDLean.Millennium.BSD.Th3h.idOk_more' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Th3h.idOk_more

/-- info: 'TDLean.Millennium.BSD.Th3h.cT_more' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Th3h.cT_more

/-- info: 'TDLean.Millennium.BSD.Th3h.frickeOk_lt60' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Th3h.frickeOk_lt60
