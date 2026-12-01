/-
  TDLean.Audit.MillenniumBSD25 -- axiom guards for **the coefficients of `E_p : y² = x³ − p²x`, uniform in the
  odd prime `p`** (`Millennium/BSDpRecip`, `BSDpCoeff`, `BSDpThetaQ3`): quadratic reciprocity `(q/p) = (p/q)` for
  `q ≡ 1 mod 4` (Gauss sum in `ℤ[C_q]`, symbolic in `p, q`), `aₙ(E_p) = (n/p) aₙ(32a2)` for all `n`, and the lattice
  coefficient `cPL p n` with `|cP p n| ≤ 6n`.
-/
import TDLean.Millennium.BSDpCoeff
import TDLean.Millennium.BSDpThetaQ3

/-- info: 'TDLean.Millennium.BSD.CF.legP_recip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.legP_recip

/-- info: 'TDLean.Millennium.BSD.CF.leg_chiP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.leg_chiP

/-- info: 'TDLean.Millennium.BSD.CF.ap_Wp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.ap_Wp

/-- info: 'TDLean.Millennium.BSD.CF.aN_Wp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.aN_Wp

/-- info: 'TDLean.Millennium.BSD.CF.aN_Wp_chiP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.aN_Wp_chiP

/-- info: 'TDLean.Millennium.BSD.MCx.cPL_eq_tcP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cPL_eq_tcP

/-- info: 'TDLean.Millennium.BSD.MCx.cP_eq_L' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cP_eq_L

/-- info: 'TDLean.Millennium.BSD.MCx.cPL_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cPL_lin

/-- info: 'TDLean.Millennium.BSD.MCx.cP_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cP_bd

/-- info: 'TDLean.Millennium.BSD.MCx.cP_eq_aN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cP_eq_aN
