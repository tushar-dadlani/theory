/-
  TDLean.Audit.MillenniumBSD27 -- axiom guards for **the lattice Poisson identity of `E_p : y² = x³ − p²x`, uniform
  in the odd prime `p`** (`Constructive/CxBSDpFour1–5`, `CxBSDpFt`: the mod-`p` transform of `χ_p(v² + w²)` is
  `p·χ_p(k² + l²)`, the CRT split mod `4p`, sign `sgnP p`), and **`L_Wp_cf`** (`Millennium/BSDpCx`): the entire
  continuation and functional equation of `L(E_p, s)` with root number `sgnP p · χ_p(2)`, for every odd prime `p`,
  unconditionally.
-/
import TDLean.Millennium.BSDpCx

/-- info: 'TDLean.Constructive.Cx.sgnP_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sgnP_sq

/-- info: 'TDLean.Constructive.Cx.LatP_transform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LatP_transform

/-- info: 'TDLean.Constructive.Cx.fourierP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fourierP

/-- info: 'TDLean.Constructive.Cx.That_valP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.That_valP

/-- info: 'TDLean.Constructive.Cx.rhatP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhatP

/-- info: 'TDLean.Constructive.Cx.sum_eP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sum_eP

/-- info: 'TDLean.Constructive.Cx.fibP_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fibP_val

/-- info: 'TDLean.Constructive.Cx.chiP_legP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chiP_legP

/-- info: 'TDLean.Millennium.BSD.MCx.L_Wp_cf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.L_Wp_cf
