/-
  TDLean.Audit.MillenniumBSD26 -- axiom guards for **the theta functional equation and the entire continuation of
  `L(y² = x³ − p²x, s)`, uniform in the odd prime `p`, conditional on the lattice Poisson identity
  `LatPoissonP p s`** (`Millennium/BSDpThetaQ1–2`, `BSDpMellin1–3`, `BSDpThetaGlue`, `Constructive/CxBSDpQ1–2`):
  root number `s·χ_p(2)`; at `p = 41` the hypothesis is `Lat41_transform` (`BSDpTheta41`).
-/
import TDLean.Millennium.BSDpThetaGlue
import TDLean.Millennium.BSDpTheta41

/-- info: 'TDLean.Millennium.BSD.MCx.PhiP_feq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.PhiP_feq

/-- info: 'TDLean.Millennium.BSD.MCx.L_Wp_continuation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.L_Wp_continuation

/-- info: 'TDLean.Millennium.BSD.MCx.LamP_continuation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamP_continuation

/-- info: 'TDLean.Millennium.BSD.MCx.LamP_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamP_holo

/-- info: 'TDLean.Millennium.BSD.MCx.LamP_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamP_symm

/-- info: 'TDLean.Millennium.BSD.MCx.LamP_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamP_eq

/-- info: 'TDLean.Millennium.BSD.MCx.LatRotP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LatRotP

/-- info: 'TDLean.Millennium.BSD.MCx.Phi_latP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Phi_latP

/-- info: 'TDLean.Millennium.BSD.MCx.Lat_qP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Lat_qP

/-- info: 'TDLean.Millennium.BSD.MCx.chiP_mulP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.chiP_mulP

/-- info: 'TDLean.Millennium.BSD.MCx.latPoisson41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.latPoisson41

/-- info: 'TDLean.Millennium.BSD.MCx.L_W41_viaP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.L_W41_viaP

/-- info: 'TDLean.Constructive.Cx.rotP_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rotP_even

/-- info: 'TDLean.Constructive.Cx.rotP_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rotP_odd

/-- info: 'TDLean.Constructive.Cx.CUP_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CUP_eq
