/-
  TDLean.Audit.MillenniumBSD16 -- axiom guards for BSD rank 2, `y² = x³ − 17x` (conductor 9248, CM by `ℤ[i]`):
  the theta transformation with root number `+1` and the entire continuation of `L(E, s)`, choice-free
  (`Constructive/CxBSD17*`, `Millennium/BSD17ThetaQ1–2`, `BSD17Mellin1–3`, `BSD17ThetaGlue`).
-/
import TDLean.Millennium.BSD17ThetaGlue

/-! ### BSD-9248: theta functional equation (sign `+1`) and continuation, choice-free

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.c17_small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c17_small

/-- info: 'TDLean.Constructive.Cx.CU17_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CU17_eq

/-- info: 'TDLean.Constructive.Cx.rot17_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rot17_even

/-- info: 'TDLean.Constructive.Cx.rot17_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rot17_odd

/-- info: 'TDLean.Constructive.Cx.c17_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c17_lin

/-- info: 'TDLean.Constructive.Cx.Ecl17_transform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ecl17_transform

/-- info: 'TDLean.Constructive.Cx.Ocl17_transform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ocl17_transform

/-- info: 'TDLean.Constructive.Cx.sum_e17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sum_e17

/-- info: 'TDLean.Constructive.Cx.fourier17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fourier17

/-- info: 'TDLean.Constructive.Cx.Lat17_transform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lat17_transform

/-- info: 'TDLean.Millennium.BSD.MCx.Lat_q17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Lat_q17

/-- info: 'TDLean.Millennium.BSD.MCx.LatRot17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LatRot17

/-- info: 'TDLean.Millennium.BSD.MCx.Phi_lat17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Phi_lat17

/-- info: 'TDLean.Millennium.BSD.MCx.c17_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.c17_bd

/-- info: 'TDLean.Millennium.BSD.MCx.mellin17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.mellin17

/-- info: 'TDLean.Millennium.BSD.MCx.fold17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.fold17

/-- info: 'TDLean.Millennium.BSD.MCx.IvC17_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvC17_holo

/-- info: 'TDLean.Millennium.BSD.MCx.Lam17_continuation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Lam17_continuation

/-- info: 'TDLean.Millennium.BSD.MCx.Phi17_feq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Phi17_feq

/-- info: 'TDLean.Millennium.BSD.MCx.L_W17_continuation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.L_W17_continuation
