/-
  TDLean.Audit.MillenniumBSD8 -- axiom guards for BSD-3 (`L(y² = x³ − x, 1) ≠ 0`), choice-free: the termwise
  evaluation `I(1) = Σ aₙ e^{−βn}/(βn)` of the half-line Mellin integral (`Millennium/BSDLOneCx1`) and the
  rational certificate `Re Λ_E(1) ≥ 1/4`, `Im Λ_E(1) = 0` (`Millennium/BSDLOneCx2`).
-/
import TDLean.Millennium.BSDLOneCx2
import TDLean.Millennium.BSD32Cx

/-! ### BSD-3: the central value `Λ_E(1)`, choice-free

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Millennium.BSD.MCx.IvC_tsumA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvC_tsumA

/-- info: 'TDLean.Millennium.BSD.MCx.Tint_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Tint_one

/-- info: 'TDLean.Millennium.BSD.MCx.IvC_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvC_one

/-- info: 'TDLean.Millennium.BSD.MCx.I1_W32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.I1_W32

/-- info: 'TDLean.Millennium.BSD.MCx.LamE_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamE_one

/-- info: 'TDLean.Millennium.BSD.MCx.rho0_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.rho0_ge

/-- info: 'TDLean.Millennium.BSD.MCx.dsum10_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.dsum10_ge

/-- info: 'TDLean.Millennium.BSD.MCx.dsum_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.dsum_inv

/-- info: 'TDLean.Millennium.BSD.MCx.I1_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.I1_ge

/-- info: 'TDLean.Millennium.BSD.MCx.I1_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.I1_im

/-- info: 'TDLean.Millennium.BSD.MCx.LamE_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamE_one_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamE_one_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamE_one_im

/-- info: 'TDLean.Millennium.BSD.MCx.LamE_one_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamE_one_norm

/-- info: 'TDLean.Millennium.BSD.MCx.LamE_one_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamE_one_apart

/-- info: 'TDLean.Millennium.BSD.MCx.L_W32_rank0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.L_W32_rank0

/-! ### BSD (rank 0) for `y² = x³ − x`, choice-free -/

/-- info: 'TDLean.Millennium.BSD.MCx.BSD_W32_cf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.BSD_W32_cf
