/-
  TDLean.Audit.MillenniumWave8 -- axiom guards for the Cx-to-ℂ bridge of the choice-free
  `L(E, s)` (`TDLean/Audit/BridgeBSDL.lean`) and the Euler product of `L(E, s)`
  (`TDLean/Millennium/BSDEuler.lean`). Classical tier, like every bridge.
-/
import TDLean.Audit.BridgeBSDL

/-- info: 'TDLean.Audit.BridgeCx.sharp_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeCx.sharp_iff

/-- info: 'TDLean.Audit.BridgeCx.re_gt_of_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeCx.re_gt_of_sharp

/-- info: 'TDLean.Audit.BridgeCx.toC_lT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeCx.toC_lT

/-- info: 'TDLean.Audit.BridgeCx.summable_of_dbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeCx.summable_of_dbound

/-- info: 'TDLean.Audit.BridgeCx.toC_Lsharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeCx.toC_Lsharp

/-- info: 'TDLean.Audit.BridgeCx.Lsharp_eq_L' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeCx.Lsharp_eq_L

/-- info: 'TDLean.Audit.BridgeCx.Lsharp_euler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeCx.Lsharp_euler

/-- info: 'TDLean.Millennium.BSD.term_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.term_mul

/-- info: 'TDLean.Millennium.BSD.Lterm_prime_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Lterm_prime_pow

/-- info: 'TDLean.Millennium.BSD.local_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.local_factor

/-- info: 'TDLean.Millennium.BSD.L_euler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.L_euler
