/-
  TDLean.Audit.MillenniumWave1 -- axiom guards for the Millennium statements
  (`TDLean/Millennium/`, see its README) and the check that `Millennium.RH` is mathlib's
  `RiemannHypothesis`. The statements are definitions; what is guarded are the sanity and
  non-vacuity theorems next to them. Classical tier L1 (mathlib's ℝ, ℂ, TMs, curves).
-/
import TDLean.Millennium.PvsNP
import TDLean.Millennium.NavierStokes
import TDLean.Millennium.BSD
import TDLean.Millennium.Hodge
import TDLean.Millennium.YangMills
import TDLean.Millennium.Poincare
import TDLean.Millennium.RH
import TDLean.Audit.BridgeCxMathlib

namespace TDLean.Audit.MillenniumWave1

/-- **`Millennium.RH` is the standard Riemann hypothesis** (mathlib's statement). -/
theorem rh_iff_mathlib : TDLean.Millennium.RH ↔ _root_.RiemannHypothesis :=
  TDLean.Audit.BridgeCx.cx_rh_iff_mathlib

end TDLean.Audit.MillenniumWave1

/-- info: 'TDLean.Audit.MillenniumWave1.rh_iff_mathlib' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.MillenniumWave1.rh_iff_mathlib

/-- info: 'TDLean.Millennium.PvsNP.P_ne_NP_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PvsNP.P_ne_NP_iff

/-- info: 'TDLean.Millennium.PvsNP.const_polyTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PvsNP.const_polyTime

/-- info: 'TDLean.Millennium.PvsNP.empty_inP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PvsNP.empty_inP

/-- info: 'TDLean.Millennium.PvsNP.univ_inP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PvsNP.univ_inP

/-- info: 'TDLean.Millennium.PvsNP.empty_inNP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PvsNP.empty_inNP

/-- info: 'TDLean.Millennium.PvsNP.univ_inNP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PvsNP.univ_inNP

/-- info: 'TDLean.Millennium.NavierStokes.pdx_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.NavierStokes.pdx_const

/-- info: 'TDLean.Millennium.NavierStokes.zero_solves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.NavierStokes.zero_solves

/-- info: 'TDLean.Millennium.NavierStokes.zero_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.NavierStokes.zero_smooth

/-- info: 'TDLean.Millennium.NavierStokes.zero_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.NavierStokes.zero_energy

/-- info: 'TDLean.Millennium.BSD.ap11_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ap11_2

/-- info: 'TDLean.Millennium.BSD.ap11_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ap11_3

/-- info: 'TDLean.Millennium.BSD.ap11_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ap11_5

/-- info: 'TDLean.Millennium.BSD.ap11_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ap11_7

/-- info: 'TDLean.Millennium.BSD.ap11_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ap11_11

/-- info: 'TDLean.Millennium.Hodge.conjV_conjV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.Hodge.conjV_conjV

/-- info: 'TDLean.Millennium.Hodge.weight0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.Hodge.weight0

/-- info: 'TDLean.Millennium.Hodge.hodgeClasses_weight0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.Hodge.hodgeClasses_weight0

/-- info: 'TDLean.Millennium.YangMills.trivial_hasMassGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.trivial_hasMassGap

/-- info: 'TDLean.Millennium.YangMills.twoVacua_noGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.twoVacua_noGap
