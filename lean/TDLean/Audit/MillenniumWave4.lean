/-
  TDLean.Audit.MillenniumWave4 -- axiom guards for P vs NP-1: the MSW "O(n·m) 3-SAT" algorithm
  is incomplete (`TDLean/Millennium/PvsNPMSW.lean`).
-/
import TDLean.Millennium.PvsNPMSW

-- Choice-free: no guard below lists `Classical.choice`.

/-- info: 'TDLean.Millennium.PvsNP.MSW.asg3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PvsNP.MSW.asg3

/-- info: 'TDLean.Millennium.PvsNP.MSW.run_le_union' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PvsNP.MSW.run_le_union

/-- info: 'TDLean.Millennium.PvsNP.MSW.F_sat' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PvsNP.MSW.F_sat

/-- info: 'TDLean.Millennium.PvsNP.MSW.F_three_distinct' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PvsNP.MSW.F_three_distinct

/-- info: 'TDLean.Millennium.PvsNP.MSW.rho_C₁' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PvsNP.MSW.rho_C₁

/-- info: 'TDLean.Millennium.PvsNP.MSW.rho_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PvsNP.MSW.rho_zero

/-- info: 'TDLean.Millennium.PvsNP.MSW.F_unsat_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PvsNP.MSW.F_unsat_on

/-- info: 'TDLean.Millennium.PvsNP.MSW.msw_incomplete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PvsNP.MSW.msw_incomplete

/-- info: 'TDLean.Millennium.PvsNP.MSW.rhoMsb_isRho' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PvsNP.MSW.rhoMsb_isRho

/-- info: 'TDLean.Millennium.PvsNP.MSW.msw_incomplete_instance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PvsNP.MSW.msw_incomplete_instance
