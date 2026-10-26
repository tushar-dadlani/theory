/-
  TDLean.Audit.ConstructiveWave428 -- axiom guards for: W428: sum (psi(n+1)-(n+1)) Delta_n = -zeta'/zeta - zeta.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiSer

/-! ### W428: sum (psi(n+1)-(n+1)) Delta_n = -zeta'/zeta - zeta

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.cψ_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cψ_zero

/-- info: 'TDLean.Constructive.Cx.cψ_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cψ_succ

/-- info: 'TDLean.Constructive.Cx.abel_psi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abel_psi

/-- info: 'TDLean.Constructive.Cx.bψ_lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bψ_lam

/-- info: 'TDLean.Constructive.Cx.esum_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_sub

/-- info: 'TDLean.Constructive.Cx.zsum_dsum2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zsum_dsum2

/-- info: 'TDLean.Constructive.Cx.bdry_smallC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bdry_smallC

/-- info: 'TDLean.Constructive.Cx.v5_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.v5_alg

/-- info: 'TDLean.Constructive.Cx.psiSer_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiSer_eq

