/-
  TDLean.Audit.ConstructiveWave484 -- axiom guards for: Selberg A6a: the rho-decomposition of Y_rho.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRhoDec

/-! ### Selberg A6a: the rho-decomposition of Y_rho

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Yhat_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Yhat_dec

/-- info: 'TDLean.Constructive.Cx.sum_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sum_split

/-- info: 'TDLean.Constructive.Cx.split_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.split_unique

/-- info: 'TDLean.Constructive.Cx.inner_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inner_eq

/-- info: 'TDLean.Constructive.Cx.mulN_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mulN_split

