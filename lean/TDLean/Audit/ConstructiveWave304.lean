/-
  TDLean.Audit.ConstructiveWave304 -- axiom guards for: Constructive ladder -- W304: psi(X) = X + O(X polylog 2^(-m/2)) in terms of X alone.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiX

/-! ### Constructive ladder -- W304: psi(X) = X + O(X polylog 2^(-m/2)) in terms of X alone

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.num_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.num_gen

/-- info: 'TDLean.Constructive.Cx.Ebd_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ebd_gen

/-- info: 'TDLean.Constructive.Cx.lnat_ge_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnat_ge_half

/-- info: 'TDLean.Constructive.Cx.fin_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fin_q

/-- info: 'TDLean.Constructive.Cx.psi_X' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_X

