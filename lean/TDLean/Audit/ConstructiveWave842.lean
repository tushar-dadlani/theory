/-
  TDLean.Audit.ConstructiveWave842 -- axiom guards for: eigenvalues of a real symmetric matrix are real, given an eigenvector (sr_eig_real); Move 9

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSymReal

/-! ### W842

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.srMV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.srMV

/-- info: 'TDLean.Constructive.Cx.sr_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sr_swap

/-- info: 'TDLean.Constructive.Cx.sr_antisym' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sr_antisym

/-- info: 'TDLean.Constructive.Cx.sr_eig_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sr_eig_real
