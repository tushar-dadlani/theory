/-
  TDLean.Audit.ConstructiveWave549 -- axiom guards for: W549: shift bounds only for a,b <= N (the unrestricted hypothesis was unsatisfiable); grid sums vs integrals; Stirling at y near pi/2; sum of (n+1)^{-1/2} (Selberg F2).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRSgrid

/-! ### W549: shift bounds only for a,b <= N (the unrestricted hypothesis was unsatisfiable); grid sums vs integrals; Stirling at y near pi/2; sum of (n+1)^{-1/2} (Selberg F2)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rs_grid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rs_grid

/-- info: 'TDLean.Constructive.Cx.kappa_lb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kappa_lb

/-- info: 'TDLean.Constructive.Cx.X_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.X_le

/-- info: 'TDLean.Constructive.Cx.uci_dsum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uci_dsum_le

/-- info: 'TDLean.Constructive.Cx.Fsum_uci_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Fsum_uci_r

