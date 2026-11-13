/-
  TDLean.Audit.ConstructiveWave776 -- axiom guards for: The logarithmic derivative of `ξ` off the critical line. On `FD` (`Re w ≥ 1/(j+1)`, `|w| ≤ S`,
  `|w − 1/2| ≥ 1/(k+1)`), where `ξ(w) = 2w(w − 1/2)·Ξ_P(w)`, `Ξ_P(w) = π^{−w}Γ(w)ζ(2w)`: `Ξ_P`, `Ξ_P′` bounded
  (`Cx.XiP_bds`); `ξ′ = (2w(w − 1/2))′Ξ_P + 2w(w − 1/2)Ξ_P′` (`Cx.Xid_strip`); `1/ξ` as a product
  (`Cx.xi_inv_strip`); **`ξ′/ξ(w) = 1/w + 1/(w − 1/2) + (−log π + Γ′/Γ(w) + 2ζ′/ζ(2w))`** (`Cx.xi_logd`).
  An identity between functions already defined; it evaluates nothing. `RQ515` and `TQ515` of W775 are still
  hypotheses; not progress on the Riemann hypothesis

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiQuot

/-! ### W776

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.XiP_bds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.XiP_bds

/-- info: 'TDLean.Constructive.Cx.Xid_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xid_strip

/-- info: 'TDLean.Constructive.Cx.xg1_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xg1_alg

/-- info: 'TDLean.Constructive.Cx.xg2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xg2_alg

/-- info: 'TDLean.Constructive.Cx.xg3_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xg3_alg

/-- info: 'TDLean.Constructive.Cx.xg4_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xg4_alg

/-- info: 'TDLean.Constructive.Cx.xi_inv_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_inv_strip

/-- info: 'TDLean.Constructive.Cx.xi_logd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_logd
