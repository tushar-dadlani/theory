/-
  TDLean.Audit.ConstructiveWave775 -- axiom guards for: The Rolle box conditions for `ξ` on `r₅₁₅ = [−1/2, 1] × [−103/4, 103/4]` reduced by the symmetries
  `ξ(w̄) = conj ξ(w)` and `ξ(1/2 − w) = ξ(w)` to two half conditions, `Cx.RQ515` (`Re ξ′/ξ(1 + iy) ≥ 1/64`,
  `0 ≤ y ≤ 103/4`) and `Cx.TQ515` (`Im ξ′/ξ(x + 103i/4) ≥ 1/64`, `1/4 ≤ x ≤ 1`): `Cx.bdqd_515`; under these two
  conditions `|ξ′| ≥ 1/(c+1)` on the boundary (`Cx.xid_low515`), the winding number of `ξ′` is `2πi·21`
  (`Cx.xid_count515`), count data `Cx.cdXid515 : CData xidEnt r₅₁₅` with `N′ = 21`, and the Rolle sample has
  deficit `2` (`Cx.rolle_515`, `Cx.xid_deficit515`). CONDITIONAL: `RQ515` and `TQ515` are hypotheses, not
  proved here (floating point suggests `≥ 0.138` and `≥ 1.31`; a proof needs certified values of `ζ′/ζ` and of
  the digamma function, which do not exist yet); no unconditional count of zeros of `ξ′`; Speiser's theorem
  is not proved; not progress on the Riemann hypothesis

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRolle515

/-! ### W775

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.le_total_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.le_total_nn

/-- info: 'TDLean.Constructive.Cx.neg_neg_cx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.neg_neg_cx

/-- info: 'TDLean.Constructive.Cx.ratio_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ratio_conj

/-- info: 'TDLean.Constructive.Cx.ratio_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ratio_neg

/-- info: 'TDLean.Constructive.Cx.qd_tr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qd_tr

/-- info: 'TDLean.Constructive.Cx.qd_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qd_stable

/-- info: 'TDLean.Constructive.Cx.xi_cj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_cj

/-- info: 'TDLean.Constructive.Cx.xid_cj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_cj

/-- info: 'TDLean.Constructive.Cx.xi_rf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_rf

/-- info: 'TDLean.Constructive.Cx.xid_rf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_rf

/-- info: 'TDLean.Constructive.Cx.qd_cj_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qd_cj_re

/-- info: 'TDLean.Constructive.Cx.qd_cj_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qd_cj_im

/-- info: 'TDLean.Constructive.Cx.qd_rf_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qd_rf_re

/-- info: 'TDLean.Constructive.Cx.qd_rf_nim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qd_rf_nim

/-- info: 'TDLean.Constructive.Cx.RQ515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RQ515

/-- info: 'TDLean.Constructive.Cx.TQ515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.TQ515

/-- info: 'TDLean.Constructive.Cx.rlow515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rlow515

/-- info: 'TDLean.Constructive.Cx.right_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.right_all

/-- info: 'TDLean.Constructive.Cx.top_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.top_all

/-- info: 'TDLean.Constructive.Cx.bdqd_515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bdqd_515

/-- info: 'TDLean.Constructive.Cx.xid_low515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_low515

/-- info: 'TDLean.Constructive.Cx.xid_count515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_count515

/-- info: 'TDLean.Constructive.Cx.cdXid515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cdXid515

/-- info: 'TDLean.Constructive.Cx.rolle_515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rolle_515

/-- info: 'TDLean.Constructive.Cx.xid_deficit515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_deficit515
