/-
  TDLean.Audit.ConstructiveWave642 -- axiom guards for: the first moment of a polynomial lies in the moment box (W642).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPolyMoment

/-! ### The first moment of a polynomial lies in the moment box (W642)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wsum1_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsum1_eq

/-- info: 'TDLean.Constructive.Cx.wk_split_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wk_split_alg

/-- info: 'TDLean.Constructive.Cx.mom_re_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mom_re_alg

/-- info: 'TDLean.Constructive.Cx.mom_add_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mom_add_eqv

/-- info: 'TDLean.Constructive.Cx.mom_zero_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mom_zero_eqv

/-- info: 'TDLean.Constructive.Cx.norm_le_bnd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_le_bnd

/-- info: 'TDLean.Constructive.Cx.wpt1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wpt1

/-- info: 'TDLean.Constructive.Cx.wpt_mom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wpt_mom

/-- info: 'TDLean.Constructive.Cx.wmom_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wmom_list

/-- info: 'TDLean.Constructive.Cx.poly_mom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_mom

/-- info: 'TDLean.Constructive.Cx.wind1_smul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wind1_smul
