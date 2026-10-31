/-
  TDLean.Audit.ConstructiveWave645 -- axiom guards for: the first moment from a partial list of zeros (W645).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMomPartial

/-! ### The first moment from a partial list of zeros (W645)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Lv0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lv0

/-- info: 'TDLean.Constructive.Cx.mom_partial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mom_partial

/-- info: 'TDLean.Constructive.Cx.top_lo_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.top_lo_alg

/-- info: 'TDLean.Constructive.Cx.sumZ_re_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumZ_re_top

/-- info: 'TDLean.Constructive.Cx.mom_partial_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mom_partial_top
