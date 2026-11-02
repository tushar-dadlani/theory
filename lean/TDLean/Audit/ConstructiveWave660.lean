/-
  TDLean.Audit.ConstructiveWave660 -- axiom guards for: the integral of log |g| along a segment, from a polynomial
  model and its near roots (W660).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxNearInt

/-! ### the generic near-root integral bound (W660)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.near_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.near_int

/-- info: 'TDLean.Constructive.Cx.near_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.near_pt

/-- info: 'TDLean.Constructive.Cx.int_sumAbs_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int_sumAbs_ge

/-- info: 'TDLean.Constructive.Cx.prod_sep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prod_sep

/-- info: 'TDLean.Constructive.Cx.root_sep_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.root_sep_low
