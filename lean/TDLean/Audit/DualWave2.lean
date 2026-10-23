/-
  TDLean.Audit.DualWave2 -- axiom guards for: Dual boundary emergence -- the order route: no internal supremum, joint emergence iff cofinal, forced exchange.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Dual.Order

/-! ### Dual boundary emergence -- the order route: no internal supremum, joint emergence iff cofinal, forced exchange

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Dual.OGrp.inf_order_of_ne_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.OGrp.inf_order_of_ne_one

/-- info: 'TDLean.Dual.OGrp.smaller_ub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.OGrp.smaller_ub

/-- info: 'TDLean.Dual.OGrp.no_lub_fwd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.OGrp.no_lub_fwd

/-- info: 'TDLean.Dual.OGrp.larger_lb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.OGrp.larger_lb

/-- info: 'TDLean.Dual.OGrp.no_glb_bwd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.OGrp.no_glb_bwd

/-- info: 'TDLean.Dual.OGrp.otends_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.OGrp.otends_unique

/-- info: 'TDLean.Dual.OGrp.otends_eD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.OGrp.otends_eD

/-- info: 'TDLean.Dual.OGrp.fwd_tends_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.OGrp.fwd_tends_iff

/-- info: 'TDLean.Dual.OGrp.joint_emergence' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.OGrp.joint_emergence

/-- info: 'TDLean.Dual.OGrp.bwd_tends_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.OGrp.bwd_tends_iff

/-- info: 'TDLean.Dual.OGrp.archimedean_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.OGrp.archimedean_iff

/-- info: 'TDLean.Dual.OGrp.no_emergence_of_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.OGrp.no_emergence_of_bound

/-- info: 'TDLean.Dual.OGrp.anti_invol_swaps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.OGrp.anti_invol_swaps

/-- info: 'TDLean.Dual.OGrp.ext_inv_unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.OGrp.ext_inv_unique

/-- info: 'TDLean.Dual.int_emerges' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.int_emerges

/-- info: 'TDLean.Dual.lex_no_emergence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.lex_no_emergence

