/-
  TDLean.Audit.ConstructiveWave581 -- axiom guards for: Constructive W581: the Riemann hypothesis up to height 51.5.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRH51
import TDLean.Constructive.CxZPtGen

/-! ### Constructive W581: the Riemann hypothesis up to height 51.5

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.margin_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.margin_pt

/-- info: 'TDLean.Constructive.Cx.margin_sides' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.margin_sides

/-- info: 'TDLean.Constructive.Cx.side_gaps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_gaps

/-- info: 'TDLean.Constructive.Cx.read_lo_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.read_lo_q

/-- info: 'TDLean.Constructive.Cx.read_hi_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.read_hi_q

/-- info: 'TDLean.Constructive.Cx.ZPt.ofMargin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZPt.ofMargin

/-- info: 'TDLean.Constructive.Cx.xi_zero_lz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_zero_lz

/-- info: 'TDLean.Constructive.Cx.xi_zero_lzC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_zero_lzC

/-- info: 'TDLean.Constructive.Cx.lzPt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lzPt

/-- info: 'TDLean.Constructive.Cx.lzPtC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lzPtC

/-- info: 'TDLean.Constructive.Cx.key20' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.key20

/-- info: 'TDLean.Constructive.Cx.hap20' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hap20

/-- info: 'TDLean.Constructive.Cx.hin515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hin515

/-- info: 'TDLean.Constructive.Cx.no_extra_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.no_extra_zero

/-- info: 'TDLean.Constructive.Cx.rh_upto_51' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_upto_51

