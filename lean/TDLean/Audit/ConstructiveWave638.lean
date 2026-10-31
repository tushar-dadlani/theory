/-
  TDLean.Audit.ConstructiveWave638 -- axiom guards for: the log-zeta part of a horizontal side of Turing's rectangle (W638).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSideZeta

/-! ### the log-zeta part of a horizontal side of Turing's rectangle (W638)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.R.ucOn_negF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.ucOn_negF

/-- info: 'TDLean.Constructive.Cx.zp_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zp_alg

/-- info: 'TDLean.Constructive.Cx.two_q_clamp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.two_q_clamp

/-- info: 'TDLean.Constructive.Cx.side_two_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_two_eqv

/-- info: 'TDLean.Constructive.Cx.zpart_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpart_pt

/-- info: 'TDLean.Constructive.Cx.zside_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zside_bd
