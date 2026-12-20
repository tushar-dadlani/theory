/-
  TDLean.Audit.ConstructiveWave746 -- axiom guards for: the A2 constant at finite height made printable, |xi| >= delta/10^89 (W746).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxA2Print

/-! ### W746

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.a2p_gam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.a2p_gam

/-- info: 'TDLean.Constructive.Cx.a2p_exp_qa' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.a2p_exp_qa

/-- info: 'TDLean.Constructive.Cx.a2p_EG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.a2p_EG

/-- info: 'TDLean.Constructive.Cx.a2p_xi_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.a2p_xi_low

/-- info: 'TDLean.Constructive.Cx.a2p_right_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.a2p_right_low

/-- info: 'TDLean.Constructive.Cx.a2p_left_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.a2p_left_low

/-- info: 'TDLean.Constructive.Cx.a2p_top_low_hp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.a2p_top_low_hp

/-- info: 'TDLean.Constructive.Cx.a2p_top_low_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.a2p_top_low_all

/-- info: 'TDLean.Constructive.Cx.a2p_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.a2p_low

/-- info: 'TDLean.Constructive.Cx.a2p_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.a2p_count

/-- info: 'TDLean.Constructive.Cx.xi_A2print_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_A2print_c

/-- info: 'TDLean.Constructive.Cx.a2p_qA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.a2p_qA

/-- info: 'TDLean.Constructive.Cx.a2p_C_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.a2p_C_ge

/-- info: 'TDLean.Constructive.Cx.xi_A2print' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_A2print
