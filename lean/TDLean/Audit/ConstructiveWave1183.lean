/-
  TDLean.Audit.ConstructiveWave1183 -- axiom guards for: ξ′/ξ grows at most linearly in a zero-free strip (wc_xi_ld); Move 18 Θ converse

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinConvB

/-! ### W1183

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wc_log2_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_log2_le

/-- info: 'TDLean.Constructive.Cx.wc_sLo_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_sLo_ge

/-- info: 'TDLean.Constructive.Cx.wc_half_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_half_inv

/-- info: 'TDLean.Constructive.Cx.wc_fd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_fd

/-- info: 'TDLean.Constructive.Cx.wcCps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcCps

/-- info: 'TDLean.Constructive.Cx.wc_psi_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_psi_alg

/-- info: 'TDLean.Constructive.Cx.wc_psi_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_psi_bd

/-- info: 'TDLean.Constructive.Cx.wc_ratio_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_ratio_bd

/-- info: 'TDLean.Constructive.Cx.wc_L_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_L_nat

/-- info: 'TDLean.Constructive.Cx.wc_xi_ld' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_xi_ld
