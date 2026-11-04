/-
  TDLean.Audit.ConstructiveWave716 -- axiom guards for: Selberg constants C2, the Stirling constant G = 8 (W716).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSelFin4

/-! ### W716

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.phk_re_lb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phk_re_lb

/-- info: 'TDLean.Constructive.Cx.exp_neg_ge_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_neg_ge_inv

/-- info: 'TDLean.Constructive.Cx.exp_qGE_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_qGE_le

/-- info: 'TDLean.Constructive.Cx.stir_c8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.stir_c8

/-- info: 'TDLean.Constructive.Cx.gs_arith' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gs_arith

/-- info: 'TDLean.Constructive.Cx.gs_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gs_final

/-- info: 'TDLean.Constructive.Cx.zgam_nsq8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zgam_nsq8

/-- info: 'TDLean.Constructive.Cx.norm_of_nsq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_of_nsq

/-- info: 'TDLean.Constructive.Cx.zgam_norm8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zgam_norm8

/-- info: 'TDLean.Constructive.Cx.wLine_im47' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wLine_im47

/-- info: 'TDLean.Constructive.Cx.kappa_lb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kappa_lb

/-- info: 'TDLean.Constructive.Cx.kap0_pow_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kap0_pow_ge

/-- info: 'TDLean.Constructive.Cx.schLo_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.schLo_ge

/-- info: 'TDLean.Constructive.Cx.selberg_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.selberg_count

/-- info: 'TDLean.Constructive.Cx.selberg_interp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.selberg_interp

/-- info: 'TDLean.Constructive.Cx.selberg_positive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.selberg_positive
