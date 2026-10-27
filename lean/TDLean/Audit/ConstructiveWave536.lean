/-
  TDLean.Audit.ConstructiveWave536 -- axiom guards for: W536: |pi^{-w}Gamma(w)| on the critical line from below, (T+1)^{-1/4}e^{-pi|t|/4} (Selberg L1).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGamLine

/-! ### W536: |pi^{-w}Gamma(w)| on the critical line from below, (T+1)^{-1/4}e^{-pi|t|/4} (Selberg L1)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sx_re_lb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sx_re_lb

/-- info: 'TDLean.Constructive.Cx.sx_gpt_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sx_gpt_bd

/-- info: 'TDLean.Constructive.Cx.lre_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lre_le

/-- info: 'TDLean.Constructive.Cx.zgam_nsq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zgam_nsq

/-- info: 'TDLean.Constructive.Cx.ge_of_sq_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge_of_sq_ge

/-- info: 'TDLean.Constructive.Cx.zgam_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zgam_norm

