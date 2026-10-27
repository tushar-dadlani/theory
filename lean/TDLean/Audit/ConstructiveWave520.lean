/-
  TDLean.Audit.ConstructiveWave520 -- axiom guards for: Selberg D20 — the eps-weighted theta-part of int |K|^2.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThetaSum

/-! ### Selberg D20 — the eps-weighted theta-part of int |K|^2

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.tau_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tau_gap

/-- info: 'TDLean.Constructive.Cx.quad_tau_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.quad_tau_le

/-- info: 'TDLean.Constructive.Cx.dsum4_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum4_split

/-- info: 'TDLean.Constructive.Cx.theta_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_bd

