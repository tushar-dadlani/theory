/-
  TDLean.Audit.ConstructiveWave524 -- axiom guards for: From |K2|^2 to |K|^2, epsilon-weighted (Selberg D24).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxKwbd

/-! ### From |K2|^2 to |K|^2, epsilon-weighted (Selberg D24)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.vTm_eE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vTm_eE

/-- info: 'TDLean.Constructive.Cx.K2N_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.K2N_uci

/-- info: 'TDLean.Constructive.Cx.intI_re_le_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_re_le_c

/-- info: 'TDLean.Constructive.Cx.para_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.para_bd

/-- info: 'TDLean.Constructive.Cx.wsq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsq_le

/-- info: 'TDLean.Constructive.Cx.K_wbd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.K_wbd

