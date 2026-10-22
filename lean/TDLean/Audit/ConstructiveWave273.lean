/-
  TDLean.Audit.ConstructiveWave273 -- axiom guards for: Constructive ladder --
  Xi(0) >= 1/4

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiZero0

/-- info: 'TDLean.Constructive.Cx.exp_m3_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_m3_le

/-- info: 'TDLean.Constructive.Cx.q12m_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q12m_nonneg

/-- info: 'TDLean.Constructive.Cx.xi0_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi0_exp

/-- info: 'TDLean.Constructive.Cx.xi0_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi0_term

/-- info: 'TDLean.Constructive.Cx.GV0_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GV0_bd

/-- info: 'TDLean.Constructive.Cx.Iw0_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Iw0_bd

/-- info: 'TDLean.Constructive.Cx.RXi0_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXi0_pos
