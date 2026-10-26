/-
  TDLean.Audit.ConstructiveWave467 -- axiom guards for: W467 (Hardy G7f): the positivity bound.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyPB

/-! ### W467 (Hardy G7f): the positivity bound

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.re5_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re5_ge

/-- info: 'TDLean.Constructive.Cx.WtF_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WtF_resp

/-- info: 'TDLean.Constructive.Cx.re_Wt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_Wt

/-- info: 'TDLean.Constructive.Cx.pos_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pos_bd

