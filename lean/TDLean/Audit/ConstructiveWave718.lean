/-
  TDLean.Audit.ConstructiveWave718 -- axiom guards for: sharp Turing sides 1, the discrete Schwarz formula (W718).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSchwarzD

/-! ### W718

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sw_scal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sw_scal

/-- info: 'TDLean.Constructive.Cx.esum_re_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_re_respects

/-- info: 'TDLean.Constructive.Cx.esum_re_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_re_le

/-- info: 'TDLean.Constructive.Cx.sl_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sl_term

/-- info: 'TDLean.Constructive.Cx.schwarz_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.schwarz_c

/-- info: 'TDLean.Constructive.Cx.schwarz_d' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.schwarz_d

/-- info: 'TDLean.Constructive.Cx.schwarz_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.schwarz_re

/-- info: 'TDLean.Constructive.Cx.schwarz_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.schwarz_low
