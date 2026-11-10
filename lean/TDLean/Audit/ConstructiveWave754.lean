/-
  TDLean.Audit.ConstructiveWave754 -- axiom guards for: RH as an explicit Pi01 sentence, unconditionally (W754).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRHKB

/-! ### W754

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.kb7_low_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kb7_low_gen

/-- info: 'TDLean.Constructive.Cx.kb7_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kb7_low

/-- info: 'TDLean.Constructive.Cx.box7_rate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box7_rate

/-- info: 'TDLean.Constructive.Cx.epsCX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.epsCX

/-- info: 'TDLean.Constructive.Cx.zeta_epsX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_epsX

/-- info: 'TDLean.Constructive.Cx.kb_sLo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kb_sLo

/-- info: 'TDLean.Constructive.Cx.kbC_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kbC_pos

/-- info: 'TDLean.Constructive.Cx.kbX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kbX

/-- info: 'TDLean.Constructive.Cx.band_of_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_of_rh

/-- info: 'TDLean.Constructive.Cx.rh_iff_pi01X' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_pi01X
