/-
  TDLean.Audit.PureRealWave576 -- axiom guards for: PureReal H476 (PRamHilbert).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PRamHilbert

/-! ### PureReal H476 (PRamHilbert)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Ram.hilLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.hilLo

/-- info: 'TDLean.PureReal.Ram.hilHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.hilHi

/-- info: 'TDLean.PureReal.Ram.hilK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.hilK

/-- info: 'TDLean.PureReal.Ram.hilRho' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.hilRho

/-- info: 'TDLean.PureReal.Ram.hil_cert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.hil_cert

/-- info: 'TDLean.PureReal.Ram.hil_box_psd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.hil_box_psd

/-- info: 'TDLean.PureReal.Ram.hil_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.hil_bound

/-- info: 'TDLean.PureReal.Ram.hil_box_psd_realv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.hil_box_psd_realv

/-- info: 'TDLean.PureReal.Ram.hil4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.hil4

/-- info: 'TDLean.PureReal.Ram.inBoxB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.inBoxB

/-- info: 'TDLean.PureReal.Ram.inBoxB_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.inBoxB_sound

/-- info: 'TDLean.PureReal.Ram.hil4_psd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.hil4_psd
