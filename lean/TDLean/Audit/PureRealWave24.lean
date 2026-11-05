/-
  TDLean.Audit.PureRealWave24 -- axiom guards for: D5, the pure term check of a zeta certificate.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.TermCheck

/-! ### D5, the pure term check of a zeta certificate

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.TC.MX' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.MX

/-- info: 'TDLean.PureReal.TC.KX' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.KX

/-- info: 'TDLean.PureReal.TC.expUp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.expUp

/-- info: 'TDLean.PureReal.TC.expDn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.expDn

/-- info: 'TDLean.PureReal.TC.exp_le_up' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.exp_le_up

/-- info: 'TDLean.PureReal.TC.dn_le_exp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.dn_le_exp

/-- info: 'TDLean.PureReal.TC.TDP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.TDP

/-- info: 'TDLean.PureReal.TC.PBox' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.PBox

/-- info: 'TDLean.PureReal.TC.InPB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.InPB

/-- info: 'TDLean.PureReal.TC.KT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.KT

/-- info: 'TDLean.PureReal.TC.y1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.y1

/-- info: 'TDLean.PureReal.TC.y2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.y2

/-- info: 'TDLean.PureReal.TC.cosLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.cosLo

/-- info: 'TDLean.PureReal.TC.cosHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.cosHi

/-- info: 'TDLean.PureReal.TC.sinLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.sinLo

/-- info: 'TDLean.PureReal.TC.sinHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.sinHi

/-- info: 'TDLean.PureReal.TC.encLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.encLo

/-- info: 'TDLean.PureReal.TC.encHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.encHi

/-- info: 'TDLean.PureReal.TC.tdBoxP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.tdBoxP

/-- info: 'TDLean.PureReal.TC.TermOK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.TermOK

/-- info: 'TDLean.PureReal.TC.enc_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.enc_lo

/-- info: 'TDLean.PureReal.TC.enc_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.enc_hi

/-- info: 'TDLean.PureReal.TC.pmul_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.pmul_le

/-- info: 'TDLean.PureReal.TC.one_le_pmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.one_le_pmul

/-- info: 'TDLean.PureReal.TC.term_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.TC.term_spec
