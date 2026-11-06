/-
  TDLean.Audit.PureRealWave105 -- axiom guards for: H65: CGaussFT.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CGaussFT

/-! ### H65: CGaussFT

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.decay_cmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.decay_cmul

/-- info: 'TDLean.PureReal.C.gx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gx

/-- info: 'TDLean.PureReal.C.ga' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ga

/-- info: 'TDLean.PureReal.C.gb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gb

/-- info: 'TDLean.PureReal.C.gx_gb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gx_gb

/-- info: 'TDLean.PureReal.C.ga_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ga_ge

/-- info: 'TDLean.PureReal.C.ga_norm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ga_norm

/-- info: 'TDLean.PureReal.C.gb_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gb_pos

/-- info: 'TDLean.PureReal.C.gft_core' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gft_core

/-- info: 'TDLean.PureReal.C.gft_exp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gft_exp

/-- info: 'TDLean.PureReal.C.gft_pt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gft_pt

/-- info: 'TDLean.PureReal.C.gb_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gb_le

/-- info: 'TDLean.PureReal.C.gC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gC

/-- info: 'TDLean.PureReal.C.gft_locuc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gft_locuc

/-- info: 'TDLean.PureReal.C.gft_tdecay' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gft_tdecay

/-- info: 'TDLean.PureReal.C.gauss_ft' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gauss_ft
