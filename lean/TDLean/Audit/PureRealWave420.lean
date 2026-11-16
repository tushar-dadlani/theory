/-
  TDLean.Audit.PureRealWave420 -- axiom guards for: PureReal H320 (CLxiFacts308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CLxiFacts308

/-! ### PureReal H320 (CLxiFacts308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.R.arctan_nonneg_on' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.arctan_nonneg_on

/-- info: 'TDLean.PureReal.C.R.arctan_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.arctan_nonneg

/-- info: 'TDLean.PureReal.C.R.div_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.div_nonneg

/-- info: 'TDLean.PureReal.C.R.arctan_add_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.arctan_add_alg

/-- info: 'TDLean.PureReal.C.R.arctan_add_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.arctan_add_inv

/-- info: 'TDLean.PureReal.C.Lxi_real_im' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Lxi_real_im

/-- info: 'TDLean.PureReal.C.Lxi_rot_im' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Lxi_rot_im
