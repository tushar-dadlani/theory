/-
  TDLean.Audit.PureRealWave414 -- axiom guards for: PureReal H314 (CGamRight308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CGamRight308

/-! ### PureReal H314 (CGamRight308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.zetaC_strip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zetaC_strip

/-- info: 'TDLean.PureReal.C.sub_back_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sub_back_alg

/-- info: 'TDLean.PureReal.C.gm_xi_ratio' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gm_xi_ratio

/-- info: 'TDLean.PureReal.C.gf_rgt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gf_rgt

/-- info: 'TDLean.PureReal.C.rgt_xi_sub_g' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rgt_xi_sub_g

/-- info: 'TDLean.PureReal.C.rgt_im_small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rgt_im_small
