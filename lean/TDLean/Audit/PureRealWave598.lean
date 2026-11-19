/-
  TDLean.Audit.PureRealWave598 -- axiom guards for: move 12, PHasse.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PHasse

/-! ### move 12, PHasse

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Hasse.add_sub_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Hasse.add_sub_self

/-- info: 'TDLean.PureReal.Hasse.sub_add_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Hasse.sub_add_self

/-- info: 'TDLean.PureReal.Hasse.dist_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Hasse.dist_succ

/-- info: 'TDLean.PureReal.Hasse.dist_add_l' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Hasse.dist_add_l

/-- info: 'TDLean.PureReal.Hasse.dist_add_r' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Hasse.dist_add_r

/-- info: 'TDLean.PureReal.Hasse.arith_fwd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Hasse.arith_fwd

/-- info: 'TDLean.PureReal.Hasse.arith_bwd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Hasse.arith_bwd

/-- info: 'TDLean.PureReal.Hasse.bound_of_laws' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Hasse.bound_of_laws

/-- info: 'TDLean.PureReal.Hasse.hasse_core' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Hasse.hasse_core

/-- info: 'TDLean.PureReal.Hasse.odd_of_prime' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Hasse.odd_of_prime

/-- info: 'TDLean.PureReal.Hasse.hasse' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Hasse.hasse

/-- info: 'TDLean.PureReal.Hasse.hasse_rh' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Hasse.hasse_rh
