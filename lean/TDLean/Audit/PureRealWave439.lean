/-
  TDLean.Audit.PureRealWave439 -- axiom guards for: PureReal H339 (CTuringFarN308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CTuringFarN308

/-! ### PureReal H339 (CTuringFarN308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.zetaC_eqv2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zetaC_eqv2

/-- info: 'TDLean.PureReal.C.zside_bdF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zside_bdF

/-- info: 'TDLean.PureReal.C.turing_moment_boundF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.turing_moment_boundF

/-- info: 'TDLean.PureReal.C.turing_partialF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.turing_partialF

/-- info: 'TDLean.PureReal.C.turing_certifyF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.turing_certifyF

/-- info: 'TDLean.PureReal.C.turing_certify_ucF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.turing_certify_ucF

/-- info: 'TDLean.PureReal.C.turing_certify_logT_numF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.turing_certify_logT_numF

/-- info: 'TDLean.PureReal.C.turing_certify_dom_numF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.turing_certify_dom_numF

/-- info: 'TDLean.PureReal.C.turing_certify_gam_numF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.turing_certify_gam_numF

/-- info: 'TDLean.PureReal.C.turing_certify_wideF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.turing_certify_wideF
