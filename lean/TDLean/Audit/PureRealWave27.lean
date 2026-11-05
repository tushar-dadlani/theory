/-
  TDLean.Audit.PureRealWave27 -- axiom guards for: E2: Re zeta(sigma + 308i) >= 1/2 on [2055/1024, 33/16], zeta the pure Dirichlet series.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.ZPiece308P53

/-! ### E2: Re zeta(sigma + 308i) >= 1/2 on [2055/1024, 33/16], zeta the pure Dirichlet series

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.PZSeg308P53.sumBox' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZSeg308P53.sumBox

/-- info: 'TDLean.PureReal.PZSeg308P53.zBox' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZSeg308P53.zBox

/-- info: 'TDLean.PureReal.PZSeg308P53.two_le_sa' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZSeg308P53.two_le_sa

/-- info: 'TDLean.PureReal.PZSeg308P53.two_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZSeg308P53.two_le

/-- info: 'TDLean.PureReal.PZSeg308P53.zeta_in_box' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZSeg308P53.zeta_in_box

/-- info: 'TDLean.PureReal.PZSeg308P53.sum_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZSeg308P53.sum_ok

/-- info: 'TDLean.PureReal.PZSeg308P53.re_zeta_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PZSeg308P53.re_zeta_ge
