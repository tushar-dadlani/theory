/-
  TDLean.Audit.PureRealWave343 -- axiom guards for: PureReal H296 (CRT344308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CRT344308

/-! ### PureReal H296 (CRT344308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.rT344' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rT344

/-- info: 'TDLean.PureReal.C.rT344_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rT344_bd

/-- info: 'TDLean.PureReal.C.rh3_apart_of_im_gapE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rh3_apart_of_im_gapE

/-- info: 'TDLean.PureReal.C.lqsumH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lqsumH

/-- info: 'TDLean.PureReal.C.lsumH_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lsumH_ge
