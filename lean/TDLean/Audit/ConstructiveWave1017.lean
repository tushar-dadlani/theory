/-
  TDLean.Audit.ConstructiveWave1017 -- axiom guards for: the certificate data for a = 19/50 (CxWeilP1950); Move 13

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilP1950

/-! ### W1017

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.p1950a' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p1950a

/-- info: 'TDLean.Constructive.Cx.p1950lpi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p1950lpi

/-- info: 'TDLean.Constructive.Cx.p1950X' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p1950X

/-- info: 'TDLean.Constructive.Cx.p1950Y' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p1950Y

/-- info: 'TDLean.Constructive.Cx.p1950D' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p1950D

/-- info: 'TDLean.Constructive.Cx.p1950G' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p1950G

/-- info: 'TDLean.Constructive.Cx.p1950F' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p1950F
