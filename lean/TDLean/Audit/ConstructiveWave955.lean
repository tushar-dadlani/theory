/-
  TDLean.Audit.ConstructiveWave955 -- axiom guards for: the certificate data for a = 1/4 (CxWeilP14); Move 11

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilP14

/-! ### W955

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.p14a' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p14a

/-- info: 'TDLean.Constructive.Cx.p14lpi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p14lpi

/-- info: 'TDLean.Constructive.Cx.p14X' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p14X

/-- info: 'TDLean.Constructive.Cx.p14D' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p14D

/-- info: 'TDLean.Constructive.Cx.p14G' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p14G
