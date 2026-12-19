/-
  TDLean.Audit.ConstructiveWave967 -- axiom guards for: the certificate data for a = 3/10 (CxWeilP310); Move 11

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilP310

/-! ### W967

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.p310a' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p310a

/-- info: 'TDLean.Constructive.Cx.p310lpi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p310lpi

/-- info: 'TDLean.Constructive.Cx.p310X' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p310X

/-- info: 'TDLean.Constructive.Cx.p310Y' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p310Y

/-- info: 'TDLean.Constructive.Cx.p310D' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p310D

/-- info: 'TDLean.Constructive.Cx.p310G' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p310G
