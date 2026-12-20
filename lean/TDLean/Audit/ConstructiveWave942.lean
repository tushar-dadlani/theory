/-
  TDLean.Audit.ConstructiveWave942 -- axiom guards for: the certificate data for a = 1/5 (CxWeilP15); Move 11

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilP15

/-! ### W942

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.p15a' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p15a

/-- info: 'TDLean.Constructive.Cx.p15eL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p15eL

/-- info: 'TDLean.Constructive.Cx.p15eH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p15eH

/-- info: 'TDLean.Constructive.Cx.p15lpi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p15lpi

/-- info: 'TDLean.Constructive.Cx.p15_eL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p15_eL

/-- info: 'TDLean.Constructive.Cx.p15_eH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p15_eH

/-- info: 'TDLean.Constructive.Cx.p15_lpi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p15_lpi

/-- info: 'TDLean.Constructive.Cx.p15X' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p15X

/-- info: 'TDLean.Constructive.Cx.p15c0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p15c0

/-- info: 'TDLean.Constructive.Cx.p15D' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p15D

/-- info: 'TDLean.Constructive.Cx.p15_c0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p15_c0

/-- info: 'TDLean.Constructive.Cx.p15_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p15_good
