/-
  TDLean.Audit.ConstructiveWave847 -- axiom guards for: K₄ end to end: per-instance Ihara–Bass and RH for its Ihara zeta (k4_bass, k4_rh); Move 9

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxIharaK4

/-! ### W847

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.k4_char_factor' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_char_factor

/-- info: 'TDLean.Constructive.Cx.k4_ib' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_ib

/-- info: 'TDLean.Constructive.Cx.k4_darts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_darts

/-- info: 'TDLean.Constructive.Cx.k4_bass' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_bass

/-- info: 'TDLean.Constructive.Cx.k4Triv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4Triv

/-- info: 'TDLean.Constructive.Cx.k4NT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4NT

/-- info: 'TDLean.Constructive.Cx.k4_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_split

/-- info: 'TDLean.Constructive.Cx.k4_E1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_E1

/-- info: 'TDLean.Constructive.Cx.k4_E2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_E2

/-- info: 'TDLean.Constructive.Cx.k4_E3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_E3

/-- info: 'TDLean.Constructive.Cx.k4_A1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_A1

/-- info: 'TDLean.Constructive.Cx.k4_A2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_A2

/-- info: 'TDLean.Constructive.Cx.k4_nt_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_nt_eval

/-- info: 'TDLean.Constructive.Cx.k4_zinv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_zinv

/-- info: 'TDLean.Constructive.Cx.k4_ram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_ram

/-- info: 'TDLean.Constructive.Cx.k4_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4_rh
