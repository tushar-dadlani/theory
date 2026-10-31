/-
  TDLean.Audit.ConstructiveWave647 -- axiom guards for: Turing's completeness criterion (W647).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuringCert

/-! ### Turing's completeness criterion (W647)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pi_nonneg'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi_nonneg'

/-- info: 'TDLean.Constructive.Cx.turing_cert_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_cert_alg

/-- info: 'TDLean.Constructive.Cx.count_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.count_exact

/-- info: 'TDLean.Constructive.Cx.turing_certify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify
