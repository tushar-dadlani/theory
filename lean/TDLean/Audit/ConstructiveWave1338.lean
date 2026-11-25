/-
  TDLean.Audit.ConstructiveWave1338 -- axiom guards for: W1338: Gauss sums of separable character tables, G(m) = v(m mod q) tau (gauss_table), instances mod 5 and 8 by decide; Move 21 L-function layer.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGaussSum

/-! ### W1338: Gauss sums of separable character tables, G(m) = v(m mod q) tau (gauss_table), instances mod 5 and 8 by decide; Move 21 L-function layer

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.esum_ofZ_delta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_ofZ_delta

/-- info: 'TDLean.Constructive.Cx.fibZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fibZ

/-- info: 'TDLean.Constructive.Cx.esum_fiber' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_fiber

/-- info: 'TDLean.Constructive.Cx.eQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eQ

/-- info: 'TDLean.Constructive.Cx.eQ_mod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eQ_mod

/-- info: 'TDLean.Constructive.Cx.eQ_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eQ_neg

/-- info: 'TDLean.Constructive.Cx.gaussG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gaussG

/-- info: 'TDLean.Constructive.Cx.tauGc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tauGc

/-- info: 'TDLean.Constructive.Cx.gauss_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gauss_table

/-- info: 'TDLean.Constructive.Cx.chi5_gauss' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chi5_gauss

/-- info: 'TDLean.Constructive.Cx.chi5_even' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chi5_even

/-- info: 'TDLean.Constructive.Cx.chi8a_gauss' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chi8a_gauss

/-- info: 'TDLean.Constructive.Cx.chi8a_even' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chi8a_even

