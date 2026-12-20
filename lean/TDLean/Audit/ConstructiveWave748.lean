/-
  TDLean.Audit.ConstructiveWave748 -- axiom guards for: the table checks of CxXiCert0-3 split into per-moment kernel checks, so a clean rebuild fits under 8 GB (W748).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiCert0
import TDLean.Constructive.CxXiCert1
import TDLean.Constructive.CxXiCert2
import TDLean.Constructive.CxXiCert3

/-! ### W748

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.tabOK_ofM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tabOK_ofM

/-- info: 'TDLean.Constructive.Cx.momT_lit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.momT_lit

/-- info: 'TDLean.Constructive.Cx.pratCoef_stepM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pratCoef_stepM

/-- info: 'TDLean.Constructive.Cx.tabC0_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tabC0_ok

/-- info: 'TDLean.Constructive.Cx.tabC1_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tabC1_ok

/-- info: 'TDLean.Constructive.Cx.tabC2_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tabC2_ok

/-- info: 'TDLean.Constructive.Cx.tabC3_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tabC3_ok
