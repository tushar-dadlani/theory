/-
  TDLean.Audit.ConstructiveWave1111 -- axiom guards for: the Landau sum: σ∫(C − q)e^{−σu} ≤ C + M for 0 ≤ σ ≤ 3 (qo_landau); Move 16

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQShiftO

/-! ### W1111

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qo_tm_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_tm_nonneg

/-- info: 'TDLean.Constructive.Cx.qo_p3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_p3

/-- info: 'TDLean.Constructive.Cx.qo_mu3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_mu3

/-- info: 'TDLean.Constructive.Cx.qoS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qoS

/-- info: 'TDLean.Constructive.Cx.qo_grec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_grec

/-- info: 'TDLean.Constructive.Cx.qo_geo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_geo

/-- info: 'TDLean.Constructive.Cx.qoS_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qoS_le

/-- info: 'TDLean.Constructive.Cx.qo_F_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_F_nonneg

/-- info: 'TDLean.Constructive.Cx.qo_tF_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_tF_pos

/-- info: 'TDLean.Constructive.Cx.qo_re_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_re_cmul

/-- info: 'TDLean.Constructive.Cx.qo_term_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_term_int

/-- info: 'TDLean.Constructive.Cx.qo_sum_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_sum_int

/-- info: 'TDLean.Constructive.Cx.qo_F_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_F_le

/-- info: 'TDLean.Constructive.Cx.qo_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_small

/-- info: 'TDLean.Constructive.Cx.qo_landau' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qo_landau
