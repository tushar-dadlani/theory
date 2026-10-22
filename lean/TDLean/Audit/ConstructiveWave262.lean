/-
  TDLean.Audit.ConstructiveWave262 -- axiom guards for: Constructive ladder --
  finite differences of complex sequences

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxFinDiff

/-- info: 'TDLean.Constructive.Cx.fdf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fdf

/-- info: 'TDLean.Constructive.Cx.fdn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fdn

/-- info: 'TDLean.Constructive.Cx.fdn_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fdn_congr

/-- info: 'TDLean.Constructive.Cx.add_neg_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.add_neg_alg

/-- info: 'TDLean.Constructive.Cx.fdn_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fdn_add

/-- info: 'TDLean.Constructive.Cx.cmul_sub_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cmul_sub_alg

/-- info: 'TDLean.Constructive.Cx.fdn_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fdn_cmul

/-- info: 'TDLean.Constructive.Cx.fdn_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fdn_shift

/-- info: 'TDLean.Constructive.Cx.fdn_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fdn_zero

/-- info: 'TDLean.Constructive.Cx.neg_as_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.neg_as_cmul

/-- info: 'TDLean.Constructive.Cx.fdn_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fdn_neg

/-- info: 'TDLean.Constructive.Cx.fdn_succR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fdn_succR

/-- info: 'TDLean.Constructive.Cx.fdn_esum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fdn_esum

/-- info: 'TDLean.Constructive.Cx.kN_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kN_succ

/-- info: 'TDLean.Constructive.Cx.mulk_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mulk_alg

/-- info: 'TDLean.Constructive.Cx.fdf_mulk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fdf_mulk

/-- info: 'TDLean.Constructive.Cx.kmul_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kmul_alg

/-- info: 'TDLean.Constructive.Cx.kmul0_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kmul0_alg

/-- info: 'TDLean.Constructive.Cx.fdn_mulk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fdn_mulk

/-- info: 'TDLean.Constructive.Cx.fact_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fact_alg

/-- info: 'TDLean.Constructive.Cx.fdn_pow_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fdn_pow_top

/-- info: 'TDLean.Constructive.Cx.fdn_zero_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fdn_zero_up

/-- info: 'TDLean.Constructive.Cx.fdn_pow_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fdn_pow_low

/-- info: 'TDLean.Constructive.Cx.fdn_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fdn_bd
