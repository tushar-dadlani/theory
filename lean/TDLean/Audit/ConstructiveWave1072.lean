/-
  TDLean.Audit.ConstructiveWave1072 -- axiom guards for: Jensen polynomials and hyperbolicity (jpoly, JHyp, jg_factor); Move 15

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxJgHyp

/-! ### W1072

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.jpoly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jpoly

/-- info: 'TDLean.Constructive.Cx.JHyp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.JHyp

/-- info: 'TDLean.Constructive.Cx.jg_inv_nonpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_inv_nonpos

/-- info: 'TDLean.Constructive.Cx.jg_le_of_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_le_of_lt

/-- info: 'TDLean.Constructive.Cx.jpoly_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jpoly_resp

/-- info: 'TDLean.Constructive.Cx.jg_re_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_re_ge

/-- info: 'TDLean.Constructive.Cx.jg_lin_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_lin_real

/-- info: 'TDLean.Constructive.Cx.jg_prodLin_PL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_prodLin_PL

/-- info: 'TDLean.Constructive.Cx.jg_map_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_map_nonneg

/-- info: 'TDLean.Constructive.Cx.jg_one_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_one_mul

/-- info: 'TDLean.Constructive.Cx.jg_term_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_term_alg

/-- info: 'TDLean.Constructive.Cx.jg_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_cancel

/-- info: 'TDLean.Constructive.Cx.jg_eval0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_eval0

/-- info: 'TDLean.Constructive.Cx.jg_lead0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_lead0

/-- info: 'TDLean.Constructive.Cx.jgF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jgF

/-- info: 'TDLean.Constructive.Cx.jgF_lead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jgF_lead

/-- info: 'TDLean.Constructive.Cx.jpoly0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jpoly0

/-- info: 'TDLean.Constructive.Cx.jgF_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jgF_eval

/-- info: 'TDLean.Constructive.Cx.jg_root_nonpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_root_nonpos

/-- info: 'TDLean.Constructive.Cx.jg_factor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_factor
