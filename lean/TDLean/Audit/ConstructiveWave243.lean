/-
  TDLean.Audit.ConstructiveWave243 -- axiom guards for: Constructive ladder --
  zeta of the conjugate is the conjugate of zeta

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaConj

/-- info: 'TDLean.Constructive.Cx.cj_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_add

/-- info: 'TDLean.Constructive.Cx.cj_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_neg

/-- info: 'TDLean.Constructive.Cx.cj_ofR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_ofR

/-- info: 'TDLean.Constructive.Cx.cj_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_sub

/-- info: 'TDLean.Constructive.Cx.cj_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_norm

/-- info: 'TDLean.Constructive.Cx.cj_add1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_add1

/-- info: 'TDLean.Constructive.Cx.cj_sub1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_sub1

/-- info: 'TDLean.Constructive.Cx.cj_mulR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_mulR

/-- info: 'TDLean.Constructive.Cx.cj_Rmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_Rmul

/-- info: 'TDLean.Constructive.Cx.cj_npow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_npow

/-- info: 'TDLean.Constructive.Cx.cj_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_inv

/-- info: 'TDLean.Constructive.Cx.cj_psumN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_psumN

/-- info: 'TDLean.Constructive.Cx.cj_dsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_dsum

/-- info: 'TDLean.Constructive.Cx.cj_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_lim

/-- info: 'TDLean.Constructive.Cx.cj_psum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_psum

/-- info: 'TDLean.Constructive.Cx.cj_dLim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_dLim

/-- info: 'TDLean.Constructive.Cx.cj_phi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_phi

/-- info: 'TDLean.Constructive.Cx.cj_wgap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_wgap

/-- info: 'TDLean.Constructive.Cx.cj_bracket' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_bracket

/-- info: 'TDLean.Constructive.Cx.cj_cterm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_cterm

/-- info: 'TDLean.Constructive.Cx.cj_npow1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_npow1

/-- info: 'TDLean.Constructive.Cx.cj_emterm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_emterm

/-- info: 'TDLean.Constructive.Cx.cj_zsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_zsum

/-- info: 'TDLean.Constructive.Cx.zetaE_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaE_conj

/-- info: 'TDLean.Constructive.Cx.norm_zetaE_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_zetaE_conj
