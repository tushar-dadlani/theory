/-
  TDLean.Audit.ConstructiveWave43 -- axiom guards for: Constructive ladder -- limits in `ℂ`, and
  power series.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSeries

/-! ### Constructive ladder -- `Cx.CauchySeq`; `Cx.psum a z = Σ aₙ zⁿ` for `‖aₙ‖ ≤ B/n!`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.CauchySeq.lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CauchySeq.lim

/-- info: 'TDLean.Constructive.Cx.CauchySeq.lim_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CauchySeq.lim_spec

/-- info: 'TDLean.Constructive.Cx.CauchySeq.lim_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CauchySeq.lim_eqv

/-- info: 'TDLean.Constructive.Cx.eqv_of_norm_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eqv_of_norm_sub

/-- info: 'TDLean.Constructive.Cx.pow_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_bound

/-- info: 'TDLean.Constructive.Cx.term_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.term_bound

/-- info: 'TDLean.Constructive.Cx.psum_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psum_tail

/-- info: 'TDLean.Constructive.Cx.psum_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psum_close

/-- info: 'TDLean.Constructive.Cx.psumSeq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumSeq

/-- info: 'TDLean.Constructive.Cx.psum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psum

/-- info: 'TDLean.Constructive.Cx.psum_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psum_spec

/-- info: 'TDLean.Constructive.Cx.psum_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psum_respects
