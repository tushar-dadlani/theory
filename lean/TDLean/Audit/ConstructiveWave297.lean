/-
  TDLean.Audit.ConstructiveWave297 -- axiom guards for: Constructive ladder -- W297: the zero-free region sigma >= 1 - c/log t, unconditional in the height (rounding, low zeros by the fixed rectangle, conjugate zeros).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZFRound
import TDLean.Constructive.CxZFUnc

/-! ### Constructive ladder -- W297: the zero-free region sigma >= 1 - c/log t, unconditional in the height (rounding, low zeros by the fixed rectangle, conjugate zeros)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rnd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rnd

/-- info: 'TDLean.Constructive.Cx.rnd_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rnd_spec

/-- info: 'TDLean.Constructive.Cx.zone_of_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zone_of_zero

/-- info: 'TDLean.Constructive.Cx.rlo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rlo

/-- info: 'TDLean.Constructive.Cx.rhi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhi

/-- info: 'TDLean.Constructive.Cx.round_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.round_near

/-- info: 'TDLean.Constructive.Cx.blen_ge_of_pow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blen_ge_of_pow

/-- info: 'TDLean.Constructive.Cx.MmL_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.MmL_mono

/-- info: 'TDLean.Constructive.Cx.zf_high' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zf_high

/-- info: 'TDLean.Constructive.Cx.zetaC_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaC_zero

/-- info: 'TDLean.Constructive.Cx.G_conj_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.G_conj_zero

/-- info: 'TDLean.Constructive.Cx.zf_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zf_low

/-- info: 'TDLean.Constructive.Cx.nδ_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nδ_ge

/-- info: 'TDLean.Constructive.Cx.zf_unc_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zf_unc_gen

/-- info: 'TDLean.Constructive.Cx.zero_free_unc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_free_unc

