/-
  TDLean.Audit.ConstructiveWave791 -- axiom guards for: ξ from below under RH at every height (W791), consequences of RH: `1 ≤ e^{7k + B}·|ξ(w)|²` for
  `|Im w| ≤ k` in the band `½ + 1/(d+1) ≤ Re 2w ≤ 2` (`Cx.xi_band_lowE`, `Cx.xi_band_low_orE`,
  `Cx.xi_band_low`; from `Cx.xi_sharpUnifRH` with `n = 0`) and on `¼ + 1/(2(d+1)) ≤ Re w ≤ X`
  (`Cx.xi_low_RHE`, `Cx.xi_low_RH_bandE`, `Cx.xi_low_RH`, `Cx.xi_low_RH_band`; glued with the unconditional
  bound of W790 by the sign of `Re w − 1`); `xiBandA = 7`, and `xiBandB`, `xiGlueB` are computable relative to
  RH. Every bound for ξ here has the hypothesis `RiemannHypothesis`, which is not proved; RH stays open

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiGrowRH

/-! ### W791

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.xiBandC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiBandC

/-- info: 'TDLean.Constructive.Cx.pow_log2_div_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_log2_div_le

/-- info: 'TDLean.Constructive.Cx.xiSharpDelta_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiSharpDelta_le

/-- info: 'TDLean.Constructive.Cx.lnat_le_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnat_le_succ

/-- info: 'TDLean.Constructive.Cx.xShT_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xShT_le

/-- info: 'TDLean.Constructive.Cx.xiBandA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiBandA

/-- info: 'TDLean.Constructive.Cx.xiBandB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiBandB

/-- info: 'TDLean.Constructive.Cx.xi_band_low_orE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_band_low_orE

/-- info: 'TDLean.Constructive.Cx.xi_band_lowE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_band_lowE

/-- info: 'TDLean.Constructive.Cx.xi_band_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_band_low

/-- info: 'TDLean.Constructive.Cx.xiGlueB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiGlueB

/-- info: 'TDLean.Constructive.Cx.two_re_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.two_re_le

/-- info: 'TDLean.Constructive.Cx.band_left_of_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.band_left_of_re

/-- info: 'TDLean.Constructive.Cx.xi_low_RH_bandE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_low_RH_bandE

/-- info: 'TDLean.Constructive.Cx.xi_low_RHE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_low_RHE

/-- info: 'TDLean.Constructive.Cx.xi_low_RH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_low_RH

/-- info: 'TDLean.Constructive.Cx.xi_low_RH_band' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_low_RH_band
