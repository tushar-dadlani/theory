/-
  TDLean.Audit.ConstructiveWave786 -- axiom guards for: the maximum modulus principle on a rectangle (W786): for `F` holomorphic on a closed rectangle
  (`HoloOn`), a bound `|F|² ≤ Y` on the four sides holds on the whole rectangle (`Cx.max_mod_rect`); no
  zero-freeness and no case distinction on `Y`. Route: Cauchy's estimate (`cauchy_est_holo`, W421) for the powers
  `F^(2n)` at rational interior points (`Cx.plMaxInt`), a Bernoulli inequality without division (`Cx.plBern`),
  `xⁿ ≤ c·Yⁿ` for every `n` gives `x ≤ Y` (`Cx.plRoot`), density of the rational interior points (`Cx.plDense`)
  and uniform continuity. An unconditional tool of complex analysis; it says nothing about the zeros of ζ

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPLMax

/-! ### W786

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.plGapQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plGapQ

/-- info: 'TDLean.Constructive.Cx.plGap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plGap

/-- info: 'TDLean.Constructive.Cx.plBern' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plBern

/-- info: 'TDLean.Constructive.Cx.plRootQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plRootQ

/-- info: 'TDLean.Constructive.Cx.plRoot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plRoot

/-- info: 'TDLean.Constructive.Cx.plNormSqr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plNormSqr

/-- info: 'TDLean.Constructive.Cx.plHoloPow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plHoloPow

/-- info: 'TDLean.Constructive.Cx.plMaxInt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plMaxInt

/-- info: 'TDLean.Constructive.Cx.plQle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plQle

/-- info: 'TDLean.Constructive.Cx.plMargL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plMargL

/-- info: 'TDLean.Constructive.Cx.plMargR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plMargR

/-- info: 'TDLean.Constructive.Cx.plMaxLe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plMaxLe

/-- info: 'TDLean.Constructive.Cx.plLeMin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plLeMin

/-- info: 'TDLean.Constructive.Cx.plClamp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plClamp

/-- info: 'TDLean.Constructive.Cx.plApprox' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plApprox

/-- info: 'TDLean.Constructive.Cx.plFour' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plFour

/-- info: 'TDLean.Constructive.Cx.plGapLt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plGapLt

/-- info: 'TDLean.Constructive.Cx.plDense1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plDense1

/-- info: 'TDLean.Constructive.Cx.plDense' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plDense

/-- info: 'TDLean.Constructive.Cx.plBd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plBd

/-- info: 'TDLean.Constructive.Cx.plNsqLip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plNsqLip

/-- info: 'TDLean.Constructive.Cx.max_mod_rect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.max_mod_rect
