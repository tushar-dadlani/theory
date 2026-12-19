/-
  TDLean.Audit.MillenniumBSD24 -- axiom guards for **`L(y² = x³ − 1681x, 1) = 0` in the choice-free tower**
  (`Millennium/BSD41ZeroCx*`): the Eichler integral of `32a2` on the right half-plane, its Fricke rule by the
  constructive identity theorem, the CM shift, the cusp values `κ(4a/41)Φ̂`, Birch's sum `S₄₁ = 0`, the Gauss
  sum `τ(χ₄₁)² = 41`, and `I(1) = Λ(1) = 0`; and the package `BSD_W41_cf` with the new conjunct.
-/
import TDLean.Millennium.BSD41Cx

/-! ### The Eichler integral `R(w)` of `32a2` and its holomorphy (`BSD41ZeroCx1`, `BSD41ZeroCx6`) -/

/-- info: 'TDLean.Millennium.BSD.MCx.RZ41_indep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.RZ41_indep

/-- info: 'TDLean.Millennium.BSD.MCx.rtZ41_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.rtZ41_norm

/-- info: 'TDLean.Millennium.BSD.MCx.RZ41_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.RZ41_hasDeriv

/-- info: 'TDLean.Millennium.BSD.MCx.rtZ41_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.rtZ41_rem

/-- info: 'TDLean.Millennium.BSD.MCx.rdZ41_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.rdZ41_norm

/-! ### The theta functional equation on the axis (`BSD41ZeroCx2`) -/

/-- info: 'TDLean.Millennium.BSD.MCx.PZ41_fold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.PZ41_fold

/-- info: 'TDLean.Millennium.BSD.MCx.PZ41_fold41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.PZ41_fold41

/-- info: 'TDLean.Millennium.BSD.MCx.PZ41_fold32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.PZ41_fold32

/-- info: 'TDLean.Millennium.BSD.MCx.RZ41_axis_P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.RZ41_axis_P

/-- info: 'TDLean.Millennium.BSD.MCx.RZ41_axis_fricke' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.RZ41_axis_fricke

/-! ### `I(1)` termwise and the decay of `P` (`BSD41ZeroCx3`) -/

/-- info: 'TDLean.Millennium.BSD.MCx.IvC41_one_PZ41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvC41_one_PZ41

/-- info: 'TDLean.Millennium.BSD.MCx.PZ41_small41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.PZ41_small41

/-! ### The Gauss sum of `χ₄₁` and the twist (`BSD41ZeroCx4a`, `BSD41ZeroCx4`) -/

/-- info: 'TDLean.Millennium.BSD.MCx.chi41_fibZ41d' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.chi41_fibZ41d

/-- info: 'TDLean.Millennium.BSD.MCx.fibp_valZ41d' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.fibp_valZ41d

/-- info: 'TDLean.Millennium.BSD.MCx.gauss41Z41d' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gauss41Z41d

/-- info: 'TDLean.Millennium.BSD.MCx.tau41_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tau41_sq

/-- info: 'TDLean.Millennium.BSD.MCx.twistZ41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.twistZ41

/-! ### The CM shift and the decay of `R` (`BSD41ZeroCx5`) -/

/-- info: 'TDLean.Millennium.BSD.MCx.aW32_mod4Z41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.aW32_mod4Z41

/-- info: 'TDLean.Millennium.BSD.MCx.RZ41_shiftI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.RZ41_shiftI

/-- info: 'TDLean.Millennium.BSD.MCx.RZ41_shiftI'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.RZ41_shiftI'

/-- info: 'TDLean.Millennium.BSD.MCx.RZ41_shiftInt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.RZ41_shiftInt

/-- info: 'TDLean.Millennium.BSD.MCx.RZ41_decay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.RZ41_decay

/-! ### The identity theorem: the Fricke rule on the right half-plane (`BSD41ZeroCx7`, `BSD41ZeroCx8`, `BSD41ZeroCx10`) -/

/-- info: 'TDLean.Millennium.BSD.MCx.ivZ41_indep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.ivZ41_indep

/-- info: 'TDLean.Millennium.BSD.MCx.ivZ41_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.ivZ41_hasDeriv

/-- info: 'TDLean.Millennium.BSD.MCx.ivZ41_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.ivZ41_re

/-- info: 'TDLean.Millennium.BSD.MCx.disc_subZ41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.disc_subZ41

/-- info: 'TDLean.Millennium.BSD.MCx.frickeZ41_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.frickeZ41_box

/-- info: 'TDLean.Millennium.BSD.MCx.fricke_of_axisZ41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.fricke_of_axisZ41

/-- info: 'TDLean.Millennium.BSD.MCx.ivZ41_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.ivZ41_real

/-- info: 'TDLean.Millennium.BSD.MCx.axisW32Z41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.axisW32Z41

/-- info: 'TDLean.Millennium.BSD.MCx.frickeW32Z41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.frickeW32Z41

/-! ### The cocycle and the cusp limits (`BSD41ZeroCx9*`) -/

/-- info: 'TDLean.Millennium.BSD.MCx.mob_imZ41f' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.mob_imZ41f

/-- info: 'TDLean.Millennium.BSD.MCx.cocBaseZ41f' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cocBaseZ41f

/-- info: 'TDLean.Millennium.BSD.MCx.cocStepZ41f' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cocStepZ41f

/-- info: 'TDLean.Millennium.BSD.MCx.cocycleZ41f' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cocycleZ41f

/-- info: 'TDLean.Millennium.BSD.MCx.cuspEstZ41f' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cuspEstZ41f

/-- info: 'TDLean.Millennium.BSD.MCx.cuspZ41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cuspZ41

/-- info: 'TDLean.Millennium.BSD.MCx.cusp41Z41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cusp41Z41

/-! ### Birch's sum and the assembly (`BSD41ZeroCx11`, `BSD41ZeroCx12`) -/

/-- info: 'TDLean.Millennium.BSD.MCx.legZ41' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.legZ41

/-- info: 'TDLean.Millennium.BSD.MCx.SgZ41_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.SgZ41_zero

/-- info: 'TDLean.Millennium.BSD.MCx.tau_divZ41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tau_divZ41

/-- info: 'TDLean.Millennium.BSD.MCx.sig_smallZ41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.sig_smallZ41

/-- info: 'TDLean.Millennium.BSD.MCx.P0_zeroZ41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.P0_zeroZ41

/-- info: 'TDLean.Millennium.BSD.MCx.IvC41_one_zero_of_cusp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvC41_one_zero_of_cusp

/-- info: 'TDLean.Millennium.BSD.MCx.cuspW32Z41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cuspW32Z41

/-- info: 'TDLean.Millennium.BSD.MCx.IvC41_one_zero41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvC41_one_zero41

/-- info: 'TDLean.Millennium.BSD.MCx.Lam41_one_zero41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Lam41_one_zero41

/-- info: 'TDLean.Millennium.BSD.MCx.LamTwo_one_zero41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamTwo_one_zero41

/-! ### The package -/

/-- info: 'TDLean.Millennium.BSD.MCx.BSD_W41_cf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.BSD_W41_cf
