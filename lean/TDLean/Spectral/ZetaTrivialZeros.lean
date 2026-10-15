/-
  TDLean.Spectral.ZetaTrivialZeros

  ORACLE: spectral-theory/ZetaTrivialZeros.v

  WHAT THE ROCQ FILE PROVES. For `m < N` the shift product vanishes at `−m`
  (`prodshift_zero`), `m < lvl (−m)` (`lvl_gt`), hence `GamH (−m) = 0` (`GamH_neg_int`), and
  so `zeta_ext (−2m) = J(−2m) π^{−m} / GamH(−m) = 0` (`zeta_ext_trivial_zero`, `m ≥ 1`), with
  the instances `zeta_ext (−2) = zeta_ext (−4) = 0`. All 4 lemmas/theorems and the 2
  corollaries are ported with their names.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `GamH_neg_int` is mathlib's `Real.Gamma_neg_nat_eq_zero` (`GamH = Real.Gamma`).
  * `zeta_ext_trivial_zero_zetaFE`: through `XiTwoSided.zeta_ext_eq_zetaFE` the zero is the
    zero of the repository's continued `ζ` (`TDLean.FE.zetaFE`) at `−2m`, and
    `zeta_ext_trivial_zero_genuine`: `zetaFE` is complex-differentiable at `−2m`, `m ≥ 1`
    (`TDLean.FE.zetaFE_trivial_zero_genuine`), so the value `0` is the value of the analytic
    continuation, not only of the division convention.
  * `trivial_zeros_only`: for real `x < 0`, `zeta_ext x = 0 ↔ x = −2m` for some `m`.

  FINDINGS.
  * The Rocq proof is the division convention `1/0 = 0` at a pole of `Γ`; the statement is
    nevertheless the true trivial zero, because `J = Λ` is finite at `−2m` (`m ≥ 1`) and `1/Γ`
    is entire (the genuine statement above).
  * The hypothesis `1 ≤ m` is unused in the Rocq proof, and the same computation gives
    `zeta_ext 0 = 0` (`zeta_ext_zero_convention`). That is *not* `ζ(0)`, which is `−1/2`
    (`ZetaZero.zeta_ext_tendsto_zero`): at `0` both `J` and `Γ(x/2)` have poles, so the
    hypothesis `m ≥ 1` is necessary for the theorem's meaning, not for its proof.
  * No nontrivial zero is involved.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiTwoSided
import TDLean.FE.Continuation

namespace TDLean.Spectral.ZetaTrivialZeros

open Real
open TDLean.Spectral.GammaExtend (prodshift prodshift_eq_zero_iff)
open TDLean.Spectral.XiTwoSided (lvl GamH GamH_eq_Gamma zeta_ext zeta_ext_eq_zetaFE)

/-- ORACLE: spectral-theory/ZetaTrivialZeros.v : prodshift_zero. -/
theorem prodshift_zero (m N : ℕ) (hlt : m < N) : prodshift (-(m : ℝ)) N = 0 :=
  (prodshift_eq_zero_iff _ _).2 ⟨m, hlt, by ring⟩

/-- ORACLE: spectral-theory/ZetaTrivialZeros.v : lvl_gt. -/
theorem lvl_gt (m : ℕ) : m < lvl (-(m : ℝ)) := by
  simp [lvl]

/-- ORACLE: spectral-theory/ZetaTrivialZeros.v : GamH_neg_int.
`GamH (−m) = 0` (mathlib: `Real.Gamma_neg_nat_eq_zero`). -/
theorem GamH_neg_int (m : ℕ) : GamH (-(m : ℝ)) = 0 := by
  rw [GamH_eq_Gamma, Real.Gamma_neg_nat_eq_zero]

/-- The Rocq route of `GamH_neg_int`: the level-`lvl` shift product has the factor `−m + m`. -/
theorem GamH_neg_int_via_prodshift (m : ℕ) : GamH (-(m : ℝ)) = 0 := by
  rw [GamH, GammaExtend.GamN, prodshift_zero m _ (lvl_gt m), div_zero]

/-- ORACLE: spectral-theory/ZetaTrivialZeros.v : zeta_ext_trivial_zero.
`zeta_ext (−2m) = 0` for `m ≥ 1` (the hypothesis is unused by the proof; see the header). -/
theorem zeta_ext_trivial_zero (m : ℕ) (_hm : 1 ≤ m) : zeta_ext (-(2 * (m : ℝ))) = 0 := by
  rw [zeta_ext, show -(2 * (m : ℝ)) / 2 = -(m : ℝ) by ring, GamH_neg_int, div_zero]

/-- ORACLE: spectral-theory/ZetaTrivialZeros.v : zeta_ext_neg2. -/
theorem zeta_ext_neg2 : zeta_ext (-2) = 0 := by
  simpa using zeta_ext_trivial_zero 1 le_rfl

/-- ORACLE: spectral-theory/ZetaTrivialZeros.v : zeta_ext_neg4. -/
theorem zeta_ext_neg4 : zeta_ext (-4) = 0 := by
  have := zeta_ext_trivial_zero 2 (by norm_num)
  norm_num at this
  exact this

/-! ## Beyond Rocq: the continued `ζ` -/

/-- The trivial zero is a zero of the repository's continued `ζ` (`TDLean.FE.zetaFE`). -/
theorem zeta_ext_trivial_zero_zetaFE (m : ℕ) (hm : 1 ≤ m) :
    TDLean.FE.zetaFE (-(2 * (m : ℂ))) = 0 := by
  have h := zeta_ext_eq_zetaFE (-(2 * (m : ℝ)))
  rw [zeta_ext_trivial_zero m hm] at h
  push_cast at h
  exact h.symm

/-- **The trivial zeros, genuinely.** For `m ≥ 1`, `zetaFE` is complex-differentiable at
`−2m` and vanishes there, and the real `zeta_ext` agrees with it. -/
theorem zeta_ext_trivial_zero_genuine (m : ℕ) (hm : 1 ≤ m) :
    DifferentiableAt ℂ TDLean.FE.zetaFE (-(2 * (m : ℂ))) ∧
      ((zeta_ext (-(2 * (m : ℝ))) : ℝ) : ℂ) = TDLean.FE.zetaFE (-(2 * (m : ℂ))) ∧
      zeta_ext (-(2 * (m : ℝ))) = 0 := by
  refine ⟨(TDLean.FE.zetaFE_trivial_zero_genuine hm).1, ?_, zeta_ext_trivial_zero m hm⟩
  rw [zeta_ext_eq_zetaFE]; push_cast; rfl

/-- On the negative real axis the trivial zeros are the only zeros of `zeta_ext`. -/
theorem trivial_zeros_only (x : ℝ) (hx : x < 0) :
    zeta_ext x = 0 ↔ ∃ m : ℕ, x = -(2 * (m : ℝ)) := by
  have h := TDLean.FE.zetaFE_eq_zero_iff_of_re_lt_zero (s := (x : ℂ)) (by simpa using hx)
  rw [← zeta_ext_eq_zetaFE, Complex.ofReal_eq_zero] at h
  rw [h]
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m, by exact_mod_cast hm⟩
  · rintro ⟨m, hm⟩; exact ⟨m, by rw [hm]; push_cast; ring⟩

/-- **Finding.** The same division convention gives `zeta_ext 0 = 0`, which is *not* `ζ(0)`
(`= −1/2`, the limit in `ZetaZero`): `m ≥ 1` in `zeta_ext_trivial_zero` carries the meaning. -/
theorem zeta_ext_zero_convention : zeta_ext 0 = 0 := by
  have := GamH_neg_int 0
  simp only [Nat.cast_zero, neg_zero] at this
  rw [zeta_ext, zero_div, this, div_zero]

end TDLean.Spectral.ZetaTrivialZeros
