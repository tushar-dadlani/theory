/-
  TDLean.Spectral.ThirdZeroCheap

  ORACLE: spectral-theory/ThirdZeroCheap.v

  WHAT THE ROCQ FILE PROVES. `Ξ(26) < 0` by the Hardy-`Z` route instead of `ThirdZeroT26`'s
  Simpson quadrature: `Ξ = −c(t) Z(t)` with `c > 0` (`XirSignZ`),
  `Z = cos θ · Re ζ − sin θ · Im ζ` (`GammaArg`), `θ(26) ∈ Th26 = [5.048, 5.084]`
  (`ThetaEnclose.theta_26_bounds`), `ζ(½ + 26i)` from the trapezoid evaluator `Izeta2` with
  `M = 40` terms and tail `≤ 1/2` (`ZetaEnclose`, `tail_le` with `r = 1/6`):
  * `chk26` (a `vm_compute` run): `Izeta2 80 28 60 40 60 8 5 8 26 40 (1/2)` and then
    `IZ 60 8 5 Th26` return an interval with lower end `≥ 1/2`;
  * `xir_26_neg_cheap`: `Ξ(26) < 0` (via `ZSign.xir_neg_of_IZ`).
  Both results and the definition `Th26` are ported with their names.

  PORT. `chk26` is proved by `decide +kernel` (no `native_decide`): Lean's kernel evaluates the
  whole `Izeta2`/`IZ` pipeline at `t = 26`. This is a single heavy kernel reduction (a few
  minutes of CPU when the module is built), but it is kernel-checked, so `xir_26_neg_cheap`
  is a second, independent certificate of `Ξ(26) < 0` (the first is
  `ThirdZeroChk26.xir_26_neg`, `128` integer blocks against Simpson's rule).

  BEYOND ROCQ.
  * `Zfun_26_ge_half`: the certificate is quantitative: Hardy's `Z(26) ≥ 1/2`; hence
    `half_le_norm_zeta_26`: `‖ζ(½ + 26i)‖ ≥ 1/2` (`ζ = TDLean.Zeta.zetaCont`) and
    `zeta_26_ne_zero`.
  * `Zfun_26_pos_cheap` restates `XirSignZ.Zfun_26_pos`, proved without the Simpson blocks.

  FINDINGS. True as stated, none vacuous. The header's "40 terms suffice, against 1024 panels"
  is accurate for the evaluator, but the cost of a `vm_compute`/kernel run also depends on the
  interval precisions; the claim is about Rocq's cost model and is not a theorem. Nothing about
  other zeros or RH. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZSign
import TDLean.Spectral.ThetaEnclose

namespace TDLean.Spectral.ThirdZeroCheap

open Complex
open TDLean.Spectral.IntervalArith
open TDLean.Spectral.ZetaEnclose (Izeta2 Izeta2_sound_zetaCont)
open TDLean.Spectral.ZSign (IZ IZ_sound_zetaCont)
open TDLean.Spectral.XirSignZ (Zfun xir_neg_iff_Z_pos)
open TDLean.Spectral.CoherenceSingularity (xir)
open TDLean.Spectral.GammaArg (theta)

/-- ORACLE (definition): spectral-theory/ThirdZeroCheap.v : Th26. `[5.048, 5.084] ∋ θ(26)`. -/
def Th26 : Itv := ⟨5048 / 1000, 5084 / 1000⟩

set_option maxRecDepth 100000 in
/-- ORACLE: spectral-theory/ThirdZeroCheap.v : chk26.
The `Izeta2`/`IZ` pipeline at `t = 26` (`M = 40`, tail `1/2`, `θ ∈ Th26`) returns an interval
with lower end `≥ 1/2`. Kernel-checked (`decide +kernel`). -/
theorem chk26 :
    (match Izeta2 80 28 60 40 60 8 5 8 26 40 (1 / 2) with
      | some (zr, zi) =>
          match IZ 60 8 5 Th26 zr zi with
          | some i => decide (1 / 2 ≤ i.ilo)
          | none => false
      | none => false) = true := by
  decide +kernel

/-- **Hardy's `Z(26) ≥ 1/2`**, from `chk26`. -/
theorem Zfun_26_ge_half : 1 / 2 ≤ Zfun 26 := by
  have hc := chk26
  split at hc
  · rename_i zr zi hz
    have hzeta := Izeta2_sound_zetaCont 80 28 60 40 60 8 5 8 26 40 (1 / 2) zr zi (1 / 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hz
    split at hc
    · rename_i i hi
      have hlo : ((1 / 2 : ℚ) : ℝ) ≤ (i.ilo : ℝ) := by
        simp only [decide_eq_true_eq] at hc; exact_mod_cast hc
      have h26 : ((26 : ℚ) : ℝ) = 26 := by norm_num
      rw [h26] at hzeta
      have hTh : Icontains Th26 (theta 26) := by
        obtain ⟨T1, T2⟩ := ThetaEnclose.theta_26_bounds
        simp only [Icontains, Th26]; push_cast; exact ⟨T1, T2⟩
      have hZ := IZ_sound_zetaCont 60 8 5 Th26 zr zi i 26 (by norm_num) hTh hzeta.1 hzeta.2 hi
      push_cast at hlo
      linarith [hZ.1]
    · cases hc
  · cases hc

/-- ORACLE: spectral-theory/ThirdZeroCheap.v : xir_26_neg_cheap. **`Ξ(26) < 0`**. -/
theorem xir_26_neg_cheap : xir 26 < 0 :=
  (xir_neg_iff_Z_pos 26).2 (by linarith [Zfun_26_ge_half])

/-- `0 < Z(26)` by the cheap route (cf. `XirSignZ.Zfun_26_pos`). -/
theorem Zfun_26_pos_cheap : 0 < Zfun 26 := by linarith [Zfun_26_ge_half]

/-- **`‖ζ(½ + 26i)‖ ≥ 1/2`** (`ζ = TDLean.Zeta.zetaCont`). -/
theorem half_le_norm_zeta_26 :
    1 / 2 ≤ ‖TDLean.Zeta.zetaCont (1 / 2 + ((26 : ℝ) : ℂ) * I)‖ := by
  rw [← XirSignZ.abs_Zfun]
  exact Zfun_26_ge_half.trans (le_abs_self _)

/-- `ζ(½ + 26i) ≠ 0`. -/
theorem zeta_26_ne_zero : TDLean.Zeta.zetaCont (1 / 2 + ((26 : ℝ) : ℂ) * I) ≠ 0 := by
  intro h
  have := half_le_norm_zeta_26
  rw [h, norm_zero] at this
  norm_num at this

end TDLean.Spectral.ThirdZeroCheap
