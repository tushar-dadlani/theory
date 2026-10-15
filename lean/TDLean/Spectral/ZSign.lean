/-
  TDLean.Spectral.ZSign

  ORACLE: spectral-theory/ZSign.v

  WHAT THE ROCQ FILE PROVES. With `IZ pc mc nc Th Zr Zi`, the interval
  `cos(Th)·Zr − sin(Th)·Zi` (guarded interval `cos`/`sin`, `ZetaEnclose.Icos_itvc`/`Isin_itvc`;
  `none` if a guard fails):
  * `IZ_sound`: for `t ≥ 0`, if `θ(t) ∈ Th`, `Re ζ(½ + it) ∈ Zr`, `Im ζ(½ + it) ∈ Zi` and
    `IZ … = some i`, then Hardy's `Z(t) ∈ i` (via `GammaArg.Zfun_polar`);
  * `xir_neg_of_IZ` (`0 < lo i → Ξ(t) < 0`) and `xir_pos_of_IZ` (`hi i < 0 → 0 < Ξ(t)`), via
    `XirSignZ.xir_neg_iff_Z_pos`/`xir_pos_iff_Z_neg`.
  All 3 results and the definition `IZ` are ported with their names; `ζ` is `ZetaFn.zF`,
  `θ` is `GammaArg.theta`, `Ξ` is `CoherenceSingularity.xir`, `Z` is `XirSignZ.Zfun`.

  BEYOND ROCQ. The Z-level forms `Zfun_pos_of_IZ`, `Zfun_neg_of_IZ`; `IZ_sound_zetaCont` with
  the repository's `ζ = TDLean.Zeta.zetaCont`; `theta_zero : θ(0) = 0`. Non-vacuity,
  kernel-checked (`decide +kernel`, no `native_decide`): at `t = 0`, with `Th = [0, 0]` and the
  `ζ(½)` enclosure of `ZetaEnclose.Izeta2`, `IZ` returns an interval with negative upper end
  (`IZ_zero_check`), so the Rocq pipeline itself certifies `Z(0) < 0` (`Zfun_zero_neg_IZ`)
  and `0 < Ξ(0)` (`xir_zero_pos_IZ`). These agree with `XirSignZ.Zfun_zero_neg`.

  FINDINGS. All true as stated, none vacuous. The Rocq file evaluates nothing: no sign of `Ξ`
  or `Z` at any `t` is computed there (the header's "both factors are now certified" needs a
  `θ` enclosure from `ThetaEnclose.v`, which this file does not import). The only sign proved
  in this module is at `t = 0`. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XirSignZ
import TDLean.Spectral.GammaArg
import TDLean.Spectral.ZetaEnclose

namespace TDLean.Spectral.ZSign

open Complex
open TDLean.Spectral.IntervalArith
open TDLean.Spectral.ZetaEnclose (Icos_itvc Isin_itvc Icos_itvc_sound Isin_itvc_sound Izeta2)
open TDLean.Spectral.GammaArg (theta Zfun_polar)
open TDLean.Spectral.XirSignZ (Zfun xir_neg_iff_Z_pos xir_pos_iff_Z_neg)
open TDLean.Spectral.CoherenceSingularity (crit crit_eq xir)
open TDLean.Spectral.ZetaFn (zF)

/-- ORACLE (definition): spectral-theory/ZSign.v : IZ.
The interval `cos(Th)·Zr − sin(Th)·Zi`, or `none` if a trigonometric guard fails. -/
def IZ (pc mc nc : ℕ) (Th Zr Zi : Itv) : Option Itv :=
  match Icos_itvc pc mc nc Th, Isin_itvc pc mc nc Th with
  | some Cv, some Sv => some (Isub (Imul Cv Zr) (Imul Sv Zi))
  | _, _ => none

/-- ORACLE: spectral-theory/ZSign.v : IZ_sound.
If `θ(t) ∈ Th`, `Re ζ(½+it) ∈ Zr`, `Im ζ(½+it) ∈ Zi` and `IZ` returns `i`, then `Z(t) ∈ i`. -/
theorem IZ_sound (pc mc nc : ℕ) (Th Zr Zi i : Itv) (t : ℝ) (Ht : 0 ≤ t)
    (HTh : Icontains Th (theta t)) (HZr : Icontains Zr (zF (crit t)).re)
    (HZi : Icontains Zi (zF (crit t)).im) (H : IZ pc mc nc Th Zr Zi = some i) :
    Icontains i (Zfun t) := by
  unfold IZ at H
  rcases hC : Icos_itvc pc mc nc Th with _ | Cv <;> rw [hC] at H
  · cases H
  rcases hS : Isin_itvc pc mc nc Th with _ | Sv <;> rw [hS] at H
  · cases H
  cases H
  rw [Zfun_polar t Ht]
  exact Isub_sound _ _ _ _ (Imul_sound _ _ _ _ (Icos_itvc_sound _ _ _ _ _ _ HTh hC) HZr)
    (Imul_sound _ _ _ _ (Isin_itvc_sound _ _ _ _ _ _ HTh hS) HZi)

/-- `Z(t) > 0` when the `IZ` enclosure lies in `(0, ∞)`. -/
theorem Zfun_pos_of_IZ (pc mc nc : ℕ) (Th Zr Zi i : Itv) (t : ℝ) (Ht : 0 ≤ t)
    (HTh : Icontains Th (theta t)) (HZr : Icontains Zr (zF (crit t)).re)
    (HZi : Icontains Zi (zF (crit t)).im) (H : IZ pc mc nc Th Zr Zi = some i)
    (Hpos : 0 < (i.ilo : ℝ)) : 0 < Zfun t :=
  Hpos.trans_le (IZ_sound pc mc nc Th Zr Zi i t Ht HTh HZr HZi H).1

/-- `Z(t) < 0` when the `IZ` enclosure lies in `(−∞, 0)`. -/
theorem Zfun_neg_of_IZ (pc mc nc : ℕ) (Th Zr Zi i : Itv) (t : ℝ) (Ht : 0 ≤ t)
    (HTh : Icontains Th (theta t)) (HZr : Icontains Zr (zF (crit t)).re)
    (HZi : Icontains Zi (zF (crit t)).im) (H : IZ pc mc nc Th Zr Zi = some i)
    (Hneg : (i.ihi : ℝ) < 0) : Zfun t < 0 :=
  (IZ_sound pc mc nc Th Zr Zi i t Ht HTh HZr HZi H).2.trans_lt Hneg

/-! ## The sign test -/

/-- ORACLE: spectral-theory/ZSign.v : xir_neg_of_IZ. -/
theorem xir_neg_of_IZ (pc mc nc : ℕ) (Th Zr Zi i : Itv) (t : ℝ) (Ht : 0 ≤ t)
    (HTh : Icontains Th (theta t)) (HZr : Icontains Zr (zF (crit t)).re)
    (HZi : Icontains Zi (zF (crit t)).im) (H : IZ pc mc nc Th Zr Zi = some i)
    (Hpos : 0 < (i.ilo : ℝ)) : xir t < 0 :=
  (xir_neg_iff_Z_pos t).2 (Zfun_pos_of_IZ pc mc nc Th Zr Zi i t Ht HTh HZr HZi H Hpos)

/-- ORACLE: spectral-theory/ZSign.v : xir_pos_of_IZ. -/
theorem xir_pos_of_IZ (pc mc nc : ℕ) (Th Zr Zi i : Itv) (t : ℝ) (Ht : 0 ≤ t)
    (HTh : Icontains Th (theta t)) (HZr : Icontains Zr (zF (crit t)).re)
    (HZi : Icontains Zi (zF (crit t)).im) (H : IZ pc mc nc Th Zr Zi = some i)
    (Hneg : (i.ihi : ℝ) < 0) : 0 < xir t :=
  (xir_pos_iff_Z_neg t).2 (Zfun_neg_of_IZ pc mc nc Th Zr Zi i t Ht HTh HZr HZi H Hneg)

/-! ## Beyond Rocq: the repository's `ζ`, and a kernel-checked instance at `t = 0` -/

theorem zF_crit_eq_zetaCont (t : ℝ) : zF (crit t) = TDLean.Zeta.zetaCont (1 / 2 + t * I) := by
  rw [ZetaFn.zF_eq_zetaCont ⟨XirSignZ.crit_Re_pos t, XirSignZ.crit_ne1 t⟩, crit_eq]

/-- `IZ_sound` with `ζ = TDLean.Zeta.zetaCont`. -/
theorem IZ_sound_zetaCont (pc mc nc : ℕ) (Th Zr Zi i : Itv) (t : ℝ) (Ht : 0 ≤ t)
    (HTh : Icontains Th (theta t))
    (HZr : Icontains Zr (TDLean.Zeta.zetaCont (1 / 2 + t * I)).re)
    (HZi : Icontains Zi (TDLean.Zeta.zetaCont (1 / 2 + t * I)).im)
    (H : IZ pc mc nc Th Zr Zi = some i) : Icontains i (Zfun t) :=
  IZ_sound pc mc nc Th Zr Zi i t Ht HTh (by rwa [zF_crit_eq_zetaCont])
    (by rwa [zF_crit_eq_zetaCont]) H

/-- `θ(0) = 0`. -/
theorem theta_zero : theta 0 = 0 := by
  have hW : GammaDir.Wangl ⟨4⁻¹, 0⟩ = 0 := by
    have h := GammaDir.Wangl_tail2 ⟨4⁻¹, 0⟩ 1 (by norm_num) le_rfl le_rfl
    have hs : GammaDir.wangsum ⟨4⁻¹, 0⟩ 1 = 0 := by
      simp [GammaDir.wangsum, GammaDir.wang, Finset.sum_range_succ]
    rw [hs] at h
    simpa using h
  simp [theta, GammaDir.Pang, hW]

/-- The `IZ` verdict at `t = 0` (`Th = [0, 0]`, `ζ(½)` from `Izeta2`), run in the kernel. -/
def IZ_zero_check : Bool :=
  match Izeta2 80 28 60 40 60 8 5 8 0 8 (1 / 200) with
  | some (zr, zi) =>
      match IZ 60 8 5 ⟨0, 0⟩ zr zi with
      | some i => decide (i.ihi < 0)
      | none => false
  | none => false

theorem IZ_zero_check_eq : IZ_zero_check = true := by decide +kernel

/-- **`Z(0) < 0` certified by the Rocq pipeline** (`decide +kernel` on `IZ_zero_check`). -/
theorem Zfun_zero_neg_IZ : Zfun 0 < 0 := by
  have hc := IZ_zero_check_eq
  unfold IZ_zero_check at hc
  split at hc
  · rename_i zr zi hz
    have hzeta := ZetaEnclose.Izeta2_sound_zetaCont 80 28 60 40 60 8 5 8 0 8 (1 / 200) zr zi
      (1 / 3) (by simp) (by norm_num) (by norm_num) (by norm_num) hz
    simp only [Rat.cast_zero] at hzeta
    split at hc
    · rename_i i hi
      have hneg : (i.ihi : ℝ) < 0 := by
        simp only [decide_eq_true_eq] at hc; exact_mod_cast hc
      have hTh : Icontains ⟨0, 0⟩ (theta 0) := by
        rw [theta_zero]; simp [Icontains]
      exact (IZ_sound_zetaCont 60 8 5 ⟨0, 0⟩ zr zi i 0 le_rfl hTh hzeta.1 hzeta.2 hi).2.trans_lt
        hneg
    · cases hc
  · cases hc

/-- **`0 < Ξ(0)`**, from `Zfun_zero_neg_IZ` and `xir_pos_iff_Z_neg`. -/
theorem xir_zero_pos_IZ : 0 < xir 0 := (xir_pos_iff_Z_neg 0).2 Zfun_zero_neg_IZ

end TDLean.Spectral.ZSign
