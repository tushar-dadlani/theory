/-
  TDLean.Spectral.ThetaEnclose

  ORACLE: spectral-theory/ThetaEnclose.v

  WHAT THE ROCQ FILE PROVES. A certified rational interval for the Riemann–Siegel angle
  `theta t = −(t/2) log π − Pang (¼ + it/2)` (`GammaArg.theta`), where
  `Pang z = arctan (Im z/Re z) + γ Im z + Σ_{k≥1} [arctan (Im z/(k + Re z)) − Im z/k]`
  (`GammaDir.Pang`, the continuous angle of `1/Γ`):
  * `IlnPI_sound`, `Igamma_sound`: rational intervals for `log π` (`LnConstants.lnPI_bounds`)
    and `γ` (`GammaConst.gamma_bounds`);
  * `wang_zt`: the `k`-th series term at `z = ¼ + it/2` is `arctan (2t/(4k+1)) − t/(2k)`;
  * `IwangQ_sound`, `IwangsumQ_sound`: interval enclosures of each term (`IntervalAtan.Iatan`)
    and of the partial sum, rounded outward after every step (`IntervalArithFun.Iround`);
  * `Itail_sound`: the truncation error after `n ≥ 1` terms is at most
    `t/(8n) + t³/(16n²)` (`GammaDir.Wangl_tail2`);
  * `IWangl_sound`, `IPang_sound`, `Itheta_sound`: the interval `Itheta pr M Ma tq n` contains
    `theta tq` for every rational `tq > 0`, every precision and truncation, every `n ≥ 1`;
  * `chk_theta26` (a finite computation) and `theta_26_bounds`:
    `5.048 ≤ theta 26 ≤ 5.084`.
  All 18 results and the 13 definitions are ported with their names.

  THE COMPUTATION IS KERNEL-CHECKED. `chk_theta26` evaluates `Itheta 40 4 4 26 500` (500
  arctan enclosures, 40-bit outward rounding after each accumulation) exactly over `ℚ` by
  `decide +kernel` (no `native_decide`, no `ofReduceBool`); `Itheta_sound` transfers it to
  `Real.arctan`, `Real.log`, `Real.pi` and the Euler–Mascheroni constant.

  MATHLIB IDENTIFICATIONS. `Icontains i x ↔ x ∈ Set.Icc` (`IntervalArith`), so
  `Itheta_sound_mem` is set membership; `theta_26_angle`: there is `x ∈ [5.048, 5.084]` with
  `x ≡ −13 log π + arg Γ(¼ + 13i) (mod 2π)` (mathlib's `Complex.Gamma`, `Complex.arg`,
  through `GammaArg.theta_eq_arg_Gamma`).

  FINDINGS. All true as stated; none vacuous. The hypothesis `0 < t` of `wang_zt` is not used
  (the identity is algebraic in `t`). `theta` is the continuous branch built from the
  arctan series (not merely `θ mod 2π`); the value `θ(26) ≈ 5.07` agrees with the
  Riemann–Siegel asymptotic `t/2 log(t/2π) − t/2 − π/8 + 1/(48t)`. Nothing about zeros of ζ.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GammaArg
import TDLean.Spectral.GammaDir
import TDLean.Spectral.IntervalAtan
import TDLean.Spectral.IntervalArithFun
import TDLean.Spectral.LnConstants
import TDLean.Spectral.GammaConst

namespace TDLean.Spectral.ThetaEnclose

open Finset
open TDLean.Spectral.IntervalArith
open TDLean.Spectral.IntervalArithFun (Iround Iround_sound)
open TDLean.Spectral.IntervalAtan (Iatan Iatan_sound qinj Q2R_qinj)
open TDLean.Spectral.GammaDir (wang wangsum Wangl Pang Wangl_tail2)
open TDLean.Spectral.GammaArg (theta)
open TDLean.Spectral.EulerMascheroni (gamma)

/-! ## The two constants as intervals -/

/-- ORACLE (definition): spectral-theory/ThetaEnclose.v : IlnPI. -/
def IlnPI : Itv := ⟨1144668 / 1000000, 1144737 / 1000000⟩

/-- ORACLE: spectral-theory/ThetaEnclose.v : IlnPI_sound. `IlnPI` contains `log π`. -/
theorem IlnPI_sound : Icontains IlnPI (Real.log Real.pi) := by
  obtain ⟨h1, h2⟩ := LnConstants.lnPI_bounds
  simp only [Icontains, IlnPI]
  push_cast
  exact ⟨h1, h2⟩

/-- ORACLE (definition): spectral-theory/ThetaEnclose.v : Igamma. -/
def Igamma : Itv := ⟨5765495 / 10000000, 5774830 / 10000000⟩

/-- ORACLE: spectral-theory/ThetaEnclose.v : Igamma_sound. `Igamma` contains `γ`. -/
theorem Igamma_sound : Icontains Igamma gamma := by
  obtain ⟨h1, h2⟩ := GammaConst.gamma_bounds
  simp only [Icontains, Igamma]
  push_cast
  exact ⟨h1, h2⟩

/-! ## Small numeric bridges -/

/-- ORACLE: spectral-theory/ThetaEnclose.v : Q2R_four. -/
theorem Q2R_four : (((4 : ℚ)) : ℝ) = 4 := by norm_num

/-- ORACLE: spectral-theory/ThetaEnclose.v : Q2R_eight. -/
theorem Q2R_eight : (((8 : ℚ)) : ℝ) = 8 := by norm_num

/-- ORACLE: spectral-theory/ThetaEnclose.v : Q2R_sixteen. -/
theorem Q2R_sixteen : (((16 : ℚ)) : ℝ) = 16 := by norm_num

/-! ## The `k`-th term -/

/-- ORACLE (definition): spectral-theory/ThetaEnclose.v : kq. `m + 1` as a rational. -/
def kq (m : ℕ) : ℚ := qinj (m + 1)

/-- ORACLE: spectral-theory/ThetaEnclose.v : Q2R_kq. -/
theorem Q2R_kq (m : ℕ) : ((kq m : ℚ) : ℝ) = ((m + 1 : ℕ) : ℝ) := Q2R_qinj _

/-- ORACLE: spectral-theory/ThetaEnclose.v : kq_pos. -/
theorem kq_pos (m : ℕ) : 0 < ((kq m : ℚ) : ℝ) := by rw [Q2R_kq]; positivity

/-- ORACLE (definition): spectral-theory/ThetaEnclose.v : wargQ. `2t/(4k+1)`, `k = m + 1`. -/
def wargQ (tq : ℚ) (m : ℕ) : ℚ := 2 * tq / (4 * kq m + 1)

/-- ORACLE (definition): spectral-theory/ThetaEnclose.v : wsubQ. `t/(2k)`, `k = m + 1`. -/
def wsubQ (tq : ℚ) (m : ℕ) : ℚ := tq / (2 * kq m)

/-- ORACLE: spectral-theory/ThetaEnclose.v : Q2R_wargQ. -/
theorem Q2R_wargQ (tq : ℚ) (m : ℕ) :
    ((wargQ tq m : ℚ) : ℝ) = 2 * (tq : ℝ) / (4 * ((m + 1 : ℕ) : ℝ) + 1) := by
  simp only [wargQ, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat,
    Q2R_kq]

/-- ORACLE: spectral-theory/ThetaEnclose.v : Q2R_wsubQ. -/
theorem Q2R_wsubQ (tq : ℚ) (m : ℕ) :
    ((wsubQ tq m : ℚ) : ℝ) = (tq : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) := by
  simp only [wsubQ, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Q2R_kq]

/-- ORACLE (definition): spectral-theory/ThetaEnclose.v : zt. The point `¼ + it/2`. -/
noncomputable def zt (t : ℝ) : ℂ := ⟨4⁻¹, t / 2⟩

/-- ORACLE: spectral-theory/ThetaEnclose.v : wang_zt.
`wang (¼ + it/2) k = arctan (2t/(4k+1)) − t/(2k)` (`k = m + 1`; `0 < t` is not needed). -/
theorem wang_zt (t : ℝ) (m : ℕ) (_Ht : 0 < t) :
    wang (zt t) (m + 1) = Real.arctan (2 * t / (4 * ((m + 1 : ℕ) : ℝ) + 1))
      - t / (2 * ((m + 1 : ℕ) : ℝ)) := by
  have hk : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  simp only [wang, zt]
  have e : t / 2 / ((m + 1 : ℕ) : ℝ) / (1 + 4⁻¹ / ((m + 1 : ℕ) : ℝ))
      = 2 * t / (4 * ((m + 1 : ℕ) : ℝ) + 1) := by
    field_simp; ring
  have e2 : t / 2 / ((m + 1 : ℕ) : ℝ) = t / (2 * ((m + 1 : ℕ) : ℝ)) := by
    field_simp
  rw [e, e2]

/-- ORACLE (definition): spectral-theory/ThetaEnclose.v : IwangQ. The `(m+1)`-th term. -/
def IwangQ (pr M : ℕ) (tq : ℚ) (m : ℕ) : Itv :=
  Iround pr (Isub (Iatan M (wargQ tq m)) (Iconst (wsubQ tq m)))

/-- ORACLE: spectral-theory/ThetaEnclose.v : IwangQ_sound. -/
theorem IwangQ_sound (pr M : ℕ) (tq : ℚ) (m : ℕ) (Ht : 0 < (tq : ℝ)) :
    Icontains (IwangQ pr M tq m) (wang (zt tq) (m + 1)) := by
  rw [wang_zt _ m Ht, ← Q2R_wargQ, ← Q2R_wsubQ]
  refine Iround_sound _ _ _ (Isub_sound _ _ _ _ (Iatan_sound _ _ ?_) (Iconst_sound _))
  rw [Q2R_wargQ]; positivity

/-! ## The truncated sum -/

/-- ORACLE (definition): spectral-theory/ThetaEnclose.v : IwangsumQ. -/
def IwangsumQ (pr M : ℕ) (tq : ℚ) : ℕ → Itv
  | 0 => Iconst 0
  | k + 1 => Iround pr (Iadd (IwangsumQ pr M tq k) (IwangQ pr M tq k))

/-- ORACLE: spectral-theory/ThetaEnclose.v : IwangsumQ_sound. -/
theorem IwangsumQ_sound (pr M : ℕ) (tq : ℚ) (n : ℕ) (Ht : 0 < (tq : ℝ)) :
    Icontains (IwangsumQ pr M tq n) (wangsum (zt tq) n) := by
  induction n with
  | zero =>
    have h := Iconst_sound 0
    simpa [IwangsumQ, wangsum, wang] using h
  | succ n ih =>
    simp only [IwangsumQ, wangsum, sum_range_succ _ (n + 1)]
    exact Iround_sound _ _ _ (Iadd_sound _ _ _ _ ih (IwangQ_sound pr M tq n Ht))

/-! ## The truncation error -/

/-- ORACLE (definition): spectral-theory/ThetaEnclose.v : BtailQ. `t/(8n) + t³/(16n²)`. -/
def BtailQ (tq : ℚ) (n : ℕ) : ℚ :=
  tq / (8 * qinj n) + tq * (tq * tq) / (16 * (qinj n * qinj n))

/-- ORACLE (definition): spectral-theory/ThetaEnclose.v : Itail. -/
def Itail (tq : ℚ) (n : ℕ) : Itv := ⟨-BtailQ tq n, BtailQ tq n⟩

/-- ORACLE: spectral-theory/ThetaEnclose.v : Itail_sound. -/
theorem Itail_sound (tq : ℚ) (n : ℕ) (Ht : 0 < (tq : ℝ)) (Hn : 1 ≤ n) :
    Icontains (Itail tq n) (Wangl (zt tq) - wangsum (zt tq) n) := by
  have hb := Wangl_tail2 (zt tq) n (by simp [zt]) (div_nonneg Ht.le zero_le_two) Hn
  have hn : (0 : ℝ) < n := by exact_mod_cast Hn
  have hB : ((BtailQ tq n : ℚ) : ℝ) = (zt tq).re * (zt tq).im / n
      + (zt tq).im ^ 3 / 2 / (n : ℝ) ^ 2 := by
    simp only [BtailQ, zt, Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Q2R_qinj]
    field_simp
    ring
  simp only [Icontains, Itail, Rat.cast_neg, hB]
  exact abs_le.1 hb

/-! ## The whole angle -/

/-- ORACLE (definition): spectral-theory/ThetaEnclose.v : IWangl. -/
def IWangl (pr M : ℕ) (tq : ℚ) (n : ℕ) : Itv := Iadd (IwangsumQ pr M tq n) (Itail tq n)

/-- ORACLE: spectral-theory/ThetaEnclose.v : IWangl_sound. -/
theorem IWangl_sound (pr M : ℕ) (tq : ℚ) (n : ℕ) (Ht : 0 < (tq : ℝ)) (Hn : 1 ≤ n) :
    Icontains (IWangl pr M tq n) (Wangl (zt tq)) := by
  have h := Iadd_sound _ _ _ _ (IwangsumQ_sound pr M tq n Ht) (Itail_sound tq n Ht Hn)
  rwa [add_sub_cancel] at h

/-- ORACLE (definition): spectral-theory/ThetaEnclose.v : IPang. -/
def IPang (pr M Ma : ℕ) (tq : ℚ) (n : ℕ) : Itv :=
  Iround pr (Iadd (Iadd (Iatan Ma (2 * tq)) (Imul Igamma (Iconst (tq / 2))))
    (IWangl pr M tq n))

/-- ORACLE: spectral-theory/ThetaEnclose.v : IPang_sound. -/
theorem IPang_sound (pr M Ma : ℕ) (tq : ℚ) (n : ℕ) (Ht : 0 < (tq : ℝ)) (Hn : 1 ≤ n) :
    Icontains (IPang pr M Ma tq n) (Pang (zt tq)) := by
  have ha : (zt tq).im / (zt tq).re = ((2 * tq : ℚ) : ℝ) := by
    simp only [zt]; push_cast; ring
  have hg : gamma * (zt tq).im = gamma * ((tq / 2 : ℚ) : ℝ) := by
    simp only [zt]; push_cast; ring
  unfold IPang Pang
  rw [ha, hg]
  refine Iround_sound _ _ _ (Iadd_sound _ _ _ _ (Iadd_sound _ _ _ _ ?_ ?_)
    (IWangl_sound pr M tq n Ht Hn))
  · exact Iatan_sound _ _ (by push_cast; positivity)
  · exact Imul_sound _ _ _ _ Igamma_sound (Iconst_sound _)

/-! ## `theta` itself -/

/-- ORACLE (definition): spectral-theory/ThetaEnclose.v : Itheta. -/
def Itheta (pr M Ma : ℕ) (tq : ℚ) (n : ℕ) : Itv :=
  Iround pr (Iadd (Imul (Iconst (-(tq / 2))) IlnPI) (Ineg (IPang pr M Ma tq n)))

/-- ORACLE: spectral-theory/ThetaEnclose.v : Itheta_sound.
For rational `tq > 0` and `n ≥ 1`, `Itheta pr M Ma tq n` contains `theta tq`. -/
theorem Itheta_sound (pr M Ma : ℕ) (tq : ℚ) (n : ℕ) (Ht : 0 < (tq : ℝ)) (Hn : 1 ≤ n) :
    Icontains (Itheta pr M Ma tq n) (theta tq) := by
  have e : theta tq = ((-(tq / 2) : ℚ) : ℝ) * Real.log Real.pi + -Pang (zt tq) := by
    simp only [theta, zt]; push_cast; ring
  rw [e]
  exact Iround_sound _ _ _ (Iadd_sound _ _ _ _ (Imul_sound _ _ _ _ (Iconst_sound _) IlnPI_sound)
    (Ineg_sound _ _ (IPang_sound pr M Ma tq n Ht Hn)))

/-- `Itheta_sound` as membership in mathlib's `Set.Icc`. -/
theorem Itheta_sound_mem (pr M Ma : ℕ) (tq : ℚ) (n : ℕ) (Ht : 0 < (tq : ℝ)) (Hn : 1 ≤ n) :
    theta tq ∈ Set.Icc ((Itheta pr M Ma tq n).ilo : ℝ) ((Itheta pr M Ma tq n).ihi : ℝ) :=
  Itheta_sound pr M Ma tq n Ht Hn

/-! ## A certified value at `t = 26` -/

/-- ORACLE: spectral-theory/ThetaEnclose.v : chk_theta26.
The finite check, evaluated exactly over `ℚ` in the kernel (`decide +kernel`). -/
theorem chk_theta26 :
    (decide ((5048 / 1000 : ℚ) ≤ (Itheta 40 4 4 26 500).ilo) &&
      decide ((Itheta 40 4 4 26 500).ihi ≤ 5084 / 1000)) = true := by
  decide +kernel

/-- ORACLE: spectral-theory/ThetaEnclose.v : theta_26_bounds. `5.048 ≤ θ(26) ≤ 5.084`. -/
theorem theta_26_bounds : 5048 / 1000 ≤ theta 26 ∧ theta 26 ≤ 5084 / 1000 := by
  have h := Itheta_sound 40 4 4 26 500 (by norm_num) (by norm_num)
  have hc := chk_theta26
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have lo : ((5048 / 1000 : ℚ) : ℝ) ≤ ((Itheta 40 4 4 26 500).ilo : ℝ) := by exact_mod_cast hc.1
  have hi : ((Itheta 40 4 4 26 500).ihi : ℝ) ≤ ((5084 / 1000 : ℚ) : ℝ) := by exact_mod_cast hc.2
  have h26 : ((26 : ℚ) : ℝ) = 26 := by norm_num
  rw [h26] at h
  push_cast at lo hi
  exact ⟨lo.trans h.1, h.2.trans hi⟩

/-- **The Riemann–Siegel angle at `t = 26`, in mathlib's terms**: some `x ∈ [5.048, 5.084]`
satisfies `x ≡ −13 log π + arg Γ(¼ + 13i) (mod 2π)`. -/
theorem theta_26_angle : ∃ x ∈ Set.Icc (5048 / 1000 : ℝ) (5084 / 1000),
    (x : Real.Angle) = ((-(26 / 2) * Real.log Real.pi : ℝ) : Real.Angle) +
      (Complex.arg (Complex.Gamma (1 / 4 + ((26 / 2 : ℝ) : ℂ) * Complex.I)) : Real.Angle) :=
  ⟨theta 26, theta_26_bounds, GammaArg.theta_eq_arg_Gamma 26 (by norm_num)⟩

end TDLean.Spectral.ThetaEnclose
