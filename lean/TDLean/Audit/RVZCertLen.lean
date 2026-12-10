/-
  TDLean.Audit.RVZCertLen -- **an a-priori head length for `Λ_p(1)`, every prime `p ≡ 1 (mod 9)`**
  (Classical, Audit only).

  For any scale `sc`, coefficients `c` with `|c(n)| ≤ B n` and `Λ = LamPE sc 1 c hc` (root number `+1`):
  `Re Λ(1) = 2 Σ_{m ≥ 0} X · c(m+1)/(m+1) · e^{−(m+1)/X}` with `X = e^ℓ e^{−lB}` (`= √N/2π`)
  (`BSDRVZU1.lamU_re`, `f_reK2`, `BridgeCxGamma.tendsto_dLim`). So, with `headR N = 2 Σ_{m<N} …` (the first
  `N` coefficients `a₁ … a_N`):

  * **`lam_tail`**: `|Re Λ(1) − headR N| ≤ 2 B X r^{N+1}/(1 − r)`, `r = e^{−1/X}` (the generic tail bound,
    the real form of `BSDRVZU1.tailU`);
  * `inv_one_sub_le`: `1/(1 − e^{−1/X}) ≤ X + 1`, so the tail is `≤ 2B X (X+1) e^{−(N+1)/X}`;
  * **`Xs_scC`**: at `scC p`, `X = √27 · p / (2π)` (`N = 27p²`);
  * **`cube_head_close`**: for `N ≥ N0 p = ⌈X log(256 X (X+1))⌉`, `|Re Λ_p(1) − headR N| ≤ 3/32`
    (`B = 12`, `a_kX_bd`); and `N0_le`: `N0 p ≤ p (2 log p + 5) + 1`;
  * **`LZero_iff_head`**: with `RVZGap.lam_cube_gap` (`Λ_p(1) = 0` or `|Λ_p(1)| ≥ 3/8`): for every prime
    `p ≡ 1 (mod 9)` and every `N ≥ N0 p`, `L(E_p, 1) = 0 ⟺ |headR N| < 3/16`.

  Numerically `N0 p ≈ X ln(256 X²)`, about `X ln(800/256) ≈ 1.14 X` below the route-T generator's
  `M ≈ X ln(800 X²)` (`docs/bsd_cube_frontier_model.md` §2.2, target `0.03` there against `3/32` here):
  `p = 523`: `N0 = 7650` (committed `M = 8150`); `p = 4951`: `N0 = 90816` (model `95480`).
-/
import TDLean.Audit.RVZGap
import TDLean.Millennium.BSDRVZU1
import TDLean.Audit.BridgeCxGamma
import TDLean.Audit.BridgeBSDCx
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset Filter Topology

noncomputable section

namespace RVZCertLen

open TDLean.Audit TDLean.Constructive TDLean.Audit.BridgeCx
open TDLean.Millennium.BSD TDLean.Millennium.BSD.SX.CS TDLean.Millennium.BSD.SX.CS.AD
open TDLean.Audit.BridgeBSDCubeR2An
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false

/-! ## 1. `Re Λ(1)` as a real series -/

/-- `X = e^ℓ e^{−lB}` (`= √N / 2π`). -/
def Xs (sc : MCx.ScaleE) : ℝ := toReal (X0K2 sc)

theorem Xs_eq (sc : MCx.ScaleE) : Xs sc = Real.exp (toReal sc.ℓ) * Real.exp (-toReal MCx.lB) := by
  unfold Xs X0K2; rw [toReal_mul, toReal_exp, toReal_exp, toReal_neg]

theorem Xs_pos (sc : MCx.ScaleE) : 0 < Xs sc := by rw [Xs_eq]; positivity

/-- The `m`-th term `X · c(m+1)/(m+1) · e^{−(m+1)/X}` of `I(1)`. -/
def termR (sc : MCx.ScaleE) (c : ℕ → ℤ) (m : ℕ) : ℝ :=
  Xs sc * ((c (m + 1) : ℝ) / ((m : ℝ) + 1)) * Real.exp (-((m : ℝ) + 1) / Xs sc)

/-- **The head**: `2 Σ_{m<N} X · c(m+1)/(m+1) · e^{−(m+1)/X}` (uses `c(1), …, c(N)`). -/
def headR (sc : MCx.ScaleE) (c : ℕ → ℤ) (N : ℕ) : ℝ := 2 * ∑ m ∈ range N, termR sc c m

theorem toReal_fK2 (sc : MCx.ScaleE) (c : ℕ → ℤ) (m : ℕ) : toReal (fK2 sc c m).re = termR sc c m := by
  have hZ : toReal (ZK2 sc m) = Real.exp (toReal MCx.lB) * ((m : ℝ) + 1) * Real.exp (-toReal sc.ℓ) := by
    rw [eqv_iff.1 (Z_eqK2 sc m), toReal_mul, toReal_mul, toReal_exp, toReal_exp, toReal_neg, toReal_ofQ, qR_mq']
    push_cast; ring
  rw [eqv_iff.1 (f_reK2 sc c m), toReal_mul (X0K2 sc), toReal_mul (R.ofQ _), toReal_exp (-ZK2 sc m), toReal_neg,
    hZ, toReal_ofQ, qR_mul, qR_ofInt, qR_invSucc]
  change Xs sc * _ = _
  unfold termR
  rw [Xs_eq]
  have ha := Real.exp_pos (toReal sc.ℓ)
  have hb := Real.exp_pos (toReal MCx.lB)
  rw [Real.exp_neg (toReal sc.ℓ), Real.exp_neg (toReal MCx.lB)]
  have he : -(Real.exp (toReal MCx.lB) * ((m : ℝ) + 1) * (Real.exp (toReal sc.ℓ))⁻¹) =
      -((m : ℝ) + 1) / (Real.exp (toReal sc.ℓ) * (Real.exp (toReal MCx.lB))⁻¹) := by
    field_simp
  rw [he]
  ring

theorem exists_Ki (sc : MCx.ScaleE) : ∃ Ki : ℕ, R.Le (R.ofQ (Q.invSucc Ki)) (R.exp (-sc.ℓ)) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (Real.exp_pos (-toReal sc.ℓ))
  refine ⟨n, le_iff.2 ?_⟩
  rw [toReal_ofQ, qR_invSucc, toReal_exp, toReal_neg]
  exact hn.le

theorem reLam_eq (sc : MCx.ScaleE) {c : ℕ → ℤ} {B : ℕ} (hc : MCx.CBd c B) :
    toReal (MCx.LamPE sc 1 c hc MCx.oneB).re = 2 * toReal (MCx.PZ41 c hc sc.ℓ (R.ofQ 0)).re := by
  obtain ⟨Ki, hK⟩ := exists_Ki sc
  rw [eqv_iff.1 (lamU_re sc hK c hc), toReal_add]; ring

theorem tendsto_termR (sc : MCx.ScaleE) {c : ℕ → ℤ} {B : ℕ} (hc : MCx.CBd c B) :
    Tendsto (fun N => ∑ n ∈ range (N + 1), termR sc c n) atTop
      (𝓝 (toReal (MCx.PZ41 c hc sc.ℓ (R.ofQ 0)).re)) := by
  have t := tendsto_dLim (MCx.PZ41_dbound hc sc.ℓ (R.ofQ 0))
  have t2 := (Complex.continuous_re.tendsto _).comp t
  have e : (fun N => ∑ n ∈ range (N + 1), termR sc c n) =
      Complex.re ∘ (fun N => ∑ n ∈ range (N + 1), toC (MCx.wPZ41 sc.ℓ n * MCx.qB c (R.ofQ 0 + -sc.ℓ) n)) := by
    funext N
    simp only [Function.comp, Complex.re_sum]
    exact Finset.sum_congr rfl fun n _ => (toReal_fK2 sc c n).symm
  rw [e]
  exact t2

/-! ## 2. The tail -/

/-- `r = e^{−1/X}`. -/
def rs (sc : MCx.ScaleE) : ℝ := Real.exp (-1 / Xs sc)

theorem rs_pos (sc : MCx.ScaleE) : 0 < rs sc := Real.exp_pos _

theorem rs_lt_one (sc : MCx.ScaleE) : rs sc < 1 := by
  unfold rs
  rw [Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by norm_num) (Xs_pos sc)

theorem exp_eq_rs_pow (sc : MCx.ScaleE) (m : ℕ) : Real.exp (-((m : ℝ) + 1) / Xs sc) = rs sc ^ (m + 1) := by
  unfold rs
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast; ring

theorem termR_abs_le (sc : MCx.ScaleE) {c : ℕ → ℤ} {B : ℕ} (hc : MCx.CBd c B) (m : ℕ) :
    |termR sc c m| ≤ B * Xs sc * rs sc ^ (m + 1) := by
  have hX := Xs_pos sc
  have hcb : |(c (m + 1) : ℝ)| ≤ (B : ℝ) * ((m : ℝ) + 1) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    have := hc m
    exact_mod_cast this
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  unfold termR
  rw [exp_eq_rs_pow, abs_mul, abs_mul, abs_div, abs_of_pos hX, abs_of_pos hm,
    abs_of_pos (pow_pos (rs_pos sc) _)]
  have hr := pow_pos (rs_pos sc) (m + 1)
  have : |(c (m + 1) : ℝ)| / ((m : ℝ) + 1) ≤ B := by
    rw [div_le_iff₀ hm]; exact hcb
  calc Xs sc * (|(c (m + 1) : ℝ)| / ((m : ℝ) + 1)) * rs sc ^ (m + 1)
      ≤ Xs sc * B * rs sc ^ (m + 1) := by gcongr
    _ = B * Xs sc * rs sc ^ (m + 1) := by ring

theorem partial_tail (sc : MCx.ScaleE) {c : ℕ → ℤ} {B : ℕ} (hc : MCx.CBd c B) {N M : ℕ} (hNM : N ≤ M) :
    |∑ m ∈ range M, termR sc c m - ∑ m ∈ range N, termR sc c m| ≤
      B * Xs sc * (rs sc ^ (N + 1) / (1 - rs sc)) := by
  rw [← Finset.sum_Ico_eq_sub _ hNM]
  have hr0 := (rs_pos sc).le
  have hr1 := rs_lt_one sc
  calc |∑ m ∈ Ico N M, termR sc c m| ≤ ∑ m ∈ Ico N M, |termR sc c m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Ico N M, B * Xs sc * rs sc ^ (m + 1) := Finset.sum_le_sum fun m _ => termR_abs_le sc hc m
    _ = B * Xs sc * rs sc * ∑ m ∈ Ico N M, rs sc ^ m := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    _ ≤ B * Xs sc * rs sc * (rs sc ^ N / (1 - rs sc)) := by
        have : (0 : ℝ) ≤ B * Xs sc * rs sc := by have := Xs_pos sc; positivity
        exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hr0 hr1) this
    _ = B * Xs sc * (rs sc ^ (N + 1) / (1 - rs sc)) := by rw [pow_succ]; ring

/-- **The generic tail bound**: `|Re Λ(1) − headR N| ≤ 2 B X r^{N+1} / (1 − r)`, `r = e^{−1/X}`. -/
theorem lam_tail (sc : MCx.ScaleE) {c : ℕ → ℤ} {B : ℕ} (hc : MCx.CBd c B) (N : ℕ) :
    |toReal (MCx.LamPE sc 1 c hc MCx.oneB).re - headR sc c N| ≤
      2 * B * Xs sc * (rs sc ^ (N + 1) / (1 - rs sc)) := by
  rw [reLam_eq, headR]
  set P := toReal (MCx.PZ41 c hc sc.ℓ (R.ofQ 0)).re
  have t := ((tendsto_termR sc hc).sub_const (∑ m ∈ range N, termR sc c m)).abs
  have hle : |P - ∑ m ∈ range N, termR sc c m| ≤ B * Xs sc * (rs sc ^ (N + 1) / (1 - rs sc)) := by
    refine le_of_tendsto t (Filter.eventually_atTop.2 ⟨N, fun M hM => ?_⟩)
    exact partial_tail sc hc (by omega)
  rw [← mul_sub, abs_mul, abs_two]
  linarith

/-- `1/(1 − e^{−1/X}) ≤ X + 1`. -/
theorem inv_one_sub_le (sc : MCx.ScaleE) : 1 / (1 - rs sc) ≤ Xs sc + 1 := by
  have hX := Xs_pos sc
  have h1 := rs_lt_one sc
  have he : 1 / Xs sc + 1 ≤ Real.exp (1 / Xs sc) := Real.add_one_le_exp _
  have hm : rs sc * Real.exp (1 / Xs sc) = 1 := by
    unfold rs; rw [← Real.exp_add]; rw [show -1 / Xs sc + 1 / Xs sc = 0 by ring, Real.exp_zero]
  -- `r (1 + 1/X) ≤ 1`, so `1 − r ≥ 1/(X + 1)`
  have hr : rs sc * (1 / Xs sc + 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left he (rs_pos sc).le).trans hm.le
  have hr' : 1 ≤ (1 - rs sc) * (Xs sc + 1) := by
    have : rs sc * (1 / Xs sc + 1) * Xs sc = rs sc * (Xs sc + 1) := by
      rw [mul_assoc, add_mul, one_div, inv_mul_cancel₀ hX.ne']; ring
    nlinarith
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- **The tail in closed form**: `|Re Λ(1) − headR N| ≤ 2 B X (X + 1) e^{−(N+1)/X}`. -/
theorem lam_tail' (sc : MCx.ScaleE) {c : ℕ → ℤ} {B : ℕ} (hc : MCx.CBd c B) (N : ℕ) :
    |toReal (MCx.LamPE sc 1 c hc MCx.oneB).re - headR sc c N| ≤
      2 * B * Xs sc * (Xs sc + 1) * Real.exp (-((N : ℝ) + 1) / Xs sc) := by
  refine (lam_tail sc hc N).trans ?_
  rw [exp_eq_rs_pow, div_eq_mul_one_div]
  have hX := Xs_pos sc
  have hp := pow_pos (rs_pos sc) (N + 1)
  have h := mul_le_mul_of_nonneg_left (inv_one_sub_le sc) hp.le
  have hB : (0 : ℝ) ≤ 2 * B * Xs sc := by positivity
  calc 2 * B * Xs sc * (rs sc ^ (N + 1) * (1 / (1 - rs sc)))
      ≤ 2 * B * Xs sc * (rs sc ^ (N + 1) * (Xs sc + 1)) := mul_le_mul_of_nonneg_left h hB
    _ = _ := by ring

/-! ## 3. The scale `scC p`: `X = √27 · p / (2π)` -/

theorem Xs_scC {p : ℕ} (h5 : 5 ≤ p) : Xs (scC p h5) = Real.sqrt 27 * p / (2 * Real.pi) := by
  rw [Xs_eq]
  have hl : toReal (scC p h5).ℓ = Real.log p - Real.log 4 + 3 / 2 * (Real.log 3 - Real.log 2) + Real.log 2 := by
    show toReal (ellC p) = _
    unfold ellC
    rw [toReal_add, toReal_add, toReal_add, toReal_neg, toReal_mul, toReal_add, toReal_neg, toReal_ofQ, qR_mul,
      qR_mq', qR_invSucc, toReal_lnat, toReal_lnat, toReal_lnat, toReal_lnat]
    have : ((p - 1 : ℕ) : ℝ) + 1 = p := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; norm_num; ring
  rw [hl, BridgeBSDCx.toReal_lB, ← Real.exp_add]
  have hp : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpos : 0 < Real.sqrt 27 * p / (2 * Real.pi) := by positivity
  rw [← Real.exp_log hpos]
  congr 1
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) Real.pi_ne_zero, Real.log_sqrt (by norm_num),
    show (27 : ℝ) = 3 ^ 3 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Real.log_pow]
  push_cast; ring

theorem Xs_scC_le {p : ℕ} (h5 : 5 ≤ p) : Xs (scC p h5) ≤ 83 / 100 * p := by
  rw [Xs_scC]
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hs : Real.sqrt 27 ≤ 52 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hpi : (314 / 100 : ℝ) < Real.pi := lt_of_le_of_lt (by norm_num) Real.pi_gt_d2
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hs hp, mul_le_mul_of_nonneg_right hpi.le hp]

theorem Xs_scC_ge {p : ℕ} (h5 : 5 ≤ p) : 1 ≤ Xs (scC p h5) := by
  rw [Xs_scC]
  have hp : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have hs : 5 ≤ Real.sqrt 27 := Real.le_sqrt_of_sq_le (by norm_num)
  have hpi : Real.pi < 315 / 100 := lt_of_lt_of_le Real.pi_lt_d2 (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-! ## 4. The head length -/

/-- **The a-priori head length** `N0 p = ⌈X log(256 X (X + 1))⌉`, `X = √27 p/(2π) = √N/(2π)`. -/
def N0 (p : ℕ) (h5 : 5 ≤ p) : ℕ :=
  ⌈Xs (scC p h5) * Real.log (256 * Xs (scC p h5) * (Xs (scC p h5) + 1))⌉₊

/-- **`|Re Λ_p(1) − headR N| ≤ 3/32` for `N ≥ N0 p`** (`x³ + y³ = p`, any `k`; `|aₙ| ≤ 12 n`). -/
theorem cube_head_close {p : ℕ} (h5 : 5 ≤ p) (k : ℤ) {N : ℕ} (hN : N0 p h5 ≤ N) :
    |toReal (RVZGap.LamC p h5 k).re - headR (scC p h5) (CF.aN (SX.WXc k)) N| ≤ 3 / 32 := by
  refine (lam_tail' (scC p h5) (a_kX_bd k) N).trans ?_
  set X := Xs (scC p h5)
  have hX := Xs_scC_ge h5
  have hA : 0 < 256 * X * (X + 1) := by positivity
  have hN' : X * Real.log (256 * X * (X + 1)) ≤ (N : ℝ) + 1 := by
    have := Nat.le_ceil (X * Real.log (256 * X * (X + 1)))
    have h2 : ((N0 p h5 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    unfold N0 at h2
    linarith
  have he : Real.exp (-((N : ℝ) + 1) / X) ≤ 1 / (256 * X * (X + 1)) := by
    rw [one_div, ← Real.exp_log hA, ← Real.exp_neg]
    apply Real.exp_le_exp.2
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hc : (0 : ℝ) ≤ 2 * ((12 : ℕ) : ℝ) * X * (X + 1) := by positivity
  calc 2 * ((12 : ℕ) : ℝ) * X * (X + 1) * Real.exp (-((N : ℝ) + 1) / X)
      ≤ 2 * ((12 : ℕ) : ℝ) * X * (X + 1) * (1 / (256 * X * (X + 1))) := mul_le_mul_of_nonneg_left he hc
    _ = 3 / 32 := by
        rw [mul_one_div, div_eq_iff (by positivity)]; push_cast; ring

/-- **`N0 p ≤ p (2 log p + 5) + 1`** (so `N0 = O(√N log N)`, `N = 27p²`). -/
theorem N0_le {p : ℕ} (h5 : 5 ≤ p) : (N0 p h5 : ℝ) ≤ p * (2 * Real.log p + 5) + 1 := by
  set X := Xs (scC p h5)
  have hX1 := Xs_scC_ge h5
  have hXu := Xs_scC_le h5
  have hp : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have hA : 1 ≤ 256 * X * (X + 1) := by nlinarith
  have hl0 : 0 ≤ Real.log (256 * X * (X + 1)) := Real.log_nonneg hA
  have hXX : X * (X + 1) ≤ (p : ℝ) ^ 2 := by nlinarith
  have hlog : Real.log (256 * X * (X + 1)) ≤ 8 * Real.log 2 + 2 * Real.log p := by
    calc Real.log (256 * X * (X + 1)) ≤ Real.log (2 ^ 8 * (p : ℝ) ^ 2) :=
          Real.log_le_log (by linarith) (by rw [mul_assoc]; norm_num; linarith)
      _ = 8 * Real.log 2 + 2 * Real.log p := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have h2 := Real.log_two_lt_d9
  have hlp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hc := Nat.ceil_lt_add_one (mul_nonneg (by linarith) hl0 : 0 ≤ X * Real.log (256 * X * (X + 1)))
  have hm : X * Real.log (256 * X * (X + 1)) ≤ 83 / 100 * p * (8 * Real.log 2 + 2 * Real.log p) :=
    mul_le_mul hXu hlog hl0 (by positivity)
  unfold N0
  norm_num at h2
  nlinarith

/-! ## 5. The decision -/

/-- **`L(E_p, 1) = 0 ⟺ |headR N| < 3/16`, for every prime `p ≡ 1 (mod 9)` and every `N ≥ N0 p`**: the
first `N0 p ≤ p (2 log p + 5) + 1` coefficients decide `L(E_p, 1) = 0` (`RVZGap.lam_cube_gap`). -/
theorem LZero_iff_head {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {k : ℤ} (hk : 4 * k + 1 = Ec p) (h9 : p % 9 = 1)
    {N : ℕ} (hN : N0 p h5 ≤ N) :
    LZero (BSDSMinimal.WX k) ↔ |headR (scC p h5) (CF.aN (SX.WXc k)) N| < 3 / 16 := by
  have hc := cube_head_close h5 k hN
  rw [RVZGap.LZero_cube_iff_lt hp h5 hk h9]
  set y := toReal (RVZGap.LamC p h5 k).re
  set H := headR (scC p h5) (CF.aN (SX.WXc k)) N
  have hd := abs_sub_abs_le_abs_sub y H
  have hd' := abs_sub_abs_le_abs_sub H y
  rw [abs_sub_comm H y] at hd'
  constructor
  · intro h
    rcases RVZGap.lam_cube_gap hp h5 hk h9 with h0 | hg
    · have : y = 0 := by have := congrArg Complex.re h0; simpa using this
      rw [this] at hc; rw [zero_sub, abs_neg] at hc; linarith
    · linarith
  · intro h; linarith

end RVZCertLen

/-- info: 'RVZCertLen.lam_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZCertLen.lam_tail

/-- info: 'RVZCertLen.lam_tail'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZCertLen.lam_tail'

/-- info: 'RVZCertLen.Xs_scC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZCertLen.Xs_scC

/-- info: 'RVZCertLen.cube_head_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZCertLen.cube_head_close

/-- info: 'RVZCertLen.N0_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZCertLen.N0_le

/-- info: 'RVZCertLen.LZero_iff_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RVZCertLen.LZero_iff_head
