/-
  TDLean.Spectral.SelbergDlogWeight

  ORACLE: spectral-theory/SelbergDlogWeight.v

  WHAT THE ROCQ FILE PROVES (all 12 results and the definition `dln` ported with their names).
  The total mass of the log-weight `Λ(n) log n / n`, with the sharp constant `½`:
  * **`dlog_total_weight`**: for `N ≥ 1`,
    `|Σ_{n≤N} Λ(n) log n / n − ½ log² N| ≤ 2 Kup log N + 1`;
  * by Abel summation against Mertens (`msum n = Σ_{d≤n} Λ(d)/d`, `|msum n − log n| ≤ Kup`,
    `MertensVonMangoldt.mertens_lam'`): `abel_id`, `msum_snoc`; the exact telescoping
    `Σ log n · dln n = ½ log²(N+1) − ½ Σ dln n²` (`sum_lndln`, `dln n = log (n+1) − log n`);
    `0 ≤ Σ dln n² ≤ 2` (`dlnsq_sum_bound`, from `dln n ≤ 1/n`, `Σ 1/n² ≤ 2 − 1/(N+1)`);
  * list-sum helpers `Rabs_le_inv`, `Rls_snoc`, `Rls_nonneg`, `Rls_telescope`, `dln_nonneg`,
    `dln_ub`, `invsq_sum`.

  TRANSCRIPTION (`DICTIONARY.md`). Rocq's `Lam` is mathlib's `Λ`
  (`VonMangoldtGlobal.Lam_eq_vonMangoldt`); `Rls (seq 1 N) f` is `Rls (List.range' 1 N) f`
  `= Σ_{n ∈ Icc 1 N} f n` (`SelbergSum.Rls_seq`); `ln` of a natural cast is `Real.log`
  (`log 0 = 0` in both); `msum` is `MertensVonMangoldt.msum`.

  BEYOND ROCQ.
  * `dlog_total_weight_sum`: the statement over `Finset.Icc 1 N`.
  * `dlog_ratio_tendsto`: `(Σ_{n≤N} Λ(n) log n / n) / log² N → ½`.

  FINDINGS. True as stated, no hypotheses beyond `N ≥ 1`, none vacuous; it uses only Mertens
  (no PNT). `Rabs_le_inv` is mathlib's `abs_le.1`.
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Chebyshev
import TDLean.Spectral.ChebyshevBound
import TDLean.Spectral.VonMangoldtGlobal
import TDLean.Spectral.RealMobius
import TDLean.Spectral.MobiusOverD
import TDLean.Spectral.SelbergEndgame
import TDLean.Spectral.SelbergAverage
import TDLean.Spectral.SelbergAverageSigned
import TDLean.Spectral.SelbergSignedExtremes
import TDLean.Spectral.SelbergDip
import TDLean.Spectral.MertensTail
import TDLean.Spectral.MertensVonMangoldt
import TDLean.Spectral.SmoothingLemma
import TDLean.Spectral.SelbergSum
import TDLean.Spectral.LnLimits

namespace TDLean.Spectral.SelbergDlogWeight

open Finset Filter Topology ArithmeticFunction
open TDLean.Spectral.RealMobius (Rls Rls_cons)
open TDLean.Spectral.ChebyshevBound (Kup)
open TDLean.Spectral.MertensVonMangoldt (msum msum_eq mertens_lam')
open TDLean.Spectral.SelbergDip (Rls_lin Rls_scal')
open TDLean.Spectral.MobiusOverD (Rls_le Rls_abs)
open TDLean.Spectral.SelbergSum (Rls_seq)

/-- ORACLE: spectral-theory/SelbergDlogWeight.v : Rabs_le_inv. -/
theorem Rabs_le_inv (x M : ℝ) (H : |x| ≤ M) : -M ≤ x ∧ x ≤ M := abs_le.1 H

/-! ## 0. list-sum snoc and nonnegativity -/

/-- ORACLE: spectral-theory/SelbergDlogWeight.v : Rls_snoc. -/
theorem Rls_snoc (f : ℕ → ℝ) (m : ℕ) :
    Rls (List.range' 1 (m + 1)) f = Rls (List.range' 1 m) f + f (m + 1) := by
  rw [Rls_seq, Rls_seq, sum_Icc_succ_top (by omega)]

/-- ORACLE: spectral-theory/SelbergDlogWeight.v : Rls_nonneg. -/
theorem Rls_nonneg (f : ℕ → ℝ) (l : List ℕ) (H : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ Rls l f :=
  List.sum_nonneg (by simpa using H)

/-- ORACLE: spectral-theory/SelbergDlogWeight.v : Rls_telescope. -/
theorem Rls_telescope (u : ℕ → ℝ) (N : ℕ) :
    Rls (List.range' 1 N) (fun n => u (n + 1) - u n) = u (N + 1) - u 1 := by
  induction N with
  | zero => simp [Rls]
  | succ N ih => rw [Rls_snoc, ih]; ring

/-! ## 1. the log-increment -/

/-- ORACLE (definition): spectral-theory/SelbergDlogWeight.v : dln. `log (n+1) − log n`. -/
noncomputable def dln (n : ℕ) : ℝ := Real.log ((n + 1 : ℕ) : ℝ) - Real.log n

/-- ORACLE: spectral-theory/SelbergDlogWeight.v : dln_nonneg. -/
theorem dln_nonneg (n : ℕ) (Hn : 1 ≤ n) : 0 ≤ dln n := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast Hn
  rw [dln, sub_nonneg]
  exact Real.log_le_log h0 (by push_cast; linarith)

/-- ORACLE: spectral-theory/SelbergDlogWeight.v : dln_ub. `dln n ≤ 1/n`. -/
theorem dln_ub (n : ℕ) (Hn : 1 ≤ n) : dln n ≤ (n : ℝ)⁻¹ := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast Hn
  have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [dln, ← Real.log_div h1.ne' h0.ne']
  calc Real.log (((n + 1 : ℕ) : ℝ) / n) ≤ ((n + 1 : ℕ) : ℝ) / n - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
    _ = (n : ℝ)⁻¹ := by push_cast; field_simp; ring

/-! ## 2. `Σ 1/n² ≤ 2` and `0 ≤ Σ dln² ≤ 2` -/

/-- ORACLE: spectral-theory/SelbergDlogWeight.v : invsq_sum.
`Σ_{n=1}^{N+1} 1/n² ≤ 2 − 1/(N+1)`. -/
theorem invsq_sum (N : ℕ) :
    Rls (List.range' 1 (N + 1)) (fun n => (n : ℝ)⁻¹ * (n : ℝ)⁻¹) ≤ 2 - ((N + 1 : ℕ) : ℝ)⁻¹ := by
  induction N with
  | zero => simp [Rls]; norm_num
  | succ N ih =>
    rw [Rls_snoc]
    have h1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    set a : ℝ := ((N + 1 : ℕ) : ℝ)
    have ha : ((N + 1 + 1 : ℕ) : ℝ) = a + 1 := by push_cast [a]; ring
    rw [ha]
    have hstep : (a + 1)⁻¹ * (a + 1)⁻¹ ≤ a⁻¹ - (a + 1)⁻¹ := by
      have e : a⁻¹ - (a + 1)⁻¹ = (a * (a + 1))⁻¹ := by field_simp; ring
      rw [e, ← mul_inv]
      exact inv_anti₀ (by positivity) (by nlinarith)
    linarith

/-- ORACLE: spectral-theory/SelbergDlogWeight.v : dlnsq_sum_bound. `0 ≤ Σ_{n≤N} dln n² ≤ 2`. -/
theorem dlnsq_sum_bound (N : ℕ) :
    0 ≤ Rls (List.range' 1 N) (fun n => dln n * dln n) ∧
      Rls (List.range' 1 N) (fun n => dln n * dln n) ≤ 2 := by
  refine ⟨Rls_nonneg _ _ fun n _ => mul_self_nonneg _, ?_⟩
  rcases N with _ | M
  · simp [Rls]
  · calc Rls (List.range' 1 (M + 1)) (fun n => dln n * dln n)
        ≤ Rls (List.range' 1 (M + 1)) (fun n => (n : ℝ)⁻¹ * (n : ℝ)⁻¹) := by
          refine Rls_le _ _ _ fun n hn => ?_
          rw [List.mem_range'_1] at hn
          have hp := dln_nonneg n hn.1
          have hu := dln_ub n hn.1
          exact mul_le_mul hu hu hp (by positivity)
      _ ≤ 2 - ((M + 1 : ℕ) : ℝ)⁻¹ := invsq_sum M
      _ ≤ 2 := by have : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ)⁻¹ := by positivity
                  linarith

/-! ## 3. Abel summation -/

/-- ORACLE: spectral-theory/SelbergDlogWeight.v : msum_snoc. -/
theorem msum_snoc (m : ℕ) : msum (m + 1) = msum m + Λ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
  rw [msum_eq, msum_eq, sum_Icc_succ_top (by omega)]

theorem msum_Rls (N : ℕ) : msum N = Rls (List.range' 1 N) (fun d => Λ d / d) := by
  rw [msum_eq, Rls_seq]

/-- ORACLE: spectral-theory/SelbergDlogWeight.v : abel_id.
`Σ_{n≤N+1} Λ(n) log n/n = msum (N+1) log (N+1) − Σ_{n≤N} msum n · dln n`. -/
theorem abel_id (N : ℕ) :
    Rls (List.range' 1 (N + 1)) (fun n => Λ n * Real.log n / n)
      = msum (N + 1) * Real.log ((N + 1 : ℕ) : ℝ)
        - Rls (List.range' 1 N) (fun n => msum n * dln n) := by
  induction N with
  | zero => simp [Rls, msum_eq]
  | succ N ih =>
    rw [Rls_snoc, ih, Rls_snoc (fun n => msum n * dln n), msum_snoc (N + 1), dln]
    have : ((N + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- ORACLE: spectral-theory/SelbergDlogWeight.v : sum_lndln.
`Σ_{n≤N} log n · dln n = (log²(N+1) − log² 1)/2 − (Σ_{n≤N} dln n²)/2`. -/
theorem sum_lndln (N : ℕ) :
    Rls (List.range' 1 N) (fun n => Real.log n * dln n)
      = (Real.log ((N + 1 : ℕ) : ℝ) * Real.log ((N + 1 : ℕ) : ℝ)
          - Real.log ((1 : ℕ) : ℝ) * Real.log ((1 : ℕ) : ℝ)) / 2
        - Rls (List.range' 1 N) (fun n => dln n * dln n) / 2 := by
  have hf : (fun n : ℕ => Real.log n * dln n) = fun n =>
      (1 / 2) * (Real.log ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)
        - Real.log n * Real.log n) + (-(1 / 2)) * (dln n * dln n) :=
    funext fun n => by unfold dln; ring
  rw [hf, Rls_lin,
    Rls_telescope (fun n : ℕ => Real.log (n : ℝ) * Real.log (n : ℝ)) N]
  push_cast
  ring

/-! ## 4. the sharp total mass -/

/-- ORACLE: spectral-theory/SelbergDlogWeight.v : dlog_total_weight.
For `N ≥ 1`: `|Σ_{n≤N} Λ(n) log n / n − ½ log² N| ≤ 2 Kup log N + 1`. -/
theorem dlog_total_weight (N : ℕ) (HN : 1 ≤ N) :
    |Rls (List.range' 1 N) (fun n => Λ n * Real.log n / n)
        - Real.log N * Real.log N / 2| ≤ 2 * Kup * Real.log N + 1 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  set LN := Real.log ((M + 1 : ℕ) : ℝ) with hLN
  have HLN0 : 0 ≤ LN := Real.log_nonneg (by exact_mod_cast Nat.succ_pos M)
  set DS := Rls (List.range' 1 M) (fun n => dln n * dln n)
  set SR := Rls (List.range' 1 M) (fun n => (msum n - Real.log n) * dln n)
  have HAB : Rls (List.range' 1 M) (fun n => msum n * dln n) = LN * LN / 2 - DS / 2 + SR := by
    have hf : (fun n : ℕ => msum n * dln n) =
        fun n : ℕ => 1 * (Real.log n * dln n) + 1 * ((msum n - Real.log n) * dln n) :=
      funext fun n => by ring
    rw [hf, Rls_lin, sum_lndln]
    simp [DS, SR, hLN]
  have Heq : Rls (List.range' 1 (M + 1)) (fun n => Λ n * Real.log n / n) - LN * LN / 2
      = (msum (M + 1) - LN) * LN + DS / 2 - SR := by
    rw [abel_id, HAB]; ring
  have Hrem := abs_le.1 (mertens_lam' (M + 1))
  obtain ⟨HDS0, HDS2⟩ := dlnsq_sum_bound M
  have HSR : |SR| ≤ Kup * LN := by
    refine (Rls_abs _ _).trans ?_
    calc Rls (List.range' 1 M) (fun n => |(msum n - Real.log n) * dln n|)
        ≤ Rls (List.range' 1 M) (fun n => Kup * dln n) := by
          refine Rls_le _ _ _ fun n hn => ?_
          rw [List.mem_range'_1] at hn
          have hp := dln_nonneg n hn.1
          rw [abs_mul, abs_of_nonneg hp]
          exact mul_le_mul_of_nonneg_right (mertens_lam' n) hp
      _ = Kup * LN := by
          rw [Rls_scal']
          unfold dln
          rw [Rls_telescope (fun n : ℕ => Real.log (n : ℝ)) M]
          simp [hLN]
  have HSR' := abs_le.1 HSR
  rw [Heq, abs_le]
  constructor <;> nlinarith [Hrem.1, Hrem.2, HSR'.1, HSR'.2]

/-! ## Beyond Rocq -/

/-- `dlog_total_weight` over `Finset.Icc 1 N`. -/
theorem dlog_total_weight_sum (N : ℕ) (HN : 1 ≤ N) :
    |∑ n ∈ Icc 1 N, Λ n * Real.log n / n - Real.log N ^ 2 / 2| ≤ 2 * Kup * Real.log N + 1 := by
  have := dlog_total_weight N HN
  rw [Rls_seq] at this
  rwa [sq]

/-- `(Σ_{n≤N} Λ(n) log n / n) / log² N → ½`. -/
theorem dlog_ratio_tendsto :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, Λ n * Real.log n / n) / Real.log N ^ 2)
      atTop (𝓝 (1 / 2)) := by
  have hL := LnLimits.cv_infty_ln
  -- the error term `(2 Kup log N + 1)/log² N → 0`
  have hinv : Tendsto (fun N : ℕ => (Real.log N)⁻¹) atTop (𝓝 0) := hL.inv_tendsto_atTop
  have herr : Tendsto (fun N : ℕ => 2 * Kup * (Real.log N)⁻¹ + ((Real.log N)⁻¹) ^ 2)
      atTop (𝓝 0) := by
    simpa using (hinv.const_mul (2 * Kup)).add (hinv.pow 2)
  have hmain : Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 N, Λ n * Real.log n / n) / Real.log N ^ 2 - 1 / 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [eventually_ge_atTop 1, hL.eventually_gt_atTop 0] with N hN hpos
    have hb := dlog_total_weight_sum N hN
    rw [Real.norm_eq_abs]
    have hsq : 0 < Real.log N ^ 2 := by positivity
    have : (∑ n ∈ Icc 1 N, Λ n * Real.log n / n) / Real.log N ^ 2 - 1 / 2
        = (∑ n ∈ Icc 1 N, Λ n * Real.log n / n - Real.log N ^ 2 / 2) / Real.log N ^ 2 := by
      field_simp
    rw [this, abs_div, abs_of_pos hsq, div_le_iff₀ hsq]
    calc _ ≤ 2 * Kup * Real.log N + 1 := hb
      _ = _ := by field_simp
  have := hmain.add_const (1 / 2)
  simp only [sub_add_cancel, zero_add] at this
  exact this

end TDLean.Spectral.SelbergDlogWeight
