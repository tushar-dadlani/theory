/-
  TDLean.Spectral.Ell2ZetaConverge

  ORACLE: spectral-theory/Ell2ZetaConverge.v

  WHAT IS PROVED. The partial trace `diag_trace (z s) N = Σ_{n=1}^{N} n^{−s}` of the diagonal
  operator `Z_s` (`Ell2Zeta.zetaOp`) converges as `N → ∞` for every real `s ≥ 2`
  (`zeta_partition_converges`, `zeta_trace_converges`; at `s = 2`
  `zeta_partition_converges_2`). Route: `dzeta 2 (M+1) = zpart M` (`dzeta2_eq_zpart`, via
  `z2_recip`, `z2_eq_zterm`, `dzeta_succ`), so `s = 2` is `ZetaConverge.zeta2_converges`
  (`dzeta2_converges`, `Un_cv_unshift`); for `s ≥ 2`, `n^{−s} ≤ n^{−2}` (`z_mono`,
  `exp_le_compat`, `dzeta_mono_s`) and monotone-bounded convergence (`dzeta_growing`). List
  helpers: `fold_Rplus_app`, `fold_Rplus_le`. All 15 Rocq results are ported.

  TRANSCRIPTION. Rocq's `{ l | Un_cv u l }` (a `sig`) is `∃ l, Tendsto u atTop (𝓝 l)`, as in
  `ZetaConverge`; `fold_right Rplus 0` is `List.sum`; `Un_growing` is `Monotone`; `Rpower`
  on `n ≥ 1` is `rpow`.

  BEYOND ROCQ (the header's "honest scope" lists these as not done):
  * the exact range: the trace converges iff `1 < s` (`zeta_partition_converges_iff`), so
    `s ≥ 2` is far from sharp;
  * the value: for real `s > 1` the limit is `Re ζ(s)`, ζ the repository's from-scratch
    `TDLean.Zeta.zetaSeries` (`zeta_partition_tendsto`, from `Ell2Zeta.dzeta_tendsto`), and at
    `s = 2` it is `π²/6` (`zeta_partition_tendsto_two`, via `BaselZeta.basel_tendsto`; no
    mathlib `ZetaValues`).

  FINDINGS. All true as stated. "The partition function ζ(s) = Tr Z_s exists" means only that
  the partial sums of the diagonal converge; no trace-class statement about the operator is
  proved (nor needed for the sums). Nothing about ζ's zeros. Rocq: classical reals; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Ell2Zeta
import TDLean.Spectral.ZetaConverge
import TDLean.Spectral.BaselZeta

namespace TDLean.Spectral.Ell2ZetaConverge

open Filter Topology Finset TDLean.Spectral.Ell2Zeta TDLean.Spectral.ZetaConverge

/-- ORACLE: spectral-theory/Ell2ZetaConverge.v : fold_Rplus_app. -/
theorem fold_Rplus_app (l1 l2 : List ℝ) : (l1 ++ l2).sum = l1.sum + l2.sum := List.sum_append

/-- ORACLE: spectral-theory/Ell2ZetaConverge.v : dzeta_succ. -/
theorem dzeta_succ (s : ℝ) (N : ℕ) : dzeta s (N + 1) = dzeta s N + z s (N + 1) :=
  sum_Icc_succ_top (by omega) _

/-- ORACLE: spectral-theory/Ell2ZetaConverge.v : fold_Rplus_le. -/
theorem fold_Rplus_le (f g : ℕ → ℝ) (l : List ℕ) (h : ∀ x, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; linarith [h a]

/-- ORACLE: spectral-theory/Ell2ZetaConverge.v : z2_recip. `n^{−2} = 1/n²`. -/
theorem z2_recip (n : ℕ) (hn : 1 ≤ n) : z 2 n = ((n : ℝ) ^ 2)⁻¹ := by
  rw [z, if_neg (by omega), Real.rpow_neg (Nat.cast_nonneg _)]
  norm_cast

/-- ORACLE: spectral-theory/Ell2ZetaConverge.v : z2_eq_zterm. -/
theorem z2_eq_zterm (k : ℕ) : z 2 (k + 1) = zterm k := by
  rw [z2_recip _ (by omega), zterm]

/-- ORACLE: spectral-theory/Ell2ZetaConverge.v : dzeta2_eq_zpart. -/
theorem dzeta2_eq_zpart (M : ℕ) : dzeta 2 (M + 1) = zpart M := by
  induction M with
  | zero => rw [dzeta_succ, z2_eq_zterm]; simp [dzeta, zpart]
  | succ M ih =>
    rw [dzeta_succ, ih, z2_eq_zterm, zpart, zpart, sum_range_succ _ (M + 1)]

/-- ORACLE: spectral-theory/Ell2ZetaConverge.v : Un_cv_unshift. -/
theorem Un_cv_unshift (U : ℕ → ℝ) (l : ℝ) (H : Tendsto (fun M => U (M + 1)) atTop (𝓝 l)) :
    Tendsto U atTop (𝓝 l) :=
  (tendsto_add_atTop_iff_nat 1).1 H

/-- ORACLE: spectral-theory/Ell2ZetaConverge.v : dzeta2_converges. -/
theorem dzeta2_converges : ∃ l : ℝ, Tendsto (fun N => dzeta 2 N) atTop (𝓝 l) := by
  obtain ⟨l, hl⟩ := zeta2_converges
  exact ⟨l, Un_cv_unshift _ _ (hl.congr fun M => (dzeta2_eq_zpart M).symm)⟩

/-- ORACLE: spectral-theory/Ell2ZetaConverge.v : exp_le_compat. -/
theorem exp_le_compat (x y : ℝ) (h : x ≤ y) : Real.exp x ≤ Real.exp y := Real.exp_le_exp.2 h

/-- ORACLE: spectral-theory/Ell2ZetaConverge.v : z_mono. `n^{−s} ≤ n^{−2}` for `s ≥ 2`. -/
theorem z_mono (s : ℝ) (n : ℕ) (hs : 2 ≤ s) : z s n ≤ z 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [z]
  rw [z_exp s n hn, z_exp 2 n hn]
  apply exp_le_compat
  have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  nlinarith

/-- ORACLE: spectral-theory/Ell2ZetaConverge.v : dzeta_mono_s. -/
theorem dzeta_mono_s (s : ℝ) (N : ℕ) (hs : 2 ≤ s) : dzeta s N ≤ dzeta 2 N :=
  sum_le_sum fun n _ => z_mono s n hs

/-- ORACLE: spectral-theory/Ell2ZetaConverge.v : dzeta_growing. -/
theorem dzeta_growing (s : ℝ) (hs : 0 ≤ s) : Monotone (dzeta s) :=
  monotone_nat_of_le_succ fun n => by
    rw [dzeta_succ]; linarith [(z_bounds s (n + 1) hs).1]

/-- ORACLE: spectral-theory/Ell2ZetaConverge.v : zeta_trace_converges. -/
theorem zeta_trace_converges (s : ℝ) (hs : 2 ≤ s) :
    ∃ l : ℝ, Tendsto (fun N => dzeta s N) atTop (𝓝 l) := by
  obtain ⟨l2, hl2⟩ := dzeta2_converges
  have hmono := dzeta_growing s (by linarith)
  refine ⟨_, tendsto_atTop_ciSup hmono ⟨l2, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  exact (dzeta_mono_s s n hs).trans ((dzeta_growing 2 (by norm_num)).ge_of_tendsto hl2 n)

/-- ORACLE: spectral-theory/Ell2ZetaConverge.v : zeta_partition_converges.
The partial traces `Σ_{n≤N} ⟨Z_s e n, e n⟩` converge for `s ≥ 2`. -/
theorem zeta_partition_converges (s : ℝ) (hs : 2 ≤ s) :
    ∃ l : ℝ, Tendsto (fun N => diag_trace (z s) N) atTop (𝓝 l) := by
  obtain ⟨l, hl⟩ := zeta_trace_converges s hs
  exact ⟨l, hl.congr fun N => (zeta_partition s N).symm⟩

/-- ORACLE: spectral-theory/Ell2ZetaConverge.v : zeta_partition_converges_2. -/
theorem zeta_partition_converges_2 :
    ∃ l : ℝ, Tendsto (fun N => diag_trace (z 2) N) atTop (𝓝 l) :=
  zeta_partition_converges 2 le_rfl

/-! ## Beyond Rocq: the exact range and the value -/

theorem z_nonneg (s : ℝ) (n : ℕ) : 0 ≤ z s n := by
  unfold z; split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem summable_z_iff (s : ℝ) : Summable (z s) ↔ 1 < s := by
  rw [← summable_nat_add_iff 1]
  have e : (fun n => z s (n + 1)) = fun n => ((n + 1 : ℕ) : ℝ) ^ (-s) := by
    funext n; rw [z, if_neg (by omega)]
  rw [e, summable_nat_add_iff 1 (f := fun n : ℕ => (n : ℝ) ^ (-s)), Real.summable_nat_rpow]
  constructor <;> intro h <;> linarith

/-- The partial traces converge **iff** `1 < s` (Rocq: `s ≥ 2`). -/
theorem zeta_partition_converges_iff (s : ℝ) :
    (∃ l : ℝ, Tendsto (fun N => diag_trace (z s) N) atTop (𝓝 l)) ↔ 1 < s := by
  have hrange : ∀ N, diag_trace (z s) N = ∑ n ∈ range (N + 1), z s n := fun N => by
    rw [zeta_partition, dzeta, sum_Icc_eq_sum_range _ (by simp [z])]
  rw [← summable_z_iff]
  constructor
  · rintro ⟨l, hl⟩
    have h1 : Tendsto (fun N => ∑ n ∈ range N, z s n) atTop (𝓝 l) :=
      Un_cv_unshift _ _ (hl.congr hrange)
    exact ((hasSum_iff_tendsto_nat_of_nonneg (z_nonneg s) l).2 h1).summable
  · intro h
    exact ⟨_, (Ell2.tendsto_range_succ_of_summable h).congr fun N => (hrange N).symm⟩

/-- For real `s > 1` the partial traces converge to `Re ζ(s)` (`TDLean.Zeta.zetaSeries`). -/
theorem zeta_partition_tendsto {s : ℝ} (hs : 1 < s) :
    Tendsto (fun N => diag_trace (z s) N) atTop (𝓝 (TDLean.Zeta.zetaSeries s).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (dzeta_tendsto hs)
  refine h.congr fun N => ?_
  simp [Function.comp_apply, zeta_partition]

/-- At `s = 2` the limit is `π²/6` (the repository's Basel theorem). -/
theorem zeta_partition_tendsto_two :
    Tendsto (fun N => diag_trace (z 2) N) atTop (𝓝 (Real.pi ^ 2 / 6)) := by
  refine Un_cv_unshift _ _ (BaselZeta.basel_tendsto.congr fun M => ?_)
  rw [zeta_partition, dzeta2_eq_zpart]

end TDLean.Spectral.Ell2ZetaConverge
