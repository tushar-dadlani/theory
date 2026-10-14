/-
  TDLean.Spectral.Ell2VMPartition

  ORACLE: spectral-theory/Ell2VMPartition.v

  WHAT IS PROVED. All six Rocq results. The von Mangoldt diagonal partial traces
  `dvmzeta b N = Σ_{n=1}^{N} Λ(n) n^{−b}` satisfy the recursion `dvmzeta_succ`, are dominated by
  the log-weighted majorant `Σ_{n≤N} log(n+1)(n+1)^{−b}` of `CVonMangoldtSeries.blam`
  (`dvm_le_blam`, from `Λ(n) ≤ log n`), which is nonnegative and increasing (`blam_nonneg`,
  `blam_growing`); hence for `b > 1` they converge (`vm_partition_converges`, monotone
  convergence), and each is `Σ_{n≤N} Λ(n) e^{−b log n}`.

  TRANSCRIPTION. `{ W | Un_cv u W ∧ … }` is `∃ W, Tendsto u atTop (𝓝 W) ∧ …`; `Un_growing` is
  `Monotone`; `sum_f_R0 f N` is `∑ n ∈ range (N+1), f n`; `RtoC b` is `(b : ℂ)`; `INR (S n)`
  is `(n : ℝ) + 1`. Rocq's `Lam` is `VonMangoldtGlobal.Lam` (`= Λ`).

  BEYOND ROCQ. The Rocq file never names the limit (the header's `−ζ'/ζ(b)` is a comment).
  `vm_partition_tendsto_logDeriv`: the partial traces tend to `Re(−ζ'(b)/ζ(b))` for the
  repository's `TDLean.Zeta.zetaSeries` (from `Ell2Zeta.dvmzeta_tendsto`), and
  `vm_partition_limit_eq` identifies Rocq's `W` with it.

  FINDINGS. All true; none vacuous. The name/header's "spectral trace is −ζ'/ζ" is not proved
  in Rocq (only existence of a limit); it is proved here. "Trace" means limit of diagonal
  partial sums in the standard basis. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Ell2Partition
import TDLean.Spectral.CVonMangoldtSeries

namespace TDLean.Spectral.Ell2VMPartition

open Filter Topology Finset TDLean.Spectral.Ell2Zeta TDLean.Spectral.Ell2ZetaConverge
  TDLean.Spectral.VonMangoldtGlobal TDLean.Spectral.CVonMangoldtSeries

/-- ORACLE: spectral-theory/Ell2VMPartition.v : dvmzeta_succ. -/
theorem dvmzeta_succ (b : ℝ) (N : ℕ) :
    dvmzeta b (N + 1) = dvmzeta b N + Lam (N + 1) * z b (N + 1) := by
  rw [dvmzeta, dvmzeta, sum_Icc_succ_top (by omega)]

/-- ORACLE: spectral-theory/Ell2VMPartition.v : ln_INR_Sn_nonneg. -/
theorem ln_INR_Sn_nonneg (n : ℕ) : 0 ≤ Real.log ((n : ℝ) + 1) :=
  Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])

/-- ORACLE: spectral-theory/Ell2VMPartition.v : blam_nonneg. -/
theorem blam_nonneg (b : ℝ) (n : ℕ) : 0 ≤ blam (b : ℂ) n :=
  mul_nonneg (ln_INR_Sn_nonneg n) (Real.exp_pos _).le

/-- ORACLE: spectral-theory/Ell2VMPartition.v : blam_growing. -/
theorem blam_growing (b : ℝ) : Monotone fun N => ∑ n ∈ range (N + 1), blam (b : ℂ) n :=
  monotone_nat_of_le_succ fun N => by
    rw [sum_range_succ _ (N + 1)]; linarith [blam_nonneg b (N + 1)]

/-- ORACLE: spectral-theory/Ell2VMPartition.v : dvm_le_blam.
`Σ_{n=1}^{N+1} Λ(n) n^{−b} ≤ Σ_{n=0}^{N} log(n+1)(n+1)^{−b}`. -/
theorem dvm_le_blam (b : ℝ) (N : ℕ) :
    dvmzeta b (N + 1) ≤ ∑ n ∈ range (N + 1), blam (b : ℂ) n := by
  rw [dvmzeta, sum_Icc_eq_sum_range _ (by simp [z]), sum_range_succ']
  simp only [Nat.cast_zero, z, if_true, mul_zero, add_zero]
  refine sum_le_sum fun n _ => ?_
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [if_neg (by omega), blam, CoqReals.Rpower_eq_rpow h1, Complex.ofReal_re]
  push_cast
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Lam_le_ln_coq (n + 1) (by omega))
    (by positivity)

/-- ORACLE: spectral-theory/Ell2VMPartition.v : vm_partition_converges.
For `b > 1` the partial traces `Σ_{n≤N} Λ(n) n^{−b}` converge, and each equals
`Σ_{n≤N} Λ(n) e^{−b log n}`. (Limit named in `vm_partition_tendsto_logDeriv`.) -/
theorem vm_partition_converges (b : ℝ) (hb : 1 < b) :
    ∃ W : ℝ, Tendsto (fun N => diag_trace (fun n => Lam n * z b n) N) atTop (𝓝 W) ∧
      ∀ N, diag_trace (fun n => Lam n * z b n) N
        = diag_trace (fun n => Lam n * Real.exp (-b * Hlog n)) N := by
  have hbC : 1 < (b : ℂ).re := by simpa using hb
  obtain ⟨T, hT⟩ := blam_sum_cv (b : ℂ) hbC
  have hgrow : Monotone (dvmzeta b) := monotone_nat_of_le_succ fun N => by
    rw [dvmzeta_succ]
    have := mul_nonneg (Chebyshev.Lam_nonneg (N + 1)) (z_bounds b (N + 1) (by linarith)).1
    linarith
  have hle : ∀ M, (∑ n ∈ range (M + 1), blam (b : ℂ) n) ≤ T :=
    fun M => (blam_growing b).ge_of_tendsto hT M
  have hub : BddAbove (Set.range (dvmzeta b)) := by
    refine ⟨T, ?_⟩
    rintro _ ⟨N, rfl⟩
    rcases N with _ | M
    · simpa [dvmzeta] using (blam_nonneg b 0).trans (by simpa using hle 0)
    · exact (dvm_le_blam b M).trans (hle M)
  refine ⟨_, (tendsto_atTop_ciSup hgrow hub).congr fun N => (vonmangoldt_zeta_trace b N).symm,
    fun N => ?_⟩
  rw [diag_trace_eq, diag_trace_eq]
  exact sum_congr rfl fun n hn => by rw [zeta_is_exp_neg_sH b n (mem_Icc.1 hn).1]

/-- Beyond Rocq: the partial traces tend to `Re(−ζ'(b)/ζ(b))` (`TDLean.Zeta.zetaSeries`). -/
theorem vm_partition_tendsto_logDeriv {b : ℝ} (hb : 1 < b) :
    Tendsto (fun N => diag_trace (fun n => Lam n * z b n) N) atTop
      (𝓝 (-deriv TDLean.Zeta.zetaSeries b / TDLean.Zeta.zetaSeries b).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (dvmzeta_tendsto hb)
  refine h.congr fun N => ?_
  simp [vonmangoldt_zeta_trace]

/-- Beyond Rocq: Rocq's limit `W` is `Re(−ζ'(b)/ζ(b))`. -/
theorem vm_partition_limit_eq {b W : ℝ} (hb : 1 < b)
    (hW : Tendsto (fun N => diag_trace (fun n => Lam n * z b n) N) atTop (𝓝 W)) :
    W = (-deriv TDLean.Zeta.zetaSeries b / TDLean.Zeta.zetaSeries b).re :=
  tendsto_nhds_unique hW (vm_partition_tendsto_logDeriv hb)

end TDLean.Spectral.Ell2VMPartition
