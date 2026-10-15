/-
  TDLean.Spectral.EtaZeta

  ORACLE: spectral-theory/EtaZeta.v

  WHAT IS PROVED. All 12 Rocq results. With `z s n = n^{−s}` (`Ell2Zeta.z`):
  * `eta_partial_id`: at even cutoffs (`2M+2` terms) the alternating sum is
    `Σ_{i<2M+2} (−1)^i (i+1)^{−s} = Σ_{i<2M+2} (i+1)^{−s} − 2·2^{−s} Σ_{i≤M} (i+1)^{−s}`
    (every real `s`; `z_mult2`: `(2n)^{−s} = 2^{−s} n^{−s}`);
  * `eta_from_zeta`: if `Σ_{i≤N} (i+1)^{−s} → Z`, the even-cutoff alternating partial sums tend
    to `(1 − 2^{1−s})·Z`;
  * `eta_zeta_cont`: for `s > 1` they tend to `(1 − 2^{1−s})·zeta_cont s`, via the partition
    bridge `Σ_{i≤N} (i+1)^{−s} = dzeta s (N+1)` (`zp_eq_dzeta`) and
    `Ell2ZetaCont.operator_zeta_eq_cont`.

  TRANSCRIPTION. `Un_cv u l` is `Tendsto u atTop (𝓝 l)`; `sum_f_R0 f N` is
  `Σ_{i ∈ range (N+1)} f i`; `Rpower 2 x` is `(2 : ℝ) ^ x` (`CoqReals.Rpower_eq_rpow`, base
  `2 > 0`). Rocq's `zeta_cont s Hs0 Hs1` is `Ell2ZetaCont.zeta_cont s` (a `tsum`, no proof
  arguments); the redundant hypotheses `0 < s`, `s ≠ 1` next to `1 < s` are dropped.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `eta_zetaSeries`: the limit is `(1 − 2^{1−s})·Re ζ(s)` with `TDLean.Zeta.zetaSeries`.
  * `hasSum_eta`: for `s > 1` the alternating series is (absolutely) summable,
    `HasSum (i ↦ (−1)^i (i+1)^{−s}) ((1 − 2^{1−s}) ζ(s))`, so ALL partial sums converge
    (`eta_tendsto_all`), not just the even cutoffs of Rocq's statement.

  FINDINGS. True; nothing vacuous. Only the even-cutoff subsequence is treated in Rocq, and
  only `s > 1`, where the series converges absolutely; the "alternating" continuation to
  `0 < s ≤ 1` (where `η` converges conditionally and the identity continues `ζ`) is not
  stated. The header's "(−2)^∞" / "first prime" reading is interpretation: the content is the
  classical identity `η(s) = (1 − 2^{1−s}) ζ(s)` on `s > 1`. Axioms: the standard three.
-/
import TDLean.Spectral.Ell2ZetaCont
import TDLean.Spectral.CountTwoCollapse
import Mathlib.Analysis.PSeries

namespace TDLean.Spectral.EtaZeta

open Filter Topology Finset TDLean.Spectral.Ell2Zeta TDLean.Spectral.Ell2ZetaCont
  TDLean.Spectral.Ell2ZetaConverge

/-- ORACLE: spectral-theory/EtaZeta.v : z_1. -/
theorem z_1 (s : ℝ) : z s 1 = 1 := by simp [z]

/-- ORACLE: spectral-theory/EtaZeta.v : z_mult2. `(2n)^{−s} = 2^{−s} n^{−s}`. -/
theorem z_mult2 (s : ℝ) (n : ℕ) (hn : 1 ≤ n) : z s (2 * n) = z s 2 * z s n := by
  rw [z, if_neg (by omega), z, if_neg (by omega), z, if_neg (by omega)]
  push_cast
  exact Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)

/-- ORACLE: spectral-theory/EtaZeta.v : eta_partial_id.
The partial-sum eta identity at even cutoffs (`2M+2` terms), every real `s`. -/
theorem eta_partial_id (s : ℝ) (M : ℕ) :
    ∑ i ∈ range (2 * M + 2), (-1 : ℝ) ^ i * z s (i + 1)
      = ∑ i ∈ range (2 * M + 2), z s (i + 1)
        - 2 * z s 2 * ∑ i ∈ range (M + 1), z s (i + 1) := by
  induction M with
  | zero => simp [sum_range_succ, z_1]; ring
  | succ M ih =>
    rw [show 2 * (M + 1) + 2 = 2 * M + 2 + 1 + 1 by ring,
      sum_range_succ _ (2 * M + 2 + 1), sum_range_succ _ (2 * M + 2),
      sum_range_succ (fun i => z s (i + 1)) (2 * M + 2 + 1),
      sum_range_succ (fun i => z s (i + 1)) (2 * M + 2),
      sum_range_succ (fun i => z s (i + 1)) (M + 1), ih]
    have h1 : (-1 : ℝ) ^ (2 * M + 2) = 1 := by
      rw [show 2 * M + 2 = 2 * (M + 1) by ring]; exact CountTwoCollapse.m1_pow_even _
    have h2 : (-1 : ℝ) ^ (2 * M + 2 + 1) = -1 := by
      rw [show 2 * M + 2 + 1 = 2 * (M + 1) + 1 by ring]; exact CountTwoCollapse.m1_pow_odd _
    have h3 : z s (2 * M + 2 + 1 + 1) = z s 2 * z s (M + 1 + 1) := by
      rw [show 2 * M + 2 + 1 + 1 = 2 * (M + 1 + 1) by ring]; exact z_mult2 s _ (by omega)
    rw [h1, h2, h3]; ring

/-- ORACLE: spectral-theory/EtaZeta.v : Un_cv_const_loc. -/
theorem Un_cv_const_loc (c : ℝ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds

/-- ORACLE: spectral-theory/EtaZeta.v : Un_cv_subseq. -/
theorem Un_cv_subseq (u : ℕ → ℝ) (l : ℝ) (phi : ℕ → ℕ) (hphi : ∀ M, M ≤ phi M)
    (hu : Tendsto u atTop (𝓝 l)) : Tendsto (fun M => u (phi M)) atTop (𝓝 l) :=
  hu.comp (tendsto_atTop_mono hphi tendsto_id)

/-- ORACLE: spectral-theory/EtaZeta.v : two_z2. `2·2^{−s} = 2^{1−s}`. -/
theorem two_z2 (s : ℝ) : 2 * z s 2 = (2 : ℝ) ^ (1 - s) := by
  rw [z, if_neg (by norm_num), sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]
  norm_num

/-- ORACLE: spectral-theory/EtaZeta.v : eta_from_zeta.
If `Σ_{i≤N} (i+1)^{−s} → Z`, the alternating partial sums with `2M+2` terms tend to
`(1 − 2^{1−s})·Z`. -/
theorem eta_from_zeta (s Z : ℝ)
    (hZ : Tendsto (fun N => ∑ i ∈ range (N + 1), z s (i + 1)) atTop (𝓝 Z)) :
    Tendsto (fun M => ∑ i ∈ range (2 * M + 2), (-1 : ℝ) ^ i * z s (i + 1)) atTop
      (𝓝 ((1 - (2 : ℝ) ^ (1 - s)) * Z)) := by
  rw [show (1 - (2 : ℝ) ^ (1 - s)) * Z = Z - 2 * z s 2 * Z by rw [two_z2]; ring]
  have hsub := Un_cv_subseq _ _ (fun M => 2 * M + 1) (fun M => by simp only; omega) hZ
  refine (hsub.sub (hZ.const_mul (2 * z s 2))).congr fun M => ?_
  exact (eta_partial_id s M).symm

/-- ORACLE: spectral-theory/EtaZeta.v : fold_add_init. -/
theorem fold_add_init (l : List ℝ) (a : ℝ) :
    List.foldr (· + ·) a l = List.foldr (· + ·) 0 l + a := by
  induction l with
  | nil => simp
  | cons h t ih => simp only [List.foldr_cons, ih]; ring

/-- ORACLE: spectral-theory/EtaZeta.v : dzeta_S. -/
theorem dzeta_S (s : ℝ) (N : ℕ) : dzeta s (N + 1) = dzeta s N + z s (N + 1) := dzeta_succ s N

/-- ORACLE: spectral-theory/EtaZeta.v : zp_eq_dzeta. -/
theorem zp_eq_dzeta (s : ℝ) (N : ℕ) : ∑ i ∈ range (N + 1), z s (i + 1) = dzeta s (N + 1) := by
  induction N with
  | zero => simp [dzeta]
  | succ N ih => rw [sum_range_succ, ih, dzeta_S s (N + 1)]

/-- ORACLE: spectral-theory/EtaZeta.v : zp_cv_zeta_cont.
For `s > 1`, `Σ_{i≤N} (i+1)^{−s} → zeta_cont s`. -/
theorem zp_cv_zeta_cont (s : ℝ) (hs : 1 < s) :
    Tendsto (fun N => ∑ i ∈ range (N + 1), z s (i + 1)) atTop (𝓝 (zeta_cont s)) := by
  have h := (operator_zeta_eq_cont s hs).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun N => ?_
  simp only [Function.comp_apply, zeta_partition, zp_eq_dzeta]

/-- ORACLE: spectral-theory/EtaZeta.v : eta_zeta_cont.
For `s > 1`, the alternating partial sums (`2M+2` terms) tend to `(1 − 2^{1−s})·zeta_cont s`. -/
theorem eta_zeta_cont (s : ℝ) (hs : 1 < s) :
    Tendsto (fun M => ∑ i ∈ range (2 * M + 2), (-1 : ℝ) ^ i * z s (i + 1)) atTop
      (𝓝 ((1 - (2 : ℝ) ^ (1 - s)) * zeta_cont s)) :=
  eta_from_zeta s _ (zp_cv_zeta_cont s hs)

/-! ## Beyond Rocq -/

/-- The limit is `(1 − 2^{1−s})·Re ζ(s)` (`TDLean.Zeta.zetaSeries`), `s > 1`. -/
theorem eta_zetaSeries (s : ℝ) (hs : 1 < s) :
    Tendsto (fun M => ∑ i ∈ range (2 * M + 2), (-1 : ℝ) ^ i * z s (i + 1)) atTop
      (𝓝 ((1 - (2 : ℝ) ^ (1 - s)) * (TDLean.Zeta.zetaSeries s).re)) := by
  rw [← zeta_cont_eq_zetaSeries hs]; exact eta_zeta_cont s hs

theorem summable_z_succ (s : ℝ) (hs : 1 < s) : Summable fun i : ℕ => z s (i + 1) := by
  have h : Summable fun n : ℕ => (n : ℝ) ^ (-s) := Real.summable_nat_rpow.2 (by linarith)
  refine ((summable_nat_add_iff 1).2 h).congr fun i => ?_
  rw [z, if_neg (by omega)]

/-- **`η(s) = (1 − 2^{1−s}) ζ(s)`** for real `s > 1`, as an unconditional sum:
`Σ_{i≥0} (−1)^i (i+1)^{−s} = (1 − 2^{1−s})·zeta_cont s`. -/
theorem hasSum_eta (s : ℝ) (hs : 1 < s) :
    HasSum (fun i : ℕ => (-1 : ℝ) ^ i * z s (i + 1)) ((1 - (2 : ℝ) ^ (1 - s)) * zeta_cont s) := by
  have hsum : Summable fun i : ℕ => (-1 : ℝ) ^ i * z s (i + 1) :=
    (summable_z_succ s hs).of_norm_bounded fun i => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact (abs_of_nonneg (z_bounds s (i + 1) (by linarith)).1).le
  have h1 := hsum.hasSum.tendsto_sum_nat.comp
    (tendsto_atTop_mono (fun M : ℕ => (by omega : M ≤ 2 * M + 2)) tendsto_id)
  have h2 := eta_zeta_cont s hs
  rw [tendsto_nhds_unique h2 h1]
  exact hsum.hasSum

/-- All partial sums of the alternating series converge (Rocq: only the even cutoffs). -/
theorem eta_tendsto_all (s : ℝ) (hs : 1 < s) :
    Tendsto (fun N => ∑ i ∈ range N, (-1 : ℝ) ^ i * z s (i + 1)) atTop
      (𝓝 ((1 - (2 : ℝ) ^ (1 - s)) * (TDLean.Zeta.zetaSeries s).re)) := by
  rw [← zeta_cont_eq_zetaSeries hs]; exact (hasSum_eta s hs).tendsto_sum_nat

end TDLean.Spectral.EtaZeta
