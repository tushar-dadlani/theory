/-
  TDLean.Spectral.CZetaHolo

  ORACLE: spectral-theory/CZetaHolo.v

  WHAT THE ROCQ FILE PROVES. `zetaC` (`CZeta`) is complex-differentiable at every `z` with
  `Re z > 0`, `z ≠ 1` (`zetaC_holo`, in Rocq's ε–δ form `is_Cderiv`, with the proof
  arguments of `zetaC` quantified). The route:
  * Part 1: along the segment `t ↦ z + t h`, the real and imaginary parts of `gtermC · n`
    have derivatives `(dgtermC · h)` and `(d2gtermC · h · h)` (`line_phi'_Re/Im`,
    `line_phi''_Re/Im`, with `Cderiv_mul_const_r`), so the order-2 mean-value bound
    (`CexpRemainder.order2_bound`) gives the per-term remainder bound `remainder_Re/Im`.
  * Part 2: `∑ (2 log(n+2) + log²(n+2) M)(n+1)^{−q−1}` converges for `q > 0`, `M ≥ 0`
    (`weighted_pseries_cv`).
  * Part 3: the segment stays in `{Re ≥ Re z/2} \ {1}` for small `h` (`seg_Re`, `seg_ne1`,
    with `Cmod_rev_triangle`, `Cmod_C0`, `Cmod_gt0_ne0`).
  * Part 4: the weight `Wsummand z n` bounds `d2gtermC` on the segment (`seg_d2_bound`), so
    each term's remainder is `≤ 4 Wsummand z n ‖h‖²` (`Rn_bound`, `seg_pt_0/1`); comparison
    of nonnegative series (`Rseries_le_cv`, `Un_cv_nonneg`, `Wsummand_nonneg`) gives the
    derivative of the series `∑ gtermC` (`sum_deriv`); with the pole term (`head_deriv`) this
    is `zetaC_holo`.
  All 25 Rocq results (and the definition `Wsummand`) are ported.

  TRANSCRIPTION. `C` is `ℂ`, `Cmod` is `‖·‖`, `RtoC t` is `(t : ℂ)`, `is_Cderiv` is
  `HasDerivAt` (`Holomorphic.is_Cderiv_iff_hasDerivAt`), `derivable_pt_lim` is `HasDerivAt`,
  Rocq `ln`/`Rpower` at the positive arguments used are `Real.log`/`rpow`
  (`Wsummand_coq`), `{T | Un_cv (sum_f_R0 f) T}` is `∃ T, Tendsto (∑ range (N+1)) …`
  (as in `CZetaTerm2`), `proj1_sig (dgtermC_cv …)` is `Classical.choose`. `zetaC_holo` keeps
  Rocq's shape: `∃ D, ∀ ε > 0, ∃ δ > 0, ∀ h K0 K1, ‖h‖ < δ → ‖zetaC (z+h) K0 K1 − zetaC z H0
  H1 − D h‖ ≤ ε ‖h‖`.

  MATHLIB / REPOSITORY IDENTIFICATIONS. `zetaC = TDLean.Zeta.zetaCont`
  (`CZeta.zetaC_eq_zetaCont`), whose holomorphy the repository already proves
  (`TDLean.Zeta.differentiableAt_zetaCont`). Here: `HasDerivAt zetaCont
  (−1/(z−1)² + ∑' n, dgtermC z n) z` (`zetaCont_hasDerivAt`, from
  `CZetaDeriv3.deriv_zetaCont`), and Rocq's derivative witness
  `Dhead + proj1_sig (dgtermC_cv …)` equals `deriv zetaCont z` (`zetaC_holo_D_eq_deriv`).
  `zetaC_holo` and `sum_deriv` are proved from these `HasDerivAt` facts (through
  `is_Cderiv_iff_hasDerivAt` and uniqueness of series limits), not by re-running Rocq's
  domination argument; the domination lemmas themselves are all proved as stated.
  `weighted_pseries_cv` follows from `CZetaTerm2.summable_d2bound` at `s = q + M i`.

  FINDINGS. All true as stated. `sum_deriv` needs no smallness of `h` beyond keeping `z + h`
  in `{Re > 0} \ {1}`; Rocq's `Cmod h < 1` and `Re z / 2` margins serve only the domination
  route. Nothing here concerns ζ's zeros: "holomorphic on the critical strip" means on
  `Re z > 0`, `z ≠ 1`. AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZeta
import TDLean.Spectral.CZetaDeriv3
import TDLean.Spectral.CexpRemainder
import TDLean.Spectral.CDerivLine

namespace TDLean.Spectral.CZetaHolo

open Complex Finset Filter Topology Set TDLean.Spectral.CoqReals TDLean.Spectral.CZetaTerm
  TDLean.Spectral.CZetaTerm2 TDLean.Spectral.CZetaDeriv2 TDLean.Spectral.CZeta

/-- ORACLE: spectral-theory/CZetaHolo.v : Cderiv_mul_const_r. -/
theorem Cderiv_mul_const_r {F : ℂ → ℂ} {z dF : ℂ} (c : ℂ) (hF : HasDerivAt F dF z) :
    HasDerivAt (fun w => F w * c) (dF * c) z :=
  hF.mul_const c

/-! ## Part 1: the per-term remainder along the segment -/

section Remainder

variable (z h : ℂ) (n : ℕ) (Hseg : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → 1 - (z + t * h) ≠ 0)
include Hseg

/-- ORACLE: spectral-theory/CZetaHolo.v : line_phi'_Re. -/
theorem line_phi'_Re (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ => (gtermC (z + u * h) n).re) (dgtermC (z + t * h) n * h).re t :=
  CDerivLine.is_Cderiv_line_Re (gtermC_sderiv _ n (Hseg t ht))

/-- ORACLE: spectral-theory/CZetaHolo.v : line_phi''_Re. -/
theorem line_phi''_Re (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ => (dgtermC (z + u * h) n * h).re)
      (d2gtermC (z + t * h) n * h * h).re t :=
  CDerivLine.is_Cderiv_line_Re (F := fun w => dgtermC w n * h)
    (Cderiv_mul_const_r h (dgtermC_sderiv _ n (Hseg t ht)))

/-- ORACLE: spectral-theory/CZetaHolo.v : line_phi'_Im. -/
theorem line_phi'_Im (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ => (gtermC (z + u * h) n).im) (dgtermC (z + t * h) n * h).im t :=
  CDerivLine.is_Cderiv_line_Im (gtermC_sderiv _ n (Hseg t ht))

/-- ORACLE: spectral-theory/CZetaHolo.v : line_phi''_Im. -/
theorem line_phi''_Im (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ => (dgtermC (z + u * h) n * h).im)
      (d2gtermC (z + t * h) n * h * h).im t :=
  CDerivLine.is_Cderiv_line_Im (F := fun w => dgtermC w n * h)
    (Cderiv_mul_const_r h (dgtermC_sderiv _ n (Hseg t ht)))

/-- ORACLE: spectral-theory/CZetaHolo.v : remainder_Re. -/
theorem remainder_Re (Bn : ℝ) (hBn : 0 ≤ Bn)
    (Hbd : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ‖d2gtermC (z + t * h) n‖ ≤ Bn) :
    |(gtermC (z + ((1 : ℝ) : ℂ) * h) n).re - (gtermC (z + ((0 : ℝ) : ℂ) * h) n).re
      - (dgtermC (z + ((0 : ℝ) : ℂ) * h) n * h).re| ≤ Bn * (‖h‖ * ‖h‖) :=
  CexpRemainder.order2_bound (fun u : ℝ => (gtermC (z + u * h) n).re)
    (fun t => (dgtermC (z + t * h) n * h).re) (fun t => (d2gtermC (z + t * h) n * h * h).re)
    _ (by positivity) (line_phi'_Re z h n Hseg) (line_phi''_Re z h n Hseg) fun t ht => by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, ← mul_assoc]
      gcongr; exact Hbd t ht

/-- ORACLE: spectral-theory/CZetaHolo.v : remainder_Im. -/
theorem remainder_Im (Bn : ℝ) (hBn : 0 ≤ Bn)
    (Hbd : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ‖d2gtermC (z + t * h) n‖ ≤ Bn) :
    |(gtermC (z + ((1 : ℝ) : ℂ) * h) n).im - (gtermC (z + ((0 : ℝ) : ℂ) * h) n).im
      - (dgtermC (z + ((0 : ℝ) : ℂ) * h) n * h).im| ≤ Bn * (‖h‖ * ‖h‖) :=
  CexpRemainder.order2_bound (fun u : ℝ => (gtermC (z + u * h) n).im)
    (fun t => (dgtermC (z + t * h) n * h).im) (fun t => (d2gtermC (z + t * h) n * h * h).im)
    _ (by positivity) (line_phi'_Im z h n Hseg) (line_phi''_Im z h n Hseg) fun t ht => by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, norm_mul, ← mul_assoc]
      gcongr; exact Hbd t ht

end Remainder

/-! ## Part 2: the weighted p-series -/

/-- ORACLE: spectral-theory/CZetaHolo.v : weighted_pseries_cv.
`∑ (2 log(n+2) + log²(n+2) M)(n+1)^{−q−1}` converges for `q > 0`, `M ≥ 0`. -/
theorem weighted_pseries_cv (q M : ℝ) (hq : 0 < q) (hM : 0 ≤ M) :
    ∃ T, Tendsto (fun N => ∑ n ∈ range (N + 1),
      (2 * Real.log ((n : ℝ) + 2) + Real.log ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) * M)
        * ((n : ℝ) + 1) ^ (-q - 1)) atTop (𝓝 T) := by
  set s : ℂ := (q : ℂ) + (M : ℂ) * I
  have hsre : s.re = q := by simp [s]
  have hsM : M ≤ ‖s‖ := by
    have := Complex.abs_im_le_norm s
    have him : s.im = M := by simp [s]
    rw [him] at this
    exact (le_abs_self M).trans this
  have hsum : Summable fun n : ℕ =>
      (2 * Real.log ((n : ℝ) + 2) + Real.log ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) * M)
        * ((n : ℝ) + 1) ^ (-q - 1) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      (summable_d2bound s (by rw [hsre]; exact hq))
    · have : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
      positivity
    · have : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
      rw [d2bound, hsre]
      gcongr
  exact ⟨_, (tendsto_add_atTop_iff_nat 1).2 hsum.hasSum.tendsto_sum_nat⟩

/-! ## Part 3: the segment stays in the domain -/

/-- ORACLE: spectral-theory/CZetaHolo.v : Cmod_rev_triangle. -/
theorem Cmod_rev_triangle (a b : ℂ) : ‖a‖ - ‖b‖ ≤ ‖a + b‖ := by
  simpa using norm_sub_norm_le a (-b)

/-- ORACLE: spectral-theory/CZetaHolo.v : Cmod_C0. -/
theorem Cmod_C0 : ‖(0 : ℂ)‖ = 0 := norm_zero

/-- ORACLE: spectral-theory/CZetaHolo.v : Cmod_gt0_ne0. -/
theorem Cmod_gt0_ne0 {c : ℂ} (hc : 0 < ‖c‖) : c ≠ 0 := norm_pos_iff.1 hc

theorem norm_ofReal_mul_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : ℂ) : ‖(t : ℂ) * h‖ ≤ ‖h‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg h) ht.2

/-- ORACLE: spectral-theory/CZetaHolo.v : seg_Re. -/
theorem seg_Re (z h : ℂ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hh : ‖h‖ < z.re / 2) :
    z.re / 2 ≤ (z + t * h).re := by
  have h1 := (Complex.abs_re_le_norm ((t : ℂ) * h)).trans (norm_ofReal_mul_le ht h)
  have h2 := neg_abs_le ((t : ℂ) * h).re
  rw [add_re]; linarith

/-- ORACLE: spectral-theory/CZetaHolo.v : seg_ne1. -/
theorem seg_ne1 (z h : ℂ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hh : ‖h‖ < ‖z - 1‖ / 2) :
    1 - (z + t * h) ≠ 0 := by
  apply Cmod_gt0_ne0
  have heq : 1 - (z + t * h) = -((z - 1) + t * h) := by ring
  rw [heq, norm_neg]
  have := Cmod_rev_triangle (z - 1) ((t : ℂ) * h)
  have := norm_ofReal_mul_le ht h
  linarith [norm_nonneg h]

/-! ## Part 4: assembly -/

/-- ORACLE: spectral-theory/CZetaHolo.v : Rseries_le_cv.
A nonnegative series dominated by a convergent one converges, to a limit no larger. -/
theorem Rseries_le_cv (a b : ℕ → ℝ) (Sb : ℝ) (Ha0 : ∀ n, 0 ≤ a n) (Hab : ∀ n, a n ≤ b n)
    (HSb : Tendsto (fun N => ∑ i ∈ range (N + 1), b i) atTop (𝓝 Sb)) :
    ∃ Sa, Tendsto (fun N => ∑ i ∈ range (N + 1), a i) atTop (𝓝 Sa) ∧ Sa ≤ Sb := by
  have Hb0 : ∀ n, 0 ≤ b n := fun n => (Ha0 n).trans (Hab n)
  have hb : HasSum b Sb := (hasSum_iff_tendsto_nat_of_nonneg Hb0 Sb).2
    ((tendsto_add_atTop_iff_nat (f := fun N => ∑ i ∈ range N, b i) 1).1 HSb)
  have ha : Summable a := Summable.of_nonneg_of_le Ha0 Hab hb.summable
  exact ⟨_, (tendsto_add_atTop_iff_nat 1).2 ha.hasSum.tendsto_sum_nat,
    hasSum_le Hab ha.hasSum hb⟩

/-- ORACLE (definition): spectral-theory/CZetaHolo.v : Wsummand.
The segment-uniform weight `(2 log(n+2) + log²(n+2)(‖z‖+1))(n+1)^{−Re z/2 − 1}`. -/
noncomputable def Wsummand (z : ℂ) (n : ℕ) : ℝ :=
  (2 * Real.log ((n : ℝ) + 2) + Real.log ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) * (‖z‖ + 1))
    * ((n : ℝ) + 1) ^ (-(z.re / 2) - 1)

/-- `Wsummand` with Rocq's `ln`, `Rpower`. -/
theorem Wsummand_coq (z : ℂ) (n : ℕ) :
    Wsummand z n = (2 * ln ((n : ℝ) + 2) + ln ((n : ℝ) + 2) * ln ((n : ℝ) + 2) * (‖z‖ + 1))
      * Rpower ((n : ℝ) + 1) (-(z.re / 2) - 1) := by
  rw [Wsummand, ln_of_pos (by positivity), Rpower_eq_rpow (by positivity)]

/-- ORACLE: spectral-theory/CZetaHolo.v : seg_d2_bound. -/
theorem seg_d2_bound (z h : ℂ) (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (Hz : 0 < z.re)
    (Hh1 : ‖h‖ < z.re / 2) (Hh2 : ‖h‖ < ‖z - 1‖ / 2) (Hh3 : ‖h‖ < 1) :
    ‖d2gtermC (z + t * h) n‖ ≤ 2 * Wsummand z n := by
  have HRe := seg_Re z h t ht Hh1
  have Hne := seg_ne1 z h t ht Hh2
  have Hlnb : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
  have HsM : ‖z + t * h‖ ≤ ‖z‖ + 1 := by
    have := norm_ofReal_mul_le ht h
    linarith [norm_add_le z ((t : ℂ) * h)]
  refine (Cmod_d2gtermC_bound _ n (by linarith) Hne).trans ?_
  rw [d2bound, Wsummand]
  have hb1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  gcongr
  · exact hb1

/-- ORACLE: spectral-theory/CZetaHolo.v : seg_pt_1. -/
theorem seg_pt_1 (z h : ℂ) : z + ((1 : ℝ) : ℂ) * h = z + h := by simp

/-- ORACLE: spectral-theory/CZetaHolo.v : seg_pt_0. -/
theorem seg_pt_0 (z h : ℂ) : z + ((0 : ℝ) : ℂ) * h = z := by simp

/-- ORACLE: spectral-theory/CZetaHolo.v : Rn_bound.
The per-term remainder bound with the segment-uniform weight. -/
theorem Rn_bound (z h : ℂ) (n : ℕ) (Hz : 0 < z.re) (Hh1 : ‖h‖ < z.re / 2)
    (Hh2 : ‖h‖ < ‖z - 1‖ / 2) (Hh3 : ‖h‖ < 1) :
    ‖gtermC (z + h) n - gtermC z n - dgtermC z n * h‖ ≤ 4 * Wsummand z n * (‖h‖ * ‖h‖) := by
  have Hseg : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → 1 - (z + t * h) ≠ 0 :=
    fun t ht => seg_ne1 z h t ht Hh2
  have Hbd : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ‖d2gtermC (z + t * h) n‖ ≤ 2 * Wsummand z n :=
    fun t ht => seg_d2_bound z h n t ht Hz Hh1 Hh2 Hh3
  have HW0 : 0 ≤ 2 * Wsummand z n :=
    (norm_nonneg _).trans (Hbd 0 ⟨le_rfl, zero_le_one⟩)
  have HRe := remainder_Re z h n Hseg _ HW0 Hbd
  have HIm := remainder_Im z h n Hseg _ HW0 Hbd
  rw [seg_pt_1, seg_pt_0] at HRe HIm
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [sub_re, sub_im] at HRe HIm ⊢
  linarith

/-- ORACLE: spectral-theory/CZetaHolo.v : Wsummand_nonneg. -/
theorem Wsummand_nonneg (z : ℂ) (n : ℕ) : 0 ≤ Wsummand z n := by
  have : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
  rw [Wsummand]; positivity

/-- ORACLE: spectral-theory/CZetaHolo.v : Un_cv_nonneg. -/
theorem Un_cv_nonneg (u : ℕ → ℝ) (l : ℝ) (Hcv : Tendsto u atTop (𝓝 l)) (Hu : ∀ n, 0 ≤ u n) :
    0 ≤ l :=
  ge_of_tendsto' Hcv Hu

/-! ## The derivative of the series and of `zetaC` -/

/-- An `HasDerivAt` in Rocq's ε–δ form. -/
theorem eps_delta_of_hasDerivAt {F : ℂ → ℂ} {z d : ℂ} (hF : HasDerivAt F d z) (eps : ℝ)
    (heps : 0 < eps) : ∃ del, 0 < del ∧ ∀ h : ℂ, ‖h‖ < del →
      ‖F (z + h) - F z - d * h‖ ≤ eps * ‖h‖ :=
  (Holomorphic.is_Cderiv_iff_hasDerivAt F z d).2 hF eps heps

/-- The limit chosen by `dgtermC_cv` is `(zetaDiffSum)'(z)`. -/
theorem choose_dgtermC_cv (z : ℂ) (H0 : 0 < z.re) (H1 : 1 - z ≠ 0) :
    Classical.choose (CZetaDeriv3.dgtermC_cv z H0 H1) = deriv TDLean.Zeta.zetaDiffSum z := by
  have h1 := (CSeries.Cseries_cv_iff _ _).1 (Classical.choose_spec (CZetaDeriv3.dgtermC_cv z H0 H1))
  exact tendsto_nhds_unique h1 (CZetaDeriv3.hasSum_dgtermC z H0 H1).tendsto_sum_nat

/-- Any `Cseries_cv` limit of `gtermC s` is `zetaDiffSum s`. -/
theorem Cseries_cv_gtermC_eq {s V : ℂ} (hs0 : 0 < s.re) (hs1 : 1 - s ≠ 0)
    (hV : CSeries.Cseries_cv (gtermC s) V) : V = TDLean.Zeta.zetaDiffSum s :=
  tendsto_nhds_unique ((CSeries.Cseries_cv_iff _ _).1 hV) (gtermC_hasSum s hs0 hs1).tendsto_sum_nat

/-- ORACLE: spectral-theory/CZetaHolo.v : sum_deriv.
The series `S(w) = ∑ gtermC w n` is differentiable at `z` with derivative the chosen limit
`D = ∑ dgtermC z n`, stated over the convergence witnesses. -/
theorem sum_deriv (z : ℂ) (H0 : 0 < z.re) (H1 : 1 - z ≠ 0) (eps : ℝ) (heps : 0 < eps) :
    ∃ del, 0 < del ∧ ∀ h Vzh Vz : ℂ, ‖h‖ < del →
      CSeries.Cseries_cv (gtermC (z + h)) Vzh → CSeries.Cseries_cv (gtermC z) Vz →
      ‖Vzh - Vz - Classical.choose (CZetaDeriv3.dgtermC_cv z H0 H1) * h‖ ≤ eps * ‖h‖ := by
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hD : HasDerivAt TDLean.Zeta.zetaDiffSum (deriv TDLean.Zeta.zetaDiffSum z) z :=
    (TDLean.Zeta.differentiableOn_zetaDiffSum.differentiableAt (hopen.mem_nhds H0)).hasDerivAt
  obtain ⟨d1, hd1, hF⟩ := eps_delta_of_hasDerivAt hD eps heps
  have hz1 : 0 < ‖z - 1‖ := norm_pos_iff.2 fun h => H1 (by rw [← neg_sub, h, neg_zero])
  refine ⟨min d1 (min z.re ‖z - 1‖), lt_min hd1 (lt_min H0 hz1), ?_⟩
  intro h Vzh Vz hh HVzh HVz
  have hh1 : ‖h‖ < d1 := hh.trans_le (min_le_left _ _)
  have hh2 : ‖h‖ < z.re := hh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh3 : ‖h‖ < ‖z - 1‖ := hh.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have K0 : 0 < (z + h).re := by
    have := Complex.abs_re_le_norm h
    rw [add_re]; linarith [neg_abs_le h.re]
  have K1 : 1 - (z + h) ≠ 0 := by
    intro hc
    have : z - 1 = -h := by linear_combination -hc
    rw [this, norm_neg] at hh3; exact lt_irrefl _ hh3
  rw [Cseries_cv_gtermC_eq K0 K1 HVzh, Cseries_cv_gtermC_eq H0 H1 HVz,
    choose_dgtermC_cv z H0 H1]
  exact hF h hh1

/-- ORACLE: spectral-theory/CZetaHolo.v : head_deriv. -/
theorem head_deriv (z : ℂ) (hz : z - 1 ≠ 0) :
    HasDerivAt (fun w => (w - 1)⁻¹) (1 * -((z - 1) * (z - 1))⁻¹) z := by
  have := (hasDerivAt_inv hz).comp z ((hasDerivAt_id z).sub_const (1 : ℂ))
  convert this using 1
  simp [sq]

/-- `ζ' = −1/(z−1)² + ∑ dgtermC z n` as a `HasDerivAt` for `TDLean.Zeta.zetaCont`. -/
theorem zetaCont_hasDerivAt (z : ℂ) (H0 : 0 < z.re) (H1 : 1 - z ≠ 0) :
    HasDerivAt TDLean.Zeta.zetaCont (-((z - 1) ^ 2)⁻¹ + ∑' n, dgtermC z n) z := by
  rw [← CZetaDeriv3.deriv_zetaCont z H0 H1]
  exact (TDLean.Zeta.differentiableAt_zetaCont H0 fun h => H1 (by rw [h]; ring)).hasDerivAt

/-- Rocq's derivative witness `Dhead + proj1_sig (dgtermC_cv …)` is `ζ'(z)`. -/
theorem zetaC_holo_D_eq_deriv (z : ℂ) (H0 : 0 < z.re) (H1 : 1 - z ≠ 0) :
    1 * -((z - 1) * (z - 1))⁻¹ + Classical.choose (CZetaDeriv3.dgtermC_cv z H0 H1)
      = deriv TDLean.Zeta.zetaCont z := by
  rw [CZetaDeriv3.deriv_zetaCont z H0 H1, choose_dgtermC_cv z H0 H1,
    ← (CZetaDeriv3.hasSum_dgtermC z H0 H1).tsum_eq, sq, one_mul]

/-- ORACLE: spectral-theory/CZetaHolo.v : zetaC_holo.
`zetaC` is complex-differentiable at every `z` with `Re z > 0`, `z ≠ 1`, in Rocq's ε–δ form
with the proof arguments quantified. The witness is `ζ'(z)` (`zetaCont_hasDerivAt`). -/
theorem zetaC_holo (z : ℂ) (H0 : 0 < z.re) (H1 : 1 - z ≠ 0) :
    ∃ D : ℂ, ∀ eps : ℝ, 0 < eps → ∃ del, 0 < del ∧
      ∀ (h : ℂ) (K0 : 0 < (z + h).re) (K1 : 1 - (z + h) ≠ 0), ‖h‖ < del →
        ‖zetaC (z + h) K0 K1 - zetaC z H0 H1 - D * h‖ ≤ eps * ‖h‖ := by
  refine ⟨-((z - 1) ^ 2)⁻¹ + ∑' n, dgtermC z n, fun eps heps => ?_⟩
  obtain ⟨del, hdel, hF⟩ := eps_delta_of_hasDerivAt (zetaCont_hasDerivAt z H0 H1) eps heps
  refine ⟨del, hdel, fun h K0 K1 hh => ?_⟩
  rw [zetaC_eq_zetaCont, zetaC_eq_zetaCont]
  exact hF h hh

end TDLean.Spectral.CZetaHolo
