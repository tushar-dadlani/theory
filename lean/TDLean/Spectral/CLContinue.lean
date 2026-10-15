/-
  TDLean.Spectral.CLContinue

  ORACLE: spectral-theory/CLContinue.v

  WHAT IS PROVED. All 12 Rocq results and the definitions `ac`, `cc`. For a non-principal
  character `χ = dchar p g A` mod a prime `p` (`g` a primitive root, `0 < A < p − 1`), the
  Dirichlet series `Σ χ(n) n^{−s}` converges on the whole half-plane `Re s > 0`
  (`Lterm_cv_halfplane`), by Abel summation (`CAbelSummation.Cabel_summation_Cpsum`) against
  * `‖Σ_{n ≤ N} χ(n)‖ ≤ p` (`ac_psum_bound`, from `CCharSumBound.PS_bound`, via `Cpsum_ac`);
  * `‖(n+1)^{−s} − n^{−s}‖ ≤ 2|s| n^{−Re s − 1}` for `n ≥ 1`, `Re s ≥ 0` (`gC_diff_bound`, with
    `Re_gC_diff_bound`, `Im_gC_diff_bound`, `cc_diff_bound`);
  the Abel correction series converges absolutely (`abel_tail_ex`) and the head term
  `S(M+1)·(M+2)^{−s}` tends to `0` (`abel_head_cv`). Helpers: `Cpsum_ext`, `CUn_cv_minus`,
  `CUn_cv_unshift`.

  TRANSCRIPTION. Rocq's `Cseries_cv a L` is `CSeries.Cseries_cv` (partial sums tend to `L`,
  `CSeries.Cseries_cv_iff`); `CUn_cv` is `Tendsto` (`CSeries.CUn_cv_iff`). `gC s x = Cpw x (−s)`
  is `(x : ℂ)^{−s}` for `x > 0` (`gC_eq_cpow`); `INR (S k)` is `(k : ℝ) + 1`; Rocq's
  `Rpower (INR n) e` with `n ≥ 1` is the real power `(n : ℝ) ^ e`. The sigma type of
  `Lterm_cv_halfplane` is an existential.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `LCont p g A s := limUnder atTop (partial sums)` (no proof argument) is the sum for
    `Re s > 0` (`LCont_spec`), and agrees with `CLSeries.LC` (the `tsum`) for `Re s > 1`
    (`LCont_eq_LC`): `LCont` is the continuation of `CLSeries.LC`.
  * `exists_tendsto_dirichletCharacter`: for **every** nontrivial `χ : DirichletCharacter ℂ p`,
    `p` prime, and `Re s > 0`, `Σ_{n<N} χ(n+1) (n+1)^{−s}` converges.
  * `norm_gC_diff_le`: the sharp bound `‖(n+1)^{−s} − n^{−s}‖ ≤ |s| n^{−Re s − 1}`.

  FINDINGS. All true as stated, none vacuous. The factor `2` in `gC_diff_bound`/`cc_diff_bound`
  is an artifact of splitting into real and imaginary parts (`norm_gC_diff_le` is sharp, from
  `CZetaTerm.norm_cpow_sub_le'`). The difference bounds need only `Re s ≥ 0`; `0 < Re s` is
  used by the tail (`Σ n^{−Re s−1}`) and the head (`n^{−s} → 0`). Convergence here is the
  conditional (partial-sum) one of Rocq's `Cseries_cv`, not mathlib's `HasSum`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CLSeries
import TDLean.Spectral.CCharSumBound
import TDLean.Spectral.CAbelSummation
import TDLean.Spectral.ZetaTrap

namespace TDLean.Spectral.CLContinue

open Filter Topology Finset
open TDLean.Spectral.CZetaTerm (gC norm_cpow_sub_le')
open TDLean.Spectral.CSeries (CUn_cv CUn_cv_iff Cpsum Cpsum_eq Cseries_cv Cseries_cv_iff)
open TDLean.Spectral.CLSeries (Lterm)
open TDLean.Spectral.CCharSumBound (PS PS_bound)
open TDLean.Spectral.DirichletModP (dchar dcharMC dchar_eq_dcharMC exists_dcharMC_eq)
open TDLean.Spectral.ZmodOrder (ord)

/-! ## 1. the consecutive-difference bound for `x ↦ x^{−s}` -/

/-- `gC s x = x^{−s}` (mathlib's `cpow`) for `x > 0`. -/
theorem gC_eq_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) : gC s x = (x : ℂ) ^ (-s) :=
  CexpFull.Cpw_eq_cpow hx _

/-- The sharp bound `‖(n+1)^{−s} − n^{−s}‖ ≤ |s| n^{−Re s − 1}` (`n ≥ 1`, `Re s ≥ 0`). -/
theorem norm_gC_diff_le (s : ℂ) (n : ℕ) (hn : 1 ≤ n) (hs : 0 ≤ s.re) :
    ‖gC s ((n : ℝ) + 1) - gC s n‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [gC_eq_cpow (by linarith), gC_eq_cpow h0, norm_sub_rev]
  have := norm_cpow_sub_le' h0 (by linarith : (n : ℝ) ≤ n + 1) hs
  simpa using this

/-- ORACLE: spectral-theory/CLContinue.v : Re_gC_diff_bound. -/
theorem Re_gC_diff_bound (s : ℂ) (n : ℕ) (hn : 1 ≤ n) (hs : 0 ≤ s.re) :
    |(gC s ((n : ℝ) + 1) - gC s n).re| ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) :=
  (Complex.abs_re_le_norm _).trans (norm_gC_diff_le s n hn hs)

/-- ORACLE: spectral-theory/CLContinue.v : Im_gC_diff_bound. -/
theorem Im_gC_diff_bound (s : ℂ) (n : ℕ) (hn : 1 ≤ n) (hs : 0 ≤ s.re) :
    |(gC s ((n : ℝ) + 1) - gC s n).im| ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) :=
  (Complex.abs_im_le_norm _).trans (norm_gC_diff_le s n hn hs)

/-- ORACLE: spectral-theory/CLContinue.v : gC_diff_bound. (The `2` is an artifact.) -/
theorem gC_diff_bound (s : ℂ) (n : ℕ) (hn : 1 ≤ n) (hs : 0 ≤ s.re) :
    ‖gC s ((n : ℝ) + 1) - gC s n‖ ≤ 2 * ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  have h := norm_gC_diff_le s n hn hs
  have h0 : 0 ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  linarith

/-- ORACLE: spectral-theory/CLContinue.v : Cpsum_ext. -/
theorem Cpsum_ext (f h : ℕ → ℂ) (M : ℕ) (He : ∀ k, f k = h k) : Cpsum f M = Cpsum h M := by
  rw [funext He]

/-- ORACLE: spectral-theory/CLContinue.v : CUn_cv_minus. (`Tendsto.sub`.) -/
theorem CUn_cv_minus (u v : ℕ → ℂ) (l1 l2 : ℂ) (hu : CUn_cv u l1) (hv : CUn_cv v l2) :
    CUn_cv (fun n => u n - v n) (l1 - l2) := by
  rw [CUn_cv_iff] at *; exact hu.sub hv

/-- ORACLE: spectral-theory/CLContinue.v : CUn_cv_unshift. -/
theorem CUn_cv_unshift (u : ℕ → ℂ) (l : ℂ) (h : CUn_cv (fun M => u (M + 1)) l) : CUn_cv u l := by
  rw [CUn_cv_iff] at *; exact (tendsto_add_atTop_iff_nat 1).1 h

/-! ## 2. the section: Abel summation -/

/-- ORACLE: spectral-theory/CLContinue.v : ac. `χ(k+1)`. -/
noncomputable def ac (p g A k : ℕ) : ℂ := dchar p g A (k + 1)

/-- ORACLE: spectral-theory/CLContinue.v : cc. `(k+1)^{−s}`. -/
noncomputable def cc (s : ℂ) (k : ℕ) : ℂ := gC s ((k : ℝ) + 1)

section Cont

variable {p g A : ℕ} {s : ℂ}

/-- ORACLE: spectral-theory/CLContinue.v : Cpsum_ac. The partial sums are `PS`. -/
theorem Cpsum_ac (M : ℕ) : Cpsum (ac p g A) M = PS p g A (M + 1) := by
  induction M with
  | zero => simp [Cpsum, PS, GaussSum.Sf, ac]
  | succ M ih =>
    have e : PS p g A (M + 1 + 1) = PS p g A (M + 1) + dchar p g A (M + 2) := by
      rw [PS, PS, GaussSum.Sf, GaussSum.Sf, List.range'_concat (n := M + 1), List.map_append,
        List.sum_append]
      simp; ring_nf
    rw [Cpsum, ih, e, ac]

/-- ORACLE: spectral-theory/CLContinue.v : ac_psum_bound. -/
theorem ac_psum_bound (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (M : ℕ) : ‖Cpsum (ac p g A) M‖ ≤ p := by
  rw [Cpsum_ac]; exact PS_bound Hp Hg Hord HA _

/-- ORACLE: spectral-theory/CLContinue.v : cc_diff_bound. (Only `Re s ≥ 0` is used.) -/
theorem cc_diff_bound (hs : 0 ≤ s.re) (k : ℕ) :
    ‖cc s (k + 1) - cc s k‖ ≤ 2 * ‖s‖ * ((k : ℝ) + 1) ^ (-s.re - 1) := by
  have h := gC_diff_bound s (k + 1) (by omega) hs
  simp only [cc]; push_cast at h ⊢; exact h

/-- The majorant of the Abel correction series. -/
theorem summable_tail_majorant (hs : 0 < s.re) (p : ℕ) :
    Summable fun k : ℕ => (p : ℝ) * (2 * ‖s‖) * ((k : ℝ) + 1) ^ (-s.re - 1) := by
  have := (CLSeries.summable_majorant (sig := s.re + 1) (by linarith)).mul_left
    ((p : ℝ) * (2 * ‖s‖))
  refine this.congr fun k => ?_
  push_cast; congr 2; ring

/-- ORACLE: spectral-theory/CLContinue.v : abel_tail_ex.
The Abel correction series converges (absolutely). -/
theorem abel_tail_ex (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (hs : 0 < s.re) :
    ∃ T, Cseries_cv (fun k => Cpsum (ac p g A) k * (cc s (k + 1) - cc s k)) T := by
  have hb : ∀ k, ‖Cpsum (ac p g A) k * (cc s (k + 1) - cc s k)‖ ≤
      (p : ℝ) * (2 * ‖s‖) * ((k : ℝ) + 1) ^ (-s.re - 1) := by
    intro k
    rw [norm_mul, mul_assoc]
    exact mul_le_mul (ac_psum_bound Hp Hg Hord HA k) (by
      exact cc_diff_bound hs.le k) (norm_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨T, hT⟩ := CSeries.Cseries_abs_cv hb
    ⟨_, (summable_tail_majorant hs p).hasSum.tendsto_sum_nat⟩
  exact ⟨T, (Cseries_cv_iff _ _).2 hT⟩

/-- ORACLE: spectral-theory/CLContinue.v : abel_head_cv. The head term tends to `0`. -/
theorem abel_head_cv (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (hs : 0 < s.re) :
    CUn_cv (fun M => Cpsum (ac p g A) (M + 1) * cc s (M + 1)) 0 := by
  rw [CUn_cv_iff]
  have h0 : Tendsto (fun M : ℕ => cc s (M + 1)) atTop (𝓝 0) :=
    (ZetaTrap.tendsto_gC s hs).comp (tendsto_add_atTop_nat 1) |>.congr fun M => by
      simp [cc, Function.comp]
  have h1 : Tendsto (fun M : ℕ => (p : ℝ) * ‖cc s (M + 1)‖) atTop (𝓝 0) := by
    simpa using (tendsto_norm_zero.comp h0).const_mul (p : ℝ)
  refine squeeze_zero_norm (fun M => ?_) h1
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (ac_psum_bound Hp Hg Hord HA _) (norm_nonneg _)

/-- The `L`-series term is `ac · cc`. -/
theorem Lterm_eq (k : ℕ) : Lterm p g A s k = ac p g A k * cc s k := by
  simp only [Lterm, CTwistedCoeff.Gchi, ac, cc]
  rw [gC_eq_cpow (by positivity)]; push_cast; rfl

/-- ORACLE: spectral-theory/CLContinue.v : Lterm_cv_halfplane.
**`L(s, χ) = Σ χ(n) n^{−s}` converges for `Re s > 0`** (`χ` non-principal mod `p`). -/
theorem Lterm_cv_halfplane (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
    (HA : 0 < A ∧ A < p - 1) (hs : 0 < s.re) : ∃ L, Cseries_cv (Lterm p g A s) L := by
  obtain ⟨T, hT⟩ := abel_tail_ex Hp Hg Hord HA hs
  refine ⟨0 - T, CUn_cv_unshift _ _ ?_⟩
  have habel : ∀ M, Cpsum (Lterm p g A s) (M + 1) =
      Cpsum (ac p g A) (M + 1) * cc s (M + 1) -
        Cpsum (fun k => Cpsum (ac p g A) k * (cc s (k + 1) - cc s k)) M := by
    intro M
    rw [Cpsum_ext _ (fun k => ac p g A k * cc s k) _ Lterm_eq]
    exact CAbelSummation.Cabel_summation_Cpsum _ _ M
  simp only [habel]
  exact CUn_cv_minus _ _ _ _ (abel_head_cv Hp Hg Hord HA hs) hT

end Cont

/-! ## beyond Rocq: the continued value, and every nontrivial Dirichlet character -/

/-- The value of the series, defined for every `s` (the limit of the partial sums). -/
noncomputable def LCont (p g A : ℕ) (s : ℂ) : ℂ :=
  limUnder atTop fun N => ∑ i ∈ range N, Lterm p g A s i

/-- `LCont` is the sum of `Σ χ(n) n^{−s}` on `Re s > 0`. -/
theorem LCont_spec {p g A : ℕ} {s : ℂ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) (hs : 0 < s.re) :
    Tendsto (fun N => ∑ i ∈ range N, Lterm p g A s i) atTop (𝓝 (LCont p g A s)) := by
  obtain ⟨L, hL⟩ := Lterm_cv_halfplane Hp Hg Hord HA hs
  exact tendsto_nhds_limUnder ⟨L, (Cseries_cv_iff _ _).1 hL⟩

/-- **`LCont` continues `CLSeries.LC`**: they agree on `Re s > 1`. -/
theorem LCont_eq_LC {p g A : ℕ} {s : ℂ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1)
    (Hord : ord p g = p - 1) (HA : 0 < A ∧ A < p - 1) (hs : 1 < s.re) :
    LCont p g A s = CLSeries.LC p g A s :=
  CLSeries.L_unique p g A s hs _ (LCont_spec Hp Hg Hord HA (by linarith))

/-- **For every nontrivial Dirichlet character `χ` mod a prime `p` and `Re s > 0`,
`Σ_{n<N} χ(n+1) (n+1)^{−s}` converges.** -/
theorem exists_tendsto_dirichletCharacter (p : ℕ) (hp : p.Prime) (χ : DirichletCharacter ℂ p)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ∃ L, Tendsto (fun N => ∑ n ∈ range N, χ ((n + 1 : ℕ) : ZMod p) * ((n + 1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 L) := by
  obtain ⟨g, hg, hord⟩ := PrimitiveRoot.units_cyclic p hp
  obtain ⟨A, hA, rfl⟩ := exists_dcharMC_eq p g hp hg hord χ
  have hA0 : 0 < A := by
    rcases Nat.eq_zero_or_pos A with rfl | h
    · exact absurd (CCharSumBound.dcharMC_zero_eq_one p g hp hg hord) hχ
    · exact h
  obtain ⟨L, hL⟩ := Lterm_cv_halfplane (s := s) hp hg hord ⟨hA0, hA⟩ hs
  refine ⟨L, ((Cseries_cv_iff _ _).1 hL).congr fun N => Finset.sum_congr rfl fun n _ => ?_⟩
  rw [Lterm, CTwistedCoeff.Gchi, dchar_eq_dcharMC p g hp hg hord]

end TDLean.Spectral.CLContinue
