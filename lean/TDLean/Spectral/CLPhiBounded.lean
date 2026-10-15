/-
  TDLean.Spectral.CLPhiBounded

  ORACLE: spectral-theory/CLPhiBounded.v

  WHAT IS PROVED. All 12 Rocq results and the definitions `sc`, `dtm`, `Kb`. For a prime `p`,
  a primitive root `g` and `χ = dchar p g A` non-principal (`0 < A < p − 1`), along real
  `σ ≥ 1`: the terms `dtm σ k = χ(k+1) · log(k+1)(k+1)^{−σ}` (`dtm_eq`) have partial sums
  bounded by `Kb = log 2/2 + log 3/3 + 2p · log 4/4` (`dtm_partial_bound`: the first three terms
  directly, `head_bound`; the rest by Abel summation, `CAbelTail.Cabel_tail`, against
  `|Σ χ| ≤ p`, `PSbnd`, with the weight decreasing from `n = 3`, `CLWeightAnti.wln_anti`).
  Hence `|Phi(σ, χ) L(σ, χ)| ≤ Kb` for `σ > 1` (`Phi_L_mod_bound`, the limit of the partial
  sums by `CVonMangoldtLChi.phi_L_eq`); `|L(σ, χ)| ≥ c > 0` near `σ = 1` (`L_lower`, continuity
  of `L` and `L(1, χ) ≠ 0`, `LFunOne.LFun_one_nonzero_all`); so **`Phi(σ, χ)` is bounded for
  `1 < σ < 1 + δ`** (`Phi_bounded`). Helpers `Cmod_split2`, `Cmod_minus_comm`, `Cmod_dtm`,
  `wln_0`, `wln_small`.

  TRANSCRIPTION. `sc σ = mkC σ 0` is `(σ : ℂ)`; `Cmod` is `‖·‖`; `Cpsum F N` is
  `Σ_{k ∈ range (N+1)} F k` (`CSeries.Cpsum_eq`); `ln (INR (S k))` is `log ((k+1 : ℕ) : ℝ)`;
  `Phichi … Hs` has no proof argument (`CVonMangoldtChi.Phichi`), the hypothesis `Hs` is kept;
  `LFun` is `CLHolo1.LFun`. The section hypotheses are explicit arguments.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * **`Phichi_tendsto`**: `Phi(s, χ) → −L'(1, χ)/L(1, χ)` as `s → 1` within `Re s > 1`
    (`Phi = −L'/L`, `CLLogDeriv`; `L` analytic on `Re s > 0`, `CLHolo2`); `Phichi_tendsto_real`:
    the same along real `σ → 1⁺`. This is stronger than boundedness (a finite limit).

  FINDINGS. All true as stated, none vacuous. `Phi_L_mod_bound` holds for every `σ > 1` (no
  `δ`); `L_lower` is two-sided in `σ` (`|σ − 1| < δ`), though only `σ > 1` is used. As the
  header says, `L'` is never used in the Rocq route; here `Phichi_tendsto` uses it directly.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CLLogDeriv
import TDLean.Spectral.CLHolo2
import TDLean.Spectral.CLHolo3
import TDLean.Spectral.LFunOne
import TDLean.Spectral.CCharSumBound
import TDLean.Spectral.CharModulus
import TDLean.Spectral.CAbelTail
import TDLean.Spectral.CLWeightAnti

namespace TDLean.Spectral.CLPhiBounded

open Complex Filter Topology Finset
open TDLean.Spectral.CSeries (Cpsum Cpsum_eq Cseries_cv_iff)
open TDLean.Spectral.CListSum (Cls Cls_eq Cpsum_shift_eq_Cls)
open TDLean.Spectral.DirichletModP (dchar)
open TDLean.Spectral.CTwistedCoeff (Gchi)
open TDLean.Spectral.CLSeries (Lterm)
open TDLean.Spectral.CLHolo1 (LFun)
open TDLean.Spectral.CVonMangoldtChi (Phichi)
open TDLean.Spectral.CLWeightAnti (wln wln_nonneg wln_le wln_anti)
open TDLean.Spectral.ZmodOrder (ord)

/-- ORACLE: spectral-theory/CLPhiBounded.v : Cmod_split2. -/
theorem Cmod_split2 (x y : ℂ) : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
  simpa using norm_add_le (x - y) y

/-- ORACLE: spectral-theory/CLPhiBounded.v : Cmod_minus_comm. -/
theorem Cmod_minus_comm (x y : ℂ) : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y

/-- ORACLE (definition): spectral-theory/CLPhiBounded.v : sc. `mkC σ 0`, i.e. `(σ : ℂ)`. -/
noncomputable def sc (sig : ℝ) : ℂ := sig

@[simp] theorem sc_re (sig : ℝ) : (sc sig).re = sig := by simp [sc]

/-- ORACLE (definition): spectral-theory/CLPhiBounded.v : dtm. `χ(k+1) · wln σ k`. -/
noncomputable def dtm (p g A : ℕ) (sig : ℝ) (k : ℕ) : ℂ := dchar p g A (k + 1) * (wln sig k : ℂ)

/-- ORACLE (definition): spectral-theory/CLPhiBounded.v : Kb.
`log 2/2 + log 3/3 + 2p · log 4/4`. -/
noncomputable def Kb (p : ℕ) : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + 2 * p * (Real.log 4 / 4)

/-- ORACLE: spectral-theory/CLPhiBounded.v : dtm_eq.
`log(k+1) · χ(k+1)(k+1)^{−σ} = dtm σ k`. -/
theorem dtm_eq (p g A : ℕ) (sig : ℝ) (k : ℕ) :
    (Real.log ((k + 1 : ℕ) : ℝ) : ℂ) * Lterm p g A (sc sig) k = dtm p g A sig k := by
  have h0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  rw [Lterm, Gchi, dtm, wln, sc, Complex.ofReal_mul, Complex.ofReal_cpow h0, Complex.ofReal_neg]
  push_cast
  ring

section PhiB

variable {p g A : ℕ} (Hp : p.Prime) (Hg : 1 ≤ g ∧ g ≤ p - 1) (Hord : ord p g = p - 1)
  (HA : 0 < A ∧ A < p - 1)

include Hp Hg Hord HA in
/-- ORACLE: spectral-theory/CLPhiBounded.v : PSbnd. `‖Σ_{k ≤ n} χ(k+1)‖ ≤ p`. -/
theorem PSbnd (n : ℕ) : ‖∑ k ∈ range (n + 1), dchar p g A (k + 1)‖ ≤ p := by
  have h := CCharSumBound.PS_bound Hp Hg Hord HA (n + 1)
  rwa [CCharSumBound.PS, GaussSum.Sf, ← Cls_eq, ← Cpsum_shift_eq_Cls, Cpsum_eq] at h

/-- ORACLE: spectral-theory/CLPhiBounded.v : Cmod_dtm. -/
theorem Cmod_dtm (sig : ℝ) (k : ℕ) : ‖dtm p g A sig k‖ ≤ wln sig k := by
  rw [dtm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wln_nonneg sig k)]
  exact mul_le_of_le_one_left (wln_nonneg sig k) (CharModulus.Cmod_dchar_le p g A (k + 1))

/-- ORACLE: spectral-theory/CLPhiBounded.v : wln_0. -/
theorem wln_0 (sig : ℝ) : wln sig 0 = 0 := by simp [wln]

/-- ORACLE: spectral-theory/CLPhiBounded.v : wln_small. -/
theorem wln_small (sig : ℝ) (hs : 1 ≤ sig) :
    wln sig 1 ≤ Real.log 2 / 2 ∧ wln sig 2 ≤ Real.log 3 / 3 ∧ wln sig 3 ≤ Real.log 4 / 4 := by
  have h1 := wln_le sig 1 hs
  have h2 := wln_le sig 2 hs
  have h3 := wln_le sig 3 hs
  norm_num at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The first three terms: `Σ_{k ≤ 2} ‖dtm σ k‖ ≤ log 2/2 + log 3/3`. -/
theorem head_norm_sum (sig : ℝ) (hs : 1 ≤ sig) :
    ∑ k ∈ range 3, ‖dtm p g A sig k‖ ≤ Real.log 2 / 2 + Real.log 3 / 3 := by
  obtain ⟨h1, h2, _⟩ := wln_small sig hs
  have c0 := Cmod_dtm (p := p) (g := g) (A := A) sig 0
  have c1 := Cmod_dtm (p := p) (g := g) (A := A) sig 1
  have c2 := Cmod_dtm (p := p) (g := g) (A := A) sig 2
  rw [wln_0] at c0
  simp only [sum_range_succ, sum_range_zero]
  linarith

/-- ORACLE: spectral-theory/CLPhiBounded.v : head_bound. -/
theorem head_bound (sig : ℝ) (hs : 1 ≤ sig) :
    ‖∑ k ∈ range 3, dtm p g A sig k‖ ≤ Real.log 2 / 2 + Real.log 3 / 3 :=
  (norm_sum_le _ _).trans (head_norm_sum sig hs)

theorem Kb_ge (p : ℕ) : Real.log 2 / 2 + Real.log 3 / 3 ≤ Kb p := by
  have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold Kb; nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

include Hp Hg Hord HA in
/-- ORACLE: spectral-theory/CLPhiBounded.v : dtm_partial_bound.
`‖Σ_{k ≤ N} dtm σ k‖ ≤ Kb` for every `N` and `σ ≥ 1`. -/
theorem dtm_partial_bound (sig : ℝ) (N : ℕ) (hs : 1 ≤ sig) :
    ‖∑ k ∈ range (N + 1), dtm p g A sig k‖ ≤ Kb p := by
  rcases le_or_gt N 2 with hle | hgt
  · refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ ((head_norm_sum (p := p) (g := g) (A := A) sig hs).trans (Kb_ge p))
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
      fun _ _ _ => norm_nonneg _
  · obtain ⟨j, rfl⟩ : ∃ j, N = 2 + 1 + j := ⟨N - 3, by omega⟩
    have htail := CAbelTail.Cabel_tail (fun k => dchar p g A (k + 1)) (wln sig) p 2 j
      (PSbnd Hp Hg Hord HA) (fun n hn => wln_anti sig n hs hn)
    have h3 := (wln_small sig hs).2.2
    have hh := head_bound (p := p) (g := g) (A := A) sig hs
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have htri := Cmod_split2 (∑ k ∈ range (2 + 1 + j + 1), dtm p g A sig k)
      (∑ k ∈ range (2 + 1), dtm p g A sig k)
    rw [show 2 + 1 + (j + 1) = 2 + 1 + j + 1 by ring] at htail
    simp only [dtm, show 2 + 1 = 3 from rfl] at htri hh htail ⊢
    have hm := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * p)
    unfold Kb
    linarith

include Hp Hg Hord HA in
/-- ORACLE: spectral-theory/CLPhiBounded.v : Phi_L_mod_bound.
`‖Phi(σ, χ) L(σ, χ)‖ ≤ Kb` for real `σ > 1`. -/
theorem Phi_L_mod_bound (sig : ℝ) (Hs : 1 < (sc sig).re) :
    ‖Phichi p g A (sc sig) * LFun p g A (sc sig)‖ ≤ Kb p := by
  have hs1 : 1 ≤ sig := by simp at Hs; linarith
  have Hcv := CVonMangoldtLChi.phi_L_eq A (sc sig) Hp Hg Hord Hs (LFun p g A (sc sig))
    (CLHolo1.LFun_series Hp Hg Hord HA (sc sig) (by linarith))
  have Hcp : Tendsto (fun N => ∑ k ∈ range (N + 1), dtm p g A sig k) atTop
      (𝓝 (Phichi p g A (sc sig) * LFun p g A (sc sig))) := by
    refine (Hcv.comp (tendsto_add_atTop_nat 1)).congr fun N => ?_
    simp only [Function.comp]
    rw [← Cpsum_shift_eq_Cls, Cpsum_eq]
    refine sum_congr rfl fun k _ => ?_
    rw [← dtm_eq]; rfl
  exact le_of_tendsto' (continuous_norm.tendsto _ |>.comp Hcp)
    fun N => dtm_partial_bound Hp Hg Hord HA sig N hs1

include Hp Hg Hord HA in
/-- ORACLE: spectral-theory/CLPhiBounded.v : L_lower.
`‖L(σ, χ)‖ ≥ c > 0` for `|σ − 1| < δ`. -/
theorem L_lower : ∃ c del : ℝ, 0 < c ∧ 0 < del ∧
    ∀ sig : ℝ, |sig - 1| < del → c ≤ ‖LFun p g A (sc sig)‖ := by
  have hne : LFun p g A 1 ≠ 0 := by
    have := LFunOne.LFun_one_nonzero_all Hp Hg Hord HA
    rwa [show (⟨1, 0⟩ : ℂ) = 1 from Complex.ext (by simp) (by simp)] at this
  have hc0 : 0 < ‖LFun p g A 1‖ := norm_pos_iff.2 hne
  obtain ⟨d, hd⟩ := CLHolo3.LFun_holo Hp Hg Hord HA 1 (by norm_num)
  obtain ⟨del, hdel, H⟩ := Metric.continuousAt_iff.1 hd.continuousAt (‖LFun p g A 1‖ / 2)
    (by linarith)
  refine ⟨‖LFun p g A 1‖ / 2, del, by linarith, hdel, fun sig hsig => ?_⟩
  have hdist : dist (sc sig) 1 < del := by
    rw [Complex.dist_eq, sc, show (sig : ℂ) - 1 = ((sig - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    exact hsig
  have h := H hdist
  rw [dist_eq_norm] at h
  have := Cmod_split2 (LFun p g A 1) (LFun p g A (sc sig))
  rw [Cmod_minus_comm] at this
  linarith

include Hp Hg Hord HA in
/-- ORACLE: spectral-theory/CLPhiBounded.v : Phi_bounded.
**`Phi(σ, χ)` is bounded for real `1 < σ < 1 + δ`** (`χ` non-principal mod `p`). -/
theorem Phi_bounded : ∃ K del : ℝ, 0 < del ∧
    ∀ sig : ℝ, 1 < (sc sig).re → sig < 1 + del → ‖Phichi p g A (sc sig)‖ ≤ K := by
  obtain ⟨c, del, hc, hdel, HL⟩ := L_lower Hp Hg Hord HA
  refine ⟨Kb p / c, del, hdel, fun sig Hs hlt => ?_⟩
  have hs1 : 1 < sig := by simpa using Hs
  have HLc := HL sig (by rw [abs_of_pos (by linarith)]; linarith)
  have Hb := Phi_L_mod_bound Hp Hg Hord HA sig Hs
  rw [norm_mul] at Hb
  rw [le_div_iff₀ hc]
  exact (mul_le_mul_of_nonneg_left HLc (norm_nonneg _)).trans Hb

/-! ## Beyond Rocq: `Phi(s, χ)` has a finite limit at `s = 1` -/

include Hp Hg Hord HA in
/-- **`Phi(s, χ) → −L'(1, χ)/L(1, χ)` as `s → 1` within `Re s > 1`.** -/
theorem Phichi_tendsto :
    Tendsto (Phichi p g A) (𝓝[{s : ℂ | 1 < s.re}] 1)
      (𝓝 (-deriv (LFun p g A) 1 / LFun p g A 1)) := by
  have hne : LFun p g A 1 ≠ 0 :=
    CLLineNonzero.LFun_ne_zero_of_one_le_re p g A Hp Hg Hord HA 1 (by simp)
  have hmem : (1 : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp
  have han := CLHolo2.LFun_analyticOnNhd Hp Hg Hord HA
  have hL : ContinuousAt (LFun p g A) 1 := (han 1 hmem).continuousAt
  have hD : ContinuousAt (deriv (LFun p g A)) 1 := (han.deriv 1 hmem).continuousAt
  have hF : ContinuousAt (fun s => -deriv (LFun p g A) s / LFun p g A s) 1 :=
    hD.neg.div hL hne
  refine (hF.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (CLLogDeriv.Phichi_eq_neg_logDeriv_LFun Hp Hg Hord HA hs).symm

include Hp Hg Hord HA in
/-- **`Phi(σ, χ) → −L'(1, χ)/L(1, χ)` along real `σ → 1⁺`.** -/
theorem Phichi_tendsto_real :
    Tendsto (fun sig : ℝ => Phichi p g A (sc sig)) (𝓝[>] 1)
      (𝓝 (-deriv (LFun p g A) 1 / LFun p g A 1)) := by
  refine (Phichi_tendsto Hp Hg Hord HA).comp ?_
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    simpa [sc] using this
  · filter_upwards [self_mem_nhdsWithin] with sig hs
    simpa [sc] using hs

end PhiB

end TDLean.Spectral.CLPhiBounded
