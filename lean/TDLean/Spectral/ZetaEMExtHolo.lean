/-
  TDLean.Spectral.ZetaEMExtHolo

  ORACLE: spectral-theory/ZetaEMExtHolo.v

  WHAT THE ROCQ FILE PROVES. Holomorphy of the trapezoid (second-order Euler–Maclaurin) sum
  `HsumT s = ∑ htermC s n` and of `Bfn1 s = 1 + (s − 1)(½ + HsumT s)` (`ZetaEMExt`) at every
  `s` with `Re s > −1`, `s ≠ 1`:
  * `gC_holo_s`, `GC_holo_s`, `htermC_holo_s`: each term is holomorphic in `s` (`s ≠ 1`);
  * helpers `Rabs_le_both`, `exp_mono_le`, `Rpower_negexp_mono`, the M-test tail bound
    `Cseries_tail_bound`, and ε–δ continuity helpers `ptcont_at_add/_ext/_comp_lip`;
  * Section `Weier` (fixed centre `s0`, `Re s0 > −1`, `s0 ≠ 1`): the clamped reparametrisation
    `shw w = s0 + λ·clampw 8 0 w` keeps `s` in a disc avoiding `1` inside `Re s > −1`
    (`shw_near`, `shw_re`, `shw_ne1`), a fixed summable majorant `bmaj` (`KM_bound`,
    `bmaj_bound`, `Tmaj_ex`), uniform convergence of the partial sums `fnw` to
    `gw = HsumT ∘ shw` (`unif_all`, `unif_eps`), their continuity and holomorphy near `0`, and
    Weierstrass (`CMoreraDisk.unif_limit_holo_disk`) gives `gw_holo0`, hence `HsumT_holo_at`,
    `Bfn1_holo_at`; outside the section `Bfn1_holo`, `HsumT_holo`.
  All 40 Rocq lemmas/theorems and the definitions are ported with their names. The section
  variables become explicit arguments `s0` (and the two hypotheses where a statement needs
  them). `HsumT_holo_at` and `Bfn1_holo_at` are proved here from the already-ported
  `ZetaEMExt.HsumT_differentiableOn`/`Bfn1_differentiableOn` (mathlib's Weierstrass);
  the Rocq Weierstrass assembly (`gw_holo0`) is ported separately along the Rocq route.

  TRANSCRIPTION. `is_Cderiv F z d` is `HasDerivAt F d z`; `Cmod` is `‖·‖`; `Cpsum`,
  `Cseries_cv`, `Un_cv`, `sum_f_R0`, `Rpower` are the bridged `CSeries`/`CoqReals` notions;
  `Rpower (INR (S k)) y` is `((k : ℝ) + 1) ^ y`; `Tmaj := proj1_sig Tmaj_ex` is `∑' k, bmaj k`
  (the same number: limits are unique).

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `Bfn1_analyticOnNhd`: `Bfn1` is analytic on the whole half-plane `Re s > −1`, `s = 1`
    included (`ZetaEMExt.Bfn1_differentiableOn`); the side condition `s ≠ 1` of `Bfn1_holo`
    is unnecessary (`Bfn1_holo_all`).
  * `Bfn1_eq_zetaFE`: `Bfn1 s = (s − 1)·ζ(s)` for `Re s > −1`, `s ∉ {0, 1}`, with
    `ζ = TDLean.FE.zetaFE` the repository's continuation (identity theorem from
    `Re s > 0`, where `ZetaEMExt.Bfn1_eq_zetaCont` and `TDLean.FE.zetaFE_eq_zetaCont` apply).
    So the Euler–Maclaurin continuation and the functional-equation continuation agree.
  * `Bfn1_zero`: `Bfn1 0 = ½`, i.e. `−ζ(0) = ½`, from `ZetaZero.tendsto_zetaFE_zero`.

  FINDINGS. All true as stated, none vacuous. Redundant hypotheses: `0 < x` in `gC_holo_s`,
  `GC_holo_s` (`Cpw x` is `exp (w log x)`, entire in `w` for every real `x`); `s ≠ 1` in
  `Bfn1_holo` (`Bfn1` is regular at `1`). Nothing about zeros.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaEMExt
import TDLean.Spectral.CPeelAtCentre
import TDLean.Spectral.CMoreraDisk
import TDLean.Spectral.ZetaZero

namespace TDLean.Spectral.ZetaEMExtHolo

open Complex Finset Filter Topology Set TDLean.Spectral.CoqReals TDLean.Spectral.CexpFull
  TDLean.Spectral.CZetaTerm TDLean.Spectral.ZetaTrap TDLean.Spectral.CSeries
  TDLean.Spectral.ZetaEM TDLean.Spectral.ZetaEMExt
open TDLean.Spectral.CZeroListFactor (ptcont ptcont_iff)
open TDLean.Spectral.CPeelAtCentre (ptcont_at ptcont_at_iff)
open TDLean.Spectral.CCauchyAnalytic (clampw)
open TDLean.Spectral.CSegInt (CcontC)

/-! ## 1. Holomorphy of the trapezoid terms in `s` -/

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : gC_holo_s. `s ↦ x^{−s}` is holomorphic
(`0 < x` is not needed). -/
theorem gC_holo_s (x : ℝ) (s : ℂ) (_hx : 0 < x) : ∃ d, HasDerivAt (fun w => gC w x) d s := by
  have : DifferentiableAt ℂ (fun w => gC w x) s := by
    simp only [gC, Cpw, Cexpf_eq]; fun_prop
  exact ⟨_, this.hasDerivAt⟩

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : GC_holo_s. `s ↦ x^{1−s}/(1−s)`, `s ≠ 1`. -/
theorem GC_holo_s (x : ℝ) (s : ℂ) (_hx : 0 < x) (hs : 1 - s ≠ 0) :
    ∃ d, HasDerivAt (fun w => GC w x) d s := by
  have h : DifferentiableAt ℂ (fun w : ℂ => (1 - w)⁻¹) s :=
    ((differentiableAt_const _).sub differentiableAt_id).inv hs
  have : DifferentiableAt ℂ (fun w => GC w x) s := by
    simp only [GC, Cpw, Cexpf_eq]; fun_prop
  exact ⟨_, this.hasDerivAt⟩

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : htermC_holo_s. -/
theorem htermC_holo_s (n : ℕ) (s : ℂ) (hs : 1 - s ≠ 0) :
    ∃ d, HasDerivAt (fun w => htermC w n) d s :=
  ⟨_, (differentiableAt_htermC n hs).hasDerivAt⟩

/-! ## 2. General machinery -/

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : Rabs_le_both. -/
theorem Rabs_le_both (y a : ℝ) (h : |y| ≤ a) : -a ≤ y ∧ y ≤ a := abs_le.1 h

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : exp_mono_le. -/
theorem exp_mono_le (a b : ℝ) (h : a ≤ b) : Real.exp a ≤ Real.exp b := Real.exp_le_exp.2 h

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : Rpower_negexp_mono.
`x^{−q} ≤ x^{−p}` for `x ≥ 1`, `p ≤ q`. -/
theorem Rpower_negexp_mono (x p q : ℝ) (hx : 1 ≤ x) (hpq : p ≤ q) :
    Rpower x (-q) ≤ Rpower x (-p) := by
  rw [Rpower_eq_rpow (by linarith), Rpower_eq_rpow (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : Cseries_tail_bound.
M-test tail: `‖S − Cpsum a n‖ ≤ T − sum_f_R0 b n`. -/
theorem Cseries_tail_bound (a : ℕ → ℂ) (b : ℕ → ℝ) (Sl : ℂ) (T : ℝ)
    (hab : ∀ k, ‖a k‖ ≤ b k) (HS : Cseries_cv a Sl) (HT : Un_cv (sum_f_R0 b) T) (n : ℕ) :
    ‖Sl - Cpsum a n‖ ≤ T - sum_f_R0 b n := by
  rw [Cseries_cv_iff] at HS
  rw [Un_cv_sum_f_R0_iff] at HT
  rw [Cpsum_eq, sum_f_R0_eq]
  set P : ℕ → ℂ := fun N => ∑ i ∈ range N, a i
  set Q : ℕ → ℝ := fun N => ∑ i ∈ range N, b i
  have hstep : ∀ j, ‖P (j + (n + 1)) - P (n + 1)‖ ≤ Q (j + (n + 1)) - Q (n + 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have e1 : P (j + 1 + (n + 1)) = P (j + (n + 1)) + a (j + (n + 1)) := by
        simp only [P]; rw [show j + 1 + (n + 1) = j + (n + 1) + 1 by ring, sum_range_succ]
      have e2 : Q (j + 1 + (n + 1)) = Q (j + (n + 1)) + b (j + (n + 1)) := by
        simp only [Q]; rw [show j + 1 + (n + 1) = j + (n + 1) + 1 by ring, sum_range_succ]
      rw [e1, e2, show P (j + (n + 1)) + a (j + (n + 1)) - P (n + 1)
        = (P (j + (n + 1)) - P (n + 1)) + a (j + (n + 1)) by ring]
      have := hab (j + (n + 1))
      linarith [norm_add_le (P (j + (n + 1)) - P (n + 1)) (a (j + (n + 1)))]
  have h1 : Tendsto (fun j => ‖P (j + (n + 1)) - P (n + 1)‖) atTop (𝓝 ‖Sl - P (n + 1)‖) :=
    (((tendsto_add_atTop_iff_nat (n + 1)).2 HS).sub_const _).norm
  have h2 : Tendsto (fun j => Q (j + (n + 1)) - Q (n + 1)) atTop (𝓝 (T - Q (n + 1))) :=
    ((tendsto_add_atTop_iff_nat (n + 1)).2 HT).sub_const _
  exact le_of_tendsto_of_tendsto' h1 h2 hstep

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : ptcont_at_add. -/
theorem ptcont_at_add (F G : ℂ → ℂ) (z : ℂ) (hF : ptcont_at F z) (hG : ptcont_at G z) :
    ptcont_at (fun w => F w + G w) z := by
  rw [ptcont_at_iff] at *; exact hF.add hG

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : ptcont_at_ext. -/
theorem ptcont_at_ext (F G : ℂ → ℂ) (z : ℂ) (hE : ∀ w, F w = G w) (hG : ptcont_at G z) :
    ptcont_at F z := by
  rwa [show F = G from funext hE]

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : ptcont_at_comp_lip.
Composition with an `L`-Lipschitz inner map. -/
theorem ptcont_at_comp_lip (F h : ℂ → ℂ) (L : ℝ) (z : ℂ) (hL : 0 < L)
    (hlip : ∀ w1 w2, ‖h w1 - h w2‖ ≤ L * ‖w1 - w2‖) (hF : ptcont_at F (h z)) :
    ptcont_at (fun w => F (h w)) z := by
  intro eps heps
  obtain ⟨d, hd, hD⟩ := hF eps heps
  refine ⟨d / L, div_pos hd hL, fun z' hz' => hD _ ?_⟩
  calc ‖h z' - h z‖ ≤ L * ‖z' - z‖ := hlip z' z
    _ < L * (d / L) := mul_lt_mul_of_pos_left hz' hL
    _ = d := by field_simp

/-! ## 3. The Weierstrass assembly at a fixed centre `s0` -/

section Weier

variable (s0 : ℂ)

/-- ORACLE (definition): spectral-theory/ZetaEMExtHolo.v : qrad. -/
noncomputable def qrad : ℝ := min ((s0.re + 1) / 2) (‖s0 - 1‖ / 2)

/-- ORACLE (definition): spectral-theory/ZetaEMExtHolo.v : lamw. -/
noncomputable def lamw : ℝ := qrad s0 / 8

/-- ORACLE (definition): spectral-theory/ZetaEMExtHolo.v : sigl. -/
noncomputable def sigl : ℝ := s0.re - (s0.re + 1) / 4

/-- ORACLE (definition): spectral-theory/ZetaEMExtHolo.v : shw. `s0 + λ · clampw 8 0 w`. -/
noncomputable def shw (w : ℂ) : ℂ := s0 + (lamw s0 : ℂ) * clampw 8 0 w

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : s0_sub1_ne. -/
theorem s0_sub1_ne (Hs0ne : 1 - s0 ≠ 0) : s0 - 1 ≠ 0 := sub1_ne0 s0 Hs0ne

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : qrad_pos. -/
theorem qrad_pos (Hs0re : -1 < s0.re) (Hs0ne : 1 - s0 ≠ 0) : 0 < qrad s0 := by
  unfold qrad
  have := norm_pos_iff.2 (s0_sub1_ne s0 Hs0ne)
  exact lt_min (by linarith) (by linarith)

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : lamw_pos. -/
theorem lamw_pos (Hs0re : -1 < s0.re) (Hs0ne : 1 - s0 ≠ 0) : 0 < lamw s0 := by
  unfold lamw; have := qrad_pos s0 Hs0re Hs0ne; linarith

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : sigl_gt. -/
theorem sigl_gt (Hs0re : -1 < s0.re) : -1 < sigl s0 := by unfold sigl; linarith

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : clamp8_mod. -/
theorem clamp8_mod (w : ℂ) : ‖clampw 8 0 w‖ ≤ 4 := by
  have := CCauchyAnalytic.clampw_mod (Rr := 8) (w0 := 0) (by norm_num) w
  simpa [CCauchyAnalytic.rho] using this.trans (by norm_num [CCauchyAnalytic.rho])

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : clamp8_id. -/
theorem clamp8_id (w : ℂ) (hw : ‖w‖ < 4) : clampw 8 0 w = w :=
  CCauchyAnalytic.clampw_id w (by simpa using hw.trans_le (by norm_num))

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : shw_near. -/
theorem shw_near (Hs0re : -1 < s0.re) (Hs0ne : 1 - s0 ≠ 0) (w : ℂ) :
    ‖shw s0 w - s0‖ ≤ qrad s0 / 2 := by
  have hl := lamw_pos s0 Hs0re Hs0ne
  rw [shw, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
  calc lamw s0 * ‖clampw 8 0 w‖ ≤ lamw s0 * 4 :=
        mul_le_mul_of_nonneg_left (clamp8_mod w) hl.le
    _ = qrad s0 / 2 := by unfold lamw; ring

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : shw_re. -/
theorem shw_re (Hs0re : -1 < s0.re) (Hs0ne : 1 - s0 ≠ 0) (w : ℂ) :
    sigl s0 ≤ (shw s0 w).re := by
  have h := (Complex.abs_re_le_norm _).trans (shw_near s0 Hs0re Hs0ne w)
  rw [sub_re] at h
  have hq : qrad s0 ≤ (s0.re + 1) / 2 := min_le_left _ _
  unfold sigl
  linarith [neg_abs_le ((shw s0 w).re - s0.re)]

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : shw_ne1. -/
theorem shw_ne1 (Hs0re : -1 < s0.re) (Hs0ne : 1 - s0 ≠ 0) (w : ℂ) : 1 - shw s0 w ≠ 0 := by
  intro hc
  have h := shw_near s0 Hs0re Hs0ne w
  rw [show shw s0 w = 1 by linear_combination -hc] at h
  have hq : qrad s0 ≤ ‖s0 - 1‖ / 2 := min_le_right _ _
  have hp := norm_pos_iff.2 (s0_sub1_ne s0 Hs0ne)
  rw [norm_sub_rev] at h
  linarith

/-- ORACLE (definition): spectral-theory/ZetaEMExtHolo.v : KM. -/
noncomputable def KM : ℝ := 6⁻¹ * ((‖s0‖ + qrad s0) * (‖s0‖ + qrad s0 + 1))

/-- ORACLE (definition): spectral-theory/ZetaEMExtHolo.v : bmaj. `KM · (k+1)^{−(σ_l+2)}`. -/
noncomputable def bmaj (k : ℕ) : ℝ := KM s0 * ((k : ℝ) + 1) ^ (-(sigl s0 + 2))

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : KM_bound. -/
theorem KM_bound (Hs0re : -1 < s0.re) (Hs0ne : 1 - s0 ≠ 0) (w : ℂ) :
    Kh (shw s0 w) ≤ KM s0 := by
  have hn := shw_near s0 Hs0re Hs0ne w
  have hq := qrad_pos s0 Hs0re Hs0ne
  have h1 : ‖shw s0 w‖ ≤ ‖s0‖ + qrad s0 := by
    have := norm_add_le (shw s0 w - s0) s0
    rw [sub_add_cancel] at this; linarith
  have h2 : ‖shw s0 w + 1‖ ≤ ‖s0‖ + qrad s0 + 1 :=
    (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  unfold Kh KM
  have := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  linarith

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : bmaj_bound. -/
theorem bmaj_bound (Hs0re : -1 < s0.re) (Hs0ne : 1 - s0 ≠ 0) (w : ℂ) (k : ℕ) :
    ‖htermC (shw s0 w) k‖ ≤ bmaj s0 k := by
  have hre := shw_re s0 Hs0re Hs0ne w
  have hsg := sigl_gt s0 Hs0re
  have H := Kh_htermC_bound (shw s0 w) k (by linarith) (shw_ne1 s0 Hs0re Hs0ne w)
  have hx : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hp : ((k : ℝ) + 1) ^ (-((shw s0 w).re + 2)) ≤ ((k : ℝ) + 1) ^ (-(sigl s0 + 2)) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hK := KM_bound s0 Hs0re Hs0ne w
  have hK0 := Kh_nonneg (shw s0 w)
  have hpp : 0 ≤ ((k : ℝ) + 1) ^ (-((shw s0 w).re + 2)) := by positivity
  unfold bmaj
  calc ‖htermC (shw s0 w) k‖ ≤ Kh (shw s0 w) * ((k : ℝ) + 1) ^ (-((shw s0 w).re + 2)) := H
    _ ≤ KM s0 * ((k : ℝ) + 1) ^ (-(sigl s0 + 2)) :=
        mul_le_mul hK hp hpp (hK0.trans hK)

theorem summable_bmaj (Hs0re : -1 < s0.re) : Summable (bmaj s0) :=
  (summable_pseries (sigl s0 + 2) (by linarith [sigl_gt s0 Hs0re])).mul_left _

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : Tmaj_ex. The majorant series converges. -/
theorem Tmaj_ex (Hs0re : -1 < s0.re) : ∃ T, Un_cv (sum_f_R0 (bmaj s0)) T :=
  ⟨_, (Un_cv_sum_f_R0_iff _ _).2 (summable_bmaj s0 Hs0re).hasSum.tendsto_sum_nat⟩

/-- ORACLE (definition): spectral-theory/ZetaEMExtHolo.v : Tmaj. The majorant's sum. -/
noncomputable def Tmaj : ℝ := ∑' k, bmaj s0 k

theorem Tmaj_spec (Hs0re : -1 < s0.re) : Un_cv (sum_f_R0 (bmaj s0)) (Tmaj s0) :=
  (Un_cv_sum_f_R0_iff _ _).2 (summable_bmaj s0 Hs0re).hasSum.tendsto_sum_nat

/-- ORACLE (definition): spectral-theory/ZetaEMExtHolo.v : fnw. Partial sums along `shw`. -/
noncomputable def fnw (n : ℕ) (w : ℂ) : ℂ := Cpsum (fun k => htermC (shw s0 w) k) n

/-- ORACLE (definition): spectral-theory/ZetaEMExtHolo.v : gw. `HsumT ∘ shw`. -/
noncomputable def gw (w : ℂ) : ℂ := HsumT (shw s0 w)

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : gw_cv. -/
theorem gw_cv (Hs0re : -1 < s0.re) (Hs0ne : 1 - s0 ≠ 0) (w : ℂ) :
    Cseries_cv (fun k => htermC (shw s0 w) k) (gw s0 w) :=
  HsumT_cv _ (by linarith [shw_re s0 Hs0re Hs0ne w, sigl_gt s0 Hs0re])
    (shw_ne1 s0 Hs0re Hs0ne w)

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : unif_all. -/
theorem unif_all (Hs0re : -1 < s0.re) (Hs0ne : 1 - s0 ≠ 0) (n : ℕ) (w : ℂ) :
    ‖fnw s0 n w - gw s0 w‖ ≤ Tmaj s0 - sum_f_R0 (bmaj s0) n := by
  rw [norm_sub_rev]
  exact Cseries_tail_bound _ _ _ _ (bmaj_bound s0 Hs0re Hs0ne w)
    (gw_cv s0 Hs0re Hs0ne w) (Tmaj_spec s0 Hs0re) n

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : unif_eps. Uniform convergence `fnw → gw`. -/
theorem unif_eps (Hs0re : -1 < s0.re) (Hs0ne : 1 - s0 ≠ 0) (eps : ℝ) (heps : 0 < eps) :
    ∃ N, ∀ n, N ≤ n → ∀ w, ‖fnw s0 n w - gw s0 w‖ ≤ eps := by
  obtain ⟨N, hN⟩ := Tmaj_spec s0 Hs0re eps heps
  refine ⟨N, fun n hn w => ?_⟩
  have h1 := hN n hn
  have h2 := unif_all s0 Hs0re Hs0ne n w
  have := (abs_lt.1 h1).1
  linarith

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : shw_lip. -/
theorem shw_lip (Hs0re : -1 < s0.re) (Hs0ne : 1 - s0 ≠ 0) (w1 w2 : ℂ) :
    ‖shw s0 w1 - shw s0 w2‖ ≤ 2 * lamw s0 * ‖w1 - w2‖ := by
  have hl := lamw_pos s0 Hs0re Hs0ne
  unfold shw
  rw [CPeelAtCentre.Cmod_shift_scal s0 (lamw s0) _ _ hl.le]
  have := CClampCont.clampw_lipschitz 8 0 w1 w2 (by norm_num)
  nlinarith

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : htermC_ptcont_at. -/
theorem htermC_ptcont_at (k : ℕ) (s : ℂ) (hs : 1 - s ≠ 0) :
    ptcont_at (fun w => htermC w k) s :=
  (ptcont_at_iff _ _).2 (differentiableAt_htermC k hs).continuousAt

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : fnw_term_ptcont. -/
theorem fnw_term_ptcont (Hs0re : -1 < s0.re) (Hs0ne : 1 - s0 ≠ 0) (k : ℕ) (z : ℂ) :
    ptcont_at (fun w => htermC (shw s0 w) k) z :=
  ptcont_at_comp_lip (fun w => htermC w k) (shw s0) (2 * lamw s0) z
    (by linarith [lamw_pos s0 Hs0re Hs0ne]) (shw_lip s0 Hs0re Hs0ne)
    (htermC_ptcont_at k _ (shw_ne1 s0 Hs0re Hs0ne z))

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : fnw_ptcont. -/
theorem fnw_ptcont (Hs0re : -1 < s0.re) (Hs0ne : 1 - s0 ≠ 0) (n : ℕ) : ptcont (fnw s0 n) := by
  induction n with
  | zero => exact fun z => fnw_term_ptcont s0 Hs0re Hs0ne 0 z
  | succ n ih =>
    intro z
    exact ptcont_at_add (fnw s0 n) (fun w => htermC (shw s0 w) (n + 1)) z (ih z)
      (fnw_term_ptcont s0 Hs0re Hs0ne (n + 1) z)

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : fnw_CcontC. -/
theorem fnw_CcontC (Hs0re : -1 < s0.re) (Hs0ne : 1 - s0 ≠ 0) (n : ℕ) : CcontC (fnw s0 n) :=
  PerronRemovable.ptcont_CcontC _ (fnw_ptcont s0 Hs0re Hs0ne n)

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : gw_ptcont. -/
theorem gw_ptcont (Hs0re : -1 < s0.re) (Hs0ne : 1 - s0 ≠ 0) : ptcont (gw s0) :=
  CMorera.unif_limit_ptcont (fnw s0) (gw s0) (fun n => fnw_ptcont s0 Hs0re Hs0ne n)
    fun _ => ⟨1, one_pos, fun eps heps => by
      obtain ⟨N, hN⟩ := unif_eps s0 Hs0re Hs0ne eps heps
      exact ⟨N, fun n hn w _ => hN n hn w⟩⟩

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : gw_CcontC. -/
theorem gw_CcontC (Hs0re : -1 < s0.re) (Hs0ne : 1 - s0 ≠ 0) : CcontC (gw s0) :=
  PerronRemovable.ptcont_CcontC _ (gw_ptcont s0 Hs0re Hs0ne)

/-- ORACLE (definition): spectral-theory/ZetaEMExtHolo.v : afn. Unclamped partial sums. -/
noncomputable def afn (n : ℕ) (w : ℂ) : ℂ :=
  Cpsum (fun k => htermC (s0 + (lamw s0 : ℂ) * w) k) n

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : afn_holo. -/
theorem afn_holo (n : ℕ) (w : ℂ) (hne : 1 - (s0 + (lamw s0 : ℂ) * w) ≠ 0) :
    ∃ d, HasDerivAt (afn s0 n) d w := by
  have hterm : ∀ k, DifferentiableAt ℂ (fun v => htermC (s0 + (lamw s0 : ℂ) * v) k) w :=
    fun k => by
      have hin : DifferentiableAt ℂ (fun v : ℂ => s0 + (lamw s0 : ℂ) * v) w := by fun_prop
      exact DifferentiableAt.comp (g := fun u => htermC u k) w (differentiableAt_htermC k hne) hin
  have : DifferentiableAt ℂ (afn s0 n) w := by
    induction n with
    | zero => exact hterm 0
    | succ n ih => exact ih.add (hterm (n + 1))
  exact ⟨_, this.hasDerivAt⟩

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : fnw_eq_afn. -/
theorem fnw_eq_afn (n : ℕ) (w : ℂ) (hw : ‖w‖ < 4) : fnw s0 n w = afn s0 n w := by
  simp only [fnw, afn, shw, clamp8_id w hw]

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : fnw_holo_disk. -/
theorem fnw_holo_disk (Hs0re : -1 < s0.re) (Hs0ne : 1 - s0 ≠ 0) (n : ℕ) (z : ℂ)
    (hz : ‖z‖ < 3) : ∃ d, HasDerivAt (fnw s0 n) d z := by
  have hne : 1 - (s0 + (lamw s0 : ℂ) * z) ≠ 0 := by
    have := shw_ne1 s0 Hs0re Hs0ne z
    rwa [shw, clamp8_id z (by linarith)] at this
  obtain ⟨d, hd⟩ := afn_holo s0 n z hne
  refine ⟨d, PerronRemovable.is_Cderiv_congr _ _ z d 1 one_pos (fun z' hz' => ?_) hd⟩
  apply fnw_eq_afn
  have := norm_le_insert' z' z
  linarith

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : gw_holo0. Weierstrass at the centre. -/
theorem gw_holo0 (Hs0re : -1 < s0.re) (Hs0ne : 1 - s0 ≠ 0) : ∃ d, HasDerivAt (gw s0) d 0 :=
  CMoreraDisk.unif_limit_holo_disk (fnw s0) (gw s0) 3 (by norm_num)
    (fnw_CcontC s0 Hs0re Hs0ne) (fun n z hz => fnw_holo_disk s0 Hs0re Hs0ne n z hz)
    (gw_CcontC s0 Hs0re Hs0ne) (gw_ptcont s0 Hs0re Hs0ne)
    (fun eps heps => by
      obtain ⟨N, hN⟩ := unif_eps s0 Hs0re Hs0ne eps heps
      exact ⟨N, fun n hn w _ => hN n hn w⟩) 0 (by norm_num)

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : HsumT_holo_at. -/
theorem HsumT_holo_at (Hs0re : -1 < s0.re) (Hs0ne : 1 - s0 ≠ 0) :
    ∃ d, HasDerivAt HsumT d s0 := by
  have hopen : IsOpen ({w : ℂ | -1 < w.re} \ {1}) :=
    (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
  have hmem : s0 ∈ {w : ℂ | -1 < w.re} \ {1} :=
    ⟨Hs0re, fun h => Hs0ne (by rw [mem_singleton_iff.1 h]; ring)⟩
  exact ⟨_, ((HsumT_differentiableOn s0 hmem).differentiableAt
    (hopen.mem_nhds hmem)).hasDerivAt⟩

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : Bfn1_holo_at. -/
theorem Bfn1_holo_at (Hs0re : -1 < s0.re) (_Hs0ne : 1 - s0 ≠ 0) :
    ∃ d, HasDerivAt Bfn1 d s0 :=
  ⟨_, ((Bfn1_differentiableOn s0 Hs0re).differentiableAt
    ((isOpen_lt continuous_const continuous_re).mem_nhds Hs0re)).hasDerivAt⟩

end Weier

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : Bfn1_holo.
`Bfn1` is holomorphic at every `s` with `Re s > −1`, `s ≠ 1` (see `Bfn1_holo_all`). -/
theorem Bfn1_holo (s : ℂ) (H0 : -1 < s.re) (H1 : 1 - s ≠ 0) : ∃ d, HasDerivAt Bfn1 d s :=
  Bfn1_holo_at s H0 H1

/-- ORACLE: spectral-theory/ZetaEMExtHolo.v : HsumT_holo. -/
theorem HsumT_holo (s : ℂ) (H0 : -1 < s.re) (H1 : 1 - s ≠ 0) : ∃ d, HasDerivAt HsumT d s :=
  HsumT_holo_at s H0 H1

/-! ## Beyond Rocq -/

theorem isOpen_halfplane : IsOpen {w : ℂ | -1 < w.re} := isOpen_lt continuous_const continuous_re

/-- `Bfn1` is holomorphic at every `s` with `Re s > −1`, `s = 1` included. -/
theorem Bfn1_holo_all (s : ℂ) (H0 : -1 < s.re) : ∃ d, HasDerivAt Bfn1 d s :=
  ⟨_, ((Bfn1_differentiableOn s H0).differentiableAt
    (isOpen_halfplane.mem_nhds H0)).hasDerivAt⟩

/-- `Bfn1` is analytic on the half-plane `Re s > −1`. -/
theorem Bfn1_analyticOnNhd : AnalyticOnNhd ℂ Bfn1 {w : ℂ | -1 < w.re} :=
  Bfn1_differentiableOn.analyticOnNhd isOpen_halfplane

/-- `s ↦ (s − 1)·ζ(s)` with `ζ = TDLean.FE.zetaFE`. -/
noncomputable def BzFE (s : ℂ) : ℂ := (s - 1) * TDLean.FE.zetaFE s

theorem BzFE_analyticOnNhd (U : Set ℂ) (hU : IsOpen U) (h0 : ∀ s ∈ U, s ≠ 0)
    (h1 : ∀ s ∈ U, s ≠ 1) : AnalyticOnNhd ℂ BzFE U := by
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hU
  exact ((differentiableAt_id.sub_const 1).mul
    (TDLean.FE.differentiableAt_zetaFE (h0 s hs) (h1 s hs))).differentiableWithinAt

theorem Bfn1_eq_BzFE_of_re_pos (s : ℂ) (hs : 0 < s.re) (h1 : s ≠ 1) : Bfn1 s = BzFE s := by
  rw [Bfn1_eq_zetaCont s hs (fun h => h1 (by linear_combination -h)), BzFE,
    TDLean.FE.zetaFE_eq_zetaCont hs h1]

/-- The identity theorem step: agreement near one point of a preconnected open `U` inside
`{Re > −1} \ {0, 1}` gives agreement on `U`. -/
theorem Bfn1_eqOn_of (U : Set ℂ) (hU : IsOpen U) (hpc : IsPreconnected U)
    (hsub : ∀ s ∈ U, -1 < s.re ∧ s ≠ 0 ∧ s ≠ 1) (z0 : ℂ) (hz0 : z0 ∈ U)
    (hev : Bfn1 =ᶠ[𝓝 z0] BzFE) : EqOn Bfn1 BzFE U :=
  (Bfn1_analyticOnNhd.mono fun s hs => (hsub s hs).1).eqOn_of_preconnected_of_eventuallyEq
    (BzFE_analyticOnNhd U hU (fun s hs => (hsub s hs).2.1) fun s hs => (hsub s hs).2.2)
    hpc hz0 hev

theorem Bfn1_eventuallyEq_of_re_pos (z0 : ℂ) (hz : 0 < z0.re) (h1 : z0 ≠ 1) :
    Bfn1 =ᶠ[𝓝 z0] BzFE := by
  have hopen : IsOpen ({w : ℂ | 0 < w.re} \ {1}) :=
    (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
  filter_upwards [hopen.mem_nhds ⟨hz, h1⟩] with w hw
  exact Bfn1_eq_BzFE_of_re_pos w hw.1 hw.2

/-- Agreement on the upper (`sgn = 1`) or lower (`sgn = −1`) half of `Re s > −1`. -/
theorem Bfn1_eqOn_half (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    EqOn Bfn1 BzFE {w : ℂ | -1 < w.re ∧ 0 < sgn * w.im} := by
  have hlin : IsLinearMap ℝ fun w : ℂ => sgn * w.im :=
    ⟨fun x y => by simp [mul_add], fun c x => by
      change sgn * (c • x).im = c • (sgn * x.im)
      rw [Complex.smul_im, smul_eq_mul, smul_eq_mul]; ring⟩
  have hconv : Convex ℝ {w : ℂ | -1 < w.re ∧ 0 < sgn * w.im} :=
    (convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_gt hlin 0)
  have hopen : IsOpen {w : ℂ | -1 < w.re ∧ 0 < sgn * w.im} :=
    (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_im))
  have himne : ∀ s ∈ {w : ℂ | -1 < w.re ∧ 0 < sgn * w.im}, s.im ≠ 0 := fun s hs h => by
    simp only [mem_setOf_eq, h, mul_zero, lt_irrefl] at hs; exact hs.2
  have hz0 : (2 + sgn * I : ℂ) ∈ {w : ℂ | -1 < w.re ∧ 0 < sgn * w.im} := by
    rcases hsgn with rfl | rfl <;> norm_num
  refine Bfn1_eqOn_of _ hopen hconv.isPreconnected (fun s hs => ⟨hs.1, fun h => himne s hs
    (by rw [h]; simp), fun h => himne s hs (by rw [h]; simp)⟩) _ hz0
    (Bfn1_eventuallyEq_of_re_pos _ (by simp) fun h => ?_)
  have := congrArg Complex.im h
  rcases hsgn with rfl | rfl <;> simp at this

/-- **The Euler–Maclaurin continuation is the functional-equation continuation**:
`Bfn1 s = (s − 1)·ζ(s)` (`ζ = TDLean.FE.zetaFE`) for `Re s > −1`, `s ∉ {0, 1}`. -/
theorem Bfn1_eq_zetaFE (s : ℂ) (hs : -1 < s.re) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    Bfn1 s = (s - 1) * TDLean.FE.zetaFE s := by
  change Bfn1 s = BzFE s
  rcases lt_trichotomy s.im 0 with him | him | him
  · exact Bfn1_eqOn_half (-1) (Or.inr rfl) ⟨hs, by linarith⟩
  · rcases lt_or_ge 0 s.re with hre | hre
    · exact Bfn1_eq_BzFE_of_re_pos s hre h1
    have hre' : s.re < 0 := by
      rcases hre.lt_or_eq with h | h
      · exact h
      · exact absurd (Complex.ext (by simpa using h) (by simpa using him)) h0
    -- the strip `−1 < Re < 0`, reached from the upper half
    set S : Set ℂ := {w : ℂ | -1 < w.re ∧ w.re < 0}
    have hconv : Convex ℝ S :=
      (convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_re_lt 0)
    have hopen : IsOpen S :=
      (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
    have hsub : ∀ w ∈ S, -1 < w.re ∧ w ≠ 0 ∧ w ≠ 1 := fun w (hw : -1 < w.re ∧ w.re < 0) =>
      ⟨hw.1, fun h => by have := hw.2; rw [h] at this; simp at this,
        fun h => by have := hw.2; rw [h] at this; norm_num at this⟩
    set z0 : ℂ := s.re + I
    have hz0S : z0 ∈ S := by simp [S, z0, hs, hre']
    have hU : IsOpen {w : ℂ | -1 < w.re ∧ 0 < (1 : ℝ) * w.im} :=
      (isOpen_lt continuous_const continuous_re).inter
        (isOpen_lt continuous_const (continuous_const.mul continuous_im))
    have hz0U : z0 ∈ {w : ℂ | -1 < w.re ∧ 0 < (1 : ℝ) * w.im} := by simp [z0, hs]
    have hev : Bfn1 =ᶠ[𝓝 z0] BzFE := by
      filter_upwards [hU.mem_nhds hz0U] with w hw
      exact Bfn1_eqOn_half 1 (Or.inl rfl) hw
    exact Bfn1_eqOn_of S hopen hconv.isPreconnected hsub z0 hz0S hev ⟨hs, hre'⟩
  · exact Bfn1_eqOn_half 1 (Or.inl rfl) ⟨hs, by linarith⟩

/-- **`Bfn1 0 = ½`**, i.e. `−ζ(0) = ½`: the Euler–Maclaurin continuation recovers `ζ(0) = −½`
(`ZetaZero.tendsto_zetaFE_zero`) as an honest value of a holomorphic function. -/
theorem Bfn1_zero : Bfn1 0 = 1 / 2 := by
  have hc : Tendsto Bfn1 (𝓝[≠] 0) (𝓝 (Bfn1 0)) :=
    ((Bfn1_differentiableOn 0 (by simp)).differentiableAt
      (isOpen_halfplane.mem_nhds (by simp))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hz : Tendsto (fun s => (s - 1) * TDLean.FE.zetaFE s) (𝓝[≠] 0)
      (𝓝 ((0 - 1) * (-(1 / 2)))) :=
    ((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).mul ZetaZero.tendsto_zetaFE_zero
  have hev : Bfn1 =ᶠ[𝓝[≠] (0 : ℂ)] fun s => (s - 1) * TDLean.FE.zetaFE s := by
    have hball : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ < 1 :=
      nhdsWithin_le_nhds ((continuous_norm.tendsto (0 : ℂ)).eventually
        (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1)))
    filter_upwards [hball, self_mem_nhdsWithin] with s hs hs0
    have hre : -1 < s.re := by
      have := Complex.abs_re_le_norm s; linarith [neg_abs_le s.re]
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
    exact Bfn1_eq_zetaFE s hre hs0 hs1
  have := tendsto_nhds_unique hc (hz.congr' hev.symm)
  rw [this]; norm_num

end TDLean.Spectral.ZetaEMExtHolo
