/-
  TDLean.Audit.BridgeBSD41 -- **rank-2 BSD at `y² = x³ − 1681x`, classical assembly**.

  The tower's `Λ = MCx.Lam41 c41 c41_bd` (`Millennium/BSD41ThetaGlue`, choice-free) is entire,
  `Λ(2 − w) = Λ(w)`, and `Λ(w) = e^{−w(lB − log 41)} Γ(w) Σ c41(n) n^{−w}` on `Re w ≥ 3 + 1/(j+1)`.
  Through `toC : Cx → ℂ`:

  * `Lcl z = toC (Λ (ofC z))` is entire with `Lcl (2 − z) = Lcl z`; **`Lcl_one : Lcl 1 = 0`**
    (`BridgeBSD41Zero.toC_Lam41_one`, from the theta functional equation) and
    **`deriv_Lcl_one : deriv Lcl 1 = 0`** (symmetry);
  * `F41 s = Lcl s · e^{s(lB − log 41)} / Γ(s)` is entire and **`F41_eq_L`**: `F41 = BSD.L CF.W41`
    on `Re s > 3/2`;
  * `hasDerivAt_of_hasDerivOnD_loc`: the tower-derivative bridge of `BridgeBSD800`, needing the
    function to respect `toC` only on the open disk;
  * **`hasDerivAt_deriv_Lcl_of`**: tower derivatives `G₁ = Λ′`, `G₂ = Λ″` on `Ball S` (`S > 1`)
    give `HasDerivAt (deriv Lcl) (toC (G₂ 1)) 1`;
  * **`analyticOrderAt_F41_of`**: a nonzero second derivative gives `analyticOrderAt F41 1 = 2`;
  * **`BSD_W41_of`**, **`BSD_E41_of`**: rank-2 BSD for `y² = x³ − 1681x`, given the tower's
    `Λ′`, `Λ″` and the certificate `Re Λ″(1) ≥ 1/(k+1)`.

  Classical (Audit only).
-/
import TDLean.Audit.BridgeBSD41Zero
import TDLean.Millennium.BSD41RankBridge

namespace TDLean.Audit.BridgeBSD41

open TDLean.Constructive TDLean.Audit.BridgeCx TDLean.Audit.BridgeBSD800 Filter Topology
open TDLean.Millennium.BSD

/-! ## Tower derivatives, respecting `toC` only on the open disk -/

/-- **A tower derivative is a mathlib derivative at any tower point of the open disk**, for a
function that respects `toC` on the open disk. -/
theorem hasDerivAt_of_hasDerivOnD_loc {S : ℕ} {f : Cx → Cx}
    (hf : ∀ z w, |(toC z).re| + |(toC z).im| < S → toC z = toC w → toC (f z) = toC (f w))
    {G : (z : Cx) → Cx.Ball S z → Cx} {ω : ℕ → ℕ}
    (hd : Cx.HasDerivOnD (Cx.Ball S) (fun w _ => f w) G ω) {w₀ : Cx} (hw₀ : Cx.Ball S w₀)
    (hz : |(toC w₀).re| + |(toC w₀).im| < S) :
    HasDerivAt (fun z => toC (f (ofC z))) (toC (G w₀ hw₀)) (toC w₀) := by
  set z₀ := toC w₀
  set g' := toC (G w₀ hw₀)
  have hw0 : toC (f (ofC z₀)) = toC (f w₀) :=
    hf _ _ (by rw [toC_ofC]; exact hz) (toC_ofC _)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hc)
  set r : ℝ := min ((S - (|z₀.re| + |z₀.im|)) / 2) (1 / ((ω k : ℝ) + 1) / 2)
  have hr : 0 < r := lt_min (by linarith) (by positivity)
  refine Metric.eventually_nhds_iff.2 ⟨r, hr, fun {h} hh => ?_⟩
  rw [dist_zero_right] at hh
  have hh1 : ‖h‖ < (S - (|z₀.re| + |z₀.im|)) / 2 := lt_of_lt_of_le hh (min_le_left _ _)
  have hh2 : ‖h‖ < 1 / ((ω k : ℝ) + 1) / 2 := lt_of_lt_of_le hh (min_le_right _ _)
  have hl := l1_le_two_norm h
  have hl1 : |(z₀ + h).re| + |(z₀ + h).im| < S := by
    have := l1_add_le z₀ h; linarith
  set hC : Cx := ofC (z₀ + h) + -w₀
  have ehC : toC hC = h := by rw [toC_sub, toC_ofC]; ring
  have hsum : Cx.Eqv (w₀ + hC) (ofC (z₀ + h)) := by
    rw [cx_eqv_iff, toC_add, ehC, toC_ofC]
  have hb : Cx.Ball S (w₀ + hC) := by
    rw [ball_iff, toC_add, ehC]; exact hl1.le
  have hsm : R.Le (Cx.norm hC) (R.ofQ (Q.invSucc (ω k))) := by
    rw [le_iff, toReal_norm, toReal_ofQ, qR_invSucc, ehC]; linarith
  have e := le_iff.1 (hd k w₀ hC hw₀ hb hsm)
  rw [toReal_norm, toReal_mul, toReal_ofQ, qR_invSucc, toReal_norm, ehC] at e
  have e2 : toC (f (w₀ + hC) + -f w₀ + -(G w₀ hw₀ * hC)) =
      toC (f (ofC (z₀ + h))) - toC (f (ofC z₀)) - h • g' := by
    rw [toC_add, toC_add, toC_neg, toC_neg, toC_mul, ehC,
      hf _ _ (by rw [toC_add, ehC]; exact hl1) (cx_eqv_iff.1 hsum), smul_eq_mul, hw0]
    ring
  rw [e2] at e
  have hn := Complex.norm_le_abs_re_add_abs_im
    (toC (f (ofC (z₀ + h))) - toC (f (ofC z₀)) - h • g')
  have hk0 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  calc _ ≤ _ := hn
    _ ≤ 1 / ((k : ℝ) + 1) * (|h.re| + |h.im|) := e
    _ ≤ 1 / ((k : ℝ) + 1) * (2 * ‖h‖) := mul_le_mul_of_nonneg_left hl hk0
    _ ≤ c / 2 * (2 * ‖h‖) := mul_le_mul_of_nonneg_right hk.le (by positivity)
    _ = c * ‖h‖ := by ring

/-! ## The classical completed `L`-function -/

/-- `Λ` read on `ℂ`. -/
noncomputable def Lcl (z : ℂ) : ℂ := toC (Lam (ofC z))

theorem differentiable_Lcl : Differentiable ℂ Lcl :=
  differentiable_of_holo Lam_respects MCx.L_W41_continuation.1

theorem Lcl_toC (w : Cx) : Lcl (toC w) = toC (Lam w) :=
  toC_respects (Lam_respects _ _ (cx_eqv_iff.2 (toC_ofC _)))

/-- `Λ(2 − z) = Λ(z)` on `ℂ` (root number `+1`). -/
theorem Lcl_symm (z : ℂ) : Lcl (2 - z) = Lcl z := by
  have h := toC_respects (MCx.L_W41_continuation.2.1 (ofC z))
  rw [← Lcl_toC, toC_sub, toC_two, toC_ofC] at h
  exact h

/-- **`Λ(1) = 0`.** -/
theorem Lcl_one : Lcl 1 = 0 := by
  rw [← BridgeBSDCx.toC_oneB, Lcl_toC, toC_Lam41_one]

/-- **`Λ′(1) = 0`** (symmetry). -/
theorem deriv_Lcl_one : deriv Lcl 1 = 0 := by
  have hL : HasDerivAt Lcl (deriv Lcl 1) ((fun z : ℂ => 2 - z) 1) := by
    rw [show (fun z : ℂ => 2 - z) 1 = 1 by norm_num]
    exact (differentiable_Lcl 1).hasDerivAt
  have hc := hL.comp (1 : ℂ) ((hasDerivAt_id (1 : ℂ)).const_sub 2)
  have e : (Lcl ∘ fun z : ℂ => 2 - z) = Lcl := funext fun z => Lcl_symm z
  rw [e] at hc
  have := hc.unique (differentiable_Lcl 1).hasDerivAt
  linear_combination -this / 2

/-- `lB − log 41`, so that `e^{−s κ} = (√53792/2π)^s`. -/
noncomputable def kappa41 : ℝ := toReal MCx.lB - Real.log 41

/-- **The classical continuation**: `F(s) = Λ(s) · (2π/√53792)^s / Γ(s)`. -/
noncomputable def F41 (s : ℂ) : ℂ := Lcl s * Complex.exp (s * kappa41) * (Complex.Gamma s)⁻¹

theorem differentiable_F41 : Differentiable ℂ F41 :=
  (differentiable_Lcl.mul (Complex.differentiable_exp.comp
    (differentiable_id.mul (differentiable_const _)))).mul Complex.differentiable_one_div_Gamma

/-! ## The Dirichlet series -/

theorem toC_term41 (s : Cx) (m : ℕ) :
    toC (Cx.ofZ (MCx.c41 (m + 1)) * Cx.npow s m) =
      LSeries.term (fun n => (an CF.W41 n : ℂ)) (toC s) (m + 1) := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m), toC_mul, toC_ofZ, toC_npow,
    c41_eq (Nat.succ_pos m), div_eq_mul_inv, Complex.cpow_neg]
  push_cast; rfl

/-- **The tower's `Σ c41(n) n^{−w}` is `BSD.L CF.W41`.** -/
theorem toC_LB41 {j : ℕ} {s : Cx} (hσ : MCx.SigB j s) :
    toC (MCx.LB MCx.c41 MCx.c41_bd hσ) = L CF.W41 (toC s) := by
  set f : ℕ → ℂ := LSeries.term (fun n => (an CF.W41 n : ℂ)) (toC s)
  have h1 := tendsto_dLim (MCx.npowB_dbound MCx.c41_bd hσ)
  have hsum : Summable (fun n => f (n + 1)) := by
    have := summable_of_dbound (MCx.npowB_dbound MCx.c41_bd hσ)
    simpa only [toC_term41] using this
  have hL : L CF.W41 (toC s) = ∑' n, f (n + 1) := by
    unfold L LSeries
    change ∑' n, f n = _
    rw [Summable.tsum_eq_zero_add ((summable_nat_add_iff 1).mp hsum)]
    simp [f, LSeries.term_zero]
  have h2 : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), f (n + 1)) atTop
      (𝓝 (∑' n, f (n + 1))) :=
    (tendsto_add_atTop_iff_nat 1).mpr hsum.hasSum.tendsto_sum_nat
  simp only [toC_term41] at h1
  rw [hL]
  exact tendsto_nhds_unique h1 h2

/-! ## `F = L` on `Re s > 3/2` -/

theorem exp_kappa41 (z : ℂ) :
    Complex.exp (-(z * (toReal (MCx.lB + -R.lnat 40) : ℂ))) * Complex.exp (z * kappa41) = 1 := by
  rw [← Complex.exp_add, toReal_add, toReal_neg, toReal_lnat, kappa41, ← Complex.exp_zero]
  have h41 : ((40 : ℕ) : ℝ) + 1 = 41 := by norm_num
  rw [h41]; congr 1; push_cast; ring

theorem F41_eq_of_re {z : ℂ} (hz : 4 < z.re) : F41 z = L CF.W41 z := by
  obtain ⟨S, hS⟩ := exists_nat_ge (|z.re| + |z.im|)
  have hS' : R.Le (Cx.norm (ofC z)) (R.ofQ (mq S)) := ball_iff.2 (by rw [toC_ofC]; exact hS)
  have hre : toReal (ofC z).re = z.re := congrArg Complex.re (toC_ofC z)
  have hσ : MCx.SigB 0 (ofC z) := by
    show R.Le (R.ofQ (mq 3 + Q.invSucc 0)) (ofC z).re
    rw [le_iff, toReal_ofQ, qR_add, qR_mq', qR_invSucc, hre]; push_cast; linarith
  have h := toC_respects (MCx.L_W41_continuation.2.2 hσ hS')
  rw [toC_mul, toC_mul, toC_exp, toC_neg, toC_mul, toC_ofR, toC_ofC, toC_Gam, toC_ofC, toC_LB41,
    toC_ofC] at h
  have hG : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  unfold F41 Lcl
  rw [h]
  have e : Complex.exp (-(z * (toReal (MCx.lB + -R.lnat 40) : ℂ))) * Complex.Gamma z *
      L CF.W41 z * Complex.exp (z * kappa41) * (Complex.Gamma z)⁻¹ =
      (Complex.exp (-(z * (toReal (MCx.lB + -R.lnat 40) : ℂ))) * Complex.exp (z * kappa41)) *
        L CF.W41 z * (Complex.Gamma z * (Complex.Gamma z)⁻¹) := by ring
  rw [e, exp_kappa41, mul_inv_cancel₀ hG, one_mul, mul_one]

/-- **`F41 = BSD.L CF.W41` on `Re s > 3/2`.** -/
theorem F41_eq_L {s : ℂ} (hs : 3 / 2 < s.re) : F41 s = L CF.W41 s := by
  have hU : F41 =ᶠ[𝓝 (5 : ℂ)] L CF.W41 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (4 : ℝ) < (5 : ℂ).re by norm_num)] with z hz
    exact F41_eq_of_re hz
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ => differentiable_F41.analyticAt z) (L_analyticOnNhd CF.W41)
    (convex_halfSpace_re_gt (3 / 2 : ℝ)).isPreconnected
    (show (3 / 2 : ℝ) < (5 : ℂ).re by norm_num) hU hs

/-! ## The second derivative from the tower -/

section Deriv

variable {S : ℕ} {G₁ G₂ : Cx → Cx} {ω₁ ω₂ : ℕ → ℕ}

theorem deriv_Lcl_eq (hd₁ : Cx.HasDerivOnD (Cx.Ball S) (fun w _ => Lam w) (fun w _ => G₁ w) ω₁)
    {w : Cx} (hw : |(toC w).re| + |(toC w).im| < S) : deriv Lcl (toC w) = toC (G₁ w) :=
  (hasDerivAt_of_hasDerivOnD_at Lam_respects hd₁ (ball_iff.2 hw.le) hw).deriv

theorem l1_one : |(1 : ℂ).re| + |(1 : ℂ).im| = 1 := by simp

/-- **Tower derivatives `Λ′ = G₁`, `Λ″ = G₂` give the mathlib second derivative at `1`.** -/
theorem hasDerivAt_deriv_Lcl_of
    (hd₁ : Cx.HasDerivOnD (Cx.Ball S) (fun w _ => Lam w) (fun w _ => G₁ w) ω₁)
    (hd₂ : Cx.HasDerivOnD (Cx.Ball S) (fun w _ => G₁ w) (fun w _ => G₂ w) ω₂) (hS : 1 < S) :
    HasDerivAt (deriv Lcl) (toC (G₂ MCx.oneB)) 1 := by
  have h1 : |(toC MCx.oneB).re| + |(toC MCx.oneB).im| < S := by
    rw [BridgeBSDCx.toC_oneB, l1_one]; exact_mod_cast hS
  have hf : ∀ z w, |(toC z).re| + |(toC z).im| < S → toC z = toC w →
      toC (G₁ z) = toC (G₁ w) := fun z w hz hzw => by
    have hw : |(toC w).re| + |(toC w).im| < S := hzw ▸ hz
    rw [← deriv_Lcl_eq hd₁ hz, ← deriv_Lcl_eq hd₁ hw, hzw]
  have h := hasDerivAt_of_hasDerivOnD_loc hf hd₂ (ball_iff.2 h1.le) h1
  rw [BridgeBSDCx.toC_oneB] at h
  refine h.congr_of_eventuallyEq ?_
  have hO : IsOpen {z : ℂ | |z.re| + |z.im| < S} :=
    isOpen_lt ((continuous_abs.comp Complex.continuous_re).add
      (continuous_abs.comp Complex.continuous_im)) continuous_const
  have h1' : (1 : ℂ) ∈ {z : ℂ | |z.re| + |z.im| < S} := by
    show |(1 : ℂ).re| + |(1 : ℂ).im| < S
    rw [l1_one]; exact_mod_cast hS
  filter_upwards [hO.mem_nhds h1'] with z hz
  have hz' : |(toC (ofC z)).re| + |(toC (ofC z)).im| < S := by rw [toC_ofC]; exact hz
  have := deriv_Lcl_eq hd₁ hz'
  rw [toC_ofC] at this
  exact this

end Deriv

/-! ## The order of vanishing at `s = 1` -/

/-- **`Λ` vanishes to order exactly `2` at `1`**, given a nonzero second derivative. -/
theorem analyticOrderAt_Lcl_of {D : ℂ} (h2 : HasDerivAt (deriv Lcl) D 1) (hD : D ≠ 0) :
    analyticOrderAt Lcl 1 = 2 := by
  have hA : AnalyticAt ℂ Lcl 1 := differentiable_Lcl.analyticAt 1
  have hle : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt Lcl 1 := by
    refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hA).2 fun i hi => ?_
    interval_cases i
    · simpa using Lcl_one
    · simpa [iteratedDeriv_one] using deriv_Lcl_one
  have hnot : ¬ ((3 : ℕ) : ℕ∞) ≤ analyticOrderAt Lcl 1 := by
    intro h
    have := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hA).1 h 2 (by norm_num)
    rw [iteratedDeriv_succ, iteratedDeriv_one, h2.deriv] at this
    exact hD this
  generalize analyticOrderAt Lcl 1 = r at hle hnot
  induction r using ENat.recTopCoe with
  | top => exact absurd le_top hnot
  | coe n =>
    have h1 : 2 ≤ n := ENat.coe_le_coe.1 (show ((2 : ℕ) : ℕ∞) ≤ (n : ℕ∞) from hle)
    have h2 : ¬ 3 ≤ n := fun h => hnot (show ((3 : ℕ) : ℕ∞) ≤ (n : ℕ∞) from ENat.coe_le_coe.2 h)
    obtain rfl : n = 2 := by omega
    rfl

theorem analyticOrderAt_F41_of {D : ℂ} (h2 : HasDerivAt (deriv Lcl) D 1) (hD : D ≠ 0) :
    analyticOrderAt F41 1 = 2 := by
  set g : ℂ → ℂ := fun s => Complex.exp (s * kappa41) * (Complex.Gamma s)⁻¹
  have hg : Differentiable ℂ g := (Complex.differentiable_exp.comp
    (differentiable_id.mul (differentiable_const _))).mul Complex.differentiable_one_div_Gamma
  have hF : F41 = Lcl * g := by funext s; simp only [F41, g, Pi.mul_apply, mul_assoc]
  have hg1 : g 1 ≠ 0 := by
    simp only [g, Complex.Gamma_one, inv_one, mul_one, one_mul]; exact Complex.exp_ne_zero _
  have hg0 : analyticOrderAt g 1 = 0 := ((hg.analyticAt 1).analyticOrderAt_eq_zero).2 hg1
  rw [hF, analyticOrderAt_mul (differentiable_Lcl.analyticAt 1) (hg.analyticAt 1),
    analyticOrderAt_Lcl_of h2 hD, hg0, add_zero]

/-! ## BSD -/

theorem W41_eq : W41 = CF.W41 := rfl

theorem rank_E41 : Module.rank ℤ E41.toAffine.Point = ((2 : ℕ) : Cardinal) := by
  rw [E41_rank]; norm_num

/-- **Rank-2 BSD at `y² = x³ − 1681x`, given a nonzero (mathlib) second derivative of `Λ` at `1`.** -/
theorem BSD_W41_of_hasDerivAt {D : ℂ} (h2 : HasDerivAt (deriv Lcl) D 1) (hD : D ≠ 0) :
    BSDAt CF.W41 E41 :=
  ⟨F41, differentiable_F41, fun _ hs => F41_eq_L hs, 2, rank_E41,
    by rw [analyticOrderAt_F41_of h2 hD]; rfl⟩

/-- **Rank-2 BSD at `y² = x³ − 1681x`**, given the tower's `Λ′ = G₁`, `Λ″ = G₂` on `Ball S`
(`S > 1`) and the certificate `Re Λ″(1) ≥ 1/(k+1)`. -/
theorem BSD_W41_of {S k : ℕ} {G₁ G₂ : Cx → Cx} {ω₁ ω₂ : ℕ → ℕ}
    (hd₁ : Cx.HasDerivOnD (Cx.Ball S) (fun w _ => MCx.Lam41 MCx.c41 MCx.c41_bd w)
      (fun w _ => G₁ w) ω₁)
    (hd₂ : Cx.HasDerivOnD (Cx.Ball S) (fun w _ => G₁ w) (fun w _ => G₂ w) ω₂) (hS : 1 < S)
    (hre : R.Le (R.ofQ (Q.invSucc k)) (G₂ MCx.oneB).re) : BSDAt CF.W41 E41 := by
  refine BSD_W41_of_hasDerivAt (hasDerivAt_deriv_Lcl_of hd₁ hd₂ hS) fun h0 => ?_
  have h := le_iff.1 hre
  rw [toReal_ofQ, qR_invSucc] at h
  have h' : toReal (G₂ MCx.oneB).re = (toC (G₂ MCx.oneB)).re := rfl
  rw [h', h0, Complex.zero_re] at h
  have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  linarith

/-- **The Birch and Swinnerton-Dyer conjecture for `y² = x³ − 1681x`** (rank `2`), given the
tower's `Λ′`, `Λ″` and the certificate `Re Λ″(1) ≥ 1/(k+1)`. -/
theorem BSD_E41_of {S k : ℕ} {G₁ G₂ : Cx → Cx} {ω₁ ω₂ : ℕ → ℕ}
    (hd₁ : Cx.HasDerivOnD (Cx.Ball S) (fun w _ => MCx.Lam41 MCx.c41 MCx.c41_bd w)
      (fun w _ => G₁ w) ω₁)
    (hd₂ : Cx.HasDerivOnD (Cx.Ball S) (fun w _ => G₁ w) (fun w _ => G₂ w) ω₂) (hS : 1 < S)
    (hre : R.Le (R.ofQ (Q.invSucc k)) (G₂ MCx.oneB).re) :
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W E41 ∧ BSDAt W E41 :=
  ⟨CF.W41, W41_eq ▸ W41_minimal, BSD_W41_of hd₁ hd₂ hS hre⟩

end TDLean.Audit.BridgeBSD41

/-- info: 'TDLean.Audit.BridgeBSD41.F41_eq_L' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSD41.F41_eq_L

/-- info: 'TDLean.Audit.BridgeBSD41.analyticOrderAt_F41_of' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSD41.analyticOrderAt_F41_of

/-- info: 'TDLean.Audit.BridgeBSD41.BSD_W41_of' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSD41.BSD_W41_of

/-- info: 'TDLean.Audit.BridgeBSD41.BSD_E41_of' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSD41.BSD_E41_of
