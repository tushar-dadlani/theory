import TDLean.Millennium.BSDRVZQ1
import TDLean.Constructive.CxIntDom

/-!
# Route T, M1, piece (b5), part 3b: **B3, the real row integral**, choice-free

For `0 < c < N = P + 1` the real row on the box `[−M, M]` is `R₀(t) = Σ_m φ_m β_m f_{0, β_m}(clamp_M t)` (`rz0`), and
`rpE(0, t) Ocl41 P c t = (1/N) R₀(t)` for `|t| ≤ M` (`rz_row`). With the regularised rows
`R_K = Σ_m φ_m β_m f_{α_K, β_m}` (`rzR`, the row `j = 0` of `BSDRVZP4.rsRow`, `α_K = N/(K+1)`):

* `R_K = e^{−πα_K²eᵗ} R₀` (`rzR_eq`), so `‖R₀ − R_K‖ ≤ 4K_M α_K² F` (`rz_diff_pt`, `BSDRVZQ1.rz_maj`) and
  `‖∫R₀ − ∫R_K‖ ≤ 8N K_M α_K²` (`rz_int_diff`);
* `∫_{−M}^{M} R_K → Σ_m φ_m e^{−2πα_Kβ_m}` (`BSDRVZP4.rsRow_lim`), the Abel sum of `BSDRVZR2` (`rz_rsI`);
* the Abel sums tend to `V₀ = rrV0` (`BSDRVZR2.rr_abel`).

Hence **`rz_lim`**: `‖∫_{−M}^{M} R₀ − V₀‖ ≤ 1/(k+1)` for `M ≥ M₀(k)`, i.e. `∫_ℝ rpE(0,·) Ocl41 P c = V₀/N`,
with `π V₀ = rcCot(c/N)` (`rr_V0_cot`), i.e. `V₀ = cot(πc/N)`. No Cauchy argument: the value is known.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-! ## 1. The row `y = 0` on the box, and its regularisations -/

/-- The phases of the real row (the same for every row index). -/
abbrev rzφ (P c : Nat) : Nat → Nat → Cx := fun _ m => rpPh P c m

theorem rzφ_bd (P c : Nat) : ∀ j m, R.Le (norm (rzφ P c j m)) (R.ofQ (mq 4)) := fun _ m => rpPh_bd P c m

/-- The height `0`. -/
abbrev rzα0 : Nat → R := fun _ => R.ofQ 0

theorem rzα0_bd : ∀ j, R.Le (R.abs (rzα0 j)) (R.ofQ (mq (0 * (j + 1)))) := fun j =>
  R.le_of_eqv_of_le (R.abs_of_nonneg (R.le_refl _)) (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .const (mq (0 * (j + 1)))) fun v => by rkq))

/-- **The term** `φ_m β_m f_{0, β_m}(clamp_M t)` of the real row. -/
abbrev rzT (P c M m : Nat) (t : R) : Cx := rsT P rzα0 (rzφ P c) 0 M m t

/-- The box constant of the real row. -/
abbrev rzKB (P M : Nat) : Nat := eB M * (4 * rkKa P M)

/-- **Domination on the box** (`rk_box` without the row factor): `β_m f_{0, β_m}(s) ≤ K_B (m+1)^{−2}`, `|s| ≤ M`. -/
theorem rz_box (P m : Nat) {M : Nat} {s : R} (hs : R.Le (R.abs s) (R.ofQ (mq M))) :
    R.Le (rpB P m * rkf (R.ofQ 0) (rpB P m) s) (R.ofQ (mq (rzKB P M)) * rvrp m) := by
  have hb' := exp_two_bounds (R.le_of_eqv_of_le (TDLean.Constructive.R.abs_neg_eqv s) hs)
  have bh : R.Le (R.exp (-(rkh * s))) (R.ofQ (mq (eB M))) := rv_exp_le (rv_neg_bd (rv_half_bd hs))
  have yb : R.Le (R.ofQ (mq ((m + 1) * (m + 1)) * (invSucc P * invSucc P * invSucc (eB M))))
      (R.pi * (rpB P m * rpB P m * R.exp (-s))) := by
    have h3 := R.mul_le_mul_left' (R.mul_nonneg (rpB_nn P m) (rpB_nn P m)) hb'.1
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h3 (rv_le_pi_mul (R.mul_nonneg (R.mul_nonneg (rpB_nn P m) (rpB_nn P m)) (R.exp_nonneg _))))
    unfold rpB
    exact RE.eqv [] (e1 := .const (mq ((m + 1) * (m + 1)) * (invSucc P * invSucc P * invSucc (eB M))))
      (e2 := .mul (.mul (.const (mq (m + 1) * invSucc P)) (.const (mq (m + 1) * invSucc P))) (.const (invSucc (eB M)))) fun v => by rkq
  have gb := rk_gdec (rk_q3_nn P P (eB M)) (rk_q3 P P (eB M)) yb
  have bb : R.Le (rpB P m * R.exp (-(R.pi * (rpB P m * rpB P m * R.exp (-s))))) (R.ofQ (mq (4 * rkKa P M)) * rvrp m) := by
    have q1 : R.Le (rpB P m * (R.ofQ (mq (m + 1)) * R.ofQ (mq (m + 1))))
        (R.ofQ (mq ((m + 1) * (m + 1))) * R.ofQ (mq ((m + 1) * (m + 1)))) := rz_b3 P m
    have q2 := R.le_trans (R.mul_le_mul_left' (R.exp_nonneg (-(R.pi * (rpB P m * rpB P m * R.exp (-s))))) q1) gb
    refine rv_div_rp (R.le_trans (R.le_of_eqv ?_) q2)
    exact RE.eqv [rpB P m, R.exp (-(R.pi * (rpB P m * rpB P m * R.exp (-s)))), R.ofQ (mq (m + 1))]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.mul (.var 2) (.var 2)))) fun v => by rkq
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (rz_f0 _ s)) ?_))
    (R.le_trans (rmul_le2 bh bb (rv_mq_nn _) (R.mul_nonneg (rpB_nn P m) (R.exp_nonneg _))) (R.le_of_eqv ?_))
  · exact RE.eqv [rpB P m, R.exp (-(rkh * s)), R.exp (-(R.pi * (rpB P m * rpB P m * R.exp (-s))))]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun v => by rkq
  · exact RE.eqv [rvrp m] (e1 := .mul (.const (mq (eB M))) (.mul (.const (mq (4 * rkKa P M))) (.var 0)))
      (e2 := .mul (.const (mq (rzKB P M))) (.var 0)) fun v => by rkq

/-- The term as a `BSDRVZP1.rpT` term. -/
theorem rzT_eq (P c M m : Nat) (t : R) : Eqv (rzT P c M m t) (rpT P c (R.ofQ 0) (clM M t) m) := by
  unfold rzT rsT rpT
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (eqv_symm (ofR_mul' _ _)))
  exact CE.eqv [rpPh P c m, ofR (rpB P m), ofR (rkf (R.ofQ 0) (rpB P m) (clM M t))]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering)

theorem rzT_bd (P c M m : Nat) (t : R) : R.Le (norm (rzT P c M m t)) (R.ofQ (mq (4 * rzKB P M)) * rvrp m) := by
  refine R.le_of_eqv_of_le (norm_respects (rzT_eq P c M m t)) ?_
  unfold rpT
  refine R.le_trans (norm_mul_le_of (rpPh_bd P c m)) (R.le_trans (R.mul_le_mul_left' (rv_mq_nn 4)
    (rz_norm_ofR (R.mul_nonneg (rpB_nn P m) (rkf_nonneg _ _ _)) (rz_box P m (clM_abs M t)))) (R.le_of_eqv ?_))
  exact RE.eqv [rvrp m] (e1 := .mul (.const (mq 4)) (.mul (.const (mq (rzKB P M))) (.var 0)))
    (e2 := .mul (.const (mq (4 * rzKB P M))) (.var 0)) fun v => by rkq

theorem rzT_db (P c M : Nat) (t : R) : DBound (fun m => rzT P c M m t) (4 * rzKB P M) 0 := fun m => rzT_bd P c M m t

/-- **The real row on the box** `[−M, M]`: `R₀(t) = Σ_m φ_m β_m f_{0, β_m}(clamp_M t)`. -/
def rz0 (P c M : Nat) (t : R) : Cx :=
  sdG (F := fun M m t => rzT P c M m t) (KD := fun M => 4 * rzKB P M) (fun M t => rzT_db P c M t) M t

/-- The modulus of `R₀` on `[−M, M]`. -/
abbrev rzω (P M : Nat) : Nat → Nat := fun k => ωDS (rsω P 0 0 0 M) (dμ (4 * rzKB P M) 0 (6 * k + 5)) (3 * k + 2)

theorem rz0_uci (P c M : Nat) : UCI (rz0 P c M) M (rzω P M) :=
  sdG_uci (F := fun M m t => rzT P c M m t) (KD := fun M => 4 * rzKB P M) (fun M t => rzT_db P c M t)
    (ω := fun M m => rsω P 0 0 0 M m) (fun M m => rsT_uci (E := P) (D := 0) (U := 0) (α := rzα0) (φ := rzφ P c) rzα0_bd (rzφ_bd P c) 0 M m) M

/-- `R₀(t)` is the dual series of `BSDRVZP1.rp_row` at `clamp_M t`. -/
theorem rz0_eq (P c M : Nat) (t : R) :
    Eqv (rz0 P c M t) (dLim (rpT P c (R.ofQ 0) (clM M t)) (dbound_of_eqv (rzT_db P c M t) fun m => eqv_symm (rzT_eq P c M m t))) := by
  unfold rz0 sdG
  exact dLim_congr _ _ fun m => rzT_eq P c M m t

/-- **The real row is the class integrand**: `eᵗ Ocl(c, t) = N R₀(t)/N²`, i.e. `rpE(0,t) Ocl41 P c t = (1/N) R₀(t)`, `|t| ≤ M`. -/
theorem rz_row (P c : Nat) (hc : c < P + 1) (M : Nat) {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq M))) :
    Eqv (ofR (rpE (R.ofQ 0) t) * Ocl41 P c t) (ofR (R.ofQ (invSucc P)) * rz0 P c M t) := by
  have e := clM_fix ht
  have hT : DBound (rpT P c (R.ofQ 0) t) (4 * rzKB P M) 0 :=
    dbound_of_eqv (rzT_db P c M t) fun m => eqv_symm (eqv_trans (rzT_eq P c M m t)
      (mul_respects (eqv_refl _) (ofR_respects' (R.mul_respects (R.eqv_refl _) (rkf_resp _ _ e)))))
  refine eqv_trans (rp_row P c hc (R.ofQ 0) t hT) (mul_respects (eqv_refl _) ?_)
  unfold rz0 sdG
  exact dLim_congr _ _ fun m => eqv_symm (eqv_trans (rzT_eq P c M m t)
    (mul_respects (eqv_refl _) (ofR_respects' (R.mul_respects (R.eqv_refl _) (rkf_resp _ _ e)))))

/-- The regularising heights `α_j = (j+1) α_K`, `α_K = N/(K+1)`. -/
abbrev rzα (P K : Nat) : Nat → R := fun j => R.ofQ (mq (j + 1) * (mq (P + 1) * invSucc K))

theorem rzα_lo (P K : Nat) : ∀ j, R.Le (R.ofQ (mq (j + 1) * invSucc K)) (rzα P K j) := fun j => by
  refine R.le_of_eqv_of_le (rk_ofQ_mul _ _) (R.le_of_le_of_eqv (R.mul_le_mul_left' (rv_mq_nn _) ?_) (R.eqv_symm (rk_ofQ_mul _ _)))
  refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc K)) (e2 := .mul (.const (mq 1)) (.const (invSucc K))) fun v => by rkq)
    (R.le_of_le_of_eqv (R.mul_le_mul_nonneg (rv_mq_mono (Nat.succ_pos P)) (R.ofQ_le (invSucc_nonneg K))) (R.eqv_symm (rk_ofQ_mul _ _)))

theorem rz_inv_le1 (n : Nat) : Q.Le (invSucc n) 1 := by
  unfold Q.Le invSucc; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; omega

theorem rzα_nn (P K j : Nat) : R.Le (R.ofQ 0) (rzα P K j) :=
  R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))

theorem rzα_hi (P K : Nat) : ∀ j, R.Le (R.abs (rzα P K j)) (R.ofQ (mq ((P + 1) * (j + 1)))) := fun j => by
  refine R.le_of_eqv_of_le (R.abs_of_nonneg (rzα_nn P K j)) ?_
  refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (mq (j + 1) * (mq (P + 1) * invSucc K)))
    (e2 := .mul (.mul (.const (mq (j + 1))) (.const (mq (P + 1)))) (.const (invSucc K))) fun v => by rkq)
    (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (rv_mq_nn _) (rv_mq_nn _)) (R.ofQ_le (rz_inv_le1 K))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.mul (.const (mq (j + 1))) (.const (mq (P + 1)))) (.const 1)) (e2 := .const (mq ((P + 1) * (j + 1)))) fun v => by rkq

/-- **The regularised row** `R_K(t) = Σ_m φ_m β_m f_{α_K, β_m}(clamp_M t)` (the row `j = 0` of `BSDRVZP4`). -/
abbrev rzR (P c K M : Nat) (t : R) : Cx := rsRow P (rzα_lo P K) (rzφ_bd P c) 0 M t

/-- The regularising factor `e^{−π α_K² e^{clamp t}}`. -/
abbrev rzE (P K M : Nat) (t : R) : R := R.exp (-(R.pi * (rzα P K 0 * rzα P K 0) * R.exp (clM M t)))

/-- **`R_K = e^{−πα_K²eᵗ} R₀`** (termwise `f_{α,β} = e^{−πα²eᵗ} f_{0,β}`). -/
theorem rzR_eq (P c K M : Nat) (t : R) : Eqv (rzR P c K M t) (ofR (rzE P K M t) * rz0 P c M t) := by
  have hC := DBound_cmul (ofR (rzE P K M t)) (rzT_db P c M t)
  refine eqv_trans ?_ (dLim_cmul (ofR (rzE P K M t)) (rzT_db P c M t) hC)
  unfold rzR rsRow sdG
  refine dLim_congr _ _ fun m => ?_
  unfold rsT
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (ofR_respects' (rz_fα _ _ _)) (ofR_mul' _ _))) ?_
  exact CE.eqv [rsC P (rzφ P c) 0 m, ofR (rzE P K M t), ofR (rkf (R.ofQ 0) (rpB P m) (clM M t))]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) (fun v => by cering) (fun v => by cering)

/-! ## 2. `R₀ − R_K = (1 − e^{−πα_K²eᵗ}) R₀` is `O(α_K²)` in `L¹` -/

/-- **Pointwise**: `‖R₀(t) − R_K(t)‖ ≤ 4 K_M α_K² F(t)` on the box. -/
theorem rz_diff_pt (P c K M : Nat) (hc : c < P + 1) {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq M))) :
    R.Le (norm (rz0 P c M t + -rzR P c K M t)) (R.ofQ (mq (4 * rzKM P)) * (rzα P K 0 * rzα P K 0) * rzF P t) := by
  have hαα : R.Le (R.ofQ 0) (rzα P K 0 * rzα P K 0) := R.mul_nonneg (rzα_nn P K 0) (rzα_nn P K 0)
  have hy0 : R.Le (R.ofQ 0) (R.pi * (rzα P K 0 * rzα P K 0) * R.exp (clM M t)) :=
    R.mul_nonneg (R.mul_nonneg rv_pi_nn hαα) (R.exp_nonneg _)
  have e1 : Eqv (rz0 P c M t + -rzR P c K M t) (ofR (R.ofQ 1 + -rzE P K M t) * rz0 P c M t) := by
    refine eqv_trans (add_respects (eqv_refl _) (neg_respects (rzR_eq P c K M t))) ?_
    refine eqv_trans ?_ (mul_respects (eqv_symm (rk_ofR_sub _ _)) (eqv_refl _))
    exact CE.eqv [rz0 P c M t, ofR (rzE P K M t)] (e1 := .add (.var 0) (.neg (.mul (.var 1) (.var 0))))
      (e2 := .mul (.add (.const 1) (.neg (.var 1))) (.var 0)) (fun v => by cering) (fun v => by cering)
  have hm := rz_maj P c hc (clM M t) (dbound_of_eqv (rzT_db P c M t) fun m => eqv_symm (rzT_eq P c M m t))
  have hn : R.Eqv (norm (rz0 P c M t)) (norm (dLim (rpT P c (R.ofQ 0) (clM M t))
      (dbound_of_eqv (rzT_db P c M t) fun m => eqv_symm (rzT_eq P c M m t)))) := norm_respects (rz0_eq P c M t)
  generalize norm (dLim (rpT P c (R.ofQ 0) (clM M t)) (dbound_of_eqv (rzT_db P c M t) fun m => eqv_symm (rzT_eq P c M m t))) = Nd at hm hn
  have hF : R.Eqv (rzF P (clM M t)) (rzF P t) := rkf_resp _ _ (clM_fix ht)
  refine R.le_of_eqv_of_le (norm_respects e1) (R.le_trans (norm_mul_le _ _) ?_)
  refine R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv_of_le (norm_ofR _) (rz_one_sub hy0)) (norm_nonneg _)) ?_
  refine R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) hn) (RE.eqv [R.pi * (rzα P K 0 * rzα P K 0), R.exp (clM M t), Nd]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by rkq)))
    (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg rv_pi_nn hαα) hm) (R.mul_le_mul_nonneg (R.mul_le_mul_nonneg R.pi_le_four hαα)
      (R.mul_nonneg (rv_mq_nn _) (rkf_nonneg _ _ _))))) ?_
  refine R.eqv_trans (RE.eqv [rzα P K 0 * rzα P K 0, rzF P (clM M t)] (e1 := .mul (.mul (.const 4) (.var 0)) (.mul (.const (mq (rzKM P))) (.var 1)))
    (e2 := .mul (.mul (.const (mq (4 * rzKM P))) (.var 0)) (.var 1)) fun v => by rkq) (R.mul_respects (R.eqv_refl _) hF)

theorem rz_abs_q {q : Q} {A : Nat} (h0 : Q.Le 0 q) (h : Q.Le q (mq A)) : R.Le (R.abs (R.ofQ q)) (R.ofQ (mq A)) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le h0)) (R.ofQ_le h)

theorem rz_inv_le_mq (n A : Nat) (hA : 1 ≤ A) : Q.Le (invSucc n) (mq A) :=
  Q.le_trans (rz_inv_le1 n) (by unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; omega)

/-- `∫_{−M}^{M} F ≤ 2N` (`BSDRVZK4.rkK_le`, `b ∫ f_{a,b} ≤ e^{−2πab} ≤ 1`). -/
theorem rz_F_int (P M : Nat) (hM : 1 ≤ M) {ω : Nat → Nat} (hg : UCI (fun u => ofR (rzF P u)) M ω) :
    R.Le (R.integral (rk_reUCI hg) (negmq_abs_le M) (mq_abs_le M)) (R.ofQ (mq (2 * P + 2))) := by
  have ha0 : R.Le (R.ofQ (invSucc (2 * P + 1))) rkh := R.ofQ_le (invSucc_anti (by omega))
  have ha : R.Le (R.abs rkh) (R.ofQ (mq (2 * P + 1))) := rz_abs_q (invSucc_nonneg 1) (rz_inv_le_mq 1 _ (by omega))
  have hb : R.Le (R.abs (rzb P)) (R.ofQ (mq (2 * P + 1))) := rz_abs_q (invSucc_nonneg _) (rz_inv_le_mq _ _ (by omega))
  have hK := rkK_le ha0 ha (R.le_refl _) hb hM (rk_reUCI hg)
  have hc : R.Le (R.ofQ 0) (rkc rkh (rzb P)) := by
    unfold rkc
    exact R.mul_nonneg (rv_mq_nn 2) (R.mul_nonneg rv_pi_nn (R.mul_nonneg rkh_nonneg (R.ofQ_le (invSucc_nonneg _))))
  have h1 := R.le_trans hK (rz_exp_le1 (rk_neg_nonpos hc))
  generalize R.integral (rk_reUCI hg) (negmq_abs_le M) (mq_abs_le M) = J at h1 ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [J] (e1 := .var 0) (e2 := .mul (.const (mq (2 * P + 2))) (.mul (.const (invSucc (2 * P + 1))) (.var 0)))
    fun v => by rkq)) (R.le_trans (R.mul_le_mul_left' (rv_mq_nn _) h1) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (2 * P + 2))) (.const 1))
      (e2 := .const (mq (2 * P + 2))) fun v => by rkq)))

/-- **The integrals**: `‖∫_{−M}^{M} R₀ − ∫_{−M}^{M} R_K‖ ≤ 4 K_M α_K² · 2N`. -/
theorem rz_int_diff (P c K M : Nat) (hc : c < P + 1) (hM : 1 ≤ M) :
    R.Le (norm (intI (rz0 P c M) (rz0_uci P c M) (negmq_abs_le M) (mq_abs_le M) +
        -intI (rzR P c K M) (rsRow_uci P (rzα_lo P K) (rzα_hi P K) (rzφ_bd P c) 0 M) (negmq_abs_le M) (mq_abs_le M)))
      (R.ofQ (mq (4 * rzKM P)) * (rzα P K 0 * rzα P K 0) * R.ofQ (mq (2 * P + 2))) := by
  have U0 := rz0_uci P c M
  have UR := rsRow_uci P (rzα_lo P K) (rzα_hi P K) (rzφ_bd P c) 0 M
  have hs := uci_sub U0 UR
  have hn : UCI (fun x => -rzR P c K M x) M _ := uci_neg UR
  have e := intI_add U0 hn hs (negmq_abs_le M) (mq_abs_le M)
  have e2 := intI_neg UR hn (negmq_abs_le M) (mq_abs_le M)
  have ha : R.Le (R.abs rkh) (R.ofQ (mq (2 * P + 1))) := rz_abs_q (invSucc_nonneg 1) (rz_inv_le_mq 1 _ (by omega))
  have hb : R.Le (R.abs (rzb P)) (R.ofQ (mq (2 * P + 1))) := rz_abs_q (invSucc_nonneg _) (rz_inv_le_mq _ _ (by omega))
  have hg := rs_raw_uci ha hb M
  generalize hC : R.ofQ (mq (4 * rzKM P)) * (rzα P K 0 * rzα P K 0) = C
  have hC0 : R.Le (R.ofQ 0) C := by
    rw [← hC]; exact R.mul_nonneg (rv_mq_nn _) (R.mul_nonneg (rzα_nn P K 0) (rzα_nn P K 0))
  have hG := uci_cmul (ofR C) hg
  have hpq : Q.Le (-(mq M)) (mq M) := Q.le_of_lt (rk_negmq_lt_mq M hM)
  have dom := intI_dom hs hG (negmq_abs_le M) (mq_abs_le M) hpq (fun y hy => by
    have p := rz_diff_pt P c K M hc hy
    rw [hC] at p
    exact R.le_trans p (R.le_of_eqv (R.eqv_symm (re_ofR_mul C (ofR (rzF P y))))))
  have eG := intI_cmul (ofR C) hg hG (negmq_abs_le M) (mq_abs_le M)
  have hI := rz_F_int P M hM hg
  have h3 : R.Le (intI (fun t => ofR C * ofR (rzF P t)) hG (negmq_abs_le M) (mq_abs_le M)).re
      (C * R.ofQ (mq (2 * P + 2))) := by
    have r1 : R.Eqv (intI (fun t => ofR C * ofR (rzF P t)) hG (negmq_abs_le M) (mq_abs_le M)).re
        (C * (intI (fun u => ofR (rzF P u)) hg (negmq_abs_le M) (mq_abs_le M)).re) := R.eqv_trans eG.1 (re_ofR_mul C _)
    exact R.le_of_eqv_of_le r1 (R.mul_le_mul_left' hC0 hI)
  exact R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans e (add_respects (eqv_refl _) e2)))) (R.le_trans dom h3)

/-! ## 3. **B3: the real row integral** -/

/-- `Σ_m φ_m e^{−2πα_Kβ_m}` of `BSDRVZP4` is the Abel term of `BSDRVZR2`. -/
theorem rz_rsI (P c K m : Nat) : Eqv (rrT P c K m) (rsI P (rzα P K) (rzφ P c) 0 m) := by
  unfold rrT rsI
  refine mul_respects (eqv_refl _) (ofR_respects' (R.exp_respects (R.neg_respects ?_)))
  unfold rkc
  exact R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.mul_respects (RE.eqv []
    (e1 := .const (mq (P + 1) * invSucc K)) (e2 := .const (mq (0 + 1) * (mq (P + 1) * invSucc K))) fun v => by rkq) (R.eqv_refl _)))

theorem rz_err_q (P K : Nat) : R.Le (R.ofQ (mq (4 * rzKM P)) * (rzα P K 0 * rzα P K 0) * R.ofQ (mq (2 * P + 2)))
    (R.ofQ (ofInt ((4 * rzKM P * ((P + 1) * (P + 1)) * (2 * P + 2) : Nat) : Int) * invSucc K)) := by
  generalize rzKM P = KM
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const (mq (4 * KM))) (.mul (.const (mq (0 + 1) * (mq (P + 1) * invSucc K)))
      (.const (mq (0 + 1) * (mq (P + 1) * invSucc K))))) (.const (mq (2 * P + 2))))
    (e2 := .mul (.const (mq (4 * KM * ((P + 1) * (P + 1)) * (2 * P + 2)))) (.mul (.const (invSucc K)) (.const (invSucc K)))) fun v => by rkq))
    (R.le_trans (R.mul_le_mul_left' (rv_mq_nn _) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg K)) (R.ofQ_le (rz_inv_le1 K))))
      (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq (4 * KM * ((P + 1) * (P + 1)) * (2 * P + 2)))) (.mul (.const (invSucc K)) (.const 1)))
    (e2 := .const (ofInt ((4 * KM * ((P + 1) * (P + 1)) * (2 * P + 2) : Nat) : Int) * invSucc K)) fun v => by rkq

theorem rz_three (k : Nat) (a b c : R) (ha : R.Le a (R.ofQ (invSucc (3 * k + 2)))) (hb : R.Le b (R.ofQ (invSucc (3 * k + 2))))
    (hc : R.Le c (R.ofQ (invSucc (3 * k + 2)))) : R.Le (a + (b + c)) (R.ofQ (invSucc k)) :=
  R.le_trans (R.add_le_add ha (R.add_le_add hb hc)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (invSucc (3 * k + 2))) (.add (.const (invSucc (3 * k + 2))) (.const (invSucc (3 * k + 2)))))
    (e2 := .const (invSucc k)) fun v => by rkq))

/-- **B3 (the real row)**: for `0 < c < N = P + 1`, the truncated integrals of the real row
`R₀ = N · rpE(0, ·) Ocl41 P c` (`rz_row`) converge to the Abel value of `BSDRVZR2`:
`‖∫_{−M}^{M} R₀ − V₀‖ ≤ 1/(k+1)` for `M ≥ M₀(k)`, `V₀ = rrV0`, `π V₀ = π cot(πc/N)` (`rr_V0_cot`). -/
theorem rz_lim (P c : Nat) (hc0 : 0 < c) (hc : c < P + 1) (k : Nat) : ∃ M0, ∀ M, M0 ≤ M →
    R.Le (norm (intI (rz0 P c M) (rz0_uci P c M) (negmq_abs_le M) (mq_abs_le M) + -rrV0 hc0 hc)) (R.ofQ (invSucc k)) := by
  obtain ⟨K0, hK0⟩ := rr_abel hc0 hc (3 * k + 2)
  have herr := rz_err_q P (K0 + (4 * rzKM P * ((P + 1) * (P + 1)) * (2 * P + 2)) * (3 * k + 3))
  generalize 4 * rzKM P * ((P + 1) * (P + 1)) * (2 * P + 2) = Cb at herr
  generalize hK : K0 + Cb * (3 * k + 3) = K at herr
  have herr' := R.le_trans herr (R.ofQ_le (ofInt_mul_invSucc_le (S := Cb) (p := K) (m := 3 * k + 2) (by
    rw [← hK, show 3 * k + 2 + 1 = 3 * k + 3 by omega]; exact Nat.le_succ_of_le (Nat.le_add_left _ _))))
  obtain ⟨M1, hM1⟩ := rsRow_lim P (rzα_lo P K) (rzα_hi P K) (rzφ_bd P c) 0 (3 * k + 2)
  refine ⟨M1 + 1, fun M hM => ?_⟩
  have d1 := R.le_trans (rz_int_diff P c K M hc (by omega)) herr'
  have d2 := hM1 M (by omega)
  have hf : DBound (rrT P c K) _ 0 := dbound_of_eqv (rsI_db (E := P) (rzα_lo P K) (rzφ_bd P c) 0) (rz_rsI P c K)
  have d3 := hK0 K (by omega) hf
  have e4 : Eqv (rsV P (rzα_lo P K) (rzφ_bd P c) 0) (dLim (rrT P c K) hf) := dLim_congr _ _ fun m => eqv_symm (rz_rsI P c K m)
  generalize intI (rz0 P c M) (rz0_uci P c M) (negmq_abs_le M) (mq_abs_le M) = I0 at d1 ⊢
  generalize intI (rzR P c K M) (rsRow_uci P (rzα_lo P K) (rzα_hi P K) (rzφ_bd P c) 0 M) (negmq_abs_le M) (mq_abs_le M) = IR at d1 d2
  generalize rsV P (rzα_lo P K) (rzφ_bd P c) 0 = V at d2 e4
  generalize dLim (rrT P c K) hf = W at d3 e4
  have e : Eqv (I0 + -rrV0 hc0 hc) ((I0 + -IR) + ((IR + -V) + ((V + -W) + (W + -rrV0 hc0 hc)))) :=
    CE.eqv [I0, IR, V, W, rrV0 hc0 hc] (e1 := .add (.var 0) (.neg (.var 4)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.add (.var 1) (.neg (.var 2))) (.add (.add (.var 2) (.neg (.var 3))) (.add (.var 3) (.neg (.var 4))))))
      (fun v => by cering) (fun v => by cering)
  have z : Eqv (V + -W) (ofR (R.ofQ 0)) := eqv_trans (add_respects e4 (eqv_refl _))
    (CE.eqv [W] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) (fun v => by cering) (fun v => by cering))
  have e' : Eqv ((I0 + -IR) + ((IR + -V) + ((V + -W) + (W + -rrV0 hc0 hc)))) ((I0 + -IR) + ((IR + -V) + (W + -rrV0 hc0 hc))) := by
    refine add_respects (eqv_refl _) (add_respects (eqv_refl _) (eqv_trans (add_respects z (eqv_refl _)) ?_))
    exact CE.eqv [W + -rrV0 hc0 hc] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans e e')) (R.le_trans (norm_add_le _ _) ?_)
  exact R.le_trans (R.add_le_add (R.le_refl _) (norm_add_le _ _)) (rz_three k _ _ _ d1 d2 d3)

end TDLean.Millennium.BSD.RVZ

-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rzφ_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rzφ_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rzα0_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rzα0_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_box

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rzT_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rzT_eq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rzT_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rzT_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rzT_db' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rzT_db

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz0_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz0_uci

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz0_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz0_eq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_row

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rzα_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rzα_lo

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_inv_le1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_inv_le1

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rzα_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rzα_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rzα_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rzα_hi

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rzR_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rzR_eq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_diff_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_diff_pt

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_abs_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_abs_q

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_inv_le_mq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_inv_le_mq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_F_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_F_int

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_int_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_int_diff

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_rsI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_rsI

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_err_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_err_q

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_three

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rz_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rz_lim
