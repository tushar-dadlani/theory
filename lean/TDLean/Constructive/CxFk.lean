/-
  TDLean.Constructive.CxFk -- **F1 (Selberg): the mollified kernel transform as a function of `t`**.

  `F_K(t) = ∫_{−S}^{S} K(x)e^{itx/2}dx` (`Cx.FKt`, the parametric integral of `Cx.G_uc2` at base `0`) has a modulus in `t`
  (`Cx.FKt_uci`); it does not see `t` beyond the clamp `[−M, M]` (`Cx.FKt_clamp`), so its shifts have the same modulus
  everywhere (`Cx.FKt_shift_uci`). Windows of `F_K` are the averaged transforms: **`∫_{t₀}^{t₀+h} F_K = ∫_{−S}^{S}
  K(x)m_h(x)e^{it₀x/2}dx`** (`Cx.FKt_win`, by `Cx.intI_shift` and `Cx.avg_eq`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxCountMain
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section Fk
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2) {ωH : Nat → Nat}
  (hH : HasDerivOnD (sBox A y0) (fun u _ => HT A hy0 hcos u) (fun u _ => HT' A hy0 hcos u) ωH)
  {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)
  (yq : Q) (hyq : Q.Le (Q.abs yq) y1) (c θ : Nat → Nat → R) (N : Nat) {Rb Cb : Nat}
  (hθ : ∀ a b, a ≤ N → b ≤ N → R.Le (R.abs (θ a b)) (R.ofQ (mq Rb))) (hcB : ∀ a b, R.Le (R.abs (c a b)) (R.ofQ (mq Cb)))
  {S M : Nat} (hSM : S ≤ M) (hM : M + Rb ≤ A')

theorem abs0_le (T : Nat) : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq T)) :=
  R.le_of_eqv_of_le R.abs_zero_eqv (R.ofQ_le (ofInt_nonneg _))

/-- **`F_K(t) = ∫_{−S}^{S} K(x)e^{itx/2}dx`.** -/
abbrev FKt (t : R) : Cx :=
  PhiF (G_uc2 A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hM (R.ofQ 0) (abs0_le 0)) (negmq_abs_le' hSM) (mq_abs_le' hSM) t

theorem FKt_uci : UCI (FKt A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM) M
    (fun k => ωG A C0 ωH c N Cb M 0 (4 * (M + 1) * (k + 1))) :=
  PhiF_uci (G_uc2 A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hM (R.ofQ 0) (abs0_le 0)) (negmq_abs_le' hSM) (mq_abs_le' hSM)

/-- `F_K` only sees the clamp of `t`. -/
theorem FKt_resp_cl {t t' : R} (h : R.Eqv (clM M t) (clM M t')) :
    Eqv (FKt A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM t) (FKt A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM t') := by
  have hF := G_uc2 A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hM (R.ofQ 0) (abs0_le 0)
  exact intI_congr (uc2_v hF t) (uc2_v hF t') (negmq_abs_le' hSM) (mq_abs_le' hSM) (negmq_abs_le' hSM) (mq_abs_le' hSM)
    fun x => mul_respects (eqv_refl _) (phH_resp1 (R.add_respects (R.eqv_refl _) h) x)

theorem FKt_clamp (t : R) :
    Eqv (FKt A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM (clM M t)) (FKt A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM t) :=
  FKt_resp_cl A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM (clM_fix (clM_abs M t))

theorem FKt_resp : ∀ x y, R.Eqv x y → Eqv (FKt A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM x)
    (FKt A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM y) := fun x y h =>
  FKt_resp_cl A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM (R.clampQ_respects _ _ h)

/-- **Shifts of `F_K` keep the modulus, on every interval.** -/
theorem FKt_shift_uci (q : Q) (M' : Nat) :
    UCI (fun x => FKt A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM (x + R.ofQ q)) M'
      (fun k => ωG A C0 ωH c N Cb M 0 (4 * (M + 1) * (k + 1))) := fun k x y _ _ hxy => by
  have hc := FKt_uci A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM k (clM M (x + R.ofQ q)) (clM M (y + R.ofQ q))
    (clM_abs M _) (clM_abs M _) (R.le_trans (R.abs_clampQ_sub _ _ _ _) (R.le_of_eqv_of_le (R.abs_respects
      (RE.eqv [x, y, R.ofQ q] (e1 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 2))))
        (e2 := .add (.var 0) (.neg (.var 1))) fun _ => by qfm)) hxy))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (FKt_clamp A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM _))
    (neg_respects (eqv_symm (FKt_clamp A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM _))))) hc

include hcB in
/-- **Windows of `F_K` are averaged transforms**: `∫_{t₀}^{t₀+h} F_K = ∫_{−S}^{S} k(u)e^{iut₀/2}du`, `k = K·m_h`. -/
theorem FKt_win (hS : S + Rb ≤ A') (hq : Q) (hbS : Q.Le (Q.abs hq) (mq S)) (hbM : Q.Le (Q.abs hq) (mq M))
    (h0 : Q.Le 0 hq) (h1 : Q.Le hq 1) (t0 : Q) {T : Nat} (hT : R.Le (R.abs (R.ofQ t0)) (R.ofQ (mq T)))
    {a b : Q} (ea : Q.Eqv a t0) (eb : Q.Eqv b (hq + t0)) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    Eqv (intI (FKt A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM)
        (FKt_uci A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM) ha hb)
      (IkP (kmol A hy0 hcos yq c θ N S hq hbS) (uci_of_clamp (kfun_uci A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hS hq hbS h0 h1) M)
        (kmol_bd A hy0 hcos hy hm hA hy1 yq hyq c θ N hθ hcB hS hq hbS h0 h1) S hSM (R.ofQ t0)) := by
  have z0 : Q.Eqv (0 + t0) t0 := by
    unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring
  have ha' : Q.Le (Q.abs (0 + t0)) (mq M) := Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_trans ea (Q.eqv_symm z0))) ha
  have hb' : Q.Le (Q.abs (hq + t0)) (mq M) := Q.le_of_eqv_of_le (Q.abs_respects eb) hb
  have htM : R.Le (R.abs (R.ofQ t0)) (R.ofQ (mq M)) :=
    R.le_of_eqv_of_le (R.abs_respects (R.ofQ_eqv (Q.eqv_symm ea))) (R.le_of_eqv_of_le (R.abs_ofQ_eqv _) (R.ofQ_le ha))
  have e1 := intI_endpoints (FKt_uci A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM)
    (FKt_uci A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM) (FKt_resp A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM)
    (Q.eqv_trans ea (Q.eqv_symm z0)) eb ha hb ha' hb'
  have e2 := intI_shift t0 (FKt_uci A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM) (FKt_shift_uci A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM t0 M)
    (FKt_resp A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM) (zero_abs_le M) hbM ha' hb'
  refine eqv_trans e1 (eqv_trans (eqv_symm e2) (eqv_trans ?_ (avg_eq A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hS hSM hM hq hbS hbM h0 h1 (R.ofQ t0) hT htM)))
  have hG := G_uc2 A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hM (R.ofQ t0) hT
  refine intI_congr_on _ _ _ _ _ _ h0 fun v hv1 hv2 => ?_
  -- pointwise in `v ∈ [0, h]`
  have hv : Q.Le (Q.abs v) (mq M) := Q.abs_le_between (zero_abs_le M) hbM hv1 hv2
  have hvt : Q.Le (Q.abs (v + t0)) (mq M) := Q.abs_le_between ha' hb' (Q.add_le_add hv1 (Q.le_refl _)) (Q.add_le_add hv2 (Q.le_refl _))
  have rv : R.Le (R.abs (R.ofQ v)) (R.ofQ (mq M)) := R.le_of_eqv_of_le (R.abs_ofQ_eqv _) (R.ofQ_le hv)
  have rvt : R.Le (R.abs (R.ofQ v + R.ofQ t0)) (R.ofQ (mq M)) :=
    R.le_of_eqv_of_le (R.abs_respects R.ofQ_add) (R.le_of_eqv_of_le (R.abs_ofQ_eqv _) (R.ofQ_le hvt))
  have e : R.Eqv (R.ofQ 0 + clM M (R.ofQ v + R.ofQ t0)) (R.ofQ t0 + clM M (R.ofQ v)) := by
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (clM_fix rvt)) (R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.eqv_symm (clM_fix rv))))
    exact RE.eqv [R.ofQ v, R.ofQ t0] (e1 := .add (.const 0) (.add (.var 0) (.var 1))) (e2 := .add (.var 1) (.var 0)) fun _ => by qfm
  have hF0 := G_uc2 A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hM (R.ofQ 0) (abs0_le 0)
  exact intI_congr (uc2_v hF0 (R.ofQ v + R.ofQ t0)) (uc2_v hG (R.ofQ v)) (negmq_abs_le' hSM) (mq_abs_le' hSM) (negmq_abs_le' hSM)
    (mq_abs_le' hSM) fun x => mul_respects (eqv_refl _) (phH_resp1 e x)

/-- **`F_K` is the Plancherel transform of the clamped kernel** on `|t| ≤ M`. -/
theorem FKt_IkP {ωk : Nat → Nat} (hk : UCI (kK A hy0 hcos yq c θ N S) M ωk) {Bk : Nat}
    (hBk : ∀ u, R.Le (norm (kK A hy0 hcos yq c θ N S u)) (R.ofQ (mq Bk))) {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq M))) :
    Eqv (FKt A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM t) (IkP (kK A hy0 hcos yq c θ N S) hk hBk S hSM t) := by
  have hF0 := G_uc2 A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hM (R.ofQ 0) (abs0_le 0)
  have hab : Q.Le (-mq S) (mq S) := by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
  refine intI_congr_on (uc2_v hF0 t) _ (negmq_abs_le' hSM) (mq_abs_le' hSM) (negmq_abs_le' hSM) (mq_abs_le' hSM) hab fun u h1 h2 => ?_
  have hu1 : R.Le (R.ofQ (-mq S)) (R.ofQ u) := R.ofQ_le h1
  have hu2 : R.Le (R.ofQ u) (R.ofQ (mq S)) := R.ofQ_le h2
  show Eqv (Kmol A hy0 hcos yq c θ N (R.ofQ u) * phH (R.ofQ 0 + clM M t) (R.ofQ u))
    (Kmol A hy0 hcos yq c θ N (clM S (R.ofQ u)) * phH (R.ofQ u) (clM M t))
  refine mul_respects (Kmol_resp A hy0 hcos yq c θ N (R.eqv_symm (R.clampQ_eqv (by
    exact R.le_trans (R.le_of_eqv (R.eqv_refl _)) hu1) hu2))) ?_
  refine eqv_trans (phH_resp1 (RE.eqv [clM M t] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun _ => by qfm) _) (phH_comm _ _)

/-- **`F_K` is the integral of `sum_id`** on `|t| ≤ M`. -/
theorem FKt_Fsum {T : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq M))) (hT : R.Le (R.abs t) (R.ofQ (mq T))) :
    Eqv (FKt A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hSM hM t)
      (intI (Fsum A hy0 hcos yq c θ N t) (Fsum_uci_r A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ (show S + Rb ≤ A' by omega) t hT)
        (negmq_abs_le S) (mq_abs_le S)) := by
  have hF0 := G_uc2 A hy0 hcos hy hH hm hA hy1 yq hyq c θ N hθ hcB hM (R.ofQ 0) (abs0_le 0)
  have e1 := intI_endpoints (uc2_v hF0 t) (uc2_v hF0 t) (fun x y h => mul_respects (Kmol_resp A hy0 hcos yq c θ N h)
    (phH_resp2 _ h)) (Q.eqv_refl _) (Q.eqv_refl _) (negmq_abs_le' hSM) (mq_abs_le' hSM) (negmq_abs_le' hSM) (mq_abs_le' hSM)
  refine intI_congr _ _ _ _ _ _ fun x => ?_
  refine eqv_symm (eqv_trans (Fsum_eq A hy0 hcos yq c θ N t x) (mul_respects (eqv_refl _) (phH_resp1 ?_ x)))
  exact R.eqv_trans (R.eqv_symm (clM_fix ht)) (RE.eqv [clM M t] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun _ => by qfm)

end Fk

theorem q_pos_absurd {δ : Q} (hδ : Q.Lt 0 δ) (h : R.Le (R.ofQ δ) (R.ofQ 0)) : False :=
  Q.lt_irrefl 0 (Q.lt_of_lt_of_le hδ (R.ofQ_le_reflect h))

/-- **The sign link (positive side)**: `|g − X·H| ≤ η`, `X ≥ 0`, `g ≥ θ ≥ η + δ` (`δ > 0`) give `H ≥ 0`. -/
theorem link_pos {gr X Hre η : R} {θ δ : Q} (hX : R.Le (R.ofQ 0) X) (h : R.Le (R.abs (gr + -(X * Hre))) η)
    (hθ : R.Le (R.ofQ θ) gr) (hηθ : R.Le (η + R.ofQ δ) (R.ofQ θ)) (hδ : Q.Lt 0 δ) : R.Le (R.ofQ 0) Hre := by
  refine R.le_of_not_lt fun hl => q_pos_absurd hδ ?_
  have h1 : R.Le (X * Hre) (R.ofQ 0) := R.le_trans (R.mul_le_mul_left' hX (R.le_of_lt hl))
    (R.le_of_eqv (RE.eqv [X] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun _ => by qfm))
  have h2 : R.Le (gr + -η) (X * Hre) := by
    refine R.le_trans (R.add_le_add (R.le_refl gr) (R.neg_le_neg (R.le_trans (R.le_abs_self' _) h))) (R.le_of_eqv ?_)
    exact RE.eqv [gr, X * Hre] (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) (e2 := .var 1) fun _ => by qfm
  refine R.le_trans ?_ (R.le_trans h2 h1)
  refine R.le_trans (R.le_of_eqv (RE.eqv [η] (e1 := .const δ) (e2 := .add (.add (.var 0) (.const δ)) (.neg (.var 0))) fun _ => by qfm))
    (R.add_le_add (R.le_trans hηθ hθ) (R.le_refl _))

/-- **The sign link (negative side)**: `g ≤ −θ` gives `H ≤ 0`. -/
theorem link_neg {gr X Hre η : R} {θ δ : Q} (hX : R.Le (R.ofQ 0) X) (h : R.Le (R.abs (gr + -(X * Hre))) η)
    (hθ : R.Le gr (R.ofQ (-θ))) (hηθ : R.Le (η + R.ofQ δ) (R.ofQ θ)) (hδ : Q.Lt 0 δ) : R.Le Hre (R.ofQ 0) := by
  have h' : R.Le (R.abs (-gr + -(X * -Hre))) η := R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects
    (RE.eqv [gr, X, Hre] (e1 := .add (.neg (.var 0)) (.neg (.mul (.var 1) (.neg (.var 2)))))
      (e2 := .neg (.add (.var 0) (.neg (.mul (.var 1) (.var 2))))) fun _ => by qfm)) (R.abs_neg_eqv _))) h
  have hθ' : R.Le (R.ofQ θ) (-gr) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const θ) (e2 := .neg (.const (-θ))) fun _ => by qfm))
    (R.neg_le_neg hθ)
  have := link_pos hX h' hθ' hηθ hδ
  exact R.le_trans (R.le_of_eqv (RE.eqv [Hre] (e1 := .var 0) (e2 := .neg (.neg (.var 0))) fun _ => by qfm))
    (R.le_trans (R.neg_le_neg this) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by qfm)))

end Cx

end TDLean.Constructive
