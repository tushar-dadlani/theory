/-
  TDLean.Constructive.CxMidpoint -- **the midpoint rule with a quadratic-remainder error**: if on
  `[m − δ, m + δ]` the integrand differs from its tangent `g(m) + D(x − m)` by at most `K`, then
  `|∫_{m−δ}^{m+δ} g − 2δ g(m)| ≤ 4Kδ` (`Cx.midpt`): the linear part integrates to `0` by the
  fundamental theorem of calculus applied to `D(x − m)²/2` (`Cx.intI_lin_zero`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXi15Trunc
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem uci_xm (m : Q) (M : Nat) : UCI (fun x => ofR (x + -R.ofQ m)) M (fun k => k) := fun k x y _ _ h => by
  have e : Eqv (ofR (x + -R.ofQ m) + -ofR (y + -R.ofQ m)) (ofR (x + -y)) :=
    ⟨RE.eqv [x, y] (e1 := .add (.add (.var 0) (.neg (.const m))) (.neg (.add (.var 1) (.neg (.const m)))))
        (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qr2,
     RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by qr2⟩
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects e) (norm_ofR _)) h

/-- `G(x) = D(x − m)²/2`. -/
abbrev quadG (D : Cx) (m : Q) (x : R) : Cx := D * ofR ((x + -R.ofQ m) * (x + -R.ofQ m) * R.ofQ (invSucc 1))

theorem quad_alg (D : Cx) (m : Q) (x h : R) :
    Eqv (quadG D m (x + h) + -quadG D m x + -(D * ofR (x + -R.ofQ m) * ofR h)) (D * ofR (h * h * R.ofQ (invSucc 1))) :=
  ⟨RE.eqv [D.re, D.im, x, h]
      (e1 := .add (.add (.add (.mul (.var 0) (.mul (.mul (.add (.add (.var 2) (.var 3)) (.neg (.const m)))
          (.add (.add (.var 2) (.var 3)) (.neg (.const m)))) (.const (invSucc 1)))) (.neg (.mul (.var 1) (.const 0))))
        (.neg (.add (.mul (.var 0) (.mul (.mul (.add (.var 2) (.neg (.const m))) (.add (.var 2) (.neg (.const m))))
          (.const (invSucc 1)))) (.neg (.mul (.var 1) (.const 0))))))
        (.neg (.add (.mul (.add (.mul (.var 0) (.add (.var 2) (.neg (.const m)))) (.neg (.mul (.var 1) (.const 0)))) (.var 3))
          (.neg (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.var 2) (.neg (.const m))))) (.const 0))))))
      (e2 := .add (.mul (.var 0) (.mul (.mul (.var 3) (.var 3)) (.const (invSucc 1)))) (.neg (.mul (.var 1) (.const 0))))
      fun v => by qrh2,
   RE.eqv [D.re, D.im, x, h]
      (e1 := .add (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.add (.add (.var 2) (.var 3)) (.neg (.const m)))
          (.add (.add (.var 2) (.var 3)) (.neg (.const m)))) (.const (invSucc 1)))))
        (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.add (.var 2) (.neg (.const m))) (.add (.var 2) (.neg (.const m))))
          (.const (invSucc 1)))))))
        (.neg (.add (.mul (.add (.mul (.var 0) (.add (.var 2) (.neg (.const m)))) (.neg (.mul (.var 1) (.const 0)))) (.const 0))
          (.mul (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.var 2) (.neg (.const m))))) (.var 3)))))
      (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.mul (.mul (.var 3) (.var 3)) (.const (invSucc 1)))))
      fun v => by qrh2⟩

theorem quadG_deriv (D : Cx) (m : Q) (M : Nat) :
    HasDerivRM (quadG D m) (fun x => D * ofR (x + -R.ofQ m)) M (fun k => cxM D * (k + 1)) :=
  hasDerivRM_of_quad fun x h => by
    refine R.le_of_eqv_of_le (norm_respects (quad_alg D m x h)) (R.le_trans (R.le_of_eqv (R.eqv_trans
      (norm_respects (mul_comm' _ _)) (norm_ofR_mul _ _))) ?_)
    have hh : R.Le (R.abs (h * h * R.ofQ (invSucc 1))) (R.abs h * R.abs h) := by
      have hsq : R.Le (h * h) (R.abs h * R.abs h) :=
        R.le_of_eqv_of_le (R.eqv_symm (normSq_ofR h)) (R.le_trans (normSq_le_sq _)
          (R.le_of_eqv (R.mul_respects (norm_ofR h) (norm_ofR h))))
      have h0 := R.mul_self_nonneg h
      refine R.abs_le_of_both (R.le_trans ?_ hsq) (R.le_trans ?_ (R.mul_nonneg (R.abs_nonneg _) (R.abs_nonneg _)))
      · refine R.le_trans (R.le_of_eqv (RE.eqv [h * h] (e1 := .mul (.var 0) (.const (invSucc 1)))
          (e2 := .add (.var 0) (.neg (.mul (.var 0) (.const (invSucc 1))))) fun v => by qrh2)) ?_
        refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_nonneg h0 (R.ofQ_le (invSucc_nonneg 1)))))
          (R.le_of_eqv (RE.eqv [h * h] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrh2))
      · exact R.le_trans (R.neg_le_neg (R.mul_nonneg h0 (R.ofQ_le (invSucc_nonneg 1))))
          (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qrh2))
    exact R.le_trans (R.mul_le_mul_nonneg hh (norm_nonneg _)) (R.le_trans (R.le_of_eqv (R.mul_comm _ _))
      (R.mul_le_mul_nonneg (norm_le_cxM D) (R.mul_nonneg (R.abs_nonneg _) (R.abs_nonneg _))))

/-- **`∫_{m−δ}^{m+δ} D(x − m) dx = 0`.** -/
theorem intI_lin_zero (D : Cx) {M : Nat} (hM : 1 ≤ M) {m δ : Q} (ha : Q.Le (Q.abs (m + -δ)) (mq M))
    (hb : Q.Le (Q.abs (m + δ)) (mq M)) :
    Eqv (intI (fun x => D * ofR (x + -R.ofQ m)) (uci_cmul D (uci_xm m M)) ha hb) (ofR (R.ofQ 0)) := by
  have e := intI_ftc (uci_cmul D (uci_xm m M)) (quadG_deriv D m M)
    (fun x y h => mul_respects (eqv_refl _) (ofR_respects' (R.mul_respects (R.mul_respects
      (R.add_respects h (R.eqv_refl _)) (R.add_respects h (R.eqv_refl _))) (R.eqv_refl _)))) hM ha hb
  refine eqv_trans e ?_
  have h1 : R.Eqv ((R.ofQ (m + δ) + -R.ofQ m) * (R.ofQ (m + δ) + -R.ofQ m) * R.ofQ (invSucc 1))
      (R.ofQ (δ * δ * invSucc 1)) := RE.eqv [] (e1 := .mul (.mul (.add (.const (m + δ)) (.neg (.const m)))
        (.add (.const (m + δ)) (.neg (.const m)))) (.const (invSucc 1))) (e2 := .const (δ * δ * invSucc 1)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]
          push_cast; iring
  have h2 : R.Eqv ((R.ofQ (m + -δ) + -R.ofQ m) * (R.ofQ (m + -δ) + -R.ofQ m) * R.ofQ (invSucc 1))
      (R.ofQ (δ * δ * invSucc 1)) := RE.eqv [] (e1 := .mul (.mul (.add (.const (m + -δ)) (.neg (.const m)))
        (.add (.const (m + -δ)) (.neg (.const m)))) (.const (invSucc 1))) (e2 := .const (δ * δ * invSucc 1)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]
          push_cast; iring
  exact eqv_trans (add_respects (mul_respects (eqv_refl D) (ofR_respects' h1))
    (neg_respects (mul_respects (eqv_refl D) (ofR_respects' h2)))) (add_neg _)

theorem sub2_eqv (m δ : Q) : Q.Eqv ((m + δ) - (m + -δ)) (δ + δ) := by
  unfold Q.Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den]; push_cast; iring

theorem zero2_eqv : Q.Eqv 0 (0 + 0) := by unfold Q.Eqv; decide

theorem neg0_eqv : Q.Eqv (-(0 : Q)) 0 := by unfold Q.Eqv; decide

theorem midpt_alg (G c L : Cx) : Eqv G (c + (L + (G + -c + -L))) :=
  ⟨RE.eqv [G.re, c.re, L.re] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 2) (.add (.add (.var 0) (.neg (.var 1)))
      (.neg (.var 2))))) fun v => by qring,
   RE.eqv [G.im, c.im, L.im] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 2) (.add (.add (.var 0) (.neg (.var 1)))
      (.neg (.var 2))))) fun v => by qring⟩

/-- **The midpoint rule**: `|∫_{m−δ}^{m+δ} g − 2δ g(m)| ≤ 4Kδ` when `g` is within `K` of its tangent. -/
theorem midpt {g : R → Cx} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω)
    (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y)) (hM : 1 ≤ M) {m δ : Q} (hδ : Q.Le 0 δ)
    (ha : Q.Le (Q.abs (m + -δ)) (mq M)) (hb : Q.Le (Q.abs (m + δ)) (mq M)) (D : Cx) {K : Q} (hK : Q.Le 0 K)
    (hrem : ∀ x : R, R.Le (R.ofQ (m + -δ)) x → R.Le x (R.ofQ (m + δ)) →
      R.Le (norm (g x + -g (R.ofQ m) + -(D * ofR (x + -R.ofQ m)))) (R.ofQ K)) :
    R.Le (norm (intI g hg ha hb + -(g (R.ofQ m) * ofR (R.ofQ (δ + δ))))) (R.ofQ (K * (δ + δ) + K * (δ + δ))) := by
  have hab : Q.Le (m + -δ) (m + δ) := Q.add_le_add (Q.le_refl m) (Q.le_trans (Q.neg_le_neg' hδ)
    (Q.le_trans (Q.le_of_eqv neg0_eqv) hδ))
  -- clamp, decompose
  have hg1 := uci_clamp hg ha hb hab
  have hL := uci_clamp (uci_cmul D (uci_xm m M)) ha hb hab
  have hr := uci_add (uci_add hg1 (uci_neg (uciC (g (R.ofQ m)) M))) (uci_neg hL)
  have hLr := uci_add hL hr
  have hall := uci_add (uciC (g (R.ofQ m)) M) hLr
  have e1 : Eqv (intI g hg ha hb) (intI _ hg1 ha hb) :=
    intI_congr_on hg hg1 ha hb ha hb hab fun q h1 h2 => hge _ _ (R.eqv_symm (clamp_self h1 h2))
  have e2 : Eqv (intI _ hg1 ha hb) (intI _ hall ha hb) :=
    intI_congr _ _ _ _ _ _ fun x => midpt_alg _ _ _
  have e3 := intI_add (uciC (g (R.ofQ m)) M) hLr hall ha hb
  have e4 := intI_add hL hr hLr ha hb
  have e5 := intI_const (g (R.ofQ m)) hM ha hb
  have e6 : Eqv (intI _ hL ha hb) (ofR (R.ofQ 0)) :=
    eqv_trans (intI_congr_on hL (uci_cmul D (uci_xm m M)) ha hb ha hb hab fun q h1 h2 =>
      mul_respects (eqv_refl D) (ofR_respects' (R.add_respects (clamp_self h1 h2) (R.eqv_refl _))))
      (intI_lin_zero D hM ha hb)
  have hrb := intI_bound hr ha hb hK fun y _ => hrem _ (R.clampQ_lo _ _ y) (R.clampQ_hi hab y)
  have hXY : R.Eqv (R.ofQ (m + δ) + -R.ofQ (m + -δ)) (R.ofQ (δ + δ)) :=
    RE.eqv [] (e1 := .add (.const (m + δ)) (.neg (.const (m + -δ)))) (e2 := .const (δ + δ)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  have E : Eqv (intI g hg ha hb + -(g (R.ofQ m) * ofR (R.ofQ (δ + δ)))) (intI _ hr ha hb) := by
    refine eqv_trans (add_respects (eqv_trans e1 (eqv_trans e2 (eqv_trans e3 (add_respects e5
      (eqv_trans e4 (add_respects e6 (eqv_refl _))))))) (eqv_refl _)) ?_
    refine eqv_trans (add_respects (add_respects (mul_respects (eqv_refl _) (ofR_respects' hXY)) (eqv_refl _))
      (eqv_refl _)) ?_
    generalize intI _ hr ha hb = Rr; generalize g (R.ofQ m) * ofR (R.ofQ (δ + δ)) = c
    exact ⟨RE.eqv [c.re, Rr.re] (e1 := .add (.add (.var 0) (.add (.const 0) (.var 1))) (.neg (.var 0)))
        (e2 := .var 1) fun v => by qr2,
      RE.eqv [c.im, Rr.im] (e1 := .add (.add (.var 0) (.add (.const 0) (.var 1))) (.neg (.var 0)))
        (e2 := .var 1) fun v => by qr2⟩
  refine R.le_of_eqv_of_le (norm_respects E) (R.le_trans hrb (R.ofQ_le (Q.le_of_eqv ?_)))
  have h3 : Q.Eqv (Q.abs ((m + δ) - (m + -δ))) (δ + δ) :=
    Q.eqv_trans (Q.abs_respects (sub2_eqv m δ)) (Q.abs_of_nonneg (Q.le_trans (Q.le_of_eqv zero2_eqv)
      (Q.add_le_add hδ hδ)))
  exact Q.add_respects (Q.mul_respects (Q.eqv_refl _) h3) (Q.mul_respects (Q.eqv_refl _) h3)

end Cx

end TDLean.Constructive
