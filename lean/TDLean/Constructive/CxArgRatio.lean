/-
  TDLean.Constructive.CxArgRatio -- **comparing the arguments of two paths**, toward Backlund's bound.

  * `Cx.log_chain`: for a bounded uniformly continuous integrand `g` and a "logarithm" `L` along `[a, b]`
    that moves by at most `1/2` over small steps, with `∫ₐˢ g − (L(s) − L(a)) ∈ 2πiℤ` at every rational
    `s`, we get `∫ₐᵇ g = L(b) − L(a)` -- the chain of `Cx.arg_half`, abstracted;
  * **comparing two arguments**: if `u γ₁/γ₂` stays in `Re ≥ 1/(e+1)`, then
    `∫ γ₁'/γ₁ − ∫ γ₂'/γ₂ = log(uγ₁/γ₂)(b) − log(uγ₁/γ₂)(a)` (`Cx.arg_ratio`), so the arguments differ by at most
    `π` (`Cx.arg_ratio_im`) -- no quotient rule, from `exp ∫ γᵢ'/γᵢ = γᵢ(s)/γᵢ(a)` at each point.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaPoly

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The logarithm chain**: integrality at every rational point and small steps give
  `∫ₐᵇ g = L(b) − L(a)`. -/
theorem log_chain {g : R → Cx} {M : Nat} {ωg : Nat → Nat} (hgu : UCI g M ωg)
    (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y)) {C : Nat}
    (hgC : ∀ y, R.Le (R.abs y) (R.ofQ (mq M)) → R.Le (norm (g y)) (R.ofQ (mq C)))
    {a b : Q} (hab : Q.Lt a b) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    (L : (s : Q) → Q.Le a s → Q.Le s b → Cx)
    (hLe : ∀ s t h1 h2 h3 h4, Q.Eqv s t → Eqv (L s h1 h2) (L t h3 h4))
    {W0 : Nat} (hL : ∀ s t h1 h2 h3 h4, Q.Le (Q.abs (t - s)) (invSucc W0) →
      R.Le (norm (L t h3 h4 + -L s h1 h2)) (R.ofQ (invSucc 1)))
    (hexp : ∀ s (h1 : Q.Lt a s) (h2 : Q.Le s b) (hs : Q.Le (Q.abs s) (mq M)), ∃ n : Int,
      Eqv (intI g hgu ha hs + -(L s (Q.le_of_lt h1) h2 + -L a (Q.le_refl a) (Q.le_of_lt hab)))
        (c2pi * ofR (R.ofQ (ofInt n)))) :
    Eqv (intI g hgu ha hb) (L b (Q.le_of_lt hab) (Q.le_refl b) + -L a (Q.le_refl a) (Q.le_of_lt hab)) := by
  have hab' := Q.le_of_lt hab
  obtain ⟨W, hW⟩ : ∃ W, W = W0 + (8 * C + 3) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * M * (W + 1) := ⟨_, rfl⟩
  have hΔ : Q.Le (pΔ a b N) (invSucc W) := by rw [hN]; exact pΔ_le_W hab' ha hb W
  have hW8 : 8 * C + 3 ≤ W := by omega
  have hW0 : W0 ≤ W := by omega
  have hC0 : Q.Le 0 (mq C) := ofInt_nonneg _
  have hg : ∀ y, R.Le (R.abs y) (R.ofQ (mq M)) → R.Le (norm (g y)) (R.ofQ (mq C)) := hgC
  have h0 : Eqv (intI g hgu ha (pt_abs hab' ha hb N 0) + -(L _ (pt_ge hab' N 0) (pt_le hab' N 0) +
      -L a (Q.le_refl a) hab')) (ofR (R.ofQ 0)) := by
    have hI := intI_bound hgu ha (pt_abs hab' ha hb N 0) hC0 hg
    have hI0 : Eqv (intI g hgu ha (pt_abs hab' ha hb N 0)) (ofR (R.ofQ 0)) :=
      eqv_zero_of_norm (R.le_trans hI (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (Q.add_respects
        (Q.mul_respects (Q.eqv_refl _) (abs_pt_zero a b N)) (Q.mul_respects (Q.eqv_refl _) (abs_pt_zero a b N))))
        (RE.eqv [] (e1 := .const (mq C * 0 + mq C * 0)) (e2 := .const 0) fun v => by qringc))))
    have hLe0 := hLe _ _ (pt_ge hab' N 0) (pt_le hab' N 0) (Q.le_refl a) hab' (pt_zero a b N)
    exact eqv_trans (add_respects hI0 (neg_respects (eqv_trans (add_respects hLe0 (eqv_refl _)) (sub_self_zero _))))
      (sub_self_zero _)
  have hint : ∀ k, k ≤ N → ∃ n : Int, Eqv (intI g hgu ha (pt_abs hab' ha hb N (k + 1)) +
      -(L _ (pt_ge hab' N (k + 1)) (pt_le hab' N (k + 1)) + -L a (Q.le_refl a) hab'))
      (c2pi * ofR (R.ofQ (ofInt n))) := fun k hk =>
    hexp _ (Q.lt_of_le_of_lt (pt_ge hab' N k) (pt_lt hab hk)) (pt_le hab' N (k + 1)) (pt_abs hab' ha hb N (k + 1))
  have hLk : ∀ k, k ≤ N → R.Le (norm (L _ (pt_ge hab' N (k + 1)) (pt_le hab' N (k + 1)) +
      -L _ (pt_ge hab' N k) (pt_le hab' N k))) (R.ofQ (invSucc 1)) := fun k hk =>
    hL _ _ _ _ _ _ (Q.le_of_eqv_of_le (Q.eqv_symm (abs_pt_step hab' hk)) (Q.le_trans hΔ (invSucc_anti hW0)))
  have hI : ∀ k, k ≤ N → R.Le (norm (intI g hgu ha (pt_abs hab' ha hb N (k + 1)) +
      -intI g hgu ha (pt_abs hab' ha hb N k))) (R.ofQ (invSucc 3 + invSucc 3)) := fun k hk => by
    match k, hk with
    | 0, _ =>
      have b1 := intI_bound hgu ha (pt_abs hab' ha hb N 1) hC0 hg
      have b0 := intI_bound hgu ha (pt_abs hab' ha hb N 0) hC0 hg
      have q1 := q_step (Q.abs_nonneg _) (Q.le_of_eqv_of_le (Q.eqv_symm (abs_pt_one hab' N)) hΔ) hW8
      have q0 := q_step (Q.abs_nonneg _) (Q.le_of_eqv_of_le (Q.eqv_symm (abs_pt_zero a b N)) (invSucc_nonneg W)) hW8
      exact R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans b1 (R.ofQ_le q1))
        (R.le_trans (R.le_of_eqv (norm_neg _)) (R.le_trans b0 (R.ofQ_le q0)))) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (invSucc 3)) (.const (invSucc 3))) (e2 := .const (invSucc 3 + invSucc 3)) fun _ => Q.eqv_refl _)))
    | k' + 1, hk =>
      have h0k : Q.Lt a (ptk a b N (k' + 1)) := Q.lt_of_le_of_lt (pt_ge hab' N k') (pt_lt hab (by omega))
      have sp := intI_split hgu hge ha (pt_abs hab' ha hb N (k' + 1)) (pt_abs hab' ha hb N (k' + 2)) h0k (pt_lt hab hk)
      have bJ := intI_bound hgu (pt_abs hab' ha hb N (k' + 1)) (pt_abs hab' ha hb N (k' + 2)) hC0 hg
      have qJ := q_step (Q.abs_nonneg _) (Q.le_of_eqv_of_le (Q.eqv_symm (abs_pt_step hab' hk)) hΔ) hW8
      exact R.le_trans (R.le_of_eqv (norm_respects (eqv_trans (add_respects sp (eqv_refl _)) (add_sub_cancel_left _ _))))
        (R.le_trans bJ (R.le_trans (R.ofQ_le qJ) (R.ofQ_le (Q.le_add_of_nonneg_right (invSucc_nonneg 3)))))
  have hstep : ∀ k, k ≤ N → R.Le (norm ((intI g hgu ha (pt_abs hab' ha hb N (k + 1)) +
      -(L _ (pt_ge hab' N (k + 1)) (pt_le hab' N (k + 1)) + -L a (Q.le_refl a) hab')) +
      -(intI g hgu ha (pt_abs hab' ha hb N k) + -(L _ (pt_ge hab' N k) (pt_le hab' N k) +
        -L a (Q.le_refl a) hab')))) (R.ofQ 1) := fun k hk =>
    R.le_trans (R.le_of_eqv (norm_respects (zl3 _ _ _ _ _))) (R.le_trans (norm_add_le _ _) (R.le_trans
      (R.add_le_add (hI k hk) (R.le_trans (R.le_of_eqv (norm_neg _)) (hLk k hk))) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (invSucc 3 + invSucc 3)) (.const (invSucc 1))) (e2 := .const ((invSucc 3 + invSucc 3) + invSucc 1))
          fun _ => Q.eqv_refl _)) (R.ofQ_le q_quarter))))
  have hZ := int_chain (Z := fun k => intI g hgu ha (pt_abs hab' ha hb N k) +
    -(L _ (pt_ge hab' N k) (pt_le hab' N k) + -L a (Q.le_refl a) hab')) h0 hint hstep (N + 1) (Nat.le_refl _)
  have eI := intI_endpoints hgu hgu hge (Q.eqv_refl a) (pt_last a b N) ha (pt_abs hab' ha hb N (N + 1)) ha hb
  have eL := hLe _ _ (pt_ge hab' N (N + 1)) (pt_le hab' N (N + 1)) hab' (Q.le_refl b) (pt_last a b N)
  exact eqv_trans (eqv_symm eI) (eqv_trans (add_sub_cancel'' _ _) (eqv_trans (add_respects hZ (eqv_refl _))
    (eqv_trans (pi1 _) (add_respects eL (eqv_refl _)))))
theorem ar1 (I1 I2 Ls La : Cx) : Eqv ((I1 + -I2 + -(Ls + -La)) + Ls) (I1 + (-I2 + La)) :=
  ⟨RE.eqv [I1.re, I1.im, I2.re, I2.im, Ls.re, Ls.im, La.re, La.im]
    (e1 := (.add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 4) (.neg (.var 6))))) (.var 4)))
    (e2 := (.add (.var 0) (.add (.neg (.var 2)) (.var 6)))) fun v => by qringc,
  RE.eqv [I1.re, I1.im, I2.re, I2.im, Ls.re, Ls.im, La.re, La.im]
    (e1 := (.add (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.var 5) (.neg (.var 7))))) (.var 5)))
    (e2 := (.add (.var 1) (.add (.neg (.var 3)) (.var 7)))) fun v => by qringc⟩

theorem ar2 (E1 En EL g : Cx) : Eqv ((E1 * (En * EL)) * g) (E1 * (EL * (En * g))) :=
  ⟨RE.eqv [E1.re, E1.im, En.re, En.im, EL.re, EL.im, g.re, g.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.var 7)))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 4) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.var 5) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))))) (.neg (.mul (.var 1) (.add (.mul (.var 4) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.var 5) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))))))) fun v => by qringc,
  RE.eqv [E1.re, E1.im, En.re, En.im, EL.re, EL.im, g.re, g.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.var 7)) (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.var 6))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 4) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.var 5) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))))) (.mul (.var 1) (.add (.mul (.var 4) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.var 5) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))))))) fun v => by qringc⟩

theorem ar3 (u g i h : Cx) : Eqv ((u * (g * i)) * h) ((u * g) * (i * h)) :=
  ⟨RE.eqv [u.re, u.im, g.re, g.im, i.re, i.im, h.re, h.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.var 7)))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))) fun v => by qringc,
  RE.eqv [u.re, u.im, g.re, g.im, i.re, i.im, h.re, h.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.var 7)) (.mul (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.var 6))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))) fun v => by qringc⟩

theorem ar4 (A P I : Cx) : Eqv ((A * P) * I) (A * (P * I)) :=
  ⟨RE.eqv [A.re, A.im, P.re, P.im, I.re, I.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))) fun v => by qringc,
  RE.eqv [A.re, A.im, P.re, P.im, I.re, I.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))) fun v => by qringc⟩

theorem ar5 (a b c d : Cx) : Eqv ((a + -b) + -((c + -b) + -(d + -b))) ((a + -c) + -(-(d + -b))) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im, d.re, d.im]
    (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.add (.var 4) (.neg (.var 2))) (.neg (.add (.var 6) (.neg (.var 2))))))))
    (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.neg (.neg (.add (.var 6) (.neg (.var 2))))))) fun v => by qringc,
  RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im, d.re, d.im]
    (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.add (.var 5) (.neg (.var 3))) (.neg (.add (.var 7) (.neg (.var 3))))))))
    (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.neg (.neg (.add (.var 7) (.neg (.var 3))))))) fun v => by qringc⟩


theorem cancel_right {A B P : Cx} (ap : Apart0 P) (h : Eqv (A * P) (B * P)) : Eqv A B :=
  eqv_trans (eqv_symm (mul_one_eqv A)) (eqv_trans (mul_respects (eqv_refl A) (eqv_symm (mul_inv P ap)))
    (eqv_trans (eqv_symm (ar4 _ _ _)) (eqv_trans (mul_respects h (eqv_refl _)) (eqv_trans (ar4 _ _ _)
      (eqv_trans (mul_respects (eqv_refl B) (mul_inv P ap)) (mul_one_eqv B))))))

/-- `exp(I₁ − I₂ − (L_s − L_a)) = 1` from the two path identities and `e^L = u γ₁/γ₂`. -/
theorem exp_ratio_one {I1 I2 Ls La u g1a g1s g2a g2s iS iA : Cx} (hA : Eqv (exp I1 * g1a) g1s)
    (hB : Eqv (exp I2 * g2a) g2s) (eS : Eqv (exp Ls) (u * (g1s * iS))) (eA : Eqv (exp La) (u * (g1a * iA)))
    (hiS : Eqv (iS * g2s) (ofR (R.ofQ 1))) (hiA : Eqv (iA * g2a) (ofR (R.ofQ 1)))
    (apS : Apart0 g2s) (apL : Apart0 (exp Ls)) : Eqv (exp (I1 + -I2 + -(Ls + -La))) (ofR (R.ofQ 1)) := by
  have k1 : Eqv (exp (I1 + -I2 + -(Ls + -La)) * exp Ls) (exp I1 * (exp (-I2) * exp La)) :=
    eqv_trans (eqv_symm (exp_add _ _)) (eqv_trans (exp_respects (ar1 _ _ _ _))
      (eqv_trans (exp_add _ _) (mul_respects (eqv_refl _) (exp_add _ _))))
  have k2 : Eqv (exp (-I2) * g2s) g2a := eqv_trans (mul_respects (eqv_refl _) (eqv_symm hB)) (expneg_cancel I2 g2a)
  have k3 : Eqv ((exp (I1 + -I2 + -(Ls + -La)) * exp Ls) * g2s) (u * g1s) :=
    eqv_trans (mul_respects k1 (eqv_refl _)) (eqv_trans (ar2 _ _ _ _) (eqv_trans (mul_respects (eqv_refl _)
      (mul_respects eA k2)) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (ar3 _ _ _ _)
        (eqv_trans (mul_respects (eqv_refl _) hiA) (mul_one_eqv _)))) (eqv_trans (zl2 _ _ _)
          (mul_respects (eqv_refl _) hA)))))
  have k4 : Eqv (exp Ls * g2s) (u * g1s) :=
    eqv_trans (mul_respects eS (eqv_refl _)) (eqv_trans (ar3 _ _ _ _) (eqv_trans (mul_respects (eqv_refl _) hiS)
      (mul_one_eqv _)))
  exact cancel_apart apL (cancel_right apS (eqv_trans k3 (eqv_symm k4)))

/-- **Comparing two arguments**: if `u γ₁/γ₂` stays in `Re ≥ 1/(e+1)` along `[a, b]`, then
  `∫ γ₁'/γ₁ − ∫ γ₂'/γ₂ = log(u γ₁/γ₂)(b) − log(u γ₁/γ₂)(a)`. -/
theorem arg_ratio {γ1 γ1' γ2 γ2' : R → Cx} {M : Nat} {ωd1 ωd2 ωg1 ωg2 ωH : Nat → Nat} {c1 c2 B1 B2 B1' B2' : Nat}
    {a b : Q}
    (hd1 : HasDerivI γ1 γ1' a b ωd1) (hγe1 : ∀ x y, R.Eqv x y → Eqv (γ1 x) (γ1 y))
    (hlow1 : ∀ t, R.Le (R.ofQ (invSucc c1)) (norm (γ1 t)))
    (hB1 : ∀ t, R.Le (norm (γ1 t)) (R.ofQ (mq B1))) (hB1' : ∀ t, R.Le (norm (γ1' t)) (R.ofQ (mq B1')))
    (hgu1 : UCI (fun t => γ1' t * inv (γ1 t) ⟨c1, hlow1 t⟩) M ωg1)
    (hge1 : ∀ x y, R.Eqv x y → Eqv (γ1' x * inv (γ1 x) ⟨c1, hlow1 x⟩) (γ1' y * inv (γ1 y) ⟨c1, hlow1 y⟩))
    (hd2 : HasDerivI γ2 γ2' a b ωd2) (hγe2 : ∀ x y, R.Eqv x y → Eqv (γ2 x) (γ2 y))
    (hlow2 : ∀ t, R.Le (R.ofQ (invSucc c2)) (norm (γ2 t)))
    (hB2 : ∀ t, R.Le (norm (γ2 t)) (R.ofQ (mq B2))) (hB2' : ∀ t, R.Le (norm (γ2' t)) (R.ofQ (mq B2')))
    (hgu2 : UCI (fun t => γ2' t * inv (γ2 t) ⟨c2, hlow2 t⟩) M ωg2)
    (hge2 : ∀ x y, R.Eqv x y → Eqv (γ2' x * inv (γ2 x) ⟨c2, hlow2 x⟩) (γ2' y * inv (γ2 y) ⟨c2, hlow2 y⟩))
    (hab : Q.Lt a b) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hM : 1 ≤ M)
    {u : Cx} {e S U : Nat} (hU : R.Le (norm u) (R.ofQ (mq U)))
    (hLD : ∀ s : Q, Q.Le a s → Q.Le s b → LD e S (u * (γ1 (R.ofQ s) * inv (γ2 (R.ofQ s)) ⟨c2, hlow2 _⟩)))
    (hHu : UCI (fun t => γ1 t * inv (γ2 t) ⟨c2, hlow2 t⟩) M ωH) :
    Eqv (intI _ hgu1 ha hb + -intI _ hgu2 ha hb)
      (lgD e S _ (hLD b (Q.le_of_lt hab) (Q.le_refl b)) + -lgD e S _ (hLD a (Q.le_refl a) (Q.le_of_lt hab))) := by
  have hab' := Q.le_of_lt hab
  have hgu := uci_add hgu1 (uci_neg hgu2)
  have hge : ∀ x y, R.Eqv x y → Eqv (γ1' x * inv (γ1 x) ⟨c1, hlow1 x⟩ + -(γ2' x * inv (γ2 x) ⟨c2, hlow2 x⟩))
      (γ1' y * inv (γ1 y) ⟨c1, hlow1 y⟩ + -(γ2' y * inv (γ2 y) ⟨c2, hlow2 y⟩)) := fun x y h =>
    add_respects (hge1 x y h) (neg_respects (hge2 x y h))
  have lin : ∀ {s : Q} (hs : Q.Le (Q.abs s) (mq M)), Eqv (intI _ hgu ha hs) (intI _ hgu1 ha hs + -intI _ hgu2 ha hs) :=
    fun hs => eqv_trans (intI_add hgu1 (uci_neg hgu2) hgu ha hs) (add_respects (eqv_refl _) (intI_neg hgu2 (uci_neg hgu2) ha hs))
  have hC : ∀ y, R.Le (R.abs y) (R.ofQ (mq M)) → R.Le (norm (γ1' y * inv (γ1 y) ⟨c1, hlow1 y⟩ +
      -(γ2' y * inv (γ2 y) ⟨c2, hlow2 y⟩))) (R.ofQ (mq (elC c1 B1' + elC c2 B2'))) := fun y _ =>
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (lg_bd hlow1 hB1' y)
      (R.le_trans (R.le_of_eqv (norm_neg _)) (lg_bd hlow2 hB2' y))) (R.le_of_eqv (mq_addR _ _)))
  have hsM : ∀ s : Q, Q.Le a s → Q.Le s b → Q.Le (Q.abs s) (mq M) := fun s h1 h2 => abs_between h1 h2 ha hb
  have key := log_chain hgu hge hC hab ha hb (fun s h1 h2 => lgD e S _ (hLD s h1 h2))
    (fun s t h1 h2 h3 h4 hst => lg_resp _ _ (mul_respects (eqv_refl u) (mul_respects (hγe1 _ _ (R.ofQ_eqv hst))
      (inv_resp (hγe2 _ _ (R.ofQ_eqv hst)) _ _))))
    (W0 := ωH (2 * (lgK e S * U)))
    (fun s t h1 h2 h3 h4 hst => by
      have hl := lg_lip (hLD s h1 h2) (hLD t h3 h4)
      have hsm : R.Le (R.abs (R.ofQ t + -R.ofQ s)) (R.ofQ (invSucc (ωH (2 * (lgK e S * U))))) :=
        R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (R.eqv_symm (ofQ_sub _ _))) (R.abs_ofQ_eqv _)))
          (R.ofQ_le hst)
      have hd := hHu (2 * (lgK e S * U)) (R.ofQ t) (R.ofQ s) (R.abs_ofQ_le (hsM t h3 h4)) (R.abs_ofQ_le (hsM s h1 h2)) hsm
      refine R.le_trans hl (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
        (R.le_trans (R.le_of_eqv (norm_respects (zl4 _ _ _))) (R.le_trans (norm_mul_le _ _)
          (rmul_le2 hU hd (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))))) ?_)
      exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (lgK e S)))
        (.mul (.const (mq U)) (.const (invSucc (2 * (lgK e S * U))))))
        (e2 := .const (ofInt ((lgK e S * U : Nat) : Int) * invSucc (2 * (lgK e S * U)))) fun v => by qringc))
        (R.ofQ_le (ofInt_mul_invSucc_le (by omega))))
    (fun s h1 h2 hs => by
      have e1 := exp_logderiv (hd1.sub (Q.le_refl a) h2) hγe1 hlow1 hB1 hB1' hgu1 hge1 h1 ha hs hM
      have e2 := exp_logderiv (hd2.sub (Q.le_refl a) h2) hγe2 hlow2 hB2 hB2' hgu2 hge2 h1 ha hs hM
      have hz := hLD s (Q.le_of_lt h1) h2
      have hza := hLD a (Q.le_refl a) hab'
      have E := exp_ratio_one e1 e2 (Cx.exp_log _ (R.posBound_of_ge e hz.1)) (Cx.exp_log _ (R.posBound_of_ge e hza.1))
        (eqv_trans (mul_comm _ _) (mul_inv (γ2 (R.ofQ s)) ⟨c2, hlow2 _⟩))
        (eqv_trans (mul_comm _ _) (mul_inv (γ2 (R.ofQ a)) ⟨c2, hlow2 _⟩)) ⟨c2, hlow2 _⟩
        (apart_ld hz (eqv_symm (Cx.exp_log _ (R.posBound_of_ge e hz.1))))
      obtain ⟨n, hn⟩ := exp_one_int E
      exact ⟨n, eqv_trans (add_respects (lin hs) (eqv_refl _)) hn⟩)
  exact eqv_trans (eqv_symm (lin hb)) key

/-- **The two arguments differ by at most `π`.** -/
theorem arg_ratio_im {γ1 γ1' γ2 γ2' : R → Cx} {M : Nat} {ωd1 ωd2 ωg1 ωg2 ωH : Nat → Nat} {c1 c2 B1 B2 B1' B2' : Nat}
    {a b : Q}
    (hd1 : HasDerivI γ1 γ1' a b ωd1) (hγe1 : ∀ x y, R.Eqv x y → Eqv (γ1 x) (γ1 y))
    (hlow1 : ∀ t, R.Le (R.ofQ (invSucc c1)) (norm (γ1 t)))
    (hB1 : ∀ t, R.Le (norm (γ1 t)) (R.ofQ (mq B1))) (hB1' : ∀ t, R.Le (norm (γ1' t)) (R.ofQ (mq B1')))
    (hgu1 : UCI (fun t => γ1' t * inv (γ1 t) ⟨c1, hlow1 t⟩) M ωg1)
    (hge1 : ∀ x y, R.Eqv x y → Eqv (γ1' x * inv (γ1 x) ⟨c1, hlow1 x⟩) (γ1' y * inv (γ1 y) ⟨c1, hlow1 y⟩))
    (hd2 : HasDerivI γ2 γ2' a b ωd2) (hγe2 : ∀ x y, R.Eqv x y → Eqv (γ2 x) (γ2 y))
    (hlow2 : ∀ t, R.Le (R.ofQ (invSucc c2)) (norm (γ2 t)))
    (hB2 : ∀ t, R.Le (norm (γ2 t)) (R.ofQ (mq B2))) (hB2' : ∀ t, R.Le (norm (γ2' t)) (R.ofQ (mq B2')))
    (hgu2 : UCI (fun t => γ2' t * inv (γ2 t) ⟨c2, hlow2 t⟩) M ωg2)
    (hge2 : ∀ x y, R.Eqv x y → Eqv (γ2' x * inv (γ2 x) ⟨c2, hlow2 x⟩) (γ2' y * inv (γ2 y) ⟨c2, hlow2 y⟩))
    (hab : Q.Lt a b) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hM : 1 ≤ M)
    {u : Cx} {e S U : Nat} (hU : R.Le (norm u) (R.ofQ (mq U)))
    (hLD : ∀ s : Q, Q.Le a s → Q.Le s b → LD e S (u * (γ1 (R.ofQ s) * inv (γ2 (R.ofQ s)) ⟨c2, hlow2 _⟩)))
    (hHu : UCI (fun t => γ1 t * inv (γ2 t) ⟨c2, hlow2 t⟩) M ωH) :
    R.Le (R.abs (intI _ hgu1 ha hb + -intI _ hgu2 ha hb).im) (R.piHalf + R.piHalf) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (arg_ratio hd1 hγe1 hlow1 hB1 hB1' hgu1 hge1 hd2 hγe2 hlow2 hB2 hB2' hgu2
    hge2 hab ha hb hM hU hLD hHu).2))
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.abs_arctan_le_piHalf _)
      (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.abs_arctan_le_piHalf _))))

end Cx

end TDLean.Constructive
