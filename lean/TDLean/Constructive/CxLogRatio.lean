/-
  TDLean.Constructive.CxLogRatio -- **comparing two paths through any continuous logarithm of their ratio**,
  toward the `Γ` factor of `N(T)`.

  `Cx.arg_ratio` compares `∫ γ₁'/γ₁` with `∫ γ₂'/γ₂` when `uγ₁/γ₂` stays in a half-plane, using the
  principal logarithm. Here the logarithm is arbitrary: if `L` moves by at most `1/2` over small steps and
  `e^{L(s)} = uγ₁(s)/γ₂(s)` at every rational `s`, then
  **`∫ γ₁'/γ₁ − ∫ γ₂'/γ₂ = L(b) − L(a)`** (`Cx.log_ratio`), and the arguments differ by `Im L(b) − Im L(a)`
  (`Cx.log_ratio_im`). With `γ₁ = ξ`, `γ₂ = ζ` and `L` built from Stirling's exponent (`Cx.Sx_close`) this
  gives the `Γ`, `π^{−s/2}` and polynomial factors of `ξ` without differentiating `Γ`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxStirCont

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem kk_alg (ea P K es : Cx) : Eqv ((ea * P) * (K * es)) (es * (P * (K * ea))) :=
  ⟨RE.eqv [ea.re, ea.im, P.re, P.im, K.re, K.im, es.re, es.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
    (e2 := (.add (.mul (.var 6) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))))))) (.neg (.mul (.var 7) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))))))))) fun v => by qringc,
  RE.eqv [ea.re, ea.im, P.re, P.im, K.re, K.im, es.re, es.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
    (e2 := (.add (.mul (.var 6) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1))))))) (.mul (.var 7) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))))))))) fun v => by qringc⟩

theorem lr_pr_alg (g2 i1 g1 i2 : Cx) : Eqv ((g2 * i1) * (g1 * i2)) ((g1 * i1) * (g2 * i2)) :=
  ⟨RE.eqv [g2.re, g2.im, i1.re, i1.im, g1.re, g1.im, i2.re, i2.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
    (e2 := (.add (.mul (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3)))) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))) (.neg (.mul (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2))) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))))))) fun v => by qringc,
  RE.eqv [g2.re, g2.im, i1.re, i1.im, g1.re, g1.im, i2.re, i2.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
    (e2 := (.add (.mul (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3)))) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))) (.mul (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2))) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))))) fun v => by qringc⟩

/-- `e^z` is apart from `0`, with a bound from `‖z‖ ≤ B`. -/
def apart_exp {z : Cx} {B : Nat} (hz : R.Le (norm z) (R.ofQ (mq B))) : Apart0 (exp z) :=
  ⟨2 * eB B, by
    have hn := norm_exp_ball (R.le_of_eqv_of_le (norm_neg z) hz)
    have h1 : R.Le (R.ofQ 1) (norm (exp z) * R.ofQ (mq (2 * eB B))) :=
      R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_respects (exp_mul_exp_neg' z)) norm_ofR_one)))
        (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _) hn))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (2 * eB B)))
      (e2 := .mul (.const (invSucc (2 * eB B))) (.const 1)) fun v => by first | qr2 | qrh2 | qringc)) ?_
    refine R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg _) h1) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm (exp z)]
      (e1 := .mul (.const (invSucc (2 * eB B))) (.mul (.var 0) (.const (mq (2 * eB B)))))
      (e2 := .mul (.var 0) (.const (mq (2 * eB B) * invSucc (2 * eB B)))) fun v => by
        generalize 2 * eB B = n; qringc)) ?_
    refine R.le_trans (R.mul_le_mul_left' (norm_nonneg _) (R.ofQ_le (mq_mul_inv_le _))) (R.le_of_eqv ?_)
    exact RE.eqv [norm (exp z)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by first | qr2 | qrh2 | qringc⟩

/-- **`∫ γ₁'/γ₁ − ∫ γ₂'/γ₂ = L(b) − L(a)`** for any continuous logarithm `L` of `uγ₁/γ₂`. -/
theorem log_ratio {γ1 γ1' γ2 γ2' : R → Cx} {M : Nat} {ωd1 ωd2 ωg1 ωg2 : Nat → Nat} {c1 c2 B1 B2 B1' B2' : Nat}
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
    (hab : Q.Lt a b) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hM : 1 ≤ M) (u : Cx)
    (L : (s : Q) → Q.Le a s → Q.Le s b → Cx)
    (hLe : ∀ s t h1 h2 h3 h4, Q.Eqv s t → Eqv (L s h1 h2) (L t h3 h4))
    {W0 : Nat} (hL : ∀ s t h1 h2 h3 h4, Q.Le (Q.abs (t - s)) (invSucc W0) →
      R.Le (norm (L t h3 h4 + -L s h1 h2)) (R.ofQ (invSucc 1)))
    (hexpL : ∀ s h1 h2, Eqv (exp (L s h1 h2)) (u * (γ1 (R.ofQ s) * inv (γ2 (R.ofQ s)) ⟨c2, hlow2 _⟩)))
    (apL : ∀ s h1 h2, Apart0 (exp (L s h1 h2))) :
    Eqv (intI _ hgu1 ha hb + -intI _ hgu2 ha hb)
      (L b (Q.le_of_lt hab) (Q.le_refl b) + -L a (Q.le_refl a) (Q.le_of_lt hab)) := by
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
  have key := log_chain hgu hge hC hab ha hb L hLe (W0 := W0) hL
    (fun s h1 h2 hs => by
      have e1 := exp_logderiv (hd1.sub (Q.le_refl a) h2) hγe1 hlow1 hB1 hB1' hgu1 hge1 h1 ha hs hM
      have e2 := exp_logderiv (hd2.sub (Q.le_refl a) h2) hγe2 hlow2 hB2 hB2' hgu2 hge2 h1 ha hs hM
      have E := exp_ratio_one e1 e2 (hexpL s (Q.le_of_lt h1) h2) (hexpL a (Q.le_refl a) hab')
        (eqv_trans (mul_comm _ _) (mul_inv (γ2 (R.ofQ s)) ⟨c2, hlow2 _⟩))
        (eqv_trans (mul_comm _ _) (mul_inv (γ2 (R.ofQ a)) ⟨c2, hlow2 _⟩)) ⟨c2, hlow2 _⟩
        (apL s (Q.le_of_lt h1) h2)
      obtain ⟨n, hn⟩ := exp_one_int E
      exact ⟨n, eqv_trans (add_respects (lin hs) (eqv_refl _)) hn⟩)
  exact eqv_trans (eqv_symm (lin hb)) key

/-- **`∫ γ₁'/γ₁ − ∫ γ₂'/γ₂ = L(b) − L(a)`** when `γ₁/γ₂ = K e^{L}` along `[a, b]` with `L` bounded and
  continuous. -/
theorem log_ratio_K {γ1 γ1' γ2 γ2' : R → Cx} {M : Nat} {ωd1 ωd2 ωg1 ωg2 : Nat → Nat} {c1 c2 B1 B2 B1' B2' : Nat}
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
    (L : (s : Q) → Q.Le a s → Q.Le s b → Cx)
    (hLe : ∀ s t h1 h2 h3 h4, Q.Eqv s t → Eqv (L s h1 h2) (L t h3 h4))
    {W0 : Nat} (hL : ∀ s t h1 h2 h3 h4, Q.Le (Q.abs (t - s)) (invSucc W0) →
      R.Le (norm (L t h3 h4 + -L s h1 h2)) (R.ofQ (invSucc 1)))
    {BL : Nat} (hLB : ∀ s h1 h2, R.Le (norm (L s h1 h2)) (R.ofQ (mq BL))) (K : Cx)
    (hK : ∀ s h1 h2, Eqv (γ1 (R.ofQ s) * inv (γ2 (R.ofQ s)) ⟨c2, hlow2 _⟩) (K * exp (L s h1 h2))) :
    Eqv (intI _ hgu1 ha hb + -intI _ hgu2 ha hb)
      (L b (Q.le_of_lt hab) (Q.le_refl b) + -L a (Q.le_refl a) (Q.le_of_lt hab)) := by
  have hab' := Q.le_of_lt hab
  have hP : Eqv ((γ2 (R.ofQ a) * inv (γ1 (R.ofQ a)) ⟨c1, hlow1 _⟩) * (γ1 (R.ofQ a) * inv (γ2 (R.ofQ a)) ⟨c2, hlow2 _⟩))
      (ofR (R.ofQ 1)) :=
    eqv_trans (lr_pr_alg _ _ _ _) (eqv_trans (mul_respects (mul_inv _ _) (mul_inv _ _)) one11_alg)
  refine log_ratio hd1 hγe1 hlow1 hB1 hB1' hgu1 hge1 hd2 hγe2 hlow2 hB2 hB2' hgu2 hge2 hab ha hb hM
    (exp (L a (Q.le_refl a) hab') * (γ2 (R.ofQ a) * inv (γ1 (R.ofQ a)) ⟨c1, hlow1 _⟩)) L hLe hL ?_
    (fun s h1 h2 => apart_exp (hLB s h1 h2))
  intro s h1 h2
  refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) (hK s h1 h2)) (eqv_trans (kk_alg _ _ _ _) ?_))
  exact eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (hK a _ hab'))) hP))
    (mul_one_eqv _)

end Cx

end TDLean.Constructive
