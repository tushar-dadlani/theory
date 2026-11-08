/-
  TDLean.PureReal.CLogRatio308 -- **H185: comparing two paths through any continuous logarithm of their ratio, with
  no axioms at all** (the parts of `TDLean.Constructive.CxLogRatio` the height-308 chain uses).

  If `L` moves by at most `1/2` over small steps and `e^{L(s)} = u γ₁(s)/γ₂(s)` at every rational `s`, then
  **`∫ γ₁'/γ₁ − ∫ γ₂'/γ₂ = L(b) − L(a)`** (`C.log_ratio`); the same when `γ₁/γ₂ = K e^{L}` with `L` bounded
  (`C.log_ratio_K`). `e^z` is apart from `0` with an explicit bound (`C.apart_exp`).

  Guards: `TDLean/Audit/PureRealWave225.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CStirCont308
import TDLean.PureReal.CArgRatio308
import TDLean.PureReal.CArgSeg308
import TDLean.PureReal.CExpOneInt

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def kk_algL : CE := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))
def kk_algR : CE := .mul (.var 3) (.mul (.var 1) (.mul (.var 2) (.var 0)))

theorem kk_alg (ea P K es : C) : Eqv ((ea * P) * (K * es)) (es * (P * (K * ea))) := by
  have e : Eqv (kk_algL.toC [ea, P, K, es]) (kk_algR.toC [ea, P, K, es]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def lr_pr_algL : CE := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))
def lr_pr_algR : CE := .mul (.mul (.var 2) (.var 1)) (.mul (.var 0) (.var 3))

theorem lr_pr_alg (g2 i1 g1 i2 : C) : Eqv ((g2 * i1) * (g1 * i2)) ((g1 * i1) * (g2 * i2)) := by
  have e : Eqv (lr_pr_algL.toC [g2, i1, g1, i2]) (lr_pr_algR.toC [g2, i1, g1, i2]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- `X·n ≥ 1` and `X ≥ 0` give `X ≥ 1/(n+1)`. -/
theorem ge_inv_of_mul_ge {X : R} {n : Nat} (hX : R.Le (R.ofQ 0) X) (h : R.Le (R.ofQ 1) (X * R.ofQ (qn n))) :
    R.Le (R.ofQ (invSucc n)) X := by
  have hq : Q.Le (qn n * invSucc n) (invSucc 0) :=
    Q.ofNat_mul_invSucc_le (Nat.le_trans (Nat.le_of_eq (Nat.mul_one n)) (Nat.le_succ n))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc n)) (e2 := .mul (.const (invSucc n)) (.const 1)) fun _ => by
    show Q.Eqv (invSucc n) (invSucc n * 1); generalize invSucc n = i; pring)) ?_
  refine R.le_trans (R.mul_le_mul_ofQ (Q.invSucc_nonneg _) h) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .mul (.const (invSucc n)) (.mul (.var 0) (.const (qn n))))
    (e2 := .mul (.var 0) (.const (qn n * invSucc n))) fun v => by
      show Q.Eqv (invSucc n * (v 0 * qn n)) (v 0 * (qn n * invSucc n)); generalize invSucc n = i; generalize qn n = c;
        generalize v 0 = u; pring)) ?_
  refine R.le_trans (R.mul_le_mul_left hX (R.ofQ_le hq)) (R.le_of_eqv ?_)
  exact RE.eqv [X] (e1 := .mul (.var 0) (.const (invSucc 0))) (e2 := .var 0) fun v => by
    show Q.Eqv (v 0 * invSucc 0) (v 0); generalize v 0 = u; pring

/-- `e^z` is apart from `0`, with a bound from `n1 z ≤ B`. -/
def apart_exp {z : C} {B : Nat} (hz : R.Le (n1 z) (R.ofQ (qn B))) : Apart0 (cexp z) :=
  ⟨2 * eB B, by
    have hn := norm_exp_ball (R.le_of_eqv_of_le (n1_neg z) hz)
    have h1 : R.Le (R.ofQ 1) (n1 (cexp z) * R.ofQ (qn (2 * eB B))) :=
      R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (n1_respects (exp_mul_exp_neg' z)) n1_ofR_one)))
        (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_left (n1_nonneg _) hn))
    exact ge_inv_of_mul_ge (n1_nonneg _) h1⟩

/-- **`∫ γ₁'/γ₁ − ∫ γ₂'/γ₂ = L(b) − L(a)`** for any continuous logarithm `L` of `uγ₁/γ₂`. -/
theorem log_ratio {γ1 γ1' γ2 γ2' : R → C} {M : Nat} {ωd1 ωd2 ωg1 ωg2 : Nat → Nat} {c1 c2 B1 B2 B1' B2' : Nat}
    {a b : Q}
    (hd1 : HasDerivI γ1 γ1' a b ωd1) (hγe1 : ∀ x y, R.Eqv x y → Eqv (γ1 x) (γ1 y))
    (hlow1 : ∀ t, R.Le (R.ofQ (invSucc c1)) (n1 (γ1 t)))
    (hB1 : ∀ t, R.Le (n1 (γ1 t)) (R.ofQ (qn B1))) (hB1' : ∀ t, R.Le (n1 (γ1' t)) (R.ofQ (qn B1')))
    (hgu1 : UCI (fun t => γ1' t * invA (γ1 t) ⟨c1, hlow1 t⟩) M ωg1)
    (hge1 : ∀ x y, R.Eqv x y → Eqv (γ1' x * invA (γ1 x) ⟨c1, hlow1 x⟩) (γ1' y * invA (γ1 y) ⟨c1, hlow1 y⟩))
    (hd2 : HasDerivI γ2 γ2' a b ωd2) (hγe2 : ∀ x y, R.Eqv x y → Eqv (γ2 x) (γ2 y))
    (hlow2 : ∀ t, R.Le (R.ofQ (invSucc c2)) (n1 (γ2 t)))
    (hB2 : ∀ t, R.Le (n1 (γ2 t)) (R.ofQ (qn B2))) (hB2' : ∀ t, R.Le (n1 (γ2' t)) (R.ofQ (qn B2')))
    (hgu2 : UCI (fun t => γ2' t * invA (γ2 t) ⟨c2, hlow2 t⟩) M ωg2)
    (hge2 : ∀ x y, R.Eqv x y → Eqv (γ2' x * invA (γ2 x) ⟨c2, hlow2 x⟩) (γ2' y * invA (γ2 y) ⟨c2, hlow2 y⟩))
    (hab : Q.Lt a b) (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) (hM : 1 ≤ M) (u : C)
    (L : (s : Q) → Q.Le a s → Q.Le s b → C)
    (hLe : ∀ s t h1 h2 h3 h4, Q.Eqv s t → Eqv (L s h1 h2) (L t h3 h4))
    {W0 : Nat} (hL : ∀ s t h1 h2 h3 h4, Q.Le (Q.abs (t + -s)) (invSucc W0) →
      R.Le (n1 (L t h3 h4 + -L s h1 h2)) (R.ofQ (invSucc 1)))
    (hexpL : ∀ s h1 h2, Eqv (cexp (L s h1 h2)) (u * (γ1 (R.ofQ s) * invA (γ2 (R.ofQ s)) ⟨c2, hlow2 _⟩)))
    (apL : ∀ s h1 h2, Apart0 (cexp (L s h1 h2))) :
    Eqv (intI _ hgu1 ha hb + -intI _ hgu2 ha hb)
      (L b (Q.le_of_lt hab) (Q.le_refl b) + -L a (Q.le_refl a) (Q.le_of_lt hab)) := by
  have hab' := Q.le_of_lt hab
  have hgu := uci_add hgu1 (uci_neg hgu2)
  have hge : ∀ x y, R.Eqv x y → Eqv (γ1' x * invA (γ1 x) ⟨c1, hlow1 x⟩ + -(γ2' x * invA (γ2 x) ⟨c2, hlow2 x⟩))
      (γ1' y * invA (γ1 y) ⟨c1, hlow1 y⟩ + -(γ2' y * invA (γ2 y) ⟨c2, hlow2 y⟩)) := fun x y h =>
    add_respects (hge1 x y h) (neg_respects (hge2 x y h))
  have lin : ∀ {s : Q} (hs : Q.Le (Q.abs s) (qn M)), Eqv (intI _ hgu ha hs) (intI _ hgu1 ha hs + -intI _ hgu2 ha hs) :=
    fun hs => eqv_trans (intI_add hgu1 (uci_neg hgu2) hgu ha hs) (add_respects (eqv_refl _) (intI_neg hgu2 (uci_neg hgu2) ha hs))
  have hC : ∀ y, R.Le (R.abs y) (R.ofQ (qn M)) → R.Le (n1 (γ1' y * invA (γ1 y) ⟨c1, hlow1 y⟩ +
      -(γ2' y * invA (γ2 y) ⟨c2, hlow2 y⟩))) (R.ofQ (qn (elC c1 B1' + elC c2 B2'))) := fun y _ =>
    R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (lg_bd hlow1 hB1' y)
      (R.le_trans (R.le_of_eqv (n1_neg _)) (lg_bd hlow2 hB2' y))) (R.le_of_eqv (mq_addR _ _)))
  have key := log_chain hgu hge hC hab ha hb L hLe (W0 := W0) hL
    (fun s h1 h2 hs => by
      have e1 := exp_logderiv (hd1.sub (Q.le_refl a) h2) hγe1 hlow1 hB1 hB1' hgu1 hge1 h1 ha hs hM
      have e2 := exp_logderiv (hd2.sub (Q.le_refl a) h2) hγe2 hlow2 hB2 hB2' hgu2 hge2 h1 ha hs hM
      have E := exp_ratio_one e1 e2 (hexpL s (Q.le_of_lt h1) h2) (hexpL a (Q.le_refl a) hab')
        (eqv_trans (mul_comm _ _) (mul_invA (γ2 (R.ofQ s)) ⟨c2, hlow2 _⟩))
        (eqv_trans (mul_comm _ _) (mul_invA (γ2 (R.ofQ a)) ⟨c2, hlow2 _⟩)) ⟨c2, hlow2 _⟩
        (apL s (Q.le_of_lt h1) h2)
      obtain ⟨n, hn⟩ := exp_one_int E
      exact ⟨n, eqv_trans (add_respects (lin hs) (eqv_refl _)) hn⟩)
  exact eqv_trans (eqv_symm (lin hb)) key

/-- **`∫ γ₁'/γ₁ − ∫ γ₂'/γ₂ = L(b) − L(a)`** when `γ₁/γ₂ = K e^{L}` along `[a, b]` with `L` bounded and continuous. -/
theorem log_ratio_K {γ1 γ1' γ2 γ2' : R → C} {M : Nat} {ωd1 ωd2 ωg1 ωg2 : Nat → Nat} {c1 c2 B1 B2 B1' B2' : Nat}
    {a b : Q}
    (hd1 : HasDerivI γ1 γ1' a b ωd1) (hγe1 : ∀ x y, R.Eqv x y → Eqv (γ1 x) (γ1 y))
    (hlow1 : ∀ t, R.Le (R.ofQ (invSucc c1)) (n1 (γ1 t)))
    (hB1 : ∀ t, R.Le (n1 (γ1 t)) (R.ofQ (qn B1))) (hB1' : ∀ t, R.Le (n1 (γ1' t)) (R.ofQ (qn B1')))
    (hgu1 : UCI (fun t => γ1' t * invA (γ1 t) ⟨c1, hlow1 t⟩) M ωg1)
    (hge1 : ∀ x y, R.Eqv x y → Eqv (γ1' x * invA (γ1 x) ⟨c1, hlow1 x⟩) (γ1' y * invA (γ1 y) ⟨c1, hlow1 y⟩))
    (hd2 : HasDerivI γ2 γ2' a b ωd2) (hγe2 : ∀ x y, R.Eqv x y → Eqv (γ2 x) (γ2 y))
    (hlow2 : ∀ t, R.Le (R.ofQ (invSucc c2)) (n1 (γ2 t)))
    (hB2 : ∀ t, R.Le (n1 (γ2 t)) (R.ofQ (qn B2))) (hB2' : ∀ t, R.Le (n1 (γ2' t)) (R.ofQ (qn B2')))
    (hgu2 : UCI (fun t => γ2' t * invA (γ2 t) ⟨c2, hlow2 t⟩) M ωg2)
    (hge2 : ∀ x y, R.Eqv x y → Eqv (γ2' x * invA (γ2 x) ⟨c2, hlow2 x⟩) (γ2' y * invA (γ2 y) ⟨c2, hlow2 y⟩))
    (hab : Q.Lt a b) (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M)) (hM : 1 ≤ M)
    (L : (s : Q) → Q.Le a s → Q.Le s b → C)
    (hLe : ∀ s t h1 h2 h3 h4, Q.Eqv s t → Eqv (L s h1 h2) (L t h3 h4))
    {W0 : Nat} (hL : ∀ s t h1 h2 h3 h4, Q.Le (Q.abs (t + -s)) (invSucc W0) →
      R.Le (n1 (L t h3 h4 + -L s h1 h2)) (R.ofQ (invSucc 1)))
    {BL : Nat} (hLB : ∀ s h1 h2, R.Le (n1 (L s h1 h2)) (R.ofQ (qn BL))) (K : C)
    (hK : ∀ s h1 h2, Eqv (γ1 (R.ofQ s) * invA (γ2 (R.ofQ s)) ⟨c2, hlow2 _⟩) (K * cexp (L s h1 h2))) :
    Eqv (intI _ hgu1 ha hb + -intI _ hgu2 ha hb)
      (L b (Q.le_of_lt hab) (Q.le_refl b) + -L a (Q.le_refl a) (Q.le_of_lt hab)) := by
  have hab' := Q.le_of_lt hab
  have hP : Eqv ((γ2 (R.ofQ a) * invA (γ1 (R.ofQ a)) ⟨c1, hlow1 _⟩) * (γ1 (R.ofQ a) * invA (γ2 (R.ofQ a)) ⟨c2, hlow2 _⟩))
      (ofR (R.ofQ 1)) :=
    eqv_trans (lr_pr_alg _ _ _ _) (eqv_trans (mul_respects (mul_invA _ _) (mul_invA _ _)) one11_alg)
  refine log_ratio hd1 hγe1 hlow1 hB1 hB1' hgu1 hge1 hd2 hγe2 hlow2 hB2 hB2' hgu2 hge2 hab ha hb hM
    (cexp (L a (Q.le_refl a) hab') * (γ2 (R.ofQ a) * invA (γ1 (R.ofQ a)) ⟨c1, hlow1 _⟩)) L hLe hL ?_
    (fun s h1 h2 => apart_exp (hLB s h1 h2))
  intro s h1 h2
  refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) (hK s h1 h2)) (eqv_trans (kk_alg _ _ _ _) ?_))
  exact eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (hK a _ hab'))) hP))
    (mul_one_eqv _)

end C

end TDLean.PureReal
