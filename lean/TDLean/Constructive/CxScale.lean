/-
  TDLean.Constructive.CxScale -- **rescaling integrals** by positive rationals `r = p/(q+1)`:
  `r ∫ₐᵇ f(ru) du = ∫_{ra}^{rb} f`, and `r ∫_ℝ f(ru) du = ∫_ℝ f`.

  Riemann sums: the grid of `[a, b]` scaled by `r` is the grid of `[ra, rb]`, and a mesh `δ` there
  is a mesh `≤ (q+1) δ` here. On the line, through truncations at `(q+1)L` and `pL`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLineTrunc
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- The rational `p/(q+1)`. -/
abbrev qr (p q : Nat) : Q := mq p * invSucc q

theorem step_scale (r a b : Q) (N : Nat) :
    Q.Eqv (R.step (r * a) (r * b) N) (r * R.step a b N) := by
  unfold R.step; simp only [Q.sub_def']; unfold Q.Eqv
  simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; iring

theorem pt_scale (r a b : Q) (N i : Nat) :
    Q.Eqv (R.pt (r * a) (r * b) N i) (r * R.pt a b N i) := by
  unfold R.pt R.step; simp only [Q.sub_def']; unfold Q.Eqv
  simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; iring

/-- `|x| ≤ (q+1) |r x|` for `r = p/(q+1)`, `p ≥ 1`. -/
theorem abs_le_scaled {p q : Nat} (hp : 1 ≤ p) (x : Q) :
    Q.Le (Q.abs x) (mq (q + 1) * Q.abs (qr p q * x)) := by
  have hx := Q.abs_nonneg x
  have e : Q.Eqv (mq (q + 1) * Q.abs (qr p q * x)) (mq p * Q.abs x) := by
    refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (Q.eqv_trans (abs_mul _ _)
      (Q.mul_respects (Q.abs_of_nonneg (Q.mul_nonneg (ofInt_nonneg p) (invSucc_nonneg q)))
        (Q.eqv_refl _)))) ?_
    generalize Q.abs x = y
    unfold qr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)
  refine Q.le_of_le_of_eqv ?_ (Q.eqv_symm e)
  generalize Q.abs x = y at hx
  have h1 : Q.Le 1 (mq p) := by
    unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; omega
  exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm (one_mul' y)))
    (Q.mul_le_mul (by unfold Q.Le; decide) h1 hx (Q.le_refl y))

theorem qr_nonneg (p q : Nat) : Q.Le 0 (qr p q) := Q.mul_nonneg (ofInt_nonneg p) (invSucc_nonneg q)

/-- **`r ∫ₐᵇ f(ru) du = ∫_{ra}^{rb} f`** for `r = p/(q+1)`, `p ≥ 1`. -/
theorem R.integral_scale {f : R → R} {M M' : Nat} {ω ω' : Nat → Nat} {p q : Nat} (hp : 1 ≤ p)
    (hf : R.UCOn f M ω) (hg : R.UCOn (fun x => f (R.ofQ (qr p q) * x)) M' ω')
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y)) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M')) (hb : Q.Le (Q.abs b) (mq M'))
    (ha' : Q.Le (Q.abs (qr p q * a)) (mq M)) (hb' : Q.Le (Q.abs (qr p q * b)) (mq M)) :
    R.Eqv (R.ofQ (qr p q) * R.integral hg ha hb) (R.integral hf ha' hb') := by
  have hr := qr_nonneg p q
  refine R.integral_unique (δ1 := fun k => (q + 1) * (ω' (2 * k + 1) + 1)) ?_ (R.integral_spec hf ha' hb')
  intro k N hm
  have hs := step_scale (qr p q) a b N
  have hmesh : Q.Le (Q.abs (R.step a b N)) (invSucc (ω' (2 * k + 1))) := by
    refine Q.le_trans (abs_le_scaled hp _) (Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _)
      (Q.le_of_eqv_of_le (Q.abs_respects hs) hm)) ?_)
    exact Q.le_of_eqv_of_le (Q.eqv_refl _) (ofInt_mul_invSucc_le (Nat.le_succ _))
  have sp := R.integral_spec hg ha hb k N hmesh
  have hRS : R.Eqv (R.RS f (qr p q * a) (qr p q * b) N)
      (R.ofQ (qr p q) * R.RS (fun x => f (R.ofQ (qr p q) * x)) a b N) := by
    unfold R.RS
    refine R.eqv_trans (R.sumR_congr fun i _ => ?_) (R.sumR_smul _ _ N)
    refine R.eqv_trans (R.mul_respects (hfe _ _ (R.eqv_trans (R.ofQ_eqv (pt_scale _ a b N i))
      (RE.eqv [] (e1 := .const (qr p q * R.pt a b N i))
        (e2 := .mul (.const (qr p q)) (.const (R.pt a b N i))) fun _ => Q.eqv_refl _)))
      (R.ofQ_eqv hs)) ?_
    exact RE.eqv [f (R.ofQ (qr p q) * R.ofQ (R.pt a b N i))]
      (e1 := .mul (.var 0) (.const (qr p q * R.step a b N)))
      (e2 := .mul (.const (qr p q)) (.mul (.var 0) (.const (R.step a b N)))) fun v => by qring
  generalize R.integral hg ha hb = J at sp ⊢
  generalize R.RS (fun x => f (R.ofQ (qr p q) * x)) a b N = G at sp hRS
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _)
    (R.neg_respects hRS)) (RE.eqv [J, G]
      (e1 := .add (.mul (.const (qr p q)) (.var 0)) (.neg (.mul (.const (qr p q)) (.var 1))))
      (e2 := .mul (.const (qr p q)) (.add (.var 0) (.neg (.var 1)))) fun v => by qring)))
    (R.le_of_eqv_of_le (R.abs_mul_eqv _ _) ?_)
  refine R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le hr)))
    (R.abs_nonneg _)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hr) sp) (R.le_of_eqv ?_))
  have e : Q.Eqv (qr p q * (invSucc k * Q.abs (b - a)))
      (invSucc k * Q.abs (qr p q * b - qr p q * a)) := by
    have e1 : Q.Eqv (qr p q * b - qr p q * a) (qr p q * (b - a)) := by
      simp only [Q.sub_def']; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; iring
    refine Q.eqv_symm (Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (Q.eqv_trans (Q.abs_respects e1)
      (Q.eqv_trans (abs_mul _ _) (Q.mul_respects (Q.abs_of_nonneg hr) (Q.eqv_refl _))))) ?_)
    generalize Q.abs (b - a) = y
    unfold qr Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring
  exact RE.eqv [] (e1 := .mul (.const (qr p q)) (.const (invSucc k * Q.abs (b - a))))
    (e2 := .const (invSucc k * Q.abs (qr p q * b - qr p q * a))) fun v => by
      simp only [RE.ev]; exact e

namespace Cx

theorem ofRmul_re (r : R) (I : Cx) : R.Eqv (ofR r * I).re (r * I.re) :=
  RE.eqv [r, I.re, I.im] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))
    (e2 := .mul (.var 0) (.var 1)) fun v => by qringc

theorem ofRmul_im (r : R) (I : Cx) : R.Eqv (ofR r * I).im (r * I.im) :=
  RE.eqv [r, I.re, I.im] (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1)))
    (e2 := .mul (.var 0) (.var 2)) fun v => by qringc

/-- **`r ∫ₐᵇ g(ru) du = ∫_{ra}^{rb} g`.** -/
theorem intI_scale {g : R → Cx} {M M' : Nat} {ω ω' : Nat → Nat} {p q : Nat} (hp : 1 ≤ p)
    (hg : UCI g M ω) (hg' : UCI (fun x => g (R.ofQ (qr p q) * x)) M' ω')
    (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y)) {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M')) (hb : Q.Le (Q.abs b) (mq M'))
    (ha' : Q.Le (Q.abs (qr p q * a)) (mq M)) (hb' : Q.Le (Q.abs (qr p q * b)) (mq M)) :
    Eqv (ofR (R.ofQ (qr p q)) * intI (fun x => g (R.ofQ (qr p q) * x)) hg' ha hb)
      (intI g hg ha' hb') :=
  ⟨R.eqv_trans (ofRmul_re _ _) (R.integral_scale hp (reUCI hg) (reUCI hg')
      (fun x y h => (hge x y h).1) ha hb ha' hb'),
   R.eqv_trans (ofRmul_im _ _) (R.integral_scale hp (imUCI hg) (imUCI hg')
      (fun x y h => (hge x y h).2) ha hb ha' hb')⟩

theorem norm_ofRmul_le {r : Q} (hr : Q.Le 0 r) {c : R} (X : Cx) (hX : R.Le (norm X) c) :
    R.Le (norm (ofR (R.ofQ r) * X)) (R.ofQ r * c) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (R.eqv_trans
    (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le hr)))) (norm_nonneg _))
    (R.mul_le_mul_left' (R.ofQ_le hr) hX))

theorem scl_alg (r X Y J I : Cx) (h : Eqv (r * Y) I) :
    Eqv (r * X + -J) (r * (X + -Y) + -(J + -I)) := by
  refine eqv_trans ?_ (add_respects (eqv_refl _) (neg_respects (add_respects (eqv_refl _)
    (neg_respects h))))
  exact ⟨RE.eqv [r.re, r.im, X.re, X.im, Y.re, Y.im, J.re]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.var 6)))
      (e2 := .add (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4))))
        (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5))))))
        (.neg (.add (.var 6) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))))
      fun v => by qring,
    RE.eqv [r.re, r.im, X.re, X.im, Y.re, Y.im, J.im]
      (e1 := .add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.var 6)))
      (e2 := .add (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5))))
        (.mul (.var 1) (.add (.var 2) (.neg (.var 4)))))
        (.neg (.add (.var 6) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))))
      fun v => by qring⟩

/-- **Rescaling the line**: `r ∫_ℝ f(ru) du = ∫_ℝ f` for `r = p/(q+1)`, `p ≥ 1`. -/
theorem LInt_scale {f : R → Cx} {ω ω' : Nat → Nat → Nat} {K K' p q : Nat} (hp : 1 ≤ p)
    (hU : LocUC f ω) (hD : TDecay f K) (hU' : LocUC (fun u => f (R.ofQ (qr p q) * u)) ω')
    (hD' : TDecay (fun u => f (R.ofQ (qr p q) * u)) K') :
    Eqv (ofR (R.ofQ (qr p q)) * LInt (fun u => f (R.ofQ (qr p q) * u)) hU' hD') (LInt f hU hD) := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 4 * (p' + 1) + 4) fun k => ?_)
  generalize hL : dμ (2 * K') 0 k + dμ (2 * K) 0 k = L
  have hN1 : dμ (2 * K') 0 k ≤ (q + 1) * L + q := by
    have := Nat.le_mul_of_pos_left L (show 0 < q + 1 by omega); omega
  have hN2 : dμ (2 * K) 0 k ≤ (p' + 1) * L + p' := by
    have := Nat.le_mul_of_pos_left L (show 0 < p' + 1 by omega); omega
  have t1 := LInt_trunc hU' hD' k _ hN1
  have t2 := LInt_trunc hU hD k _ hN2
  have eA : Q.Eqv (qr (p' + 1) q * -mq ((q + 1) * L + q + 1)) (-mq ((p' + 1) * L + p' + 1)) := by
    unfold qr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, neg_num, neg_den]; first | iring | (push_cast; iring)
  have eB : Q.Eqv (qr (p' + 1) q * mq ((q + 1) * L + q + 1)) (mq ((p' + 1) * L + p' + 1)) := by
    unfold qr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)
  have ha' := Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm eA)) (negmq_abs_le ((p' + 1) * L + p' + 1))
  have hb' := Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm eB)) (mq_abs_le ((p' + 1) * L + p' + 1))
  have sc := intI_scale (by omega) (hU ((p' + 1) * L + p' + 1)) (hU' ((q + 1) * L + q + 1))
    (fun _ _ e => locuc_respects hU e) (negmq_abs_le _) (mq_abs_le _) ha' hb'
  have en := intI_endpoints (hU ((p' + 1) * L + p' + 1)) (hU ((p' + 1) * L + p' + 1))
    (fun _ _ e => locuc_respects hU e) eA eB ha' hb' (negmq_abs_le _) (mq_abs_le _)
  refine R.le_of_eqv_of_le (norm_respects (scl_alg _ _ _ _ _ (eqv_trans sc en)))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (norm_ofRmul_le (qr_nonneg _ _) _ t1)
      (R.le_of_eqv_of_le (norm_neg _) t2)) ?_))
  have hqr : Q.Le (qr (p' + 1) q) (mq (p' + 1)) :=
    Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _) (invSucc_le_one q)) (Q.le_of_eqv (by
      unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))
  refine R.le_trans (R.add_le_add (R.mul_le_mul_nonneg (R.ofQ_le hqr) (R.ofQ_le (Q.mul_nonneg
    (ofInt_nonneg _) (invSucc_nonneg _)))) (R.le_refl _)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.mul (.const (mq (p' + 1))) (.const (ofInt ((4 : Nat) : Int) *
      invSucc k))) (.const (ofInt ((4 : Nat) : Int) * invSucc k)))
    (e2 := .add (.const 0) (.const (ofInt ((4 * (p' + 1) + 4 : Nat) : Int) * invSucc k)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

end Cx

end TDLean.Constructive
