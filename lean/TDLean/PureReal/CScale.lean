/-
  TDLean.PureReal.CScale -- **H62: rescaling integrals by positive rationals `r = p/(q+1)`, with no axioms at all** (the
  parts of `TDLean.Constructive.CxScale` the RH chain uses): `r ∫ₐᵇ f(ru) du = ∫_{ra}^{rb} f` (`R.integral_scale`,
  `C.intI_scale`) and `r ∫_ℝ f(ru) du = ∫_ℝ f` (**`C.LInt_scale`**).

  Riemann sums: the grid of `[a, b]` scaled by `r` is the grid of `[ra, rb]`, and a mesh `δ` there is a mesh `≤ (q+1) δ`
  here. On the line, through truncations at `(q+1)L` and `pL`.

  Guards: `TDLean/Audit/PureRealWave102.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CLineTrunc

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- The rational `p/(q+1)`. -/
abbrev qr (p q : Nat) : Q := qn p * invSucc q

theorem step_scale (r a b : Q) (N : Nat) : Q.Eqv (R.step (r * a) (r * b) N) (r * R.step a b N) := by
  unfold R.step
  generalize invSucc N = t; generalize r = x; generalize a = y; generalize b = z; pring

theorem pt_scale (r a b : Q) (N i : Nat) : Q.Eqv (R.pt (r * a) (r * b) N i) (r * R.pt a b N i) := by
  unfold R.pt R.step
  generalize invSucc N = t; generalize qn i = m; generalize r = x; generalize a = y; generalize b = z; pring

theorem qr_nonneg (p q : Nat) : Q.Le 0 (qr p q) := Q.mul_nonneg (Q.ofNat_nonneg p) (Q.invSucc_nonneg q)

/-- `|x| ≤ (q+1) |r x|` for `r = p/(q+1)`, `p ≥ 1`. -/
theorem abs_le_scaled {p q : Nat} (hp : 1 ≤ p) (x : Q) : Q.Le (Q.abs x) (qn (q + 1) * Q.abs (qr p q * x)) := by
  have hx := Q.abs_nonneg x
  have e : Q.Eqv (qn (q + 1) * Q.abs (qr p q * x)) (qn p * Q.abs x) := by
    refine Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (Q.eqv_trans' (Q.abs_mul _ _) (Q.mul_respects (Q.abs_of_nonneg (qr_nonneg p q))
      (Q.eqv_refl' _)))) ?_
    generalize Q.abs x = y
    show Q.Eqv (qn (q + 1) * (qn p * invSucc q * y)) (qn p * y)
    pring
  refine Q.le_of_le_of_eqv ?_ (Q.eqv_symm' e)
  generalize Q.abs x = y at hx
  have h1 : Q.Le 1 (qn p) := Q.le_trans (by decide : Q.Le 1 (qn 1)) (Q.ofZ_le (Z.ofNat_le hp))
  exact Q.le_trans (Q.le_of_eqv' (show Q.Eqv y (1 * y) by generalize y = a; pring)) (Q.mul_le_mul (by decide) h1 hx (Q.le_refl y))

/-- **`r ∫ₐᵇ f(ru) du = ∫_{ra}^{rb} f`** for `r = p/(q+1)`, `p ≥ 1`. -/
theorem R.integral_scale {f : R → R} {M M' : Nat} {ω ω' : Nat → Nat} {p q : Nat} (hp : 1 ≤ p) (hf : R.UCOn f M ω)
    (hg : R.UCOn (fun x => f (R.ofQ (qr p q) * x)) M' ω') (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y)) {a b : Q}
    (ha : Q.Le (Q.abs a) (qn M')) (hb : Q.Le (Q.abs b) (qn M')) (ha' : Q.Le (Q.abs (qr p q * a)) (qn M)) (hb' : Q.Le (Q.abs (qr p q * b)) (qn M)) :
    R.Eqv (R.ofQ (qr p q) * R.integral hg ha hb) (R.integral hf ha' hb') := by
  have hr := qr_nonneg p q
  refine R.integral_unique (δ1 := fun k => (q + 1) * (ω' (2 * k + 1) + 1)) ?_ (R.integral_spec hf ha' hb')
  intro k N hm
  have hs := step_scale (qr p q) a b N
  have hmesh : Q.Le (Q.abs (R.step a b N)) (invSucc (ω' (2 * k + 1))) :=
    Q.le_trans (abs_le_scaled hp _) (Q.le_trans (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (Q.le_of_eqv_of_le (Q.abs_respects hs) hm))
      (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))
  have sp := R.integral_spec hg ha hb k N hmesh
  have hRS : R.Eqv (R.RS f (qr p q * a) (qr p q * b) N) (R.ofQ (qr p q) * R.RS (fun x => f (R.ofQ (qr p q) * x)) a b N) := by
    have hi : ∀ i, R.Eqv (f (R.ofQ (R.pt (qr p q * a) (qr p q * b) N i)) * R.ofQ (R.step (qr p q * a) (qr p q * b) N))
        (R.ofQ (qr p q) * (f (R.ofQ (qr p q) * R.ofQ (R.pt a b N i)) * R.ofQ (R.step a b N))) := fun i => by
      refine R.eqv_trans (R.mul_respects (hfe _ _ (R.eqv_trans (R.ofQ_eqv (pt_scale _ a b N i)) (R.eqv_symm (R.ofQ_mulE _ _)))) (R.ofQ_eqv hs)) ?_
      generalize f (R.ofQ (qr p q) * R.ofQ (R.pt a b N i)) = F
      generalize qr p q = r
      generalize R.step a b N = st
      exact RE.eqv [F] (e1 := .mul (.var 0) (.const (r * st))) (e2 := .mul (.const r) (.mul (.var 0) (.const st)))
        fun v => by
          show Q.Eqv (v 0 * (r * st)) (r * (v 0 * st))
          generalize v 0 = y; pring
    exact R.eqv_trans (R.sumR_congr fun i _ => hi i) (R.sumR_smul _ _ N)
  generalize R.integral hg ha hb = J at sp ⊢
  generalize R.RS (fun x => f (R.ofQ (qr p q) * x)) a b N = G at sp hRS
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects hRS)) (RE.eqv [J, G]
      (e1 := .add (.mul (.const (qr p q)) (.var 0)) (.neg (.mul (.const (qr p q)) (.var 1)))) (e2 := .mul (.const (qr p q)) (.add (.var 0) (.neg (.var 1))))
      fun v => by
        show Q.Eqv (qr p q * v 0 + -(qr p q * v 1)) (qr p q * (v 0 + -v 1))
        generalize v 0 = y; generalize v 1 = z; generalize qr p q = r; pring)))
    (R.le_of_eqv_of_le (R.abs_mul_eqv _ _) ?_)
  refine R.le_trans (R.mul_le_mul_right_r (R.le_of_eqv (R.abs_of_nonneg' (R.ofQ_le hr))) (R.abs_nonneg _))
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le hr) sp) (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv ?_))))
  have e1 : Q.Eqv (qr p q * b - qr p q * a) (qr p q * (b - a)) := by
    generalize qr p q = r; generalize a = x; generalize b = y; pring
  refine Q.eqv_symm' (Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) (Q.eqv_trans' (Q.abs_respects e1)
    (Q.eqv_trans' (Q.abs_mul _ _) (Q.mul_respects (Q.abs_of_nonneg hr) (Q.eqv_refl' _))))) ?_)
  generalize Q.abs (b - a) = y; generalize qr p q = r; generalize invSucc k = i; pring

namespace C

def sclb_algL : CE := (.add (.mul (.var 0) (.var 1)) (.neg (.var 3)))
def sclb_algR : CE := (.add (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (.neg (.add (.var 3) (.neg (.mul (.var 0) (.var 2))))))

theorem sclb_alg (r X Y J : C) : Eqv ((r * X) + (-J)) ((r * (X + (-Y))) + (-((J + (-((r * Y))))))) := by
  have e : Eqv (sclb_algL.toC [r, X, Y, J]) (sclb_algR.toC [r, X, Y, J]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


theorem ofRmul_re (r : R) (I : C) : R.Eqv (ofR r * I).re (r * I.re) :=
  RE.eqv [r, I.re, I.im] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (e2 := .mul (.var 0) (.var 1)) fun v => by
    show Q.Eqv (v 0 * v 1 + -(0 * v 2)) (v 0 * v 1)
    generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring

theorem ofRmul_im (r : R) (I : C) : R.Eqv (ofR r * I).im (r * I.im) :=
  RE.eqv [r, I.re, I.im] (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1))) (e2 := .mul (.var 0) (.var 2)) fun v => by
    show Q.Eqv (v 0 * v 2 + 0 * v 1) (v 0 * v 2)
    generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring

/-- **`r ∫ₐᵇ g(ru) du = ∫_{ra}^{rb} g`.** -/
theorem intI_scale {g : R → C} {M M' : Nat} {ω ω' : Nat → Nat} {p q : Nat} (hp : 1 ≤ p) (hg : UCI g M ω)
    (hg' : UCI (fun x => g (R.ofQ (qr p q) * x)) M' ω') (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y)) {a b : Q}
    (ha : Q.Le (Q.abs a) (qn M')) (hb : Q.Le (Q.abs b) (qn M')) (ha' : Q.Le (Q.abs (qr p q * a)) (qn M)) (hb' : Q.Le (Q.abs (qr p q * b)) (qn M)) :
    Eqv (ofR (R.ofQ (qr p q)) * intI (fun x => g (R.ofQ (qr p q) * x)) hg' ha hb) (intI g hg ha' hb') :=
  ⟨R.eqv_trans (ofRmul_re _ _) (R.integral_scale hp (reUCI hg) (reUCI hg') (fun x y h => (hge x y h).1) ha hb ha' hb'),
   R.eqv_trans (ofRmul_im _ _) (R.integral_scale hp (imUCI hg) (imUCI hg') (fun x y h => (hge x y h).2) ha hb ha' hb')⟩

theorem norm_ofRmul_le {r : Q} (hr : Q.Le 0 r) {c : R} (X : C) (hX : R.Le (n1 X) c) : R.Le (n1 (ofR (R.ofQ r) * X)) (R.ofQ r * c) :=
  R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_right_r (R.le_of_eqv (R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.ofQ_le hr)))) (n1_nonneg _))
    (R.mul_le_mul_left (R.ofQ_le hr) hX))

theorem scl_alg (r X Y J I : C) (h : Eqv (r * Y) I) : Eqv (r * X + -J) (r * (X + -Y) + -(J + -I)) :=
  eqv_trans (sclb_alg _ _ _ _) (add_respects (eqv_refl _) (neg_respects (add_respects (eqv_refl _) (neg_respects h))))

/-- **Rescaling the line**: `r ∫_ℝ f(ru) du = ∫_ℝ f` for `r = p/(q+1)`, `p ≥ 1`. -/
theorem LInt_scale {f : R → C} {ω ω' : Nat → Nat → Nat} {K K' p q : Nat} (hp : 1 ≤ p) (hU : LocUC f ω) (hD : TDecay f K)
    (hU' : LocUC (fun u => f (R.ofQ (qr p q) * u)) ω') (hD' : TDecay (fun u => f (R.ofQ (qr p q) * u)) K') :
    Eqv (ofR (R.ofQ (qr p q)) * LInt (fun u => f (R.ofQ (qr p q) * u)) hU' hD') (LInt f hU hD) := by
  cases p with
  | zero => exact absurd hp (Nat.not_succ_le_zero 0)
  | succ p' =>
  refine eqv_of_n1_sub (R.le_of_le_add_small (c := 4 * (p' + 1) + 4) fun k => ?_)
  generalize hL : dμ (2 * K') 0 k + dμ (2 * K) 0 k = L
  have hN1 : dμ (2 * K') 0 k ≤ (q + 1) * L + q :=
    Nat.le_trans (hL ▸ Nat.le_add_right _ _) (Nat.le_trans (Nat.le_mul_of_pos_left L (Nat.succ_pos q)) (Nat.le_add_right _ _))
  have hN2 : dμ (2 * K) 0 k ≤ (p' + 1) * L + p' :=
    Nat.le_trans (hL ▸ Nat.le_add_left _ _) (Nat.le_trans (Nat.le_mul_of_pos_left L (Nat.succ_pos p')) (Nat.le_add_right _ _))
  have t1 := LInt_trunc hU' hD' k _ hN1
  have t2 := LInt_trunc hU hD k _ hN2
  have eA : Q.Eqv (qr (p' + 1) q * -qn ((q + 1) * L + q + 1)) (-qn ((p' + 1) * L + p' + 1)) := by
    show Q.Eqv (qn (p' + 1) * invSucc q * -qn ((q + 1) * L + q + 1)) (-qn ((p' + 1) * L + p' + 1))
    pring
  have eB : Q.Eqv (qr (p' + 1) q * qn ((q + 1) * L + q + 1)) (qn ((p' + 1) * L + p' + 1)) := by
    show Q.Eqv (qn (p' + 1) * invSucc q * qn ((q + 1) * L + q + 1)) (qn ((p' + 1) * L + p' + 1))
    pring
  have ha' := Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm' eA)) (negmq_abs_le ((p' + 1) * L + p' + 1))
  have hb' := Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm' eB)) (mq_abs_le ((p' + 1) * L + p' + 1))
  have sc := intI_scale (Nat.succ_le_succ (Nat.zero_le p')) (hU ((p' + 1) * L + p' + 1)) (hU' ((q + 1) * L + q + 1))
    (fun _ _ e => locuc_respects hU e) (negmq_abs_le _) (mq_abs_le _) ha' hb'
  have en := intI_endpoints (hU ((p' + 1) * L + p' + 1)) (hU ((p' + 1) * L + p' + 1)) (fun _ _ e => locuc_respects hU e) eA eB ha' hb'
    (negmq_abs_le _) (mq_abs_le _)
  refine R.le_of_eqv_of_le (n1_respects (scl_alg _ _ _ _ _ (eqv_trans sc en)))
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (norm_ofRmul_le (qr_nonneg _ _) _ t1) (R.le_of_eqv_of_le (n1_neg _) t2)) ?_))
  have hqr : Q.Le (qr (p' + 1) q) (qn (p' + 1)) :=
    Q.le_trans (Q.mul_le_mul_left' (Q.ofNat_nonneg _) (Q.invSucc_le_one q)) (Q.le_of_eqv' (by generalize qn (p' + 1) = a; pring))
  refine R.le_trans (R.add_le_add (R.mul_le_mul_right_r (R.ofQ_le hqr) (R.ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _))))
    (R.le_refl _)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.mul (.const (qn (p' + 1))) (.const (qn 4 * invSucc k))) (.const (qn 4 * invSucc k)))
    (e2 := .add (.const 0) (.const (qn (4 * (p' + 1) + 4) * invSucc k))) fun _ => by
      show Q.Eqv (qn (p' + 1) * (qn 4 * invSucc k) + qn 4 * invSucc k) (0 + qn (4 * (p' + 1) + 4) * invSucc k)
      generalize invSucc k = i; pring

end C

end TDLean.PureReal
