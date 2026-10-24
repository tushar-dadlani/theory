/-
  TDLean.Constructive.CxRootProd -- **W367: products over roots moved horizontally**.

  For the lower bound on `|ζ|` in the zero-free region (Titchmarsh 3.11, with the model's roots as data):
  * `Cx.one_sub_ge_exp`: **`1 − y ≥ e^{−cw}`** whenever `y ≤ θ ≤ 1`, `c(1 − θ) ≥ 1`, `w ≥ 0`, `w ≥ y`
    (no case split on the sign of `y`);
  * `Cx.re_eq_K`: `K(x₁ − a) = 1 ⇒ Re(x₁ − a) = Re K · |x₁ − a|²`;
  * `Cx.normSq_shift`: moving left by `h ≥ 0`, **`|x − a|² ≥ |x₁ − a|²(1 − 2h Re K)`**;
  * **`Cx.prod_lowerR`**: over a list of roots, `|Π(x − a)|² ≥ |Π(x₁ − a)|² · e^{−c Σ w_a}`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFModel

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`1 − y ≥ e^{−cw}`** for `y ≤ θ ≤ 1`, `c(1−θ) ≥ 1`, `0 ≤ w`, `y ≤ w`. -/
theorem one_sub_ge_exp {y w : R} {c θ : Q} (hc0 : Q.Le 0 c) (hθ : R.Le y (R.ofQ θ)) (hθ1 : Q.Le θ 1)
    (hcθ : Q.Le 1 (c * (1 + -θ))) (hw0 : R.Le (R.ofQ 0) w) (hwy : R.Le y w) :
    R.Le (R.exp (-(R.ofQ c * w))) (R.ofQ 1 + -y) := by
  have hcw : R.Le (R.ofQ 0) (R.ofQ c * w) := R.mul_nonneg (R.ofQ_le hc0) hw0
  have he := R.one_add_le_exp hcw
  have h1y : R.Le (R.ofQ (1 + -θ)) (R.ofQ 1 + -y) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + -θ)) (e2 := .add (.const 1) (.neg (.const θ))) fun _ => Q.eqv_refl _))
      (R.add_le_add (R.le_refl _) (R.neg_le_neg hθ))
  have h1y0 : R.Le (R.ofQ 0) (R.ofQ 1 + -y) := R.le_trans (R.ofQ_le (by
    unfold Q.Le at hθ1 ⊢; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at hθ1 ⊢
    have := θ.den_pos; push_cast at hθ1 ⊢; omega)) h1y
  -- `c w (1 − y) ≥ w ≥ y`
  have k1 : R.Le w (R.ofQ c * w * (R.ofQ 1 + -y)) := by
    have t1 : R.Le w (R.ofQ (c * (1 + -θ)) * w) :=
      R.le_trans (R.le_of_eqv (RE.eqv [w] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qr2))
        (R.mul_le_mul_nonneg (R.ofQ_le hcθ) hw0)
    refine R.le_trans t1 (R.le_trans (R.le_of_eqv (RE.eqv [w] (e1 := .mul (.const (c * (1 + -θ))) (.var 0))
      (e2 := .mul (.mul (.const c) (.var 0)) (.const (1 + -θ))) fun v => by qr2)) ?_)
    exact R.mul_le_mul_left' hcw h1y
  -- `(1 − y) e^{cw} ≥ 1`
  have k2 : R.Le (R.ofQ 1) ((R.ofQ 1 + -y) * R.exp (R.ofQ c * w)) := by
    refine R.le_trans ?_ (R.mul_le_mul_left' h1y0 he)
    refine R.le_trans ?_ (R.le_trans (R.add_le_add (R.le_refl (R.ofQ 1 + -y)) (R.le_trans hwy k1)) (R.le_of_eqv ?_))
    · exact R.le_of_eqv (RE.eqv [y] (e1 := .const 1) (e2 := .add (.add (.const 1) (.neg (.var 0))) (.var 0)) fun v => by qr2)
    · exact RE.eqv [y, R.ofQ c * w] (e1 := .add (.add (.const 1) (.neg (.var 0))) (.mul (.var 1) (.add (.const 1) (.neg (.var 0)))))
        (e2 := .mul (.add (.const 1) (.neg (.var 0))) (.add (.const 1) (.var 1))) fun v => by qr2
  have k3 := R.mul_le_mul_left' (R.exp_nonneg (-(R.ofQ c * w))) k2
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-(R.ofQ c * w))] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
    fun v => by qr2)) (R.le_trans k3 (R.le_of_eqv ?_))
  refine R.eqv_trans (RE.eqv [R.exp (-(R.ofQ c * w)), R.ofQ 1 + -y, R.exp (R.ofQ c * w)]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 2) (.var 0))) fun v => by qr2) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.exp_mul_exp_neg _)) ?_
  exact RE.eqv [R.ofQ 1 + -y] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qr2

/-- `K(x₁ − a) = 1 ⇒ Re(x₁ − a) = Re K · |x₁ − a|²`. -/
theorem re_eq_K {u K : Cx} (h : Eqv (u * K) (ofR (R.ofQ 1))) : R.Eqv u.re (K.re * normSq u) := by
  have e1 : R.Eqv (u.re * K.re + -(u.im * K.im)) (R.ofQ 1) := h.1
  have e2 : R.Eqv (u.re * K.im + u.im * K.re) (R.ofQ 0) := h.2
  refine R.eqv_symm (R.eqv_trans (RE.eqv [u.re, u.im, K.re, K.im]
    (e1 := .mul (.var 2) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
    (e2 := .add (.mul (.var 0) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))
      (.mul (.var 1) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))) fun v => by qr2) ?_)
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) e1) (R.mul_respects (R.eqv_refl _) e2)) ?_
  exact RE.eqv [u.re, u.im] (e1 := .add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0))) (e2 := .var 0)
    fun v => by qr2

theorem hshift_alg (x x1 a : Cx) : Eqv ((x1 + -a) + -(x1 + -x)) (x + -a) :=
  ⟨RE.eqv [(x1).re, (x1).im, (a).re, (a).im, (x).re, (x).im]
      (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 0) (.neg (.var 4))))))
      (e2 := (.add (.var 4) (.neg (.var 2))))
      fun v => by qr2,
   RE.eqv [(x1).re, (x1).im, (a).re, (a).im, (x).re, (x).im]
      (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.var 1) (.neg (.var 5))))))
      (e2 := (.add (.var 5) (.neg (.var 3))))
      fun v => by qr2⟩


/-- **Moving left by `h`**: `|x − a|² ≥ |x₁ − a|² (1 − 2h Re K)` when `x₁ − x = h ≥ 0` and `K(x₁ − a) = 1`. -/
theorem normSq_shift {x x1 a K : Cx} {h : R} (hK : Eqv ((x1 + -a) * K) (ofR (R.ofQ 1)))
    (hx : Eqv (x1 + -x) (ofR h)) :
    R.Le (normSq (x1 + -a) * (R.ofQ 1 + -(R.ofQ 2 * h * K.re))) (normSq (x + -a)) := by
  have hre := re_eq_K hK
  have eu : Eqv (x + -a) ((x1 + -a) + -ofR h) :=
    eqv_symm (eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm hx))) (hshift_alg x x1 a))
  have hn : R.Eqv (normSq (x + -a)) (normSq (x1 + -a) + -(R.ofQ 2 * h * (x1 + -a).re) + h * h) := by
    refine R.eqv_trans (normSq_respects eu) ?_
    change R.Eqv (((x1 + -a).re + -h) * ((x1 + -a).re + -h) + ((x1 + -a).im + -R.ofQ 0) * ((x1 + -a).im + -R.ofQ 0)) _
    exact RE.eqv [(x1 + -a).re, (x1 + -a).im, h]
      (e1 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.neg (.var 2))))
        (.mul (.add (.var 1) (.neg (.const 0))) (.add (.var 1) (.neg (.const 0)))))
      (e2 := .add (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
        (.neg (.mul (.mul (.const 2) (.var 2)) (.var 0)))) (.mul (.var 2) (.var 2))) fun v => by qr2
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm hn))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.le_of_eqv (RE.eqv [normSq (x1 + -a) + -(R.ofQ 2 * h * (x1 + -a).re)]
    (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.le_refl _) (R.mul_self_nonneg h)))
  refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm hre))))
  exact RE.eqv [normSq (x1 + -a), h, K.re]
    (e1 := .mul (.var 0) (.add (.const 1) (.neg (.mul (.mul (.const 2) (.var 1)) (.var 2)))))
    (e2 := .add (.var 0) (.neg (.mul (.mul (.const 2) (.var 1)) (.mul (.var 2) (.var 0))))) fun v => by qr2

/-- A real sum over a list of roots. -/
def rsumL (f : Cx → R) : List Cx → R
  | [] => R.ofQ 0
  | a :: zs => f a + rsumL f zs

set_option maxHeartbeats 1000000 in
/-- **The product over the roots**: `|Π(x − a)|² ≥ |Π(x₁ − a)|² e^{−c Σ w_a}` when for every root
`K_a(x₁ − a) = 1`, `y_a = 2h Re K_a ≤ θ`, `0 ≤ w_a`, `y_a ≤ w_a`. -/
theorem prod_lowerR {x x1 : Cx} {h : R} (hx : Eqv (x1 + -x) (ofR h)) {c θ : Q} (hc0 : Q.Le 0 c) (hθ1 : Q.Le θ 1)
    (hcθ : Q.Le 1 (c * (1 + -θ))) (Kf : Cx → Cx) (w : Cx → R) : ∀ zs : List Cx,
    (∀ a, a ∈ zs → Eqv ((x1 + -a) * Kf a) (ofR (R.ofQ 1))) →
    (∀ a, a ∈ zs → R.Le (R.ofQ 2 * h * (Kf a).re) (R.ofQ θ)) →
    (∀ a, a ∈ zs → R.Le (R.ofQ 0) (w a)) → (∀ a, a ∈ zs → R.Le (R.ofQ 2 * h * (Kf a).re) (w a)) →
    R.Le (normSq (prodLin zs x1) * R.exp (-(R.ofQ c * rsumL w zs))) (normSq (prodLin zs x))
  | [], _, _, _, _ => by
    show R.Le (normSq (ofR (R.ofQ 1)) * R.exp (-(R.ofQ c * R.ofQ 0))) (normSq (ofR (R.ofQ 1)))
    refine R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.exp_respects
      (RE.eqv [] (e1 := .neg (.mul (.const c) (.const 0))) (e2 := .const 0) fun v => by qr2)) R.exp_zero)) ?_)
    exact RE.eqv [normSq (ofR (R.ofQ 1))] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qr2
  | a :: zs, hK, hθ, hw0, hwy => by
    have ih := prod_lowerR hx hc0 hθ1 hcθ Kf w zs (fun b hb => hK b (List.mem_cons_of_mem _ hb))
      (fun b hb => hθ b (List.mem_cons_of_mem _ hb)) (fun b hb => hw0 b (List.mem_cons_of_mem _ hb))
      (fun b hb => hwy b (List.mem_cons_of_mem _ hb))
    have ha := List.mem_cons_self (a := a) (l := zs)
    have hs := normSq_shift (hK a ha) hx
    have he := one_sub_ge_exp (y := R.ofQ 2 * h * (Kf a).re) hc0 (hθ a ha) hθ1 hcθ (hw0 a ha) (hwy a ha)
    have n1 := normSq_nonneg (x1 + -a)
    have np := normSq_nonneg (prodLin zs x1)
    -- `|x₁ − a|² e^{−c w} ≤ |x − a|²`
    have f1 : R.Le (normSq (x1 + -a) * R.exp (-(R.ofQ c * w a))) (normSq (x + -a)) :=
      R.le_trans (R.mul_le_mul_left' n1 he) hs
    show R.Le (normSq ((x1 + -a) * prodLin zs x1) * R.exp (-(R.ofQ c * (w a + rsumL w zs))))
      (normSq ((x + -a) * prodLin zs x))
    have f2 := rmul_le2 f1 ih (normSq_nonneg (x + -a)) (R.mul_nonneg np (R.exp_nonneg _))
    have ee : R.Eqv (R.exp (-(R.ofQ c * (w a + rsumL w zs))))
        (R.exp (-(R.ofQ c * w a)) * R.exp (-(R.ofQ c * rsumL w zs))) :=
      R.eqv_trans (R.exp_respects (RE.eqv [w a, rsumL w zs]
        (e1 := .neg (.mul (.const c) (.add (.var 0) (.var 1))))
        (e2 := .add (.neg (.mul (.const c) (.var 0))) (.neg (.mul (.const c) (.var 1)))) fun v => by qr2))
        (R.exp_add _ _)
    have e3 : R.Eqv (normSq ((x1 + -a) * prodLin zs x1) * R.exp (-(R.ofQ c * (w a + rsumL w zs))))
        ((normSq (x1 + -a) * R.exp (-(R.ofQ c * w a))) * (normSq (prodLin zs x1) * R.exp (-(R.ofQ c * rsumL w zs)))) := by
      refine R.eqv_trans (R.mul_respects (normSq_mul _ _) ee) ?_
      exact RE.eqv [normSq (x1 + -a), normSq (prodLin zs x1), R.exp (-(R.ofQ c * w a)), R.exp (-(R.ofQ c * rsumL w zs))]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
        (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) fun v => by qr2
    have e4 : R.Eqv (normSq (x + -a) * normSq (prodLin zs x)) (normSq ((x + -a) * prodLin zs x)) :=
      R.eqv_symm (normSq_mul _ _)
    exact R.le_trans (R.le_of_eqv e3) (R.le_trans f2 (R.le_of_eqv e4))

end Cx

end TDLean.Constructive
