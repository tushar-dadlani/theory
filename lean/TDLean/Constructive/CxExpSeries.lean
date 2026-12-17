/-
  TDLean.Constructive.CxExpSeries -- `exp z = Σ zⁿ/n!` on `ℂ`.

  * **A zero derivative gives a constant** on `ℂ` (`Cx.const_of_deriv_zero`): along the line
    `t ↦ t c`, the real and imaginary parts have real derivative `0`, so `F c = F 0`.
  * `f = Σ zⁿ/n!` has `f' = f` (termwise differentiation: `(n+1)/(n+1)! = 1/n!`) and `f 0 = 1`;
    `g = f · exp (−z)` has `g' = f e − f e = 0`, so `g = g 0 = 1`, and **`f = exp`**
    (`Cx.exp_eqv_expS`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSeriesDeriv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Constancy -/

theorem one_mul_eqv (c : Cx) : Eqv (ofR (R.ofQ 1) * c) c :=
  ⟨RE.eqv [c.re, c.im]
    (e1 := (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
    (e2 := (.var 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [c.re, c.im]
    (e1 := (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))))
    (e2 := (.var 1))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem zero_mul_eqv (c : Cx) : Eqv (ofR (R.ofQ 0) * c) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [c.re, c.im]
    (e1 := (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
    (e2 := (.const 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [c.re, c.im]
    (e1 := (.add (.mul (.const 0) (.var 1)) (.mul (.const 0) (.var 0))))
    (e2 := (.const 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem line_alg (X H c : Cx) : Eqv ((X + H) * c) (X * c + H * c) :=
  ⟨RE.eqv [X.re, X.im, H.re, H.im, c.re, c.im]
    (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.var 4)) (.neg (.mul (.add (.var 1) (.var 3))
      (.var 5)))))
    (e2 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var
      2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))
    fun v => by qring,
  RE.eqv [X.re, X.im, H.re, H.im, c.re, c.im]
    (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.var 5)) (.mul (.add (.var 1) (.var 3)) (.var
      4))))
    (e2 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2)
      (.var 5)) (.mul (.var 3) (.var 4)))))
    fun v => by qring⟩

theorem ofR_add_mul (x h : R) (c : Cx) : Eqv (ofR (x + h) * c) (ofR x * c + ofR h * c) :=
  eqv_trans (mul_respects (ofR_add x h) (eqv_refl c)) (line_alg _ _ _)

theorem norm_ofR_mul_le {x : R} {c : Cx} {Bc : Nat} (hc : R.Le (norm c) (R.ofQ (mq Bc))) :
    R.Le (norm (ofR x * c)) (R.ofQ (mq Bc) * R.abs x) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (R.le_of_eqv_of_le (R.mul_comm _ _)
    (R.mul_le_mul_nonneg hc (norm_nonneg _))) (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
      (norm_ofR x))))

theorem norm_ofR_le_one {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq 1))) {c : Cx} {M : Nat}
    (hc : R.Le (norm c) (R.ofQ (mq M))) : R.Le (norm (ofR x * c)) (R.ofQ (mq M)) :=
  R.le_trans (norm_ofR_mul_le hc) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hx)
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq M)) (.const (mq 1))) (e2 := .const (mq M))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
          Int.natCast_mul]; first | iring | (push_cast; iring))))

/-- The remainder of `F` along the line `t ↦ t c`, for `F' = 0`. -/
theorem along_zero {F : Cx → Cx} {M : Nat} {ω : Nat → Nat}
    (hD : HasDerivOn F (fun _ => ofR (R.ofQ 0)) M ω) (hF : ∀ {u v : Cx}, Eqv u v → Eqv (F u) (F v))
    {c : Cx} (hc : R.Le (norm c) (R.ofQ (mq M))) (k : Nat) (x h : R)
    (hx : R.Le (R.abs x) (R.ofQ (mq 1))) (hh : R.Le (R.abs h) (R.ofQ (mq 1)))
    (hs : R.Le (R.abs h) (R.ofQ (invSucc (M * (ω (M * (k + 1)) + 1))))) :
    R.Le (norm (F (ofR (x + h) * c) + -F (ofR x * c) + -(ofR (R.ofQ 0) * (ofR h * c))))
      (R.ofQ (invSucc k) * R.abs h) := by
  have hz := norm_ofR_le_one hx hc
  have hw := norm_ofR_le_one hh hc
  have hws : R.Le (norm (ofR h * c)) (R.ofQ (invSucc (ω (M * (k + 1))))) :=
    R.le_trans (norm_ofR_mul_le hc) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hs)
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq M))
        (.const (invSucc (M * (ω (M * (k + 1)) + 1)))))
        (e2 := .const (ofInt (M : Int) * invSucc (M * (ω (M * (k + 1)) + 1)))) fun _ =>
          Q.eqv_refl _)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))
  have D := hD (M * (k + 1)) _ _ hz hw hws
  refine R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (hF (ofR_add_mul x h c))
    (eqv_refl _)) (eqv_refl _))) (R.le_trans D (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg _)
      (norm_ofR_mul_le hc)) ?_))
  have ha := R.abs_nonneg h
  generalize R.abs h = η at ha ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [η] (e1 := .mul (.const (invSucc (M * (k + 1))))
    (.mul (.const (mq M)) (.var 0))) (e2 := .mul (.const (ofInt (M : Int) * invSucc (M * (k + 1))))
      (.var 0)) fun v => by qring)) (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le
        (Nat.le_succ _))) ha)

theorem ofR_zero_mul_re (w : Cx) (h : R) :
    R.Eqv (-((ofR (R.ofQ 0) * w).re)) (-(R.ofQ 0 * h)) :=
  RE.eqv [w.re, w.im, h] (e1 := .neg (.add (.mul (.const 0) (.var 0))
    (.neg (.mul (.const 0) (.var 1))))) (e2 := .neg (.mul (.const 0) (.var 2))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring

theorem ofR_zero_mul_im (w : Cx) (h : R) :
    R.Eqv (-((ofR (R.ofQ 0) * w).im)) (-(R.ofQ 0 * h)) :=
  RE.eqv [w.re, w.im, h] (e1 := .neg (.add (.mul (.const 0) (.var 1))
    (.mul (.const 0) (.var 0)))) (e2 := .neg (.mul (.const 0) (.var 2))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring

theorem line_re_deriv {F : Cx → Cx} {M : Nat} {ω : Nat → Nat}
    (hD : HasDerivOn F (fun _ => ofR (R.ofQ 0)) M ω) (hF : ∀ {u v : Cx}, Eqv u v → Eqv (F u) (F v))
    {c : Cx} (hc : R.Le (norm c) (R.ofQ (mq M))) :
    R.HasDerivOnR (fun t => (F (ofR t * c)).re) (fun _ => R.ofQ 0) 1
      (fun k => M * (ω (M * (k + 1)) + 1)) := by
  intro k x h hx hh hs
  dsimp only
  have A := along_zero hD hF hc k x h hx hh hs
  generalize F (ofR (x + h) * c) = P at A ⊢
  generalize F (ofR x * c) = W at A ⊢
  exact R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _)
    (R.eqv_symm (ofR_zero_mul_re (ofR h * c) h))))
    (R.le_trans (abs_re_le (P + -W + -(ofR (R.ofQ 0) * (ofR h * c)))) A)

theorem line_im_deriv {F : Cx → Cx} {M : Nat} {ω : Nat → Nat}
    (hD : HasDerivOn F (fun _ => ofR (R.ofQ 0)) M ω) (hF : ∀ {u v : Cx}, Eqv u v → Eqv (F u) (F v))
    {c : Cx} (hc : R.Le (norm c) (R.ofQ (mq M))) :
    R.HasDerivOnR (fun t => (F (ofR t * c)).im) (fun _ => R.ofQ 0) 1
      (fun k => M * (ω (M * (k + 1)) + 1)) := by
  intro k x h hx hh hs
  dsimp only
  have A := along_zero hD hF hc k x h hx hh hs
  generalize F (ofR (x + h) * c) = P at A ⊢
  generalize F (ofR x * c) = W at A ⊢
  exact R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _)
    (R.eqv_symm (ofR_zero_mul_im (ofR h * c) h))))
    (R.le_trans (abs_im_le (P + -W + -(ofR (R.ofQ 0) * (ofR h * c)))) A)

/-- **A zero derivative gives a constant**: `F' = 0` on `‖z‖ ≤ M` gives `F c = F 0`. -/
theorem const_of_deriv_zero {F : Cx → Cx} {M : Nat} {ω : Nat → Nat}
    (hD : HasDerivOn F (fun _ => ofR (R.ofQ 0)) M ω) (hF : ∀ {u v : Cx}, Eqv u v → Eqv (F u) (F v))
    {c : Cx} (hc : R.Le (norm c) (R.ofQ (mq M))) : Eqv (F c) (F (ofR (R.ofQ 0))) := by
  have h1 : R.Le (R.abs (R.ofQ 1)) (R.ofQ (mq 1)) := R.abs_ofQ_le (by unfold Q.Le; decide)
  have h0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq 1)) := R.abs_zero_le 1
  have er := R.const_of_deriv_zero (line_re_deriv hD hF hc)
    (fun h => (hF (mul_respects (show Eqv (ofR _) (ofR _) from ⟨h, R.eqv_refl _⟩)
      (eqv_refl c))).1) (Nat.le_refl 1) h0 h1
  have ei := R.const_of_deriv_zero (line_im_deriv hD hF hc)
    (fun h => (hF (mul_respects (show Eqv (ofR _) (ofR _) from ⟨h, R.eqv_refl _⟩)
      (eqv_refl c))).2) (Nat.le_refl 1) h0 h1
  have e10 : Eqv (F (ofR (R.ofQ 1) * c)) (F (ofR (R.ofQ 0) * c)) := ⟨er, ei⟩
  exact eqv_trans (hF (eqv_symm (one_mul_eqv c))) (eqv_trans e10 (hF (zero_mul_eqv c)))

/-! ## Identities -/

theorem mul_one_eqv (X : Cx) : Eqv (X * ofR (R.ofQ 1)) X :=
  ⟨RE.eqv [X.re, X.im]
    (e1 := (.add (.mul (.var 0) (.const 1)) (.neg (.mul (.var 1) (.const 0)))))
    (e2 := (.var 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [X.re, X.im]
    (e1 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))))
    (e2 := (.var 1))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem mul_zero_eqv (X : Cx) : Eqv (X * ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [X.re, X.im]
    (e1 := (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0)))))
    (e2 := (.const 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [X.re, X.im]
    (e1 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))))
    (e2 := (.const 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem add_zero_term (X Y P : Cx) : Eqv (X + Y * (P * ofR (R.ofQ 0))) X :=
  ⟨RE.eqv [X.re, X.im, Y.re, Y.im, P.re, P.im]
    (e1 := (.add (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.const 0)) (.neg (.mul (.var
      5) (.const 0))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5)
      (.const 0))))))))
    (e2 := (.var 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [X.re, X.im, Y.re, Y.im, P.re, P.im]
    (e1 := (.add (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5)
      (.const 0)))) (.mul (.var 3) (.add (.mul (.var 4) (.const 0)) (.neg (.mul (.var 5) (.const
      0))))))))
    (e2 := (.var 1))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem sub_back (s w : Cx) : Eqv w (s + -(s + -w)) :=
  ⟨RE.eqv [s.re, s.im, w.re, w.im]
    (e1 := (.var 2))
    (e2 := (.add (.var 0) (.neg (.add (.var 0) (.neg (.var 2))))))
    fun v => by qring,
  RE.eqv [s.re, s.im, w.re, w.im]
    (e1 := (.var 3))
    (e2 := (.add (.var 1) (.neg (.add (.var 1) (.neg (.var 3))))))
    fun v => by qring⟩

theorem add_mone_mul (c : Cx) : Eqv (c + (-ofR (R.ofQ 1)) * c) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [c.re, c.im]
    (e1 := (.add (.var 0) (.add (.mul (.neg (.const 1)) (.var 0)) (.neg (.mul (.neg (.const 0))
      (.var 1))))))
    (e2 := (.const 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [c.re, c.im]
    (e1 := (.add (.var 1) (.add (.mul (.neg (.const 1)) (.var 1)) (.mul (.neg (.const 0)) (.var
      0)))))
    (e2 := (.const 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem rearr (X f e : Cx) : Eqv (X * (f * e)) (f * (X * e)) :=
  ⟨RE.eqv [X.re, X.im, f.re, f.im, e.re, e.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))
      (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
    (e2 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))
      (.neg (.mul (.var 3) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))))
    fun v => by qring,
  RE.eqv [X.re, X.im, f.re, f.im, e.re, e.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul
      (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
    (e2 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.mul
      (.var 3) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
    fun v => by qring⟩

theorem prod_zero (f e : Cx) :
    Eqv (f * e + f * (e * ((-ofR (R.ofQ 1)) * ofR (R.ofQ 1)))) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [f.re, f.im, e.re, e.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var
      0) (.add (.mul (.var 2) (.add (.mul (.neg (.const 1)) (.const 1)) (.neg (.mul (.neg (.const
      0)) (.const 0))))) (.neg (.mul (.var 3) (.add (.mul (.neg (.const 1)) (.const 0)) (.mul
      (.neg (.const 0)) (.const 1))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul
      (.neg (.const 1)) (.const 0)) (.mul (.neg (.const 0)) (.const 1)))) (.mul (.var 3) (.add
      (.mul (.neg (.const 1)) (.const 1)) (.neg (.mul (.neg (.const 0)) (.const 0)))))))))))
    (e2 := (.const 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [f.re, f.im, e.re, e.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0)
      (.add (.mul (.var 2) (.add (.mul (.neg (.const 1)) (.const 0)) (.mul (.neg (.const 0))
      (.const 1)))) (.mul (.var 3) (.add (.mul (.neg (.const 1)) (.const 1)) (.neg (.mul (.neg
      (.const 0)) (.const 0))))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.neg (.const
      1)) (.const 1)) (.neg (.mul (.neg (.const 0)) (.const 0))))) (.neg (.mul (.var 3) (.add
      (.mul (.neg (.const 1)) (.const 0)) (.mul (.neg (.const 0)) (.const 1))))))))))
    (e2 := (.const 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

/-! ## Limits of constant sequences, coefficients, bounds -/

/-- **A constant sequence converges to its value.** -/
theorem CauchySeq.lim_const (s : CauchySeq) {w : Cx} (h : ∀ i, Eqv (s.zs i) w) :
    Eqv s.lim w := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 2) fun k => ?_)
  refine R.le_of_eqv_of_le (norm_sub_comm _ _) (R.le_of_eqv_of_le (norm_respects
    (add_respects (eqv_symm (h (s.μ k))) (eqv_refl _))) (R.le_trans
      (s.lim_spec k _ (Nat.le_refl _)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .const (invSucc k + invSucc k))
    (e2 := .add (.const 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt,
        invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

theorem psumN_coeff {a b : Nat → Cx} (h : ∀ n, Eqv (a n) (b n)) (z : Cx) :
    ∀ N, Eqv (psumN a z N) (psumN b z N)
  | 0 => mul_respects (h 0) (eqv_refl _)
  | N + 1 => add_respects (psumN_coeff h z N) (mul_respects (h _) (eqv_refl _))

/-- **Equal coefficients give equal sums.** -/
theorem psum_coeff {a b : Nat → Cx} {A B : Nat} (hA : ExpCoeffs a A) (hB : ExpCoeffs b B)
    (h : ∀ n, Eqv (a n) (b n)) (z : Cx) : Eqv (psum a A hA z) (psum b B hB z) :=
  CauchySeq.lim_eqv _ _ (psumN_coeff h z)

theorem psumN_at_zero (a : Nat → Cx) : ∀ N, Eqv (psumN a (ofR (R.ofQ 0)) N) (a 0)
  | 0 => mul_one_eqv (a 0)
  | N + 1 => eqv_trans (add_zero_term (psumN a (ofR (R.ofQ 0)) N) (a (N + 1))
      (pow (ofR (R.ofQ 0)) N)) (psumN_at_zero a N)

/-- **`Σ aₙ 0ⁿ = a₀`.** -/
theorem psum_at_zero {a : Nat → Cx} {B : Nat} (hA : ExpCoeffs a B) :
    Eqv (psum a B hA (ofR (R.ofQ 0))) (a 0) :=
  CauchySeq.lim_const _ (psumN_at_zero a)

theorem psumN_norm {a : Nat → Cx} {B M : Nat} (hA : ExpCoeffs a B) {z : Cx}
    (hz : R.Le (norm z) (R.ofQ (mq M))) :
    ∀ N, R.Le (norm (psumN a z N)) (R.ofQ (mq B * tay (mq M) N))
  | 0 => term_bound hA hz 0
  | N + 1 => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (psumN_norm hA hz N)
      (term_bound hA hz (N + 1))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq B * tay (mq M) N)) (.const (mq B * tm (mq M) (N + 1))))
        (e2 := .const (mq B * tay (mq M) (N + 1))) fun v => by
          simp only [RE.ev, tay]
          generalize tay (mq M) N = T
          generalize tm (mq M) (N + 1) = t
          unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring)))

/-- **`‖Σ aₙ zⁿ‖ ≤ B C + 2`** for `‖z‖ ≤ M`, `C = Cbd M`. -/
theorem psum_norm {a : Nat → Cx} {B M : Nat} (hA : ExpCoeffs a B) {z : Cx}
    (hz : R.Le (norm z) (R.ofQ (mq M))) :
    R.Le (norm (psum a B hA z)) (R.ofQ (mq (B * Cbd M + 2))) := by
  have hs := psum_spec hA z 0 _ (Nat.le_refl _)
  have hn := psumN_norm hA hz (psumμ B (cxM z) 0)
  generalize psumN a z (psumμ B (cxM z) 0) = S at hs hn
  generalize psum a B hA z = W at hs ⊢
  refine R.le_of_eqv_of_le (norm_respects (sub_back S W)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans hn (R.ofQ_le (Q.mul_le_mul_left' (ofInt_nonneg _)
      (tay_le_Cbd M _)))) (R.le_of_eqv_of_le (norm_neg _) hs)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (mq B * ofInt (Cbd M : Int)))
    (.const (invSucc 0 + invSucc 0))) (e2 := .const (mq (B * Cbd M + 2))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem norm_mul_le_one {u w : Cx} {B : Nat} (hu : R.Le (norm u) (R.ofQ (mq B)))
    (hw : R.Le (norm w) (R.ofQ (mq 1))) : R.Le (norm (u * w)) (R.ofQ (mq B)) :=
  R.le_trans (norm_mul_le_of hu) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hw)
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq B)) (.const (mq 1))) (e2 := .const (mq B))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
          Int.natCast_mul]; first | iring | (push_cast; iring))))

theorem norm_one_le : R.Le (norm (ofR (R.ofQ 1))) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le norm_ofR_one (R.ofQ_le (by unfold Q.Le; decide))

theorem norm_mone_le : R.Le (norm (-ofR (R.ofQ 1))) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (norm_neg _) norm_one_le

/-! ## The exponential series -/

/-- The coefficients `1/n!`. -/
def ecoef (n : Nat) : Cx := ofR (R.ofQ (tm (mq 1) n))

theorem ecoef_exp : ExpCoeffs ecoef 1 := fun n =>
  R.le_of_eqv_of_le (norm_ofR _) (R.abs_ofQ_le (Q.le_of_eqv (Q.eqv_trans
    (Q.abs_of_nonneg (tm_nonneg 1 n)) (by
      generalize tm (mq 1) n = T
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)))))

/-- **`(n+1)/(n+1)! = 1/n!`.** -/
theorem ecoef_d (n : Nat) : Eqv (dCoeffs ecoef n) (ecoef n) :=
  ⟨RE.eqv [] (e1 := .add (.mul (.const (ofInt ((n + 1 : Nat) : Int))) (.const (tm (mq 1) (n + 1))))
      (.neg (.mul (.const 0) (.const 0)))) (e2 := .const (tm (mq 1) n)) fun v => by
      simp only [RE.ev, tm]
      generalize tm (mq 1) n = T
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring,
    RE.eqv [] (e1 := .add (.mul (.const (ofInt ((n + 1 : Nat) : Int))) (.const 0))
      (.mul (.const 0) (.const (tm (mq 1) (n + 1))))) (e2 := .const 0) fun v => by
      simp only [RE.ev]
      generalize tm (mq 1) (n + 1) = T
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring⟩

/-- **`Σ zⁿ/n!`**, on all of `ℂ`. -/
def expS (z : Cx) : Cx := psum ecoef 1 ecoef_exp z

theorem expS_respects {z z' : Cx} (h : Eqv z z') : Eqv (expS z) (expS z') := psum_respects _ h

/-- **`(Σ zⁿ/n!)' = Σ zⁿ/n!`.** -/
theorem expS_hasDeriv {M : Nat} (hM : 1 ≤ M) :
    HasDerivOn expS expS M (fun k => 1 * Cbd (2 * (2 * M)) * (k + 1)) :=
  (psum_hasDeriv ecoef_exp hM).congr fun z => psum_coeff _ _ ecoef_d z

theorem expS_norm {M : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (mq M))) :
    R.Le (norm (expS z)) (R.ofQ (mq (Cbd M + 2))) := by
  have := psum_norm ecoef_exp hz
  rwa [Nat.one_mul] at this

theorem expS_zero : Eqv (expS (ofR (R.ofQ 0))) (ofR (R.ofQ 1)) := psum_at_zero ecoef_exp

theorem exp_zero : Eqv (exp (ofR (R.ofQ 0))) (ofR (R.ofQ 1)) :=
  eqv_trans (exp_ofR _) ⟨R.exp_zero, R.eqv_refl _⟩

theorem norm_mone_mul {M : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (mq M))) :
    R.Le (norm ((-ofR (R.ofQ 1)) * z)) (R.ofQ (mq M)) :=
  R.le_trans (norm_mul_le_of norm_mone_le) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hz)
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 1)) (.const (mq M))) (e2 := .const (mq M))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
          Int.natCast_mul]; first | iring | (push_cast; iring))))

/-- **`(Σ zⁿ/n!) · exp (−z)` has derivative `0`.** -/
theorem expS_mul_hasDeriv_zero {M : Nat} (hM : 1 ≤ M) :
    ∃ ω, HasDerivOn (fun z => expS z * exp ((-ofR (R.ofQ 1)) * z)) (fun _ => ofR (R.ofQ 0))
      M ω := by
  obtain ⟨ω, hE⟩ := exp_mul_hasDeriv (M := M) (-ofR (R.ofQ 1)) norm_mone_le
  have hB1 : ∀ z h, R.Le (norm z) (R.ofQ (mq M)) → R.Le (norm h) (R.ofQ (mq M)) →
      R.Le (norm (expS (z + h))) (R.ofQ (mq (Cbd (M + M) + 2 + cxB M))) := fun z h hz hh =>
    R.le_mq_up (expS_norm (R.le_trans (norm_add_le z h) (R.le_of_le_of_eqv (R.add_le_add hz hh)
      (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by
        unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt, Int.natCast_mul]; push_cast
        iring)))))) (Nat.le_add_right _ _)
  have hE1 : ∀ z, R.Le (norm z) (R.ofQ (mq M)) →
      R.Le (norm (exp ((-ofR (R.ofQ 1)) * z))) (R.ofQ (mq (cxB M))) := fun z hz =>
    norm_exp_le (norm_mone_mul hz)
  refine ⟨_, (HasDerivOn.mul (B := Cbd (M + M) + 2 + cxB M) (expS_hasDeriv hM) hE hB1
    (fun z hz => R.le_mq_up (hE1 z hz) (Nat.le_add_left _ _))
    (fun z hz => R.le_mq_up (expS_norm (R.le_mq_up hz (Nat.le_add_right M M)))
      (Nat.le_add_right _ _))
    (fun z hz => R.le_mq_up (norm_mul_le_one (hE1 z hz) (norm_mul_le_one norm_mone_le
      norm_one_le)) (Nat.le_add_left _ _))).congr fun z => prod_zero _ _⟩

/-- **`exp z = Σ zⁿ/n!`** on all of `ℂ`. -/
theorem exp_eqv_expS (c : Cx) : Eqv (exp c) (expS c) := by
  obtain ⟨ω, hD⟩ := expS_mul_hasDeriv_zero (M := cxM c + 1) (Nat.le_add_left 1 _)
  have g := const_of_deriv_zero hD (fun h => mul_respects (expS_respects h)
    (exp_respects (mul_respects (eqv_refl _) h))) (R.le_mq_up (norm_le_cxM c) (Nat.le_succ _))
  have g0 : Eqv (expS (ofR (R.ofQ 0)) * exp ((-ofR (R.ofQ 1)) * ofR (R.ofQ 0)))
      (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects expS_zero (eqv_trans (exp_respects (mul_zero_eqv _)) exp_zero))
      (mul_one_eqv _)
  have e1 : Eqv (exp c * exp ((-ofR (R.ofQ 1)) * c)) (ofR (R.ofQ 1)) :=
    eqv_trans (eqv_symm (exp_add _ _)) (eqv_trans (exp_respects (add_mone_mul c)) exp_zero)
  exact eqv_trans (eqv_symm (mul_one_eqv _)) (eqv_trans (mul_respects (eqv_refl _)
    (eqv_symm (eqv_trans g g0))) (eqv_trans (rearr _ _ _) (eqv_trans (mul_respects (eqv_refl _)
      e1) (mul_one_eqv _))))

end Cx

end TDLean.Constructive
