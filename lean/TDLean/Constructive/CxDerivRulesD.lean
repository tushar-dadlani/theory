/-
  TDLean.Constructive.CxDerivRulesD -- sum, product and inverse rules for complex derivatives on a
  set `D`, for functions defined on `D` (`HasDerivOnD`), with explicit moduli.

  * `(F + G)' = F' + G'`, `(−F)' = −F'` (`Cx.addD`, `Cx.negD`);
  * **`(F G)' = F' G + F G'`** for bounded `F, G, F', G'` (`Cx.mulD`);
  * **`(1/F)' = −F'/F²`** for `F` apart from `0` on `D` with a uniform rate (`Cx.invD`), from
    `1/a − 1/c + F' h/c² = −(a − c − F'h)/(ac) + F' h (a − c)/(a c²)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaHolo
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem inv_rem_alg (ia ic a c g h : Cx) :
    Eqv (ia + -ic + -((-(g * (ic * ic))) * h))
      (((-((ia * ic) * (a + -c + -(g * h))) + (g * (ic * (ic * ia))) * (h * (a + -c))) +
        (ic + -((g * (ic * ic)) * h)) * (a * ia + -ofR (R.ofQ 1))) +
        ((g * (ic * ia)) * h + -ia) * (c * ic + -ofR (R.ofQ 1))) :=
  ⟨RE.eqv [ia.re, ia.im, ic.re, ic.im, a.re, a.im, c.re, c.im, g.re, g.im, h.re, h.im]
    (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.neg (.add (.mul (.var 8)
      (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3))))) (.neg (.mul (.var 9) (.add
      (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2))))))) (.var 10)) (.neg (.mul (.neg (.add
      (.mul (.var 8) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))) (.mul (.var 9)
      (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3))))))) (.var 11)))))))
    (e2 := (.add (.add (.add (.neg (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1)
      (.var 3)))) (.add (.add (.var 4) (.neg (.var 6))) (.neg (.add (.mul (.var 8) (.var 10))
      (.neg (.mul (.var 9) (.var 11))))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var
      1) (.var 2))) (.add (.add (.var 5) (.neg (.var 7))) (.neg (.add (.mul (.var 8) (.var 11))
      (.mul (.var 9) (.var 10))))))))) (.add (.mul (.add (.mul (.var 8) (.add (.mul (.var 2) (.add
      (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1))))) (.neg (.mul (.var 3) (.add (.mul
      (.var 2) (.var 1)) (.mul (.var 3) (.var 0))))))) (.neg (.mul (.var 9) (.add (.mul (.var 2)
      (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0)))) (.mul (.var 3) (.add (.mul (.var
      2) (.var 0)) (.neg (.mul (.var 3) (.var 1))))))))) (.add (.mul (.var 10) (.add (.var 4)
      (.neg (.var 6)))) (.neg (.mul (.var 11) (.add (.var 5) (.neg (.var 7))))))) (.neg (.mul
      (.add (.mul (.var 8) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 1)) (.mul (.var 3)
      (.var 0)))) (.mul (.var 3) (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var
      1))))))) (.mul (.var 9) (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 0)) (.neg (.mul
      (.var 3) (.var 1))))) (.neg (.mul (.var 3) (.add (.mul (.var 2) (.var 1)) (.mul (.var 3)
      (.var 0)))))))) (.add (.mul (.var 10) (.add (.var 5) (.neg (.var 7)))) (.mul (.var 11) (.add
      (.var 4) (.neg (.var 6))))))))) (.add (.mul (.add (.var 2) (.neg (.add (.mul (.add (.mul
      (.var 8) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3))))) (.neg (.mul (.var
      9) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))))) (.var 10)) (.neg (.mul (.add
      (.mul (.var 8) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))) (.mul (.var 9)
      (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3)))))) (.var 11)))))) (.add (.add
      (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))) (.neg (.const 1)))) (.neg (.mul
      (.add (.var 3) (.neg (.add (.mul (.add (.mul (.var 8) (.add (.mul (.var 2) (.var 2)) (.neg
      (.mul (.var 3) (.var 3))))) (.neg (.mul (.var 9) (.add (.mul (.var 2) (.var 3)) (.mul (.var
      3) (.var 2)))))) (.var 11)) (.mul (.add (.mul (.var 8) (.add (.mul (.var 2) (.var 3)) (.mul
      (.var 3) (.var 2)))) (.mul (.var 9) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3)
      (.var 3)))))) (.var 10))))) (.add (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0)))
      (.neg (.const 0))))))) (.add (.mul (.add (.add (.mul (.add (.mul (.var 8) (.add (.mul (.var
      2) (.var 0)) (.neg (.mul (.var 3) (.var 1))))) (.neg (.mul (.var 9) (.add (.mul (.var 2)
      (.var 1)) (.mul (.var 3) (.var 0)))))) (.var 10)) (.neg (.mul (.add (.mul (.var 8) (.add
      (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0)))) (.mul (.var 9) (.add (.mul (.var 2)
      (.var 0)) (.neg (.mul (.var 3) (.var 1)))))) (.var 11)))) (.neg (.var 0))) (.add (.add (.mul
      (.var 6) (.var 2)) (.neg (.mul (.var 7) (.var 3)))) (.neg (.const 1)))) (.neg (.mul (.add
      (.add (.mul (.add (.mul (.var 8) (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var
      1))))) (.neg (.mul (.var 9) (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))))))
      (.var 11)) (.mul (.add (.mul (.var 8) (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var
      0)))) (.mul (.var 9) (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))))) (.var
      10))) (.neg (.var 1))) (.add (.add (.mul (.var 6) (.var 3)) (.mul (.var 7) (.var 2))) (.neg
      (.const 0))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [ia.re, ia.im, ic.re, ic.im, a.re, a.im, c.re, c.im, g.re, g.im, h.re, h.im]
    (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.neg (.add (.mul (.var 8)
      (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3))))) (.neg (.mul (.var 9) (.add
      (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2))))))) (.var 11)) (.mul (.neg (.add (.mul
      (.var 8) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))) (.mul (.var 9) (.add
      (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3))))))) (.var 10))))))
    (e2 := (.add (.add (.add (.neg (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1)
      (.var 3)))) (.add (.add (.var 5) (.neg (.var 7))) (.neg (.add (.mul (.var 8) (.var 11))
      (.mul (.var 9) (.var 10)))))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
      (.add (.add (.var 4) (.neg (.var 6))) (.neg (.add (.mul (.var 8) (.var 10)) (.neg (.mul
      (.var 9) (.var 11))))))))) (.add (.mul (.add (.mul (.var 8) (.add (.mul (.var 2) (.add (.mul
      (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1))))) (.neg (.mul (.var 3) (.add (.mul (.var
      2) (.var 1)) (.mul (.var 3) (.var 0))))))) (.neg (.mul (.var 9) (.add (.mul (.var 2) (.add
      (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0)))) (.mul (.var 3) (.add (.mul (.var 2)
      (.var 0)) (.neg (.mul (.var 3) (.var 1))))))))) (.add (.mul (.var 10) (.add (.var 5) (.neg
      (.var 7)))) (.mul (.var 11) (.add (.var 4) (.neg (.var 6)))))) (.mul (.add (.mul (.var 8)
      (.add (.mul (.var 2) (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0)))) (.mul (.var
      3) (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1))))))) (.mul (.var 9) (.add
      (.mul (.var 2) (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1))))) (.neg (.mul
      (.var 3) (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0)))))))) (.add (.mul (.var 10)
      (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.var 11) (.add (.var 5) (.neg (.var 7)))))))))
      (.add (.mul (.add (.var 2) (.neg (.add (.mul (.add (.mul (.var 8) (.add (.mul (.var 2) (.var
      2)) (.neg (.mul (.var 3) (.var 3))))) (.neg (.mul (.var 9) (.add (.mul (.var 2) (.var 3))
      (.mul (.var 3) (.var 2)))))) (.var 10)) (.neg (.mul (.add (.mul (.var 8) (.add (.mul (.var
      2) (.var 3)) (.mul (.var 3) (.var 2)))) (.mul (.var 9) (.add (.mul (.var 2) (.var 2)) (.neg
      (.mul (.var 3) (.var 3)))))) (.var 11)))))) (.add (.add (.mul (.var 4) (.var 1)) (.mul (.var
      5) (.var 0))) (.neg (.const 0)))) (.mul (.add (.var 3) (.neg (.add (.mul (.add (.mul (.var
      8) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3))))) (.neg (.mul (.var 9)
      (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))))) (.var 11)) (.mul (.add (.mul
      (.var 8) (.add (.mul (.var 2) (.var 3)) (.mul (.var 3) (.var 2)))) (.mul (.var 9) (.add
      (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3)))))) (.var 10))))) (.add (.add (.mul
      (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))) (.neg (.const 1)))))) (.add (.mul (.add
      (.add (.mul (.add (.mul (.var 8) (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var
      1))))) (.neg (.mul (.var 9) (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))))))
      (.var 10)) (.neg (.mul (.add (.mul (.var 8) (.add (.mul (.var 2) (.var 1)) (.mul (.var 3)
      (.var 0)))) (.mul (.var 9) (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1))))))
      (.var 11)))) (.neg (.var 0))) (.add (.add (.mul (.var 6) (.var 3)) (.mul (.var 7) (.var 2)))
      (.neg (.const 0)))) (.mul (.add (.add (.mul (.add (.mul (.var 8) (.add (.mul (.var 2) (.var
      0)) (.neg (.mul (.var 3) (.var 1))))) (.neg (.mul (.var 9) (.add (.mul (.var 2) (.var 1))
      (.mul (.var 3) (.var 0)))))) (.var 11)) (.mul (.add (.mul (.var 8) (.add (.mul (.var 2)
      (.var 1)) (.mul (.var 3) (.var 0)))) (.mul (.var 9) (.add (.mul (.var 2) (.var 0)) (.neg
      (.mul (.var 3) (.var 1)))))) (.var 10))) (.neg (.var 1))) (.add (.add (.mul (.var 6) (.var
      2)) (.neg (.mul (.var 7) (.var 3)))) (.neg (.const 1)))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem addr_alg (A1 A0 B1 B0 G1 G2 h : Cx) :
    Eqv ((A1 + B1) + -(A0 + B0) + -((G1 + G2) * h))
      ((A1 + -A0 + -(G1 * h)) + (B1 + -B0 + -(G2 * h))) :=
  ⟨RE.eqv [A1.re, A1.im, A0.re, A0.im, B1.re, B1.im, B0.re, B0.im, G1.re, G1.im, G2.re, G2.im,
      h.re, h.im]
    (e1 := (.add (.add (.add (.var 0) (.var 4)) (.neg (.add (.var 2) (.var 6)))) (.neg (.add (.mul
      (.add (.var 8) (.var 10)) (.var 12)) (.neg (.mul (.add (.var 9) (.var 11)) (.var 13)))))))
    (e2 := (.add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 8) (.var 12)) (.neg
      (.mul (.var 9) (.var 13)))))) (.add (.add (.var 4) (.neg (.var 6))) (.neg (.add (.mul (.var
      10) (.var 12)) (.neg (.mul (.var 11) (.var 13))))))))
    fun v => by qring,
  RE.eqv [A1.re, A1.im, A0.re, A0.im, B1.re, B1.im, B0.re, B0.im, G1.re, G1.im, G2.re, G2.im,
      h.re, h.im]
    (e1 := (.add (.add (.add (.var 1) (.var 5)) (.neg (.add (.var 3) (.var 7)))) (.neg (.add (.mul
      (.add (.var 8) (.var 10)) (.var 13)) (.mul (.add (.var 9) (.var 11)) (.var 12))))))
    (e2 := (.add (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 8) (.var 13)) (.mul
      (.var 9) (.var 12))))) (.add (.add (.var 5) (.neg (.var 7))) (.neg (.add (.mul (.var 10)
      (.var 13)) (.mul (.var 11) (.var 12)))))))
    fun v => by qring⟩

theorem negr_alg (A1 A0 G h : Cx) : Eqv (-A1 + -(-A0) + -((-G) * h)) (-(A1 + -A0 + -(G * h))) :=
  ⟨RE.eqv [A1.re, A1.im, A0.re, A0.im, G.re, G.im, h.re, h.im]
    (e1 := (.add (.add (.neg (.var 0)) (.neg (.neg (.var 2)))) (.neg (.add (.mul (.neg (.var 4))
      (.var 6)) (.neg (.mul (.neg (.var 5)) (.var 7)))))))
    (e2 := (.neg (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 4) (.var 6)) (.neg
      (.mul (.var 5) (.var 7))))))))
    fun v => by qring,
  RE.eqv [A1.re, A1.im, A0.re, A0.im, G.re, G.im, h.re, h.im]
    (e1 := (.add (.add (.neg (.var 1)) (.neg (.neg (.var 3)))) (.neg (.add (.mul (.neg (.var 4))
      (.var 7)) (.mul (.neg (.var 5)) (.var 6))))))
    (e2 := (.neg (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 4) (.var 7)) (.mul
      (.var 5) (.var 6)))))))
    fun v => by qring⟩

section
variable {D : Cx → Prop}

/-- **`(F + G)' = F' + G'`.** -/
theorem addD {F F' G G' : (z : Cx) → D z → Cx} {ωF ωG : Nat → Nat}
    (hF : HasDerivOnD D F F' ωF) (hG : HasDerivOnD D G G' ωG) :
    HasDerivOnD D (fun z hz => F z hz + G z hz) (fun z hz => F' z hz + G' z hz)
      (fun k => ωF (2 * k + 1) + ωG (2 * k + 1)) := by
  intro k z h hz hzh hh
  have e1 := hF (2 * k + 1) z h hz hzh (R.le_trans hh (R.ofQ_le (invSucc_anti
    (Nat.le_add_right _ _))))
  have e2 := hG (2 * k + 1) z h hz hzh (R.le_trans hh (R.ofQ_le (invSucc_anti
    (Nat.le_add_left _ _))))
  refine R.le_of_eqv_of_le (norm_respects (addr_alg _ _ _ _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add e1 e2) (R.le_of_eqv ?_)))
  exact RE.eqv [norm h] (e1 := .add (.mul (.const (invSucc (2 * k + 1))) (.var 0))
    (.mul (.const (invSucc (2 * k + 1))) (.var 0))) (e2 := .mul (.const (invSucc k)) (.var 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **`(−F)' = −F'`.** -/
theorem negD {F F' : (z : Cx) → D z → Cx} {ω : Nat → Nat} (hF : HasDerivOnD D F F' ω) :
    HasDerivOnD D (fun z hz => -F z hz) (fun z hz => -F' z hz) ω := fun k z h hz hzh hh =>
  R.le_of_eqv_of_le (R.eqv_trans (norm_respects (negr_alg _ _ _ _)) (norm_neg _))
    (hF k z h hz hzh hh)

/-- `‖F(z+h) − F z‖ ≤ (B'+1) ‖h‖` from the remainder at any precision. -/
theorem diff_le_of_rem {a c g h : Cx} {B' K : Nat} (hg : R.Le (norm g) (R.ofQ (mq B')))
    (hr : R.Le (norm (a + -c + -(g * h))) (R.ofQ (invSucc K) * norm h)) :
    R.Le (norm (a + -c)) (R.ofQ (mq (B' + 1)) * norm h) :=
  R.le_of_eqv_of_le (norm_respects (diff_eqv a c g h)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans hr (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one _))
      (norm_nonneg _))) (norm_mul_le_of hg)) (R.le_of_eqv (RE.eqv [norm h]
        (e1 := .add (.mul (.const 1) (.var 0)) (.mul (.const (mq B')) (.var 0)))
        (e2 := .mul (.const (mq (B' + 1))) (.var 0)) fun v => by qr2))))

/-- **The product rule on a set**: `(F G)' = F' G + F G'` for `F, G, F', G'` bounded on `D`. -/
theorem mulD {F F' G G' : (z : Cx) → D z → Cx} {ωF ωG : Nat → Nat} {BF BF' BG BG' : Nat}
    (hF : HasDerivOnD D F F' ωF) (hG : HasDerivOnD D G G' ωG)
    (hBF : ∀ z hz, R.Le (norm (F z hz)) (R.ofQ (mq BF)))
    (hBF' : ∀ z hz, R.Le (norm (F' z hz)) (R.ofQ (mq BF')))
    (hBG : ∀ z hz, R.Le (norm (G z hz)) (R.ofQ (mq BG)))
    (hBG' : ∀ z hz, R.Le (norm (G' z hz)) (R.ofQ (mq BG'))) :
    HasDerivOnD D (fun z hz => F z hz * G z hz) (fun z hz => F' z hz * G z hz + F z hz * G' z hz)
      (fun k => ωF (BG * (3 * k + 2 + 1)) + ωG (BF * (3 * k + 2 + 1)) +
        BG' * (BF' + 1) * (3 * k + 2 + 1)) := by
  intro k z h hz hzh hh
  have hn := norm_nonneg h
  have h1 := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_trans (Nat.le_add_right
    (ωF (BG * (3 * k + 2 + 1))) (ωG (BF * (3 * k + 2 + 1)))) (Nat.le_add_right _ _))))
  have h2 := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_trans (Nat.le_add_left
    (ωG (BF * (3 * k + 2 + 1))) (ωF (BG * (3 * k + 2 + 1)))) (Nat.le_add_right _ _))))
  have h3 := R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_left
    (BG' * (BF' + 1) * (3 * k + 2 + 1)) (ωF (BG * (3 * k + 2 + 1)) + ωG (BF * (3 * k + 2 + 1))))))
  have DF := hF _ z h hz hzh h1
  have DG := hG _ z h hz hzh h2
  have T1 := R.le_trans (norm_mul_le_of (hBF _ hzh)) (R.mul_le_mul_ofQ (ofInt_nonneg _) DG)
  have T2 := R.le_trans (norm_mul_le_of (hBG _ hz)) (R.mul_le_mul_ofQ (ofInt_nonneg _) DF)
  have hac := diff_le_of_rem (hBF' z hz) DF
  have T3 : R.Le (norm (G' z hz * ((F (z + h) hzh + -F z hz) * h)))
      (R.ofQ (mq BG') * ((R.ofQ (mq (BF' + 1)) * norm h) * norm h)) :=
    R.le_trans (norm_mul_le_of (hBG' z hz)) (R.mul_le_mul_ofQ (ofInt_nonneg _)
      (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg hac hn)))
  refine R.le_of_eqv_of_le (norm_respects (prod_rem_eqv _ _ _ _ _ _ _)) (R.le_trans
    (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add T1 T2))
      T3) ?_))
  generalize norm h = n at hn h3 ⊢
  have hs3 : R.Le (R.ofQ (mq (BG' * (BF' + 1))) * n) (R.ofQ (invSucc (3 * k + 2))) := small_mul h3
  refine R.le_trans (R.le_of_eqv (RE.eqv [n]
    (e1 := .add (.add (.mul (.const (mq BF)) (.mul (.const (invSucc (BF * (3 * k + 2 + 1))))
      (.var 0))) (.mul (.const (mq BG)) (.mul (.const (invSucc (BG * (3 * k + 2 + 1)))) (.var 0))))
      (.mul (.const (mq BG')) (.mul (.mul (.const (mq (BF' + 1))) (.var 0)) (.var 0))))
    (e2 := .add (.mul (.add (.mul (.const (mq BF)) (.const (invSucc (BF * (3 * k + 2 + 1)))))
      (.mul (.const (mq BG)) (.const (invSucc (BG * (3 * k + 2 + 1)))))) (.var 0))
      (.mul (.mul (.const (mq (BG' * (BF' + 1)))) (.var 0)) (.var 0))) fun v => by qr2))
    (R.le_trans (R.add_le_add (R.mul_le_mul_nonneg (R.ofQ_le (Q.add_le_add
      (ofInt_mul_invSucc_le (Nat.le_succ _)) (ofInt_mul_invSucc_le (Nat.le_succ _)))) hn)
      (R.mul_le_mul_nonneg hs3 hn)) (R.le_of_eqv ?_))
  exact RE.eqv [n] (e1 := .add (.mul (.add (.const (invSucc (3 * k + 2)))
    (.const (invSucc (3 * k + 2)))) (.var 0)) (.mul (.const (invSucc (3 * k + 2))) (.var 0)))
    (e2 := .mul (.const (invSucc k)) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring)

theorem inv_core {ia ic a c g h : Cx} {K BF' k : Nat}
    (ia1 : Eqv (a * ia) (ofR (R.ofQ 1))) (ic1 : Eqv (c * ic) (ofR (R.ofQ 1)))
    (nia : R.Le (norm ia) (R.ofQ (mq (2 * (K + 1)))))
    (nic : R.Le (norm ic) (R.ofQ (mq (2 * (K + 1)))))
    (hg : R.Le (norm g) (R.ofQ (mq BF')))
    (DF : R.Le (norm (a + -c + -(g * h)))
      (R.ofQ (invSucc ((2 * (K + 1)) * (2 * (K + 1)) * (2 * k + 1 + 1))) * norm h))
    (h2 : R.Le (norm h) (R.ofQ (invSucc (BF' * ((2 * (K + 1)) * ((2 * (K + 1)) * (2 * (K + 1)))) *
      (BF' + 1) * (2 * k + 1 + 1))))) :
    R.Le (norm (ia + -ic + -((-(g * (ic * ic))) * h))) (R.ofQ (invSucc k) * norm h) := by
  have hn := norm_nonneg h
  have hac := diff_le_of_rem hg DF
  have e1 : R.Le (norm ((ic + -((g * (ic * ic)) * h)) * (a * ia + -ofR (R.ofQ 1)))) (R.ofQ 0) :=
    R.le_of_eqv (norm_zero_eqv (eqv_trans (mul_respects (eqv_refl _)
      (eqv_trans (add_respects ia1 (eqv_refl _)) (sub_self_zero _))) (mul_zero_eqv _)))
  have e2 : R.Le (norm (((g * (ic * ia)) * h + -ia) * (c * ic + -ofR (R.ofQ 1)))) (R.ofQ 0) :=
    R.le_of_eqv (norm_zero_eqv (eqv_trans (mul_respects (eqv_refl _)
      (eqv_trans (add_respects ic1 (eqv_refl _)) (sub_self_zero _))) (mul_zero_eqv _)))
  have hP : R.Le (norm (ia * ic)) (R.ofQ (mq ((2 * (K + 1)) * (2 * (K + 1))))) :=
    R.le_trans (norm_mul_le_of nia) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) nic)
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (2 * (K + 1)))) (.const (mq (2 * (K + 1)))))
        (e2 := .const (mq ((2 * (K + 1)) * (2 * (K + 1))))) fun v => by qr2)))
  have hQ : R.Le (norm (g * (ic * (ic * ia))))
      (R.ofQ (mq (BF' * ((2 * (K + 1)) * ((2 * (K + 1)) * (2 * (K + 1))))))) :=
    R.le_trans (norm_mul_le_of hg) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
      (R.le_trans (norm_mul_le_of nic) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
        (R.le_trans (norm_mul_le_of nic) (R.mul_le_mul_ofQ (ofInt_nonneg _) nia)))
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (2 * (K + 1)))) (.mul
          (.const (mq (2 * (K + 1)))) (.const (mq (2 * (K + 1))))))
          (e2 := .const (mq ((2 * (K + 1)) * ((2 * (K + 1)) * (2 * (K + 1)))))) fun v => by qr2)))))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq BF'))
        (.const (mq ((2 * (K + 1)) * ((2 * (K + 1)) * (2 * (K + 1)))))))
        (e2 := .const (mq (BF' * ((2 * (K + 1)) * ((2 * (K + 1)) * (2 * (K + 1)))))))
        fun v => by qr2)))
  have T1 := R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le_of hP)
    (R.mul_le_mul_ofQ (ofInt_nonneg _) DF))
  have T2 := R.le_trans (norm_mul_le_of hQ) (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' hn hac)))
  refine R.le_of_eqv_of_le (norm_respects (inv_rem_alg _ _ _ _ _ _)) (R.le_trans
    (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_trans (norm_add_le _ _) (R.add_le_add T1 T2)) e1)) e2) ?_))
  generalize norm h = n at hn h2 ⊢
  have hs2 : R.Le (R.ofQ (mq (BF' * ((2 * (K + 1)) * ((2 * (K + 1)) * (2 * (K + 1)))) *
      (BF' + 1))) * n) (R.ofQ (invSucc (2 * k + 1))) := small_mul h2
  refine R.le_trans (R.le_of_eqv (RE.eqv [n]
    (e1 := .add (.add (.add (.mul (.const (mq ((2 * (K + 1)) * (2 * (K + 1)))))
      (.mul (.const (invSucc ((2 * (K + 1)) * (2 * (K + 1)) * (2 * k + 1 + 1)))) (.var 0)))
      (.mul (.const (mq (BF' * ((2 * (K + 1)) * ((2 * (K + 1)) * (2 * (K + 1)))))))
        (.mul (.var 0) (.mul (.const (mq (BF' + 1))) (.var 0))))) (.const 0)) (.const 0))
    (e2 := .add (.mul (.mul (.const (mq ((2 * (K + 1)) * (2 * (K + 1)))))
      (.const (invSucc ((2 * (K + 1)) * (2 * (K + 1)) * (2 * k + 1 + 1))))) (.var 0))
      (.mul (.mul (.const (mq (BF' * ((2 * (K + 1)) * ((2 * (K + 1)) * (2 * (K + 1)))) *
        (BF' + 1)))) (.var 0)) (.var 0))) fun v => by qr2))
    (R.le_trans (R.add_le_add (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le
      (Nat.le_succ _))) hn) (R.mul_le_mul_nonneg hs2 hn)) (R.le_of_eqv ?_))
  exact RE.eqv [n] (e1 := .add (.mul (.const (invSucc (2 * k + 1))) (.var 0))
    (.mul (.const (invSucc (2 * k + 1))) (.var 0))) (e2 := .mul (.const (invSucc k)) (.var 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring)


/-- **The inverse rule on a set**: `(1/F)' = −F'/F²` for `F` apart from `0` on `D` with the
  uniform rate `1/(K+1)` and `F'` bounded. -/
theorem invD {F F' : (z : Cx) → D z → Cx} {ωF : Nat → Nat} {K BF' : Nat}
    (hF : HasDerivOnD D F F' ωF) (hBF' : ∀ z hz, R.Le (norm (F' z hz)) (R.ofQ (mq BF')))
    (ha : ∀ z hz, R.Le (R.ofQ (invSucc K)) (norm (F z hz))) :
    HasDerivOnD D (fun z hz => inv (F z hz) ⟨K, ha z hz⟩)
      (fun z hz => -(F' z hz * (inv (F z hz) ⟨K, ha z hz⟩ * inv (F z hz) ⟨K, ha z hz⟩)))
      (fun k => ωF ((2 * (K + 1)) * (2 * (K + 1)) * (2 * k + 1 + 1)) +
        BF' * ((2 * (K + 1)) * ((2 * (K + 1)) * (2 * (K + 1)))) * (BF' + 1) * (2 * k + 1 + 1)) :=
  fun _ z h hz hzh hh =>
    inv_core (mul_inv _ _) (mul_inv _ _) (norm_inv_le _ _) (norm_inv_le _ _) (hBF' z hz)
      (hF _ z h hz hzh (R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))))
      (R.le_trans hh (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))

end

end Cx

end TDLean.Constructive
