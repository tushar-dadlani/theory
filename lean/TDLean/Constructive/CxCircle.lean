/-
  TDLean.Constructive.CxCircle -- circle integrals `∮ F(w) dw` and `∮ G' = 0`.

  * **`e(t) = e^{2πit}`** (`Cx.ee`), with `e(0) = e(1) = 1` (from `cos π = −1`, `sin π = 0`),
    `‖e(t)‖ ≤ 2`, and its derivative `2πi e(t)` along the reals with an explicit modulus
    (`Cx.ee_hasDerivR`, from `‖e^w − 1 − w‖ ≤ ‖w‖² e^{‖w‖}`).
  * **A chain rule along real paths** (`Cx.chainR`): a complex derivative on a set `D` composed with
    a path in `D` that has a derivative along the reals.
  * The circle `γ(t) = z₀ + r e(t)`, `γ'(t) = r · 2πi e(t)` (`Cx.cpath`, `Cx.dpath`); the integrand
    `F(γ(t)) γ'(t)` (`Cx.circG`) is uniformly continuous with an explicit modulus when `F` is on a
    set containing the circle (`Cx.circG_uc`), and `∮ F = ∫₀¹ F(γ) γ'` (`Cx.circ`).
  * **`∮ G' = 0`** (`Cx.circ_deriv_zero`): by the chain rule, the fundamental theorem of calculus,
    and `γ(1) = γ(0)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxIntegral
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- A ring identity on rational readings, with the numerals `0, 1, 2, 4` and `mq`. -/
macro "qr2" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (4 : Q).num = 4 from rfl,
    show (4 : Q).den = 1 from rfl]; first | iring | (try push_cast; try iring)))

namespace Cx

theorem expd_alg (E X c H : Cx) :
    Eqv (E * X + -E + -((c * E) * H)) (E * (X + -(ofR (R.ofQ 1) + c * H))) :=
  ⟨RE.eqv [E.re, E.im, X.re, X.im, c.re, c.im, H.re, H.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.var
      0))) (.neg (.add (.mul (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))) (.var
      6)) (.neg (.mul (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))) (.var 7)))))))
    (e2 := (.add (.mul (.var 0) (.add (.var 2) (.neg (.add (.const 1) (.add (.mul (.var 4) (.var
      6)) (.neg (.mul (.var 5) (.var 7)))))))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.add
      (.const 0) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [E.re, E.im, X.re, X.im, c.re, c.im, H.re, H.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.var 1)))
      (.neg (.add (.mul (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))) (.var 7))
      (.mul (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))) (.var 6))))))
    (e2 := (.add (.mul (.var 0) (.add (.var 3) (.neg (.add (.const 0) (.add (.mul (.var 4) (.var
      7)) (.mul (.var 5) (.var 6))))))) (.mul (.var 1) (.add (.var 2) (.neg (.add (.const 1) (.add
      (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem ch_alg (A1 A0 g p H Dl : Cx) :
    Eqv (A1 + -A0 + -((g * p) * H)) ((A1 + -A0 + -(g * Dl)) + g * (Dl + -(p * H))) :=
  ⟨RE.eqv [A1.re, A1.im, A0.re, A0.im, g.re, g.im, p.re, p.im, H.re, H.im, Dl.re, Dl.im]
    (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.add (.mul (.var 4) (.var 6))
      (.neg (.mul (.var 5) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.var 4) (.var 7)) (.mul
      (.var 5) (.var 6))) (.var 9)))))))
    (e2 := (.add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 4) (.var 10)) (.neg
      (.mul (.var 5) (.var 11)))))) (.add (.mul (.var 4) (.add (.var 10) (.neg (.add (.mul (.var
      6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))))) (.neg (.mul (.var 5) (.add (.var 11) (.neg
      (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))))))))
    fun v => by qring,
  RE.eqv [A1.re, A1.im, A0.re, A0.im, g.re, g.im, p.re, p.im, H.re, H.im, Dl.re, Dl.im]
    (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.add (.mul (.var 4) (.var 6))
      (.neg (.mul (.var 5) (.var 7)))) (.var 9)) (.mul (.add (.mul (.var 4) (.var 7)) (.mul (.var
      5) (.var 6))) (.var 8))))))
    (e2 := (.add (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 4) (.var 11)) (.mul
      (.var 5) (.var 10))))) (.add (.mul (.var 4) (.add (.var 11) (.neg (.add (.mul (.var 6) (.var
      9)) (.mul (.var 7) (.var 8)))))) (.mul (.var 5) (.add (.var 10) (.neg (.add (.mul (.var 6)
      (.var 8)) (.neg (.mul (.var 7) (.var 9))))))))))
    fun v => by qring⟩

theorem pd_path_alg (z0 r E1 E0 c H : Cx) :
    Eqv ((z0 + r * E1) + -(z0 + r * E0) + -((r * (c * E0)) * H))
      (r * (E1 + -E0 + -((c * E0) * H))) :=
  ⟨RE.eqv [z0.re, z0.im, r.re, r.im, E1.re, E1.im, E0.re, E0.im, c.re, c.im, H.re, H.im]
    (e1 := (.add (.add (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var
      5))))) (.neg (.add (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var
      7))))))) (.neg (.add (.mul (.add (.mul (.var 2) (.add (.mul (.var 8) (.var 6)) (.neg (.mul
      (.var 9) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 8) (.var 7)) (.mul (.var 9)
      (.var 6)))))) (.var 10)) (.neg (.mul (.add (.mul (.var 2) (.add (.mul (.var 8) (.var 7))
      (.mul (.var 9) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 8) (.var 6)) (.neg (.mul (.var
      9) (.var 7)))))) (.var 11)))))))
    (e2 := (.add (.mul (.var 2) (.add (.add (.var 4) (.neg (.var 6))) (.neg (.add (.mul (.add
      (.mul (.var 8) (.var 6)) (.neg (.mul (.var 9) (.var 7)))) (.var 10)) (.neg (.mul (.add (.mul
      (.var 8) (.var 7)) (.mul (.var 9) (.var 6))) (.var 11))))))) (.neg (.mul (.var 3) (.add
      (.add (.var 5) (.neg (.var 7))) (.neg (.add (.mul (.add (.mul (.var 8) (.var 6)) (.neg (.mul
      (.var 9) (.var 7)))) (.var 11)) (.mul (.add (.mul (.var 8) (.var 7)) (.mul (.var 9) (.var
      6))) (.var 10)))))))))
    fun v => by qring,
  RE.eqv [z0.re, z0.im, r.re, r.im, E1.re, E1.im, E0.re, E0.im, c.re, c.im, H.re, H.im]
    (e1 := (.add (.add (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))
      (.neg (.add (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))))) (.neg (.add
      (.mul (.add (.mul (.var 2) (.add (.mul (.var 8) (.var 6)) (.neg (.mul (.var 9) (.var 7)))))
      (.neg (.mul (.var 3) (.add (.mul (.var 8) (.var 7)) (.mul (.var 9) (.var 6)))))) (.var 11))
      (.mul (.add (.mul (.var 2) (.add (.mul (.var 8) (.var 7)) (.mul (.var 9) (.var 6)))) (.mul
      (.var 3) (.add (.mul (.var 8) (.var 6)) (.neg (.mul (.var 9) (.var 7)))))) (.var 10))))))
    (e2 := (.add (.mul (.var 2) (.add (.add (.var 5) (.neg (.var 7))) (.neg (.add (.mul (.add
      (.mul (.var 8) (.var 6)) (.neg (.mul (.var 9) (.var 7)))) (.var 11)) (.mul (.add (.mul (.var
      8) (.var 7)) (.mul (.var 9) (.var 6))) (.var 10)))))) (.mul (.var 3) (.add (.add (.var 4)
      (.neg (.var 6))) (.neg (.add (.mul (.add (.mul (.var 8) (.var 6)) (.neg (.mul (.var 9) (.var
      7)))) (.var 10)) (.neg (.mul (.add (.mul (.var 8) (.var 7)) (.mul (.var 9) (.var 6))) (.var
      11)))))))))
    fun v => by qring⟩

theorem uci_alg (F1 F0 D1 D0 : Cx) :
    Eqv (F1 * D1 + -(F0 * D0)) ((F1 + -F0) * D1 + F0 * (D1 + -D0)) :=
  ⟨RE.eqv [F1.re, F1.im, F0.re, F0.im, D1.re, D1.im, D0.re, D0.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.add (.mul
      (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))))
    (e2 := (.add (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1)
      (.neg (.var 3))) (.var 5)))) (.add (.mul (.var 2) (.add (.var 4) (.neg (.var 6)))) (.neg
      (.mul (.var 3) (.add (.var 5) (.neg (.var 7))))))))
    fun v => by qring,
  RE.eqv [F1.re, F1.im, F0.re, F0.im, D1.re, D1.im, D0.re, D0.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.neg (.add (.mul (.var
      2) (.var 7)) (.mul (.var 3) (.var 6))))))
    (e2 := (.add (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg
      (.var 3))) (.var 4))) (.add (.mul (.var 2) (.add (.var 5) (.neg (.var 7)))) (.mul (.var 3)
      (.add (.var 4) (.neg (.var 6)))))))
    fun v => by qring⟩

theorem psub_alg (z0 r E1 E0 : Cx) : Eqv ((z0 + r * E1) + -(z0 + r * E0)) (r * (E1 + -E0)) :=
  ⟨RE.eqv [z0.re, z0.im, r.re, r.im, E1.re, E1.im, E0.re, E0.im]
    (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))
      (.neg (.add (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))))))
    (e2 := (.add (.mul (.var 2) (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.var 3) (.add (.var
      5) (.neg (.var 7)))))))
    fun v => by qring,
  RE.eqv [z0.re, z0.im, r.re, r.im, E1.re, E1.im, E0.re, E0.im]
    (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.neg
      (.add (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))))))
    (e2 := (.add (.mul (.var 2) (.add (.var 5) (.neg (.var 7)))) (.mul (.var 3) (.add (.var 4)
      (.neg (.var 6))))))
    fun v => by qring⟩

theorem dsub_alg (r c E1 E0 : Cx) :
    Eqv (r * (c * E1) + -(r * (c * E0))) ((r * c) * (E1 + -E0)) :=
  ⟨RE.eqv [r.re, r.im, c.re, c.im, E1.re, E1.im, E0.re, E0.im]
    (e1 := (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var
      5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))
      (.neg (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))
      (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.var
      4) (.neg (.var 6)))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
      (.add (.var 5) (.neg (.var 7)))))))
    fun v => by qring,
  RE.eqv [r.re, r.im, c.re, c.im, E1.re, E1.im, E0.re, E0.im]
    (e1 := (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))
      (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.neg (.add
      (.mul (.var 0) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.var 1)
      (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.var
      5) (.neg (.var 7)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add
      (.var 4) (.neg (.var 6))))))
    fun v => by qring⟩

/-! ## `e(t) = e^{2πit}` -/

/-- `2πi`. -/
def c2pi : Cx := ⟨R.ofQ 0, R.ofQ 2 * R.pi⟩

/-- **`e(t) = e^{2πit}`.** -/
def ee (t : R) : Cx := exp (c2pi * ofR t)

theorem ee_respects {s t : R} (h : R.Eqv s t) : Eqv (ee s) (ee t) :=
  exp_respects (mul_respects (eqv_refl _) (ofR_respects h))

theorem ee_trig (t : R) :
    Eqv (ee t) ⟨R.cos (R.ofQ 2 * R.pi * t), R.sin (R.ofQ 2 * R.pi * t)⟩ := by
  have hre : R.Eqv (c2pi * ofR t).re (R.ofQ 0) :=
    RE.eqv [R.pi, t] (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const 2) (.var 0))
      (.const 0)))) (e2 := .const 0) fun v => by qr2
  have him : R.Eqv (c2pi * ofR t).im (R.ofQ 2 * R.pi * t) :=
    RE.eqv [R.pi, t] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.mul (.const 2) (.var 0))
      (.var 1))) (e2 := .mul (.mul (.const 2) (.var 0)) (.var 1)) fun v => by qr2
  have h1 := R.eqv_trans (R.exp_respects hre) R.exp_zero
  exact ⟨R.eqv_trans (R.mul_respects h1 (R.cos_respects him)) (RE.eqv [R.cos (R.ofQ 2 * R.pi * t)]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qr2),
    R.eqv_trans (R.mul_respects h1 (R.sin_respects him)) (RE.eqv [R.sin (R.ofQ 2 * R.pi * t)]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qr2)⟩

theorem ee_zero : Eqv (ee (R.ofQ 0)) (ofR (R.ofQ 1)) :=
  eqv_trans (exp_respects (mul_zero_eqv _)) exp_zero

theorem ee_one : Eqv (ee (R.ofQ 1)) (ofR (R.ofQ 1)) := by
  have h2 : R.Eqv (R.ofQ 2 * R.pi * R.ofQ 1) (R.pi + R.pi) :=
    RE.eqv [R.pi] (e1 := .mul (.mul (.const 2) (.var 0)) (.const 1))
      (e2 := .add (.var 0) (.var 0)) fun v => by qr2
  refine eqv_trans (ee_trig _) ⟨R.eqv_trans (R.cos_respects h2) (R.eqv_trans (R.cos_two_cos _)
    (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects R.cos_pi
      R.cos_pi)) (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.mul (.const 2) (.mul (.neg (.const 1))
        (.neg (.const 1)))) (.neg (.const 1))) (e2 := .const 1) fun v => by qr2))),
    R.eqv_trans (R.sin_respects h2) (R.eqv_trans (R.sin_two _) (R.eqv_trans (R.mul_respects
      (R.eqv_refl _) (R.mul_respects R.sin_pi R.cos_pi)) (RE.eqv []
        (e1 := .mul (.const 2) (.mul (.const 0) (.neg (.const 1)))) (e2 := .const 0)
        fun v => by qr2)))⟩

theorem norm_ee_le (t : R) : R.Le (norm (ee t)) (R.ofQ (mq 2)) :=
  R.le_of_eqv_of_le (norm_respects (ee_trig t)) (R.le_trans (R.add_le_add (R.abs_cos_le_one _)
    (R.abs_sin_le_one _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const 1))
      (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide)))

theorem two_pi_nonneg : R.Le (R.ofQ 0) (R.ofQ 2 * R.pi) :=
  R.ofQ_mul_nonneg (by unfold Q.Le; decide) (R.le_trans (R.ofQ_le (by unfold Q.Le; decide))
    R.two_le_pi)

theorem norm_c2pi_le : R.Le (norm c2pi) (R.ofQ (mq 8)) := by
  change R.Le (R.abs (R.ofQ 0) + R.abs (R.ofQ 2 * R.pi)) _
  refine R.le_trans (R.add_le_add (R.le_of_eqv R.abs_zero_eqv) (R.le_of_eqv
    (R.abs_of_nonneg two_pi_nonneg))) (R.le_trans (R.add_le_add (R.le_refl _)
      (R.mul_le_mul_ofQ (by unfold Q.Le; decide) R.pi_le_four)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const 0) (.mul (.const 2) (.const 4))) (e2 := .const (mq 8)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide)))

/-- The modulus of `e` along the reals. -/
abbrev eeω (k : Nat) : Nat := 128 * Cbd 10 * (k + 1)

/-- **`e'(t) = 2πi e(t)`** along the reals, with modulus `128 C (k+1)`. -/
theorem ee_hasDerivR : HasDerivR ee (fun t => c2pi * ee t) eeω := by
  intro k x h hx hh hs
  have ha := R.abs_nonneg h
  have hadd : Eqv (ee (x + h)) (ee x * exp (c2pi * ofR h)) :=
    eqv_trans (exp_respects (eqv_trans (mul_respects (eqv_refl _) (ofR_add x h)) (dist_alg _ _ _)))
      (exp_add _ _)
  have hw : R.Le (norm (c2pi * ofR h)) (R.ofQ (mq 8) * R.abs h) :=
    R.le_trans (norm_mul_le_of norm_c2pi_le) (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
      (norm_ofR h)))
  have hh1 : R.Le (R.abs h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (by unfold Q.Le mq ofInt; decide))
  have hw8 : R.Le (norm (c2pi * ofR h)) (R.ofQ (mq 8)) :=
    R.le_trans hw (R.le_of_le_of_eqv (R.mul_le_mul_ofQ (ofInt_nonneg _) hh1) (RE.eqv []
      (e1 := .mul (.const (mq 8)) (.const 1)) (e2 := .const (mq 8)) fun v => by qr2))
  have hn0 := norm_nonneg (c2pi * ofR h)
  have hX : R.Le (R.exp (norm (c2pi * ofR h))) (R.ofQ (mq (Cbd 10))) :=
    R.le_trans (R.le_abs_self' _) (R.exp_bounded 8 _ (R.le_of_eqv_of_le (R.abs_of_nonneg hn0) hw8))
  have hX0 := R.exp_nonneg (norm (c2pi * ofR h))
  have hrem := exp_rem_sharp (c2pi * ofR h)
  have hE := norm_ee_le x
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (add_respects hadd (eqv_refl _))
    (eqv_refl _)) (expd_alg _ _ _ _))) (R.le_trans (norm_mul_le_of hE) ?_)
  refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hrem) ?_
  generalize norm (c2pi * ofR h) = n at hw hn0 hX hX0
  generalize R.exp n = X at hX hX0
  generalize R.abs h = a at ha hs hw ⊢
  have h1 : R.Le (n * n * X) ((R.ofQ (mq 8) * a) * (R.ofQ (mq 8) * a) * R.ofQ (mq (Cbd 10))) :=
    R.le_trans (R.mul_le_mul_nonneg (R.sq_le hn0 hw) hX0) (R.mul_le_mul_left'
      (R.mul_nonneg (R.ofQ_mul_nonneg (ofInt_nonneg _) ha) (R.ofQ_mul_nonneg (ofInt_nonneg _) ha))
      hX)
  refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) h1) (R.le_of_eqv_of_le (RE.eqv [a]
    (e1 := .mul (.const (mq 2)) (.mul (.mul (.mul (.const (mq 8)) (.var 0)) (.mul (.const (mq 8))
      (.var 0))) (.const (mq (Cbd 10)))))
    (e2 := .mul (.mul (.const (mq (128 * Cbd 10))) (.var 0)) (.var 0)) fun v => by qr2)
    (R.mul_le_mul_nonneg (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hs)
      (R.le_of_eqv_of_le (RE.eqv []
        (e1 := .mul (.const (mq (128 * Cbd 10))) (.const (invSucc (eeω k))))
        (e2 := .const (ofInt ((128 * Cbd 10 : Nat) : Int) * invSucc (eeω k))) fun _ => Q.eqv_refl _)
        (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))))) ha))

/-! ## A chain rule along real paths -/

/-- **The chain rule along a real path**: `(G ∘ γ)' = G'(γ) γ'`. -/
theorem chainR {D : Cx → Prop} (hDe : ∀ {a b : Cx}, Eqv a b → D a → D b) {G G' : Cx → Cx}
    {γ γ' : R → Cx} {ωG ωγ : Nat → Nat} {BG Bγ : Nat}
    (hG : HasDerivOnD D (fun z _ => G z) (fun z _ => G' z) ωG)
    (hGe : ∀ {a b : Cx}, Eqv a b → Eqv (G a) (G b)) (hγ : HasDerivR γ γ' ωγ)
    (hmem : ∀ t, D (γ t))
    (hBγ : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) → R.Le (norm (γ' t)) (R.ofQ (mq Bγ)))
    (hBG : ∀ t, R.Le (norm (G' (γ t))) (R.ofQ (mq BG))) :
    HasDerivR (fun t => G (γ t)) (fun t => G' (γ t) * γ' t)
      (fun k => ωγ (BG * (2 * k + 1 + 1)) + (Bγ + 1) * (ωG ((Bγ + 1) * (2 * k + 1 + 1)) + 1)) := by
  intro k x h hx hh hs
  have ha := R.abs_nonneg h
  have hs1 := R.le_trans hs (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
  have hs2 := R.le_trans hs (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))
  have Dγ := hγ _ x h hx hh hs1
  -- `Δ = γ(x+h) − γ x` is small
  have hΔ : R.Le (norm (γ (x + h) + -γ x)) (R.ofQ (mq (Bγ + 1)) * R.abs h) := by
    refine R.le_of_eqv_of_le (norm_respects (diff_eqv (γ (x + h)) (γ x) (γ' x) (ofR h)))
      (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add Dγ (R.le_trans (norm_mul_le_of
        (hBγ x hx)) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (norm_ofR h))))) ?_))
    refine R.le_trans (R.add_le_add (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one _)) ha)
      (R.le_refl _)) (R.le_of_eqv (RE.eqv [R.abs h] (e1 := .add (.mul (.const 1) (.var 0))
        (.mul (.const (mq Bγ)) (.var 0))) (e2 := .mul (.const (mq (Bγ + 1))) (.var 0))
        fun v => by qr2))
  have hΔs : R.Le (norm (γ (x + h) + -γ x)) (R.ofQ (invSucc (ωG ((Bγ + 1) * (2 * k + 1 + 1))))) :=
    R.le_trans hΔ (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hs2) (R.le_of_eqv_of_le (RE.eqv []
      (e1 := .mul (.const (mq (Bγ + 1))) (.const (invSucc ((Bγ + 1) *
        (ωG ((Bγ + 1) * (2 * k + 1 + 1)) + 1)))))
      (e2 := .const (ofInt ((Bγ + 1 : Nat) : Int) * invSucc ((Bγ + 1) *
        (ωG ((Bγ + 1) * (2 * k + 1 + 1)) + 1)))) fun _ => Q.eqv_refl _)
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))
  have hsh := shift_eqv (γ (x + h)) (γ x)
  have hm : D (γ x + (γ (x + h) + -γ x)) := hDe hsh (hmem (x + h))
  have DG := hG _ (γ x) _ (hmem x) hm hΔs
  have P1 := R.le_trans DG (R.mul_le_mul_ofQ (invSucc_nonneg _) hΔ)
  have P2 := R.le_trans (norm_mul_le_of (hBG x)) (R.mul_le_mul_ofQ (ofInt_nonneg _) Dγ)
  have e1 : Eqv (G (γ (x + h)) + -G (γ x) + -((G' (γ x) * γ' x) * ofR h))
      (G (γ x + (γ (x + h) + -γ x)) + -G (γ x) + -((G' (γ x) * γ' x) * ofR h)) :=
    add_respects (add_respects (hGe hsh) (eqv_refl _)) (eqv_refl _)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans e1 (ch_alg _ _ _ _ _ _)))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add P1 P2) ?_))
  generalize R.abs h = n at ha ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [n]
    (e1 := .add (.mul (.const (invSucc ((Bγ + 1) * (2 * k + 1 + 1)))) (.mul (.const (mq (Bγ + 1)))
      (.var 0))) (.mul (.const (mq BG)) (.mul (.const (invSucc (BG * (2 * k + 1 + 1)))) (.var 0))))
    (e2 := .mul (.const (ofInt ((Bγ + 1 : Nat) : Int) * invSucc ((Bγ + 1) * (2 * k + 1 + 1)) +
      ofInt ((BG : Nat) : Int) * invSucc (BG * (2 * k + 1 + 1)))) (.var 0)) fun v => by qr2))
    (R.mul_le_mul_nonneg (R.ofQ_le (Q.le_trans (Q.add_le_add (ofInt_mul_invSucc_le (Nat.le_succ _))
      (ofInt_mul_invSucc_le (Nat.le_succ _))) (Q.le_of_eqv (invSucc_double k)))) ha)

/-! ## The circle -/

/-- `γ(t) = z₀ + r e(t)`. -/
def cpath (z0 : Cx) (r : R) (t : R) : Cx := z0 + ofR r * ee t

/-- `γ'(t) = r · 2πi e(t)`. -/
def dpath (r : R) (t : R) : Cx := ofR r * (c2pi * ee t)

theorem cpath_respects (z0 : Cx) (r : R) {s t : R} (h : R.Eqv s t) :
    Eqv (cpath z0 r s) (cpath z0 r t) :=
  add_respects (eqv_refl _) (mul_respects (eqv_refl _) (ee_respects h))

theorem norm_ofR_le {r : R} {Br : Nat} (hr : R.Le (R.abs r) (R.ofQ (mq Br))) :
    R.Le (norm (ofR r)) (R.ofQ (mq Br)) :=
  R.le_of_eqv_of_le (norm_ofR r) hr

theorem cpath_hasDerivR (z0 : Cx) {r : R} {Br : Nat} (hr : R.Le (R.abs r) (R.ofQ (mq Br))) :
    HasDerivR (cpath z0 r) (dpath r) (fun k => eeω (Br * (k + 1))) := by
  intro k x h hx hh hs
  have D := ee_hasDerivR (Br * (k + 1)) x h hx hh hs
  refine R.le_of_eqv_of_le (norm_respects (pd_path_alg _ _ _ _ _ _)) (R.le_trans
    (norm_mul_le_of (norm_ofR_le hr)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) D) ?_))
  refine R.le_of_eqv_of_le (RE.eqv [R.abs h] (e1 := .mul (.const (mq Br))
    (.mul (.const (invSucc (Br * (k + 1)))) (.var 0)))
    (e2 := .mul (.const (ofInt ((Br : Nat) : Int) * invSucc (Br * (k + 1)))) (.var 0))
    fun v => by qr2) (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))
      (R.abs_nonneg h))

theorem norm_dpath_le {r : R} {Br : Nat} (hr : R.Le (R.abs r) (R.ofQ (mq Br))) (t : R) :
    R.Le (norm (dpath r t)) (R.ofQ (mq (16 * Br))) :=
  R.le_trans (norm_mul_le_of (norm_ofR_le hr)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (R.le_trans (norm_mul_le_of norm_c2pi_le) (R.mul_le_mul_ofQ (ofInt_nonneg _) (norm_ee_le t))))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq Br)) (.mul (.const (mq 8)) (.const (mq 2))))
      (e2 := .const (mq (16 * Br))) fun v => by qr2)))

/-- The integrand `F(γ(t)) γ'(t)`. -/
def circG (F : Cx → Cx) (z0 : Cx) (r : R) (t : R) : Cx := F (cpath z0 r t) * dpath r t

/-- **`∮ F = ∫₀¹ F(γ) γ'`.** -/
def circ (F : Cx → Cx) (z0 : Cx) (r : R) {ω : Nat → Nat} (hg : UC01 (circG F z0 r) ω) : Cx :=
  int01 (circG F z0 r) hg

/-- **`∮ G' = 0`** for `G` with a complex derivative on a set containing the circle. -/
theorem circ_deriv_zero {D : Cx → Prop} (hDe : ∀ {a b : Cx}, Eqv a b → D a → D b)
    {G G' : Cx → Cx} {ωG : Nat → Nat} {BG Br : Nat} {z0 : Cx} {r : R}
    (hG : HasDerivOnD D (fun z _ => G z) (fun z _ => G' z) ωG)
    (hGe : ∀ {a b : Cx}, Eqv a b → Eqv (G a) (G b)) (hr : R.Le (R.abs r) (R.ofQ (mq Br)))
    (hmem : ∀ t, D (cpath z0 r t)) (hBG : ∀ t, R.Le (norm (G' (cpath z0 r t))) (R.ofQ (mq BG)))
    {ω : Nat → Nat} (hg : UC01 (circG G' z0 r) ω) :
    Eqv (circ G' z0 r hg) (ofR (R.ofQ 0)) := by
  have hc := chainR hDe hG hGe (cpath_hasDerivR z0 hr) hmem (fun t _ => norm_dpath_le hr t) hBG
  refine eqv_trans (int01_ftc hg hc (fun x y h => hGe (cpath_respects z0 r h))) ?_
  exact eqv_trans (add_respects (hGe (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (eqv_trans ee_one (eqv_symm ee_zero))))) (eqv_refl _)) (sub_self_zero _)

/-- `e` is Lipschitz at small scales: `‖e(s) − e(t)‖ ≤ 17 |s − t|`. -/
theorem ee_lip {s t : R} (ht : R.Le (R.abs t) (R.ofQ (mq 1)))
    (hst : R.Le (R.abs (s + -t)) (R.ofQ (invSucc (eeω 0)))) :
    R.Le (norm (ee s + -ee t)) (R.ofQ (mq 17) * R.abs (s + -t)) := by
  have hh : R.Le (R.abs (s + -t)) (R.ofQ (mq 1)) :=
    R.le_trans hst (R.ofQ_le (Q.le_trans (invSucc_le_one _) (by unfold Q.Le mq ofInt; decide)))
  have D := ee_hasDerivR 0 t (s + -t) ht hh hst
  have he : Eqv (ee (t + (s + -t))) (ee s) := ee_respects (RE.eqv [s, t]
    (e1 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) (e2 := .var 0) fun v => by qring)
  have hg : R.Le (norm (c2pi * ee t)) (R.ofQ (mq 16)) :=
    R.le_trans (norm_mul_le_of norm_c2pi_le) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
      (norm_ee_le t)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 8)) (.const (mq 2)))
        (e2 := .const (mq 16)) fun v => by qr2)))
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm he) (eqv_refl _)))
    (R.le_of_eqv_of_le (norm_respects (diff_eqv _ _ (c2pi * ee t) (ofR (s + -t))))
      (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add D (R.le_trans (norm_mul_le_of hg)
        (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (norm_ofR _))))) (R.le_of_eqv ?_))))
  exact RE.eqv [R.abs (s + -t)] (e1 := .add (.mul (.const (invSucc 0)) (.var 0))
    (.mul (.const (mq 16)) (.var 0))) (e2 := .mul (.const (mq 17)) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem small_mul {a : R} {S W : Nat} (ha : R.Le a (R.ofQ (invSucc (S * (W + 1))))) :
    R.Le (R.ofQ (mq S) * a) (R.ofQ (invSucc W)) :=
  R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) ha) (R.le_of_eqv_of_le (RE.eqv []
    (e1 := .mul (.const (mq S)) (.const (invSucc (S * (W + 1)))))
    (e2 := .const (ofInt ((S : Nat) : Int) * invSucc (S * (W + 1)))) fun _ => Q.eqv_refl _)
    (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))))

/-- The modulus of `F(γ) γ'`. -/
abbrev circω (ωF : Nat → Nat) (BF Br : Nat) (k : Nat) : Nat :=
  eeω 0 + 17 * Br * (ωF (16 * Br * (2 * k + 1 + 1)) + 1) + 136 * Br * BF * (2 * k + 1 + 1)

/-- **`F(γ(t)) γ'(t)` is uniformly continuous** when `F` is, on a set containing the circle. -/
theorem circG_uc {D : Cx → Prop} {F : Cx → Cx} {z0 : Cx} {r : R} {ωF : Nat → Nat} {BF Br : Nat}
    (hFuc : ∀ k z w, D z → D w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωF k))) →
      R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ z, D z → R.Le (norm (F z)) (R.ofQ (mq BF))) (hr : R.Le (R.abs r) (R.ofQ (mq Br)))
    (hmem : ∀ t, D (cpath z0 r t)) : UC01 (circG F z0 r) (circω ωF BF Br) := by
  intro k s t hs ht hst
  have ha := R.abs_nonneg (s + -t)
  have hst1 := R.le_trans hst (R.ofQ_le (invSucc_anti (Nat.le_trans (Nat.le_add_right (eeω 0)
    (17 * Br * (ωF (16 * Br * (2 * k + 1 + 1)) + 1))) (Nat.le_add_right _ _))))
  have hst2 := R.le_trans hst (R.ofQ_le (invSucc_anti (Nat.le_trans (Nat.le_add_left
    (17 * Br * (ωF (16 * Br * (2 * k + 1 + 1)) + 1)) (eeω 0)) (Nat.le_add_right _ _))))
  have hst3 := R.le_trans hst (R.ofQ_le (invSucc_anti (Nat.le_add_left
    (136 * Br * BF * (2 * k + 1 + 1)) (eeω 0 + 17 * Br * (ωF (16 * Br * (2 * k + 1 + 1)) + 1)))))
  have L := ee_lip ht hst1
  -- the path moves little
  have hp : R.Le (norm (cpath z0 r s + -cpath z0 r t))
      (R.ofQ (mq (17 * Br)) * R.abs (s + -t)) :=
    R.le_of_eqv_of_le (norm_respects (psub_alg _ _ _ _)) (R.le_trans (norm_mul_le_of
      (norm_ofR_le hr)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) L) (R.le_of_eqv (RE.eqv
        [R.abs (s + -t)] (e1 := .mul (.const (mq Br)) (.mul (.const (mq 17)) (.var 0)))
        (e2 := .mul (.const (mq (17 * Br))) (.var 0)) fun v => by qr2))))
  have hp' := R.le_trans hp (small_mul hst2)
  have hF := hFuc _ _ _ (hmem s) (hmem t) hp'
  have T1 : R.Le (norm ((F (cpath z0 r s) + -F (cpath z0 r t)) * dpath r s))
      (R.ofQ (invSucc (2 * k + 1))) :=
    R.le_trans (norm_mul_le_of hF) (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg _)
      (norm_dpath_le hr s)) (R.ofQ_le (Q.le_trans (Q.le_of_eqv (Q.mul_comm _ _))
        (ofInt_mul_invSucc_le (Nat.le_succ _)))))
  have hrc : R.Le (norm (ofR r * c2pi)) (R.ofQ (mq (8 * Br))) :=
    R.le_trans (norm_mul_le_of (norm_ofR_le hr)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
      norm_c2pi_le) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq Br)) (.const (mq 8)))
        (e2 := .const (mq (8 * Br))) fun v => by qr2)))
  have hd : R.Le (norm (dpath r s + -dpath r t)) (R.ofQ (mq (136 * Br)) * R.abs (s + -t)) :=
    R.le_of_eqv_of_le (norm_respects (dsub_alg _ _ _ _)) (R.le_trans (norm_mul_le_of hrc)
      (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) L) (R.le_of_eqv (RE.eqv [R.abs (s + -t)]
        (e1 := .mul (.const (mq (8 * Br))) (.mul (.const (mq 17)) (.var 0)))
        (e2 := .mul (.const (mq (136 * Br))) (.var 0)) fun v => by qr2))))
  have T2 : R.Le (norm (F (cpath z0 r t) * (dpath r s + -dpath r t)))
      (R.ofQ (invSucc (2 * k + 1))) :=
    R.le_trans (norm_mul_le_of (hFB _ (hmem t))) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
      hd) (R.le_of_eqv_of_le (RE.eqv [R.abs (s + -t)]
        (e1 := .mul (.const (mq BF)) (.mul (.const (mq (136 * Br))) (.var 0)))
        (e2 := .mul (.const (mq (136 * Br * BF))) (.var 0)) fun v => by qr2) (small_mul hst3)))
  exact R.le_of_eqv_of_le (norm_respects (uci_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add T1 T2) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_of_eqv
      (invSucc_double k))))))

end Cx

end TDLean.Constructive
