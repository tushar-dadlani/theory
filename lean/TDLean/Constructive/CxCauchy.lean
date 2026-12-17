/-
  TDLean.Constructive.CxCauchy -- the Cauchy integral formula, core part:
  `∮ (F(w) − F(z))/(w − z) dw = 0`.

  Setting: the circle `γ(t) = z₀ + r e(t)` with `r = 1/(m+1)`, a point `‖z − z₀‖ ≤ r/2`, and `F`
  with a complex derivative (uniform modulus) on `‖w − z₀‖ ≤ 4r` (`Cx.DB`).

  * Geometry: `|cos θ| + |sin θ| ≥ 1` (`Cx.one_le_norm_ee`), so `‖γ(t) − z‖ ≥ r/2`
    (`Cx.circ_apart`); the segments `z + τ(γ(t) − z)`, `|τ| ≤ 1`, stay in `‖w − z₀‖ ≤ 3r`.
  * The integrands `A_τ = (F(z + τ(γ − z)) − F(z))/(γ − z) · γ'` and `B_τ = F'(z + τ(γ − z)) γ'`
    are uniformly continuous with moduli independent of `τ`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxCauchyPrep
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem step_alg (a b c iv dp d f W : Cx) :
    Eqv (((a + -c) * iv) * dp + -(((b + -c) * iv) * dp) + -(d * (f * dp)))
      (((a + -b + -(f * (d * W))) * iv) * dp + ((d * f) * dp) * (W * iv + -ofR (R.ofQ 1))) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im, iv.re, iv.im, dp.re, dp.im, d.re, d.im, f.re,
      f.im, W.re, W.im]
    (e1 := (.add (.add (.add (.mul (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 6)) (.neg
      (.mul (.add (.var 1) (.neg (.var 5))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add
      (.var 0) (.neg (.var 4))) (.var 7)) (.mul (.add (.var 1) (.neg (.var 5))) (.var 6))) (.var
      9)))) (.neg (.add (.mul (.add (.mul (.add (.var 2) (.neg (.var 4))) (.var 6)) (.neg (.mul
      (.add (.var 3) (.neg (.var 5))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add (.var 2)
      (.neg (.var 4))) (.var 7)) (.mul (.add (.var 3) (.neg (.var 5))) (.var 6))) (.var 9))))))
      (.neg (.add (.mul (.var 10) (.add (.mul (.var 12) (.var 8)) (.neg (.mul (.var 13) (.var
      9))))) (.neg (.mul (.var 11) (.add (.mul (.var 12) (.var 9)) (.mul (.var 13) (.var
      8)))))))))
    (e2 := (.add (.add (.mul (.add (.mul (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul
      (.var 12) (.add (.mul (.var 10) (.var 14)) (.neg (.mul (.var 11) (.var 15))))) (.neg (.mul
      (.var 13) (.add (.mul (.var 10) (.var 15)) (.mul (.var 11) (.var 14)))))))) (.var 6)) (.neg
      (.mul (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 12) (.add (.mul (.var
      10) (.var 15)) (.mul (.var 11) (.var 14)))) (.mul (.var 13) (.add (.mul (.var 10) (.var 14))
      (.neg (.mul (.var 11) (.var 15)))))))) (.var 7)))) (.var 8)) (.neg (.mul (.add (.mul (.add
      (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 12) (.add (.mul (.var 10) (.var 14))
      (.neg (.mul (.var 11) (.var 15))))) (.neg (.mul (.var 13) (.add (.mul (.var 10) (.var 15))
      (.mul (.var 11) (.var 14)))))))) (.var 7)) (.mul (.add (.add (.var 1) (.neg (.var 3))) (.neg
      (.add (.mul (.var 12) (.add (.mul (.var 10) (.var 15)) (.mul (.var 11) (.var 14)))) (.mul
      (.var 13) (.add (.mul (.var 10) (.var 14)) (.neg (.mul (.var 11) (.var 15)))))))) (.var 6)))
      (.var 9)))) (.add (.mul (.add (.mul (.add (.mul (.var 10) (.var 12)) (.neg (.mul (.var 11)
      (.var 13)))) (.var 8)) (.neg (.mul (.add (.mul (.var 10) (.var 13)) (.mul (.var 11) (.var
      12))) (.var 9)))) (.add (.add (.mul (.var 14) (.var 6)) (.neg (.mul (.var 15) (.var 7))))
      (.neg (.const 1)))) (.neg (.mul (.add (.mul (.add (.mul (.var 10) (.var 12)) (.neg (.mul
      (.var 11) (.var 13)))) (.var 9)) (.mul (.add (.mul (.var 10) (.var 13)) (.mul (.var 11)
      (.var 12))) (.var 8))) (.add (.add (.mul (.var 14) (.var 7)) (.mul (.var 15) (.var 6)))
      (.neg (.const 0))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im, iv.re, iv.im, dp.re, dp.im, d.re, d.im, f.re,
      f.im, W.re, W.im]
    (e1 := (.add (.add (.add (.mul (.add (.mul (.add (.var 0) (.neg (.var 4))) (.var 6)) (.neg
      (.mul (.add (.var 1) (.neg (.var 5))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.var 0)
      (.neg (.var 4))) (.var 7)) (.mul (.add (.var 1) (.neg (.var 5))) (.var 6))) (.var 8))) (.neg
      (.add (.mul (.add (.mul (.add (.var 2) (.neg (.var 4))) (.var 6)) (.neg (.mul (.add (.var 3)
      (.neg (.var 5))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.var 2) (.neg (.var 4)))
      (.var 7)) (.mul (.add (.var 3) (.neg (.var 5))) (.var 6))) (.var 8))))) (.neg (.add (.mul
      (.var 10) (.add (.mul (.var 12) (.var 9)) (.mul (.var 13) (.var 8)))) (.mul (.var 11) (.add
      (.mul (.var 12) (.var 8)) (.neg (.mul (.var 13) (.var 9)))))))))
    (e2 := (.add (.add (.mul (.add (.mul (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul
      (.var 12) (.add (.mul (.var 10) (.var 14)) (.neg (.mul (.var 11) (.var 15))))) (.neg (.mul
      (.var 13) (.add (.mul (.var 10) (.var 15)) (.mul (.var 11) (.var 14)))))))) (.var 6)) (.neg
      (.mul (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 12) (.add (.mul (.var
      10) (.var 15)) (.mul (.var 11) (.var 14)))) (.mul (.var 13) (.add (.mul (.var 10) (.var 14))
      (.neg (.mul (.var 11) (.var 15)))))))) (.var 7)))) (.var 9)) (.mul (.add (.mul (.add (.add
      (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 12) (.add (.mul (.var 10) (.var 14)) (.neg
      (.mul (.var 11) (.var 15))))) (.neg (.mul (.var 13) (.add (.mul (.var 10) (.var 15)) (.mul
      (.var 11) (.var 14)))))))) (.var 7)) (.mul (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add
      (.mul (.var 12) (.add (.mul (.var 10) (.var 15)) (.mul (.var 11) (.var 14)))) (.mul (.var
      13) (.add (.mul (.var 10) (.var 14)) (.neg (.mul (.var 11) (.var 15)))))))) (.var 6))) (.var
      8))) (.add (.mul (.add (.mul (.add (.mul (.var 10) (.var 12)) (.neg (.mul (.var 11) (.var
      13)))) (.var 8)) (.neg (.mul (.add (.mul (.var 10) (.var 13)) (.mul (.var 11) (.var 12)))
      (.var 9)))) (.add (.add (.mul (.var 14) (.var 7)) (.mul (.var 15) (.var 6))) (.neg (.const
      0)))) (.mul (.add (.mul (.add (.mul (.var 10) (.var 12)) (.neg (.mul (.var 11) (.var 13))))
      (.var 9)) (.mul (.add (.mul (.var 10) (.var 13)) (.mul (.var 11) (.var 12))) (.var 8)))
      (.add (.add (.mul (.var 14) (.var 6)) (.neg (.mul (.var 15) (.var 7)))) (.neg (.const
      1)))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem segh_alg (z t w h : Cx) : Eqv (z + t * ((w + h) + -z)) ((z + t * (w + -z)) + t * h) :=
  ⟨RE.eqv [z.re, z.im, t.re, t.im, w.re, w.im, h.re, h.im]
    (e1 := (.add (.var 0) (.add (.mul (.var 2) (.add (.add (.var 4) (.var 6)) (.neg (.var 0))))
      (.neg (.mul (.var 3) (.add (.add (.var 5) (.var 7)) (.neg (.var 1))))))))
    (e2 := (.add (.add (.var 0) (.add (.mul (.var 2) (.add (.var 4) (.neg (.var 0)))) (.neg (.mul
      (.var 3) (.add (.var 5) (.neg (.var 1))))))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul
      (.var 3) (.var 7))))))
    fun v => by qring,
  RE.eqv [z.re, z.im, t.re, t.im, w.re, w.im, h.re, h.im]
    (e1 := (.add (.var 1) (.add (.mul (.var 2) (.add (.add (.var 5) (.var 7)) (.neg (.var 1))))
      (.mul (.var 3) (.add (.add (.var 4) (.var 6)) (.neg (.var 0)))))))
    (e2 := (.add (.add (.var 1) (.add (.mul (.var 2) (.add (.var 5) (.neg (.var 1)))) (.mul (.var
      3) (.add (.var 4) (.neg (.var 0)))))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var
      6)))))
    fun v => by qring⟩

theorem segd_alg (z t d W : Cx) : Eqv (z + (t + d) * W) ((z + t * W) + d * W) :=
  ⟨RE.eqv [z.re, z.im, t.re, t.im, d.re, d.im, W.re, W.im]
    (e1 := (.add (.var 0) (.add (.mul (.add (.var 2) (.var 4)) (.var 6)) (.neg (.mul (.add (.var
      3) (.var 5)) (.var 7))))))
    (e2 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))
      (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))
    fun v => by qring,
  RE.eqv [z.re, z.im, t.re, t.im, d.re, d.im, W.re, W.im]
    (e1 := (.add (.var 1) (.add (.mul (.add (.var 2) (.var 4)) (.var 7)) (.mul (.add (.var 3)
      (.var 5)) (.var 6)))))
    (e2 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.add
      (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))
    fun v => by qring⟩

theorem tfh_alg (t f h : Cx) : Eqv ((t * f) * h) (f * (t * h)) :=
  ⟨RE.eqv [t.re, t.im, f.re, f.im, h.re, h.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4))
      (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
    (e2 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))
      (.neg (.mul (.var 3) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))))
    fun v => by qring,
  RE.eqv [t.re, t.im, f.re, f.im, h.re, h.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5))
      (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))
    (e2 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.mul
      (.var 3) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
    fun v => by qring⟩

theorem wz2_alg (w z z0 : Cx) : Eqv (w + -z) ((w + -z0) + -(z + -z0)) :=
  ⟨RE.eqv [w.re, w.im, z.re, z.im, z0.re, z0.im]
    (e1 := (.add (.var 0) (.neg (.var 2))))
    (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.neg (.add (.var 2) (.neg (.var 4))))))
    fun v => by qring,
  RE.eqv [w.re, w.im, z.re, z.im, z0.re, z0.im]
    (e1 := (.add (.var 1) (.neg (.var 3))))
    (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.neg (.add (.var 3) (.neg (.var 5))))))
    fun v => by qring⟩

theorem zc_alg (z c : Cx) : Eqv (z + ofR (R.ofQ 1) * (c + -z)) c :=
  ⟨RE.eqv [z.re, z.im, c.re, c.im]
    (e1 := (.add (.var 0) (.add (.mul (.const 1) (.add (.var 2) (.neg (.var 0)))) (.neg (.mul
      (.const 0) (.add (.var 3) (.neg (.var 1))))))))
    (e2 := (.var 2))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [z.re, z.im, c.re, c.im]
    (e1 := (.add (.var 1) (.add (.mul (.const 1) (.add (.var 3) (.neg (.var 1)))) (.mul (.const 0)
      (.add (.var 2) (.neg (.var 0)))))))
    (e2 := (.var 3))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem sh_alg (w h z0 : Cx) : Eqv ((w + h) + -z0) ((w + -z0) + h) :=
  ⟨RE.eqv [w.re, w.im, h.re, h.im, z0.re, z0.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 4))))
    (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.var 2)))
    fun v => by qring,
  RE.eqv [w.re, w.im, h.re, h.im, z0.re, z0.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.var 5))))
    (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.var 3)))
    fun v => by qring⟩

theorem segsub_alg (z t W1 W2 : Cx) : Eqv ((z + t * W1) + -(z + t * W2)) (t * (W1 + -W2)) :=
  ⟨RE.eqv [z.re, z.im, t.re, t.im, W1.re, W1.im, W2.re, W2.im]
    (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))
      (.neg (.add (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))))))
    (e2 := (.add (.mul (.var 2) (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.var 3) (.add (.var
      5) (.neg (.var 7)))))))
    fun v => by qring,
  RE.eqv [z.re, z.im, t.re, t.im, W1.re, W1.im, W2.re, W2.im]
    (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.neg
      (.add (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))))))
    (e2 := (.add (.mul (.var 2) (.add (.var 5) (.neg (.var 7)))) (.mul (.var 3) (.add (.var 4)
      (.neg (.var 6))))))
    fun v => by qring⟩

theorem wsub_alg (C1 C2 z : Cx) : Eqv ((C1 + -z) + -(C2 + -z)) (C1 + -C2) :=
  ⟨RE.eqv [C1.re, C1.im, C2.re, C2.im, z.re, z.im]
    (e1 := (.add (.add (.var 0) (.neg (.var 4))) (.neg (.add (.var 2) (.neg (.var 4))))))
    (e2 := (.add (.var 0) (.neg (.var 2))))
    fun v => by qring,
  RE.eqv [C1.re, C1.im, C2.re, C2.im, z.re, z.im]
    (e1 := (.add (.add (.var 1) (.neg (.var 5))) (.neg (.add (.var 3) (.neg (.var 5))))))
    (e2 := (.add (.var 1) (.neg (.var 3))))
    fun v => by qring⟩

theorem csub_alg (z0 R : Cx) : Eqv ((z0 + R) + -z0) R :=
  ⟨RE.eqv [z0.re, z0.im, R.re, R.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 0))))
    (e2 := (.var 2))
    fun v => by qring,
  RE.eqv [z0.re, z0.im, R.re, R.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.var 1))))
    (e2 := (.var 3))
    fun v => by qring⟩

theorem tri1_alg (z0 R z : Cx) : Eqv R (((z0 + R) + -z) + (z + -z0)) :=
  ⟨RE.eqv [z0.re, z0.im, R.re, R.im, z.re, z.im]
    (e1 := (.var 2))
    (e2 := (.add (.add (.add (.var 0) (.var 2)) (.neg (.var 4))) (.add (.var 4) (.neg (.var 0)))))
    fun v => by qring,
  RE.eqv [z0.re, z0.im, R.re, R.im, z.re, z.im]
    (e1 := (.var 3))
    (e2 := (.add (.add (.add (.var 1) (.var 3)) (.neg (.var 5))) (.add (.var 5) (.neg (.var 1)))))
    fun v => by qring⟩

theorem wz_alg' (z0 R z : Cx) : Eqv ((z0 + R) + -z) (R + -(z + -z0)) :=
  ⟨RE.eqv [z0.re, z0.im, R.re, R.im, z.re, z.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 4))))
    (e2 := (.add (.var 2) (.neg (.add (.var 4) (.neg (.var 0))))))
    fun v => by qring,
  RE.eqv [z0.re, z0.im, R.re, R.im, z.re, z.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.var 5))))
    (e2 := (.add (.var 3) (.neg (.add (.var 5) (.neg (.var 1))))))
    fun v => by qring⟩

theorem segz_alg (z t W z0 : Cx) : Eqv ((z + t * W) + -z0) ((z + -z0) + t * W) :=
  ⟨RE.eqv [z.re, z.im, t.re, t.im, W.re, W.im, z0.re, z0.im]
    (e1 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))
      (.neg (.var 6))))
    (e2 := (.add (.add (.var 0) (.neg (.var 6))) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var
      3) (.var 5))))))
    fun v => by qring,
  RE.eqv [z.re, z.im, t.re, t.im, W.re, W.im, z0.re, z0.im]
    (e1 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.neg
      (.var 7))))
    (e2 := (.add (.add (.var 1) (.neg (.var 7))) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3)
      (.var 4)))))
    fun v => by qring⟩

/-! ## `‖e(t)‖ ≥ 1` -/

theorem one_le_norm_ee (t : R) : R.Le (R.ofQ 1) (norm (ee t)) := by
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (norm_respects (ee_trig t)))
  change R.Le (R.ofQ 1) (R.abs (R.cos (R.ofQ 2 * R.pi * t)) + R.abs (R.sin (R.ofQ 2 * R.pi * t)))
  have hp := R.pyth (R.ofQ 2 * R.pi * t)
  have hc := abs_sq_eqv (R.cos (R.ofQ 2 * R.pi * t))
  have hs := abs_sq_eqv (R.sin (R.ofQ 2 * R.pi * t))
  have hc0 := R.abs_nonneg (R.cos (R.ofQ 2 * R.pi * t))
  have hs0 := R.abs_nonneg (R.sin (R.ofQ 2 * R.pi * t))
  generalize R.cos (R.ofQ 2 * R.pi * t) = c at hp hc hc0
  generalize R.sin (R.ofQ 2 * R.pi * t) = s at hp hs hs0
  generalize R.abs c = a at hc hc0 ⊢
  generalize R.abs s = b at hs hs0 ⊢
  have hX0 : R.Le (R.ofQ 0) (a + b) :=
    R.le_of_eqv_of_le (R.eqv_symm (R.zero_add0 _)) (R.add_le_add hc0 hs0)
  have hsq : R.Le (R.ofQ 1) ((a + b) * (a + b)) := by
    refine R.le_of_eqv_of_le (R.eqv_symm hp) (R.le_of_eqv_of_le (R.add_respects (R.eqv_symm hs)
      (R.eqv_symm hc)) ?_)
    refine R.le_of_eqv_of_le (R.eqv_symm (R.add_zero0 _)) (R.le_of_le_of_eqv (R.add_le_add
      (R.le_refl (b * b + a * a)) (R.ofQ_mul_nonneg (by unfold Q.Le; decide)
        (R.mul_nonneg hc0 hs0)))
      (RE.eqv [a, b] (e1 := .add (.add (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0)))
        (.mul (.const 2) (.mul (.var 0) (.var 1))))
        (e2 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) fun v => by qr2))
  refine R.le_of_le_imp fun h => R.le_trans hsq (R.le_of_le_of_eqv (R.mul_le_mul_left' hX0 h)
    (RE.eqv [a + b] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qr2))

/-! ## The setting -/

/-- `ρ = 1/(m+1)`. -/
abbrev rho (m : Nat) : Q := invSucc m

/-- The big disk `‖w − z₀‖ ≤ 4ρ`. -/
abbrev DB (z0 : Cx) (m : Nat) (w : Cx) : Prop := R.Le (norm (w + -z0)) (R.ofQ (mq 4 * rho m))

/-- The disk of the segments, `‖w − z₀‖ ≤ 3ρ`. -/
abbrev DS (z0 : Cx) (m : Nat) (w : Cx) : Prop := R.Le (norm (w + -z0)) (R.ofQ (mq 3 * rho m))

theorem DB_respects (z0 : Cx) (m : Nat) {a b : Cx} (h : Eqv a b) (ha : DB z0 m a) : DB z0 m b :=
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm h) (eqv_refl _))) ha

theorem DS_respects (z0 : Cx) (m : Nat) {a b : Cx} (h : Eqv a b) (ha : DS z0 m a) : DS z0 m b :=
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm h) (eqv_refl _))) ha

theorem DS_sub (z0 : Cx) (m : Nat) {w : Cx} (h : DS z0 m w) : DB z0 m w :=
  R.le_trans h (R.ofQ_le (Q.mul_le_mul (ofInt_nonneg 3) (by unfold Q.Le mq ofInt; decide)
    (invSucc_nonneg m) (Q.le_refl _)))

theorem abs_rho (m : Nat) : R.Eqv (R.abs (R.ofQ (rho m))) (R.ofQ (rho m)) :=
  R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg m))

theorem abs_rho_le (m : Nat) : R.Le (R.abs (R.ofQ (rho m))) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (abs_rho m) (R.ofQ_le (Q.le_trans (invSucc_le_one m)
    (by unfold Q.Le mq ofInt; decide)))

theorem norm_circ_le (m : Nat) (t : R) :
    R.Le (norm (ofR (R.ofQ (rho m)) * ee t)) (R.ofQ (mq 2 * rho m)) :=
  R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.le_of_eqv (R.mul_respects (abs_rho m)
    (R.eqv_refl _))) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg m)) (norm_ee_le t))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (rho m)) (.const (mq 2)))
        (e2 := .const (mq 2 * rho m)) fun v => by qr2))))

theorem norm_circ_ge (m : Nat) (t : R) :
    R.Le (R.ofQ (rho m)) (norm (ofR (R.ofQ (rho m)) * ee t)) :=
  R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (rho m))
    (e2 := .mul (.const (rho m)) (.const 1)) fun v => by qr2)) (R.mul_le_mul_left'
      (R.ofQ_le (invSucc_nonneg m)) (one_le_norm_ee t)))
    (R.eqv_symm (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (abs_rho m) (R.eqv_refl _))))

theorem rho_half (m : Nat) : Q.Eqv (invSucc (2 * m + 1) + invSucc (2 * m + 1)) (rho m) :=
  invSucc_double m

/-- **`‖γ(t) − z‖ ≥ r/2`** for `‖z − z₀‖ ≤ r/2`. -/
theorem circ_apart {m : Nat} {z0 z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1))))
    (t : R) : R.Le (R.ofQ (invSucc (2 * m + 1))) (norm (cpath z0 (R.ofQ (rho m)) t + -z)) := by
  have h : R.Le (R.ofQ (rho m)) (norm (cpath z0 (R.ofQ (rho m)) t + -z) +
      R.ofQ (invSucc (2 * m + 1))) :=
    R.le_trans (norm_circ_ge m t) (R.le_of_eqv_of_le (norm_respects (tri1_alg z0 _ z))
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) hz)))
  generalize norm (cpath z0 (R.ofQ (rho m)) t + -z) = W at h ⊢
  have hq : R.Eqv (R.ofQ (invSucc (2 * m + 1)))
      (R.ofQ (rho m) + -R.ofQ (invSucc (2 * m + 1))) :=
    RE.eqv [] (e1 := .const (invSucc (2 * m + 1)))
      (e2 := .add (.const (rho m)) (.neg (.const (invSucc (2 * m + 1))))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv rho; simp only [add_num, add_den, neg_num, neg_den,
          invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)
  exact R.le_of_eqv_of_le hq (R.le_of_le_of_eqv (R.add_le_add h (R.le_refl _))
    (RE.eqv [W] (e1 := .add (.add (.var 0) (.const (invSucc (2 * m + 1))))
      (.neg (.const (invSucc (2 * m + 1))))) (e2 := .var 0) fun v => by qring))

theorem normW {m : Nat} {z0 z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1))))
    (t : R) : R.Le (norm (cpath z0 (R.ofQ (rho m)) t + -z))
      (R.ofQ (mq 2 * rho m + invSucc (2 * m + 1))) :=
  R.le_of_eqv_of_le (norm_respects (wz_alg' _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (norm_circ_le m t) (R.le_of_eqv_of_le (norm_neg _) hz))
      (R.le_of_eqv R.ofQ_add)))

theorem z_mem {m : Nat} {z0 z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) :
    DS z0 m z := by
  have hq : Q.Le (invSucc (2 * m + 1)) (mq 3 * rho m) := by
    unfold Q.Le rho; simp only [mul_num, mul_den, invSucc, mq, ofInt]; push_cast; omega
  exact R.le_trans hz (R.ofQ_le hq)

/-- **The segments `z + τ(γ(t) − z)`, `|τ| ≤ 1`, stay in `‖w − z₀‖ ≤ 3ρ`.** -/
theorem seg_mem {m : Nat} {z0 z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1))))
    {τ : R} (hτ : R.Le (R.abs τ) (R.ofQ (mq 1))) (t : R) :
    DS z0 m (z + ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z)) := by
  have hW := normW hz t
  have hτW : R.Le (norm (ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z)))
      (R.ofQ (mq 2 * rho m + invSucc (2 * m + 1))) :=
    R.le_of_eqv_of_le (norm_ofR_mul _ _) (R.le_trans (R.mul_le_mul_nonneg hτ (norm_nonneg _))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 1)) hW) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq 1)) (.const (mq 2 * rho m + invSucc (2 * m + 1))))
        (e2 := .const (mq 2 * rho m + invSucc (2 * m + 1))) fun v => by qr2))))
  refine R.le_of_eqv_of_le (norm_respects (segz_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add hz hτW) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_of_eqv ?_)))))
  unfold Q.Eqv rho; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
    Int.natCast_mul]; first | iring | (push_cast; iring)

theorem circ_mem (z0 : Cx) (m : Nat) (t : R) : DS z0 m (cpath z0 (R.ofQ (rho m)) t) :=
  R.le_of_eqv_of_le (norm_respects (csub_alg _ _)) (R.le_trans (norm_circ_le m t)
    (R.ofQ_le (Q.mul_le_mul (ofInt_nonneg 2) (by unfold Q.Le mq ofInt; decide) (invSucc_nonneg m)
      (Q.le_refl _))))

theorem DS_shift (z0 : Cx) (m : Nat) {w : Cx} (n : Nat) (hw : DS z0 m w) (hn : m ≤ n) :
    DB z0 m (w + ofR (R.ofQ (invSucc n))) :=
  R.le_of_eqv_of_le (norm_respects (sh_alg _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add hw (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg
      (R.ofQ_le (invSucc_nonneg n)))))) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le
        (Q.le_trans (Q.add_le_add (Q.le_refl _) (invSucc_anti hn)) (Q.le_of_eqv (by
          unfold Q.Eqv rho; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
            Int.natCast_mul]; first | iring | (push_cast; iring))))))))

/-! ## Lipschitz paths -/

theorem uc_of_lip {p : R → Cx} {δ0 L : Nat} (hp : LipP p δ0 L) :
    UC01 p (fun k => δ0 + L * (k + 1)) := fun _ s t hs ht hst =>
  R.le_trans (hp s t hs ht (R.le_trans hst (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))))
    (small_mul (R.le_trans hst (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))))

theorem lip_cpath (z0 : Cx) (m : Nat) : LipP (cpath z0 (R.ofQ (rho m))) (eeω 0) 17 :=
  fun s t _ ht hst => R.le_of_eqv_of_le (norm_respects (psub_alg _ _ _ _)) (R.le_trans
    (norm_mul_le_of (norm_ofR_le (abs_rho_le m))) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
      (ee_lip ht hst)) (R.le_of_eqv (RE.eqv [R.abs (s + -t)]
        (e1 := .mul (.const (mq 1)) (.mul (.const (mq 17)) (.var 0)))
        (e2 := .mul (.const (mq 17)) (.var 0)) fun v => by qr2))))

theorem lip_W (z0 z : Cx) (m : Nat) :
    LipP (fun t => cpath z0 (R.ofQ (rho m)) t + -z) (eeω 0) 17 :=
  fun s t hs ht hst => R.le_of_eqv_of_le (norm_respects (wsub_alg _ _ _))
    (lip_cpath z0 m s t hs ht hst)

theorem lip_seg (z0 z : Cx) (m : Nat) {τ : R} (hτ : R.Le (R.abs τ) (R.ofQ (mq 1))) :
    LipP (fun t => z + ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z)) (eeω 0) 17 :=
  fun s t hs ht hst => R.le_of_eqv_of_le (norm_respects (segsub_alg _ _ _ _)) (R.le_trans
    (norm_mul_le_of (norm_ofR_le hτ)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
      (R.le_of_eqv_of_le (norm_respects (wsub_alg _ _ _)) (lip_cpath z0 m s t hs ht hst)))
      (R.le_of_eqv (RE.eqv [R.abs (s + -t)]
        (e1 := .mul (.const (mq 1)) (.mul (.const (mq 17)) (.var 0)))
        (e2 := .mul (.const (mq 17)) (.var 0)) fun v => by qr2))))

theorem lip_dpath (m : Nat) : LipP (dpath (R.ofQ (rho m))) (eeω 0) 136 := by
  intro s t _ ht hst
  have hrc : R.Le (norm (ofR (R.ofQ (rho m)) * c2pi)) (R.ofQ (mq 8)) :=
    R.le_trans (norm_mul_le_of (norm_ofR_le (abs_rho_le m))) (R.le_trans (R.mul_le_mul_ofQ
      (ofInt_nonneg _) norm_c2pi_le) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq 1)) (.const (mq 8))) (e2 := .const (mq 8)) fun v => by qr2)))
  exact R.le_of_eqv_of_le (norm_respects (dsub_alg _ _ _ _)) (R.le_trans (norm_mul_le_of hrc)
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (ee_lip ht hst)) (R.le_of_eqv (RE.eqv
      [R.abs (s + -t)] (e1 := .mul (.const (mq 8)) (.mul (.const (mq 17)) (.var 0)))
      (e2 := .mul (.const (mq 136)) (.var 0)) fun v => by qr2))))

/-! ## The integrands -/

/-- `1/(γ(t) − z)`, with the uniform rate `1/(2m+2)`. -/
def civ (z0 : Cx) (m : Nat) (z : Cx)
    (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) (t : R) : Cx :=
  inv (cpath z0 (R.ofQ (rho m)) t + -z) ⟨2 * m + 1, circ_apart hz t⟩

/-- `A_τ(t) = (F(z + τ(γ − z)) − F(z))/(γ − z) · γ'`. -/
def Aint (F : Cx → Cx) (z0 : Cx) (m : Nat) (z : Cx)
    (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1)))) (τ t : R) : Cx :=
  ((F (z + ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z)) + -F z) * civ z0 m z hz t) *
    dpath (R.ofQ (rho m)) t

/-- `B_τ(t) = F'(z + τ(γ − z)) γ'`. -/
def Bint (F' : Cx → Cx) (z0 : Cx) (m : Nat) (z : Cx) (τ t : R) : Cx :=
  F' (z + ofR τ * (cpath z0 (R.ofQ (rho m)) t + -z)) * dpath (R.ofQ (rho m)) t

theorem norm_sub_le2 {a b : Cx} {B : Nat} (ha : R.Le (norm a) (R.ofQ (mq B)))
    (hb : R.Le (norm b) (R.ofQ (mq B))) : R.Le (norm (a + -b)) (R.ofQ (mq (2 * B))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add ha (R.le_of_eqv_of_le (norm_neg _) hb))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq B)) (.const (mq B)))
      (e2 := .const (mq (2 * B))) fun v => by qr2)))

theorem ucA_ex {m : Nat} {z0 z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1))))
    {F F' : Cx → Cx} {ωF : Nat → Nat} {BF BF' : Nat}
    (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
    (hBF : ∀ w, DB z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF)))
    (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF'))) :
    ∃ ω, ∀ τ, R.Le (R.abs τ) (R.ofQ (mq 1)) → UC01 (Aint F z0 m z hz τ) ω := by
  have ucF := deriv_ucF (DB_respects z0 m) hF hBF' hFe
  have hFz := hBF z (DS_sub z0 m (z_mem hz))
  have hiv : ∀ t, R.Le (norm (civ z0 m z hz t)) (R.ofQ (mq (2 * (2 * m + 1 + 1)))) :=
    fun t => norm_inv_le _ _
  exact ⟨_, fun τ hτ => uc_mul (uc_mul (uc_add (uc_comp ucF (lip_seg z0 z m hτ)
    (fun t => DS_sub z0 m (seg_mem hz hτ t))) (uc_const (-F z))) (uc_inv (lip_W z0 z m)
      (circ_apart hz)) (fun t _ => norm_sub_le2 (hBF _ (DS_sub z0 m (seg_mem hz hτ t))) hFz)
      (fun t _ => hiv t)) (uc_of_lip (lip_dpath m))
    (fun t _ => R.le_trans (norm_mul_le_of (norm_sub_le2 (hBF _ (DS_sub z0 m (seg_mem hz hτ t)))
      hFz)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (hiv t)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq (2 * BF))) (.const (mq (2 * (2 * m + 1 + 1)))))
        (e2 := .const (mq (2 * BF * (2 * (2 * m + 1 + 1))))) fun v => by qr2))))
    (fun t _ => norm_dpath_le (abs_rho_le m) t)⟩

theorem ucB_ex {m : Nat} {z0 z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc (2 * m + 1))))
    {F F' : Cx → Cx} {ωF : Nat → Nat} {BF' : Nat}
    (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
    (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF'))) :
    ∃ ω, ∀ τ, R.Le (R.abs τ) (R.ofQ (mq 1)) → UC01 (Bint F' z0 m z τ) ω := by
  have ucF' := deriv_uc (DS := DS z0 m) (Mδ := m) (DB_respects z0 m) hF hBF' hFe
    (fun _ h => DS_sub z0 m h) (fun _ n h hn => DS_shift z0 m n h hn)
  exact ⟨_, fun τ hτ => uc_mul (uc_comp ucF' (lip_seg z0 z m hτ) (seg_mem hz hτ))
    (uc_of_lip (lip_dpath m)) (fun t _ => hBF' _ (DS_sub z0 m (seg_mem hz hτ t)))
    (fun t _ => norm_dpath_le (abs_rho_le m) t)⟩

end Cx

end TDLean.Constructive
