/-
  TDLean.Constructive.LogExp -- `log (exp w) = w`, and the logarithm on the upper and lower
  half-planes.

  * **`Cx.log_exp`**: for `|im w| ≤ 2` with `cos (im w) > 0`, `log (exp w) = w`. The real part:
    `|exp w|² = exp (2 re w)` and `log ∘ exp = id`; the imaginary part: `im/re = tan (im w)` and
    `arctan (tan y) = y`.
  * **`Cx.logUp z = ½ log |z|² + i (π/2 − arctan (re/im))`** for `im z > 0`, with
    `exp (logUp z) = z` (the square-root argument of `Cx.exp_log`, with `re` and `im` exchanged,
    and `cos (π/2 − φ) = sin φ`, `sin (π/2 − φ) = cos φ`).
  * **`Cx.logDown z = conj (logUp (conj z))`** for `im z < 0`, with `exp (logDown z) = z`
    (`exp (conj w) = conj (exp w)`).

  The three half-planes cover `ℂ ∖ (−∞, 0]`. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.ArcSin
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## `log (exp w) = w` -/

/-- `(eᵃ cos b)² + (eᵃ sin b)² = exp (a + a)`. -/
theorem R.exp_sq_norm (a b : R) :
    R.Eqv (R.exp a * R.cos b * (R.exp a * R.cos b) + R.exp a * R.sin b * (R.exp a * R.sin b))
      (R.exp (a + a)) := by
  refine R.eqv_trans ?_ (R.eqv_symm (R.exp_add a a))
  have py := R.pyth b
  generalize R.exp a = E
  generalize R.sin b = sn at py
  generalize R.cos b = c at py
  refine R.eqv_trans (RE.eqv [E, c, sn]
    (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (.mul (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2))))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.add (.mul (.var 2) (.var 2)) (.mul (.var 1) (.var 1))))
    fun v => by qring) ?_
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) py) (RE.eqv [E]
    (e1 := .mul (.mul (.var 0) (.var 0)) (.const 1)) (e2 := .mul (.var 0) (.var 0)) fun v => by
      simp only [RE.ev]; exact Q.eqv_trans (Q.mul_comm _ _) (one_mul' _))

/-- `(eᵃ sin b)/(eᵃ cos b) = tan b`. -/
theorem R.div_exp_eq_tan (a b : R) (hc : R.PosBound (R.cos b))
    (h : R.PosBound (R.exp a * R.cos b)) :
    R.Eqv (R.exp a * R.sin b * R.inv (R.exp a * R.cos b) h) (R.tan b hc) := by
  have m1 := R.mul_inv _ hc
  have m2 := R.mul_inv _ h
  unfold R.tan
  generalize R.inv (R.cos b) hc = ic at m1 ⊢
  generalize R.inv (R.exp a * R.cos b) h = iw at m2 ⊢
  generalize R.exp a = E at m2 ⊢
  generalize R.sin b = sn
  generalize R.cos b = c at m1 m2
  -- `X = (c · ic) X = ic (c E sn iw) = ic (sn (E c iw)) = ic sn`
  refine R.eqv_trans (RE.eqv [E, sn, iw] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => Q.eqv_refl _) ?_
  refine R.eqv_trans (RE.eqv [E * sn * iw] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
    fun v => by simp only [RE.ev]; exact Q.eqv_symm (one_mul' _)) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_symm m1) (R.eqv_refl _)) ?_
  refine R.eqv_trans (RE.eqv [c, ic, E, sn, iw]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 3)) (.var 4)))
    (e2 := .mul (.mul (.var 3) (.var 1)) (.mul (.mul (.var 2) (.var 0)) (.var 4)))
    fun v => by qring) ?_
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) m2) (RE.eqv [sn, ic]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.const 1)) (e2 := .mul (.var 0) (.var 1)) fun v => by
      simp only [RE.ev]; exact Q.eqv_trans (Q.mul_comm _ _) (one_mul' _))

/-- **`log (exp w) = w`** for `|im w| ≤ 2`, `cos (im w) > 0`. -/
theorem Cx.log_exp (w : Cx) (hy : R.Le (R.abs w.im) (R.ofQ (mq 2)))
    (hc : R.PosBound (R.cos w.im)) (h : R.PosBound (Cx.exp w).re) :
    Cx.Eqv (Cx.log (Cx.exp w) h) w := by
  refine ⟨?_, ?_⟩
  · change R.Eqv (R.ofQ qhalf * R.log _ (h.sumSq (Cx.exp w).im)) w.re
    have l := R.eqv_trans (R.log_respects (h.sumSq (Cx.exp w).im) (R.expPosBound (w.re + w.re))
      (R.exp_sq_norm w.re w.im)) (R.log_exp _)
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) l) ?_
    exact RE.eqv [w.re] (e1 := .mul (.const qhalf) (.add (.var 0) (.var 0))) (e2 := .var 0)
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv qhalf; simp only [add_num, add_den, mul_num, mul_den,
          Int.natCast_mul]; iring
  · change R.Eqv (R.arctan (R.exp w.re * R.sin w.im * R.inv (R.exp w.re * R.cos w.im) h)) w.im
    exact R.eqv_trans (R.arctan_respects (R.div_exp_eq_tan w.re w.im hc h)) (R.arctan_tan hy hc)

/-! ## The upper half-plane -/

namespace Cx

/-- **The logarithm on `im z > 0`**: `½ log |z|² + i (π/2 − arctan (re/im))`. -/
def logUp (z : Cx) (hb : R.PosBound z.im) : Cx :=
  ⟨R.ofQ qhalf * R.log (z.im * z.im + z.re * z.re) (hb.sumSq z.re),
    R.piHalf + -R.arctan (z.re * R.inv z.im hb)⟩

end Cx

/-- **`exp (logUp z) = z`** for `im z > 0`. -/
theorem Cx.exp_logUp (z : Cx) (hb : R.PosBound z.im) : Cx.Eqv (Cx.exp (Cx.logUp z hb)) z := by
  have hρ := R.exp_half_log_sq (hb.sumSq z.re)
  have hat := R.mul_div_cancel hb z.re
  have hc := R.cos_arctan_sq (z.re * R.inv z.im hb)
  have hc0 := R.le_trans (R.ofQ_le (invSucc_nonneg _)) (R.cos_arctan_ge (z.re * R.inv z.im hb))
  have hs := R.sin_arctan (z.re * R.inv z.im hb)
  have hρ0 := (R.expPosBound (R.ofQ qhalf * R.log (z.im * z.im + z.re * z.re)
    (hb.sumSq z.re))).nonneg
  have hge := hb.ge
  have cθ := R.cos_sub R.piHalf (R.arctan (z.re * R.inv z.im hb))
  have sθ := R.sin_sub R.piHalf (R.arctan (z.re * R.inv z.im hb))
  change Cx.Eqv ⟨R.exp (R.ofQ qhalf * R.log (z.im * z.im + z.re * z.re) (hb.sumSq z.re)) *
      R.cos (R.piHalf + -R.arctan (z.re * R.inv z.im hb)),
    R.exp (R.ofQ qhalf * R.log (z.im * z.im + z.re * z.re) (hb.sumSq z.re)) *
      R.sin (R.piHalf + -R.arctan (z.re * R.inv z.im hb))⟩ z
  generalize R.exp (R.ofQ qhalf * R.log (z.im * z.im + z.re * z.re) (hb.sumSq z.re)) = ρ
    at hρ hρ0 ⊢
  generalize R.cos (R.piHalf + -R.arctan (z.re * R.inv z.im hb)) = cT at cθ ⊢
  generalize R.sin (R.piHalf + -R.arctan (z.re * R.inv z.im hb)) = sT at sθ ⊢
  generalize R.sin (R.arctan (z.re * R.inv z.im hb)) = sn at hs cθ sθ
  generalize R.cos (R.arctan (z.re * R.inv z.im hb)) = c at hc hc0 hs cθ sθ
  generalize z.re * R.inv z.im hb = t at hat hc hs
  -- `cos θ = sin φ`, `sin θ = cos φ`
  have cθ' : R.Eqv cT sn := R.eqv_trans cθ (R.eqv_trans (R.add_respects
    (R.mul_respects R.cos_piHalf (R.eqv_refl _)) (R.mul_respects R.sin_piHalf (R.eqv_refl _)))
    (RE.eqv [c, sn] (e1 := .add (.mul (.const 0) (.var 0)) (.mul (.const 1) (.var 1)))
      (e2 := .var 1) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
          Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring))
  have sθ' : R.Eqv sT c := R.eqv_trans sθ (R.eqv_trans (R.add_respects
    (R.mul_respects R.sin_piHalf (R.eqv_refl _)) (R.neg_respects (R.mul_respects R.cos_piHalf
      (R.eqv_refl _)))) (RE.eqv [c, sn] (e1 := .add (.mul (.const 1) (.var 0))
        (.neg (.mul (.const 0) (.var 1)))) (e2 := .var 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; iring))
  have sq := R.log_re_sq hρ hat hc
  have ρc := R.eqv_symm (R.eqv_of_sq_eqv hge (R.mul_nonneg hρ0 hc0) (R.eqv_symm sq))
  refine ⟨?_, R.eqv_trans (R.mul_respects (R.eqv_refl _) sθ') ρc⟩
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans cθ' hs)) (R.eqv_trans (RE.eqv
    [ρ, t, c] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 2))
      (.var 1)) fun v => by qring) ?_)
  exact R.eqv_trans (R.mul_respects ρc (R.eqv_refl _)) hat

/-! ## The lower half-plane -/

/-- `exp (conj w) = conj (exp w)`. -/
theorem Cx.exp_conj (w : Cx) : Cx.Eqv (Cx.exp (Cx.conj w)) (Cx.conj (Cx.exp w)) :=
  ⟨R.mul_respects (R.eqv_refl _) (R.cos_neg _),
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.sin_neg _)) (RE.eqv [R.exp w.re, R.sin w.im]
      (e1 := .mul (.var 0) (.neg (.var 1))) (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by
        qring)⟩

theorem Cx.conj_respects {z w : Cx} (h : Cx.Eqv z w) : Cx.Eqv (Cx.conj z) (Cx.conj w) :=
  ⟨h.1, R.neg_respects h.2⟩

theorem Cx.conj_conj (z : Cx) : Cx.Eqv (Cx.conj (Cx.conj z)) z := ⟨R.eqv_refl _, R.neg_neg_eqv _⟩

namespace Cx

/-- **The logarithm on `im z < 0`**: `conj (logUp (conj z))`. -/
def logDown (z : Cx) (hb : R.PosBound (-z.im)) : Cx := conj (logUp (conj z) hb)

end Cx

/-- **`exp (logDown z) = z`** for `im z < 0`. -/
theorem Cx.exp_logDown (z : Cx) (hb : R.PosBound (-z.im)) :
    Cx.Eqv (Cx.exp (Cx.logDown z hb)) z :=
  Cx.eqv_trans (Cx.exp_conj _) (Cx.eqv_trans (Cx.conj_respects (Cx.exp_logUp (Cx.conj z) hb))
    (Cx.conj_conj z))

end TDLean.Constructive
