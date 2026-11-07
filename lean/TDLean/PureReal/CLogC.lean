/-
  TDLean.PureReal.CLogC -- **H58: the complex logarithm on the right half-plane, square roots and conjugation, with no
  axioms at all** (the parts of `TDLean.Constructive.ComplexLog`, `ArcSin` and `LogExp` the RH chain uses).

  For `z = a + bi` with `a > 0` (a `PosBound` witness):
      `log z = ½ log (a² + b²) + i arctan (b/a)` (`C.log`), and **`exp (log z) = z`** (`C.exp_log`).
  No square root is needed: `ρ = exp (½ log (a² + b²))` has `ρ² = a² + b²`, `cos² θ (1 + (b/a)²) = 1`, so
  `(ρ cos θ)² = a²`, both positive, hence `ρ cos θ = a` and `ρ sin θ = b` (`R.log_re_sq`, `R.eqv_of_sq_eqv`).
  * `√y = exp (½ log y)` (`R.sqrtP`), `√y² = y`, `√(c²) = c` for `c ≥ 0`;
  * `exp (conj w) = conj (exp w)` (`C.exp_conj`), `|exp(a + bi)|² = e^{2a}` (`R.exp_sq_norm`);
  * `R.le_of_le_imp`: `(y ≤ x → x ≤ y) → x ≤ y`, with no excluded middle.

  Guards: `TDLean/Audit/PureRealWave98.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CArctan

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

theorem R.log_respects {y y' : R} (hy : R.PosBound y) (hy' : R.PosBound y') (h : R.Eqv y y') : R.Eqv (R.log y hy) (R.log y' hy') :=
  R.eqv_of_exp_eqv (R.eqv_trans (R.exp_log y hy) (R.eqv_trans h (R.eqv_symm (R.exp_log y' hy'))))

theorem R.le_of_le_imp {x y : R} (h : R.Le y x → R.Le x y) : R.Le x y :=
  R.le_by_cases (y + -x) (fun hn => h (R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.neg_le_neg hn) (RE.eqv [x, y]
    (e1 := .neg (.add (.var 1) (.neg (.var 0)))) (e2 := .add (.var 0) (.neg (.var 1))) fun v => by
      show Q.Eqv (-(v 1 + -v 0)) (v 0 + -v 1)
      generalize v 0 = a; generalize v 1 = b; pring) |> fun k => R.le_trans (R.le_of_eqv (show R.Eqv (R.ofQ 0) (-(R.ofQ 0)) from
        RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => show Q.Eqv 0 (-0) by decide)) k)))
    (fun hp => R.le_of_sub_nonneg hp)

/-- **`a² + b² > 0`** from `a > 0`. -/
def R.PosBound.sumSq {a : R} (ha : R.PosBound a) (b : R) : R.PosBound (a * a + b * b) :=
  R.posBound_of_ge (ha.c * ha.c + 2 * ha.c) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (ha.c * ha.c + 2 * ha.c)))
    (e2 := .add (.mul (.const (invSucc ha.c)) (.const (invSucc ha.c))) (.const 0)) fun _ =>
      show Q.Eqv (invSucc (ha.c * ha.c + 2 * ha.c)) (invSucc ha.c * invSucc ha.c + 0) by pring))
    (R.add_le_add (C.rmul_le2 ha.ge ha.ge (R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) ha.ge) (R.ofQ_le (Q.invSucc_nonneg _)))
      (R.mul_self_nonneg b)))

/-- `ρ² = y` for `ρ = exp (½ log y)`. -/
theorem R.exp_half_log_sq {y : R} (hy : R.PosBound y) :
    R.Eqv (R.exp (R.ofQ (invSucc 1) * R.log y hy) * R.exp (R.ofQ (invSucc 1) * R.log y hy)) y :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [R.log y hy]
    (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0))) (e2 := .var 0) fun v => by
      show Q.Eqv (invSucc 1 * v 0 + invSucc 1 * v 0) (v 0)
      generalize v 0 = a; pring)) (R.exp_log y hy))

/-- `a · (b/a) = b`. -/
theorem R.mul_div_cancel {a : R} (ha : R.PosBound a) (b : R) : R.Eqv (a * (b * R.inv a ha)) b :=
  R.eqv_trans (RE.eqv [a, b, R.inv a ha] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun v => by
      show Q.Eqv (v 0 * (v 1 * v 2)) (v 1 * (v 0 * v 2))
      generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; pring)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_inv a ha)) (RE.eqv [b] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by
      show Q.Eqv (v 0 * 1) (v 0)
      generalize v 0 = x; pring))

/-- The key square: `(ρ cos θ)² = a²`. -/
theorem R.log_re_sq {a b ρ c t : R} (hρ : R.Eqv (ρ * ρ) (a * a + b * b)) (hat : R.Eqv (a * t) b)
    (hc : R.Eqv (c * c * (R.ofQ 1 + t * t)) (R.ofQ 1)) : R.Eqv ((ρ * c) * (ρ * c)) (a * a) := by
  refine R.eqv_trans (RE.eqv [ρ, c] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
    fun v => by
      show Q.Eqv (v 0 * v 1 * (v 0 * v 1)) (v 0 * v 0 * (v 1 * v 1))
      generalize v 0 = x; generalize v 1 = y; pring) (R.eqv_trans (R.mul_respects hρ (R.eqv_refl _)) ?_)
  refine R.eqv_trans (R.mul_respects (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_symm hat) (R.eqv_symm hat))) (R.eqv_refl _)) ?_
  refine R.eqv_trans (RE.eqv [a, t, c * c] (e1 := .mul (.add (.mul (.var 0) (.var 0)) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))) (.var 2))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 2) (.add (.const 1) (.mul (.var 1) (.var 1))))) fun v => by
      show Q.Eqv ((v 0 * v 0 + v 0 * v 1 * (v 0 * v 1)) * v 2) (v 0 * v 0 * (v 2 * (1 + v 1 * v 1)))
      generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; pring) ?_
  show R.Eqv (a * a * (c * c * (R.ofQ 1 + t * t))) (a * a)
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) hc) (RE.eqv [a] (e1 := .mul (.mul (.var 0) (.var 0)) (.const 1)) (e2 := .mul (.var 0) (.var 0))
    fun v => by
      show Q.Eqv (v 0 * v 0 * 1) (v 0 * v 0)
      generalize v 0 = x; pring)

/-! ### Square roots -/

/-- **`√y = exp (½ log y)`** for `y > 0`. -/
def R.sqrtP (y : R) (hy : R.PosBound y) : R := R.exp (R.ofQ (invSucc 1) * R.log y hy)

def R.sqrtP_pos (y : R) (hy : R.PosBound y) : R.PosBound (R.sqrtP y hy) := R.expPosBound _

theorem R.sqrtP_sq (y : R) (hy : R.PosBound y) : R.Eqv (R.sqrtP y hy * R.sqrtP y hy) y := R.exp_half_log_sq hy

theorem R.sqrtP_respects {y y' : R} (hy : R.PosBound y) (hy' : R.PosBound y') (h : R.Eqv y y') : R.Eqv (R.sqrtP y hy) (R.sqrtP y' hy') :=
  R.exp_respects (R.mul_respects (R.eqv_refl _) (R.log_respects hy hy' h))

/-- **`√(c²) = c`** for `c ≥ 0`. -/
theorem R.sqrtP_of_sq {y c : R} (hy : R.PosBound y) (hc : R.Le (R.ofQ 0) c) (h : R.Eqv y (c * c)) : R.Eqv (R.sqrtP y hy) c :=
  R.eqv_of_sq_eqv (R.sqrtP_pos y hy).ge hc (R.eqv_trans (R.sqrtP_sq y hy) h)

/-- `(eᵃ cos b)² + (eᵃ sin b)² = exp (a + a)`. -/
theorem R.exp_sq_norm (a b : R) :
    R.Eqv (R.exp a * R.cos b * (R.exp a * R.cos b) + R.exp a * R.sin b * (R.exp a * R.sin b)) (R.exp (a + a)) := by
  refine R.eqv_trans ?_ (R.eqv_symm (R.exp_add a a))
  have py := R.cos_sq_add_sin_sq b
  generalize R.exp a = E
  generalize R.sin b = sn at py
  generalize R.cos b = c at py
  refine R.eqv_trans (RE.eqv [E, c, sn] (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2))))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2)))) fun v => by
      show Q.Eqv (v 0 * v 1 * (v 0 * v 1) + v 0 * v 2 * (v 0 * v 2)) (v 0 * v 0 * (v 1 * v 1 + v 2 * v 2))
      generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; pring) ?_
  show R.Eqv (E * E * (c * c + sn * sn)) (E * E)
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) py) (RE.eqv [E] (e1 := .mul (.mul (.var 0) (.var 0)) (.const 1)) (e2 := .mul (.var 0) (.var 0))
    fun v => by
      show Q.Eqv (v 0 * v 0 * 1) (v 0 * v 0)
      generalize v 0 = x; pring)

namespace C

/-- **The principal logarithm on `re z > 0`**: `½ log |z|² + i arctan (im/re)`. -/
def log (z : C) (ha : R.PosBound z.re) : C :=
  ⟨R.ofQ qhalf * R.log (z.re * z.re + z.im * z.im) (ha.sumSq z.im), R.arctan (z.im * R.inv z.re ha)⟩

/-- `cexp w = (eᵃ cos b, eᵃ sin b)`. -/
theorem cexp_parts (w : C) : Eqv (cexp w) ⟨R.exp w.re * R.cos w.im, R.exp w.re * R.sin w.im⟩ :=
  ⟨RE.eqv [R.exp w.re, R.cos w.im, R.sin w.im] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))
      (e2 := .mul (.var 0) (.var 1)) fun v => by
        show Q.Eqv (v 0 * v 1 + -(0 * v 2)) (v 0 * v 1)
        generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; pring,
    RE.eqv [R.exp w.re, R.cos w.im, R.sin w.im] (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1)))
      (e2 := .mul (.var 0) (.var 2)) fun v => by
        show Q.Eqv (v 0 * v 2 + 0 * v 1) (v 0 * v 2)
        generalize v 0 = x; generalize v 1 = y; generalize v 2 = z; pring⟩

/-- **`exp (log z) = z`** for `re z > 0`. -/
theorem exp_log (z : C) (ha : R.PosBound z.re) : Eqv (cexp (log z ha)) z := by
  refine eqv_trans (cexp_parts _) ?_
  have hρ := R.exp_half_log_sq (ha.sumSq z.im)
  have hat := R.mul_div_cancel ha z.im
  have hc := R.cos_arctan_sq (z.im * R.inv z.re ha)
  have hc0 := R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) (R.cos_arctan_ge (z.im * R.inv z.re ha))
  have hs := R.sin_arctan (z.im * R.inv z.re ha)
  have hρ0 := (R.expPosBound (R.ofQ (invSucc 1) * R.log (z.re * z.re + z.im * z.im) (ha.sumSq z.im))).nonneg
  have hge := ha.ge
  show Eqv ⟨R.exp (R.ofQ (invSucc 1) * R.log (z.re * z.re + z.im * z.im) (ha.sumSq z.im)) * R.cos (R.arctan (z.im * R.inv z.re ha)),
    R.exp (R.ofQ (invSucc 1) * R.log (z.re * z.re + z.im * z.im) (ha.sumSq z.im)) * R.sin (R.arctan (z.im * R.inv z.re ha))⟩ z
  generalize R.exp (R.ofQ (invSucc 1) * R.log (z.re * z.re + z.im * z.im) (ha.sumSq z.im)) = ρ at hρ hρ0 ⊢
  generalize R.sin (R.arctan (z.im * R.inv z.re ha)) = sn at hs ⊢
  generalize R.cos (R.arctan (z.im * R.inv z.re ha)) = c at hc hc0 hs ⊢
  generalize z.im * R.inv z.re ha = t at hat hc hs
  have sq := R.log_re_sq hρ hat hc
  have re := R.eqv_symm (R.eqv_of_sq_eqv hge (R.mul_nonneg hρ0 hc0) (R.eqv_symm sq))
  refine ⟨re, ?_⟩
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) hs) (R.eqv_trans (RE.eqv [ρ, t, c] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) fun v => by
      show Q.Eqv (v 0 * (v 1 * v 2)) (v 0 * v 2 * v 1)
      generalize v 0 = x; generalize v 1 = y; generalize v 2 = w; pring) ?_)
  show R.Eqv (ρ * c * t) z.im
  exact R.eqv_trans (R.mul_respects re (R.eqv_refl _)) hat

theorem log_respects {z z' : C} (h : Eqv z z') (ha : R.PosBound z.re) (ha' : R.PosBound z'.re) : Eqv (log z ha) (log z' ha') :=
  ⟨show R.Eqv (R.ofQ qhalf * R.log (z.re * z.re + z.im * z.im) (ha.sumSq z.im)) (R.ofQ qhalf * R.log (z'.re * z'.re + z'.im * z'.im) (ha'.sumSq z'.im)) from
      R.mul_respects (R.eqv_refl _) (R.log_respects _ _ (R.add_respects (R.mul_respects h.1 h.1) (R.mul_respects h.2 h.2))),
    show R.Eqv (R.arctan (z.im * R.inv z.re ha)) (R.arctan (z'.im * R.inv z'.re ha')) from
      R.arctan_respects (R.mul_respects h.2 (R.inv_resp ha ha' h.1))⟩

/-- `exp (conj w) = conj (exp w)`. -/
theorem exp_conj (w : C) : Eqv (cexp (conj w)) (conj (cexp w)) := by
  have m : Eqv (⟨R.exp w.re * R.cos (-w.im), R.exp w.re * R.sin (-w.im)⟩ : C) ⟨R.exp w.re * R.cos w.im, -(R.exp w.re * R.sin w.im)⟩ :=
    ⟨R.mul_respects (R.eqv_refl _) (R.cos_neg _), R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.sin_neg _))
      (RE.eqv [R.exp w.re, R.sin w.im] (e1 := .mul (.var 0) (.neg (.var 1))) (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by
        show Q.Eqv (v 0 * -v 1) (-(v 0 * v 1))
        generalize v 0 = x; generalize v 1 = y; pring)⟩
  have p0 : Eqv (cexp (conj w)) ⟨R.exp w.re * R.cos (-w.im), R.exp w.re * R.sin (-w.im)⟩ := cexp_parts (conj w)
  have p1 : Eqv (⟨R.exp w.re * R.cos w.im, -(R.exp w.re * R.sin w.im)⟩ : C) (conj (cexp w)) :=
    ⟨R.eqv_symm (cexp_parts w).1, R.neg_respects (R.eqv_symm (cexp_parts w).2)⟩
  exact eqv_trans p0 (eqv_trans m p1)

end C

end TDLean.PureReal
