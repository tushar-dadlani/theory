/-
  TDLean.Constructive.ArcSin -- `√`, `arcsin` and `arccos`, through `arctan`.

  * **`R.sqrtP y = exp (½ log y)`** for `y > 0`: `(√y)² = y`, `√y > 0`.
  * **`R.arcsin x = arctan (x/√(1 − x²))`** for `1 − x² > 0`: with `t = x/√(1 − x²)`,
    `cos² (arctan t)(1 + t²) = 1 = (1 − x²)(1 + t²)`, so `cos (arcsin x) = √(1 − x²)` (both are
    positive), and **`sin (arcsin x) = t √(1 − x²) = x`**.
  * **`R.arccos x = π/2 − arcsin x`**: `cos (arccos x) = x`, `sin (arccos x) = √(1 − x²)`.
  * **`arcsin (sin y) = y`** for `cos y > 0`, `|y| ≤ 2`: `√(1 − sin² y) = cos y`, then
    `arctan (tan y) = y`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.ArctanInv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## Square roots -/

/-- **`√y = exp (½ log y)`** for `y > 0`. -/
def R.sqrtP (y : R) (hy : R.PosBound y) : R := R.exp (R.ofQ qhalf * R.log y hy)

def R.sqrtP_pos (y : R) (hy : R.PosBound y) : R.PosBound (R.sqrtP y hy) := R.expPosBound _

theorem R.sqrtP_sq (y : R) (hy : R.PosBound y) : R.Eqv (R.sqrtP y hy * R.sqrtP y hy) y :=
  R.exp_half_log_sq hy

theorem R.sqrtP_respects {y y' : R} (hy : R.PosBound y) (hy' : R.PosBound y') (h : R.Eqv y y') :
    R.Eqv (R.sqrtP y hy) (R.sqrtP y' hy') :=
  R.exp_respects (R.mul_respects (R.eqv_refl _) (R.log_respects hy hy' h))

/-- **`√(c²) = c`** for `c ≥ 0`. -/
theorem R.sqrtP_of_sq {y c : R} (hy : R.PosBound y) (hc : R.Le (R.ofQ 0) c)
    (h : R.Eqv y (c * c)) : R.Eqv (R.sqrtP y hy) c :=
  R.eqv_of_sq_eqv (R.sqrtP_pos y hy).ge hc (R.eqv_trans (R.sqrtP_sq y hy) h)

/-! ## `arcsin` -/

/-- **`arcsin x = arctan (x/√(1 − x²))`**, for `1 − x² > 0`. -/
def R.arcsin (x : R) (h : R.PosBound (R.ofQ 1 + -(x * x))) : R :=
  R.arctan (x * R.inv (R.sqrtP _ h) (R.sqrtP_pos _ h))

/-- The algebra of `cos (arcsin x)`: `s² = 1 − x²`, `t s = x`, `c² (1 + t²) = 1`, `c ≥ 0`, `s ≥ ε`
  give `c = s`. -/
theorem R.cos_arcsin_alg {x s t c : R} {e : Nat} (hs : R.Eqv (s * s) (R.ofQ 1 + -(x * x)))
    (hts : R.Eqv (t * s) x) (hc : R.Eqv (c * c * (R.ofQ 1 + t * t)) (R.ofQ 1))
    (c0 : R.Le (R.ofQ 0) c) (sge : R.Le (R.ofQ (invSucc e)) s) : R.Eqv c s := by
  have one : R.Eqv ((R.ofQ 1 + t * t) * (s * s)) (R.ofQ 1) := by
    refine R.eqv_trans (RE.eqv [t, s]
      (e1 := .mul (.add (.const 1) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1)))
      (e2 := .add (.mul (.var 1) (.var 1)) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
          Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring) ?_
    refine R.eqv_trans (R.add_respects hs (R.mul_respects hts hts)) ?_
    exact RE.eqv [x] (e1 := .add (.add (.const 1) (.neg (.mul (.var 0) (.var 0))))
      (.mul (.var 0) (.var 0))) (e2 := .const 1) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; iring
  have sq : R.Eqv (s * s) (c * c) := by
    refine R.eqv_symm (R.eqv_trans (RE.eqv [c] (e1 := .mul (.var 0) (.var 0))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.const 1)) fun v => by
        simp only [RE.ev]; exact Q.eqv_symm (Q.eqv_trans (Q.mul_comm _ _) (one_mul' _)))
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm one)) ?_))
    refine R.eqv_trans (RE.eqv [c, t, s]
      (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.add (.const 1) (.mul (.var 1) (.var 1)))
        (.mul (.var 2) (.var 2))))
      (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.add (.const 1) (.mul (.var 1) (.var 1))))
        (.mul (.var 2) (.var 2))) fun v => by qring) ?_
    exact R.eqv_trans (R.mul_respects hc (R.eqv_refl _)) (RE.eqv [s]
      (e1 := .mul (.const 1) (.mul (.var 0) (.var 0))) (e2 := .mul (.var 0) (.var 0)) fun v => by
        simp only [RE.ev]; exact one_mul' _)
  exact R.eqv_symm (R.eqv_of_sq_eqv sge c0 sq)

/-- `cos (arcsin x) = √(1 − x²)`. -/
theorem R.cos_arcsin (x : R) (h : R.PosBound (R.ofQ 1 + -(x * x))) :
    R.Eqv (R.cos (R.arcsin x h)) (R.sqrtP _ h) :=
  R.cos_arcsin_alg (R.sqrtP_sq _ h)
    (R.eqv_trans (R.mul_comm _ _) (R.mul_div_cancel (R.sqrtP_pos _ h) x))
    (R.cos_arctan_sq _) (R.le_trans (R.ofQ_le (invSucc_nonneg _)) (R.cos_arctan_ge _))
    (R.sqrtP_pos _ h).ge

/-- **`sin (arcsin x) = x`**. -/
theorem R.sin_arcsin (x : R) (h : R.PosBound (R.ofQ 1 + -(x * x))) :
    R.Eqv (R.sin (R.arcsin x h)) x := by
  have hc := R.cos_arcsin x h
  have sa := R.sin_arctan (x * R.inv (R.sqrtP _ h) (R.sqrtP_pos _ h))
  have hts := R.eqv_trans (R.mul_comm _ _) (R.mul_div_cancel (R.sqrtP_pos _ h) x)
  unfold R.arcsin at hc ⊢
  generalize R.cos (R.arctan (x * R.inv (R.sqrtP _ h) (R.sqrtP_pos _ h))) = c at hc sa
  generalize R.sin (R.arctan (x * R.inv (R.sqrtP _ h) (R.sqrtP_pos _ h))) = sn at sa ⊢
  generalize x * R.inv (R.sqrtP _ h) (R.sqrtP_pos _ h) = t at sa hts
  exact R.eqv_trans sa (R.eqv_trans (R.mul_respects (R.eqv_refl _) hc) hts)

/-! ## `arccos` -/

/-- **`arccos x = π/2 − arcsin x`.** -/
def R.arccos (x : R) (h : R.PosBound (R.ofQ 1 + -(x * x))) : R := R.piHalf + -R.arcsin x h

/-- **`cos (arccos x) = x`.** -/
theorem R.cos_arccos (x : R) (h : R.PosBound (R.ofQ 1 + -(x * x))) :
    R.Eqv (R.cos (R.arccos x h)) x := by
  refine R.eqv_trans (R.cos_sub _ _) (R.eqv_trans (R.add_respects
    (R.mul_respects R.cos_piHalf (R.eqv_refl _)) (R.mul_respects R.sin_piHalf
      (R.sin_arcsin x h))) ?_)
  generalize R.cos (R.arcsin x h) = c
  exact RE.eqv [c, x] (e1 := .add (.mul (.const 0) (.var 0)) (.mul (.const 1) (.var 1)))
    (e2 := .var 1) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring

/-- `sin (arccos x) = √(1 − x²)`. -/
theorem R.sin_arccos (x : R) (h : R.PosBound (R.ofQ 1 + -(x * x))) :
    R.Eqv (R.sin (R.arccos x h)) (R.sqrtP _ h) := by
  refine R.eqv_trans (R.sin_sub _ _) (R.eqv_trans (R.add_respects
    (R.mul_respects R.sin_piHalf (R.cos_arcsin x h)) (R.neg_respects (R.mul_respects
      R.cos_piHalf (R.eqv_refl _)))) ?_)
  generalize R.sin (R.arcsin x h) = sn
  generalize R.sqrtP _ h = s
  exact RE.eqv [sn, s] (e1 := .add (.mul (.const 1) (.var 1)) (.neg (.mul (.const 0) (.var 0))))
    (e2 := .var 1) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring

/-! ## `arcsin (sin y) = y` -/

/-- **`arcsin (sin y) = y`** for `cos y > 0`, `|y| ≤ 2`. -/
theorem R.arcsin_sin {y : R} (hy : R.Le (R.abs y) (R.ofQ (mq 2))) (hc : R.PosBound (R.cos y))
    (h : R.PosBound (R.ofQ 1 + -(R.sin y * R.sin y))) : R.Eqv (R.arcsin (R.sin y) h) y := by
  have sc : R.Eqv (R.sqrtP _ h) (R.cos y) :=
    R.sqrtP_of_sq h hc.nonneg (R.eqv_trans (R.add_respects (R.eqv_symm (R.pyth y))
      (R.eqv_refl _)) (RE.eqv [R.sin y * R.sin y, R.cos y * R.cos y]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qring))
  have inv : R.Eqv (R.inv (R.sqrtP _ h) (R.sqrtP_pos _ h)) (R.inv (R.cos y) hc) :=
    R.eqv_inv_of_mul_eqv_one (R.eqv_trans (R.mul_respects (R.eqv_symm sc) (R.eqv_refl _))
      (R.mul_inv _ _)) hc
  exact R.eqv_trans (R.arctan_respects (R.mul_respects (R.eqv_refl _) inv)) (R.arctan_tan hy hc)

end TDLean.Constructive
