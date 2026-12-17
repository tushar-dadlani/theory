/-
  TDLean.Constructive.CxRealPow -- **complex powers of a real variable**, `(n + τ)^{−w}`.

  * `‖eᶻ‖ ≤ 2 e^{Re z}` (`Cx.norm_exp_le2`), and **`exp` has the derivative `exp`** on every
    bounded disk, with an explicit modulus (`Cx.exp_hasDerivOnD`).
  * For `n ≥ 3` and `τ ∈ [−1, 1]`, `L(τ) = log(n + τ)` (clamped to `[−2, 2]` so that it is total
    and bounded) has the derivative `1/(n + τ)` (`Cx.lg_hasDeriv`), and
    **`P_w(τ) = (n + τ)^{−w} = exp(−w L(τ))`** has the derivative `−w P_w(τ)/(n + τ)`
    (`Cx.upow_hasDerivR`); at `τ = 0, 1` it is `n^{−w}`, `(n+1)^{−w}` (`Cx.upow_zero`,
    `Cx.upow_one`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNewmanKernel
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`‖eᶻ‖ ≤ 2 e^{Re z}`.** -/
theorem norm_exp_le2 (z : Cx) : R.Le (norm (exp z)) (R.ofQ (mq 2) * R.exp z.re) := by
  change R.Le (R.abs (R.exp z.re * R.cos z.im) + R.abs (R.exp z.re * R.sin z.im)) _
  have h0 := R.exp_nonneg z.re
  refine R.le_trans (R.add_le_add (R.abs_mul_le_self h0 (R.abs_cos_le_one _))
    (R.abs_mul_le_self h0 (R.abs_sin_le_one _))) (R.le_of_eqv (RE.eqv [R.exp z.re]
      (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qr2))

/-- `e^B` as a natural bound. -/
abbrev eB (B : Nat) : Nat := R.bound (R.exp (R.ofQ (mq B)))

theorem norm_exp_ball {B : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (mq B))) :
    R.Le (norm (exp z)) (R.ofQ (mq (2 * eB B))) :=
  R.le_trans (norm_exp_le2 z) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg 2) (R.le_trans
    (R.exp_mono (R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le z) hz)))
    (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq 2)) (.const (mq (eB B)))) (e2 := .const (mq (2 * eB B)))
      fun v => by qr2)))

theorem exprem_alg (z h : Cx) :
    Eqv (exp z * exp h + -exp z + -(exp z * h)) (exp z * (exp h + -(ofR (R.ofQ 1) + h))) :=
  ⟨RE.eqv [(exp z).re, (exp z).im, (exp h).re, (exp h).im, h.re, h.im]
    (e1 := .add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (.neg (.var 0))) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
    (e2 := .add (.mul (.var 0) (.add (.var 2) (.neg (.add (.const 1) (.var 4)))))
      (.neg (.mul (.var 1) (.add (.var 3) (.neg (.add (.const 0) (.var 5))))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring,
   RE.eqv [(exp z).re, (exp z).im, (exp h).re, (exp h).im, h.re, h.im]
    (e1 := .add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
      (.neg (.var 1))) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
    (e2 := .add (.mul (.var 0) (.add (.var 3) (.neg (.add (.const 0) (.var 5)))))
      (.mul (.var 1) (.add (.var 2) (.neg (.add (.const 1) (.var 4)))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring⟩

/-- The constant of the `exp` remainder on the disk of radius `B`. -/
abbrev expC (B : Nat) : Nat := 2 * eB B * eB 1

/-- **`exp` has the derivative `exp`** on `‖z‖ ≤ B`. -/
theorem exp_hasDerivOnD (B : Nat) :
    HasDerivOnD (fun z => R.Le (norm z) (R.ofQ (mq B))) (fun z _ => exp z) (fun z _ => exp z)
      (fun k => expC B * (k + 1)) := by
  intro k z h hz _ hh
  have hn := norm_nonneg h
  have h1 : R.Le (norm h) (R.ofQ (mq 1)) :=
    R.le_trans hh (R.ofQ_le (Q.le_trans (invSucc_le_one _) (by unfold Q.Le mq ofInt; decide)))
  have hr := exp_rem_sharp h
  have hE1 : R.Le (R.exp (norm h)) (R.ofQ (mq (eB 1))) :=
    R.le_trans (R.exp_mono h1) (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _))
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (add_respects
    (exp_add z h) (eqv_refl _)) (eqv_refl _)) (exprem_alg z h))) (R.le_trans (norm_mul_le _ _)
      (R.le_trans (rmul_le2 (norm_exp_ball hz) (R.le_trans hr (R.mul_le_mul_left'
        (R.mul_self_nonneg _) hE1)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) ?_))
  have hsq : R.Le (norm h * norm h) (R.ofQ (invSucc (expC B * (k + 1))) * norm h) :=
    R.mul_le_mul_nonneg hh hn
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_nonneg hsq
    (R.ofQ_le (ofInt_nonneg _)))) ?_
  generalize norm h = η at hn ⊢
  exact R.le_trans (R.le_of_eqv (RE.eqv [η]
    (e1 := .mul (.const (mq (2 * eB B))) (.mul (.mul (.const (invSucc (expC B * (k + 1))))
      (.var 0)) (.const (mq (eB 1)))))
    (e2 := .mul (.const (ofInt ((expC B : Nat) : Int) * invSucc (expC B * (k + 1)))) (.var 0))
    fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)))
    (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))) hn)

/-! ## `log(n + τ)` -/

/-- `n + τ`, `n = m + 1`, with `τ` clamped to `[−2, 2]`. -/
abbrev uarg (m : Nat) (τ : R) : R := R.ofQ (mq (m + 1)) + R.clampQ (-mq 2) (mq 2) τ

/-- `log(n + τ)`. -/
abbrev lg (m : Nat) (τ : R) : R := R.logC 0 (uarg m τ)

theorem clamp2_eqv {x : R} (h : R.Le (R.abs x) (R.ofQ (mq 2))) :
    R.Eqv (R.clampQ (-mq 2) (mq 2) x) x :=
  R.clampQ_eqv (R.neg_le_of_abs_le h) (R.le_trans (R.le_abs_self' x) h)

theorem uarg_ge {m : Nat} (hm : 2 ≤ m) (τ : R) : R.Le (R.ofQ (invSucc 0)) (uarg m τ) :=
  R.le_trans (R.ofQ_le (show Q.Le (invSucc 0) (mq (m + 1) + -mq 2) by
    unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast
    omega)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (m + 1) + -mq 2))
      (e2 := .add (.const (mq (m + 1))) (.const (-mq 2))) fun _ => Q.eqv_refl _))
      (R.add_le_add (R.le_refl _) (R.clampQ_lo _ _ τ)))

theorem uarg_abs (m : Nat) (τ : R) : R.Le (R.abs (uarg m τ)) (R.ofQ (mq (m + 3))) := by
  have h1 := R.clampQ_lo (-mq 2) (mq 2) τ
  have h2 := R.clampQ_hi (show Q.Le (-mq 2) (mq 2) by unfold Q.Le mq ofInt; decide) τ
  refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv
    (R.ofQ_eqv (Q.abs_of_nonneg (ofInt_nonneg _)))) (R.abs_le_of_both h2 (R.le_trans
      (R.neg_le_neg h1) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-mq 2)))
        (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide)))))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (m + 1))) (.const (mq 2)))
        (e2 := .const (mq (m + 3))) fun v => by qr2)))

/-- The modulus of `log` on `|x| ≤ m + 3`. -/
abbrev lgω (m : Nat) (k : Nat) : Nat :=
  lG 0 (m + 3) * (_root_.TDLean.Constructive.dC (2 * lA 0 (m + 3)) *
    _root_.TDLean.Constructive.dC (2 * lA 0 (m + 3)) * (lK 0 (m + 3) k + 1) + 1)

/-- **`log(n + τ)' = 1/(n + τ)`** on `|τ| ≤ 1`. -/
theorem lg_rem {m : Nat} (hm : 2 ≤ m) (k : Nat) {x h : R} (hx : R.Le (R.abs x) (R.ofQ (mq 1)))
    (hh : R.Le (R.abs h) (R.ofQ (mq 1))) (hs : R.Le (R.abs h) (R.ofQ (invSucc (lgω m k)))) :
    R.Le (R.abs (lg m (x + h) + -lg m x + -(R.invC 0 (uarg m x) * h)))
      (R.ofQ (invSucc k) * R.abs h) := by
  have hx2 : R.Le (R.abs x) (R.ofQ (mq 2)) :=
    R.le_trans hx (R.ofQ_le (by unfold Q.Le mq ofInt; decide))
  have hxh2 : R.Le (R.abs (x + h)) (R.ofQ (mq 2)) :=
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx hh) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq 1)) (.const (mq 1))) (e2 := .const (mq 2)) fun v => by qr2)))
  have e0 : R.Eqv (uarg m x) (R.ofQ (mq (m + 1)) + x) :=
    R.add_respects (R.eqv_refl _) (clamp2_eqv hx2)
  have e1 : R.Eqv (uarg m (x + h)) ((R.ofQ (mq (m + 1)) + x) + h) :=
    R.eqv_trans (R.add_respects (R.eqv_refl _) (clamp2_eqv hxh2)) (RE.eqv [x, h]
      (e1 := .add (.const (mq (m + 1))) (.add (.var 0) (.var 1)))
      (e2 := .add (.add (.const (mq (m + 1))) (.var 0)) (.var 1)) fun v => by qring)
  have hX : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (m + 1)) + x) :=
    R.le_trans (uarg_ge hm x) (R.le_of_eqv e0)
  have hXh : R.Le (R.ofQ (invSucc 0)) ((R.ofQ (mq (m + 1)) + x) + h) :=
    R.le_trans (uarg_ge hm (x + h)) (R.le_of_eqv e1)
  have hXa : R.Le (R.abs (R.ofQ (mq (m + 1)) + x)) (R.ofQ (mq (m + 3))) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_symm e0))) (uarg_abs m x)
  have hhM : R.Le (R.abs h) (R.ofQ (mq (m + 3))) :=
    R.le_trans hh (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (by omega))))
  have d := R.log_hasDeriv 0 (m + 3) k _ h hX hXh hXa hhM hs
  refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.add_respects
    (R.logC_respects 0 e1) (R.neg_respects (R.logC_respects 0 e0)))
    (R.neg_respects (R.mul_respects (R.invC0_respects e0) (R.eqv_refl _))))) d

/-! ## `(n + τ)^{−w}` -/

/-- `−w log(n + τ)`. -/
abbrev gam (w : Cx) (m : Nat) (τ : R) : Cx := -(w * ofR (lg m τ))

/-- Its derivative `−w/(n + τ)`. -/
abbrev gam' (w : Cx) (m : Nat) (τ : R) : Cx := -(w * ofR (R.invC 0 (uarg m τ)))

/-- **`(n + τ)^{−w}`.** -/
def upow (w : Cx) (m : Nat) (τ : R) : Cx := exp (gam w m τ)

theorem gam_alg (w : Cx) (a b c h : R) :
    Eqv (-(w * ofR a) + -(-(w * ofR b)) + -((-(w * ofR c)) * ofR h))
      (-(w * ofR (a + -b + -(c * h)))) :=
  ⟨RE.eqv [w.re, w.im, a, b, c, h]
    (e1 := .add (.add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
      (.neg (.neg (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.const 0)))))))
      (.neg (.add (.mul (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.const 0)))))
        (.var 5)) (.neg (.mul (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 4))))
          (.const 0))))))
    (e2 := .neg (.add (.mul (.var 0) (.add (.add (.var 2) (.neg (.var 3)))
      (.neg (.mul (.var 4) (.var 5))))) (.neg (.mul (.var 1) (.const 0))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
   RE.eqv [w.re, w.im, a, b, c, h]
    (e1 := .add (.add (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))))
      (.neg (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 3))))))
      (.neg (.add (.mul (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.const 0)))))
        (.const 0)) (.mul (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 4))))
          (.var 5)))))
    (e2 := .neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.add (.var 2)
      (.neg (.var 3))) (.neg (.mul (.var 4) (.var 5))))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem norm_wofR (w : Cx) (a : R) : R.Le (norm (w * ofR a)) (R.ofQ (mq (cxM w)) * R.abs a) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (norm_le_cxM w) (norm_nonneg _))
    (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (norm_ofR a))))

/-- **`(−w log(n + τ))' = −w/(n + τ)`** on `|τ| ≤ 1`. -/
theorem gam_hasDerivR (w : Cx) {m : Nat} (hm : 2 ≤ m) :
    HasDerivR (gam w m) (gam' w m) (fun k => lgω m (cxM w * (k + 1))) := by
  intro k x h hx hh hs
  have d := lg_rem hm (cxM w * (k + 1)) hx hh hs
  refine R.le_of_eqv_of_le (norm_respects (gam_alg w _ _ _ _)) (R.le_of_eqv_of_le (norm_neg _)
    (R.le_trans (norm_wofR w _) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) d) ?_)))
  have ha := R.abs_nonneg h
  generalize R.abs h = n at ha ⊢
  exact R.le_trans (R.le_of_eqv (RE.eqv [n]
    (e1 := .mul (.const (mq (cxM w))) (.mul (.const (invSucc (cxM w * (k + 1)))) (.var 0)))
    (e2 := .mul (.const (ofInt ((cxM w : Nat) : Int) * invSucc (cxM w * (k + 1)))) (.var 0))
    fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)))
    (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))) ha)

/-- The bound of `‖−w log(n + τ)‖`. -/
abbrev gamB (w : Cx) (m : Nat) : Nat := cxM w * lgA (m + 3 + 5) 0

theorem gam_bd (w : Cx) (m : Nat) (τ : R) : R.Le (norm (gam w m τ)) (R.ofQ (mq (gamB w m))) :=
  R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_wofR w _) (R.le_trans (R.mul_le_mul_ofQ
    (ofInt_nonneg _) (R.logC_bound 0 (m + 3) (uarg_abs m τ))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (cxM w))) (.const (mq (lgA (m + 3 + 5) 0))))
      (e2 := .const (mq (gamB w m))) fun v => by qr2))))

theorem gam'_bd (w : Cx) (m : Nat) (τ : R) : R.Le (norm (gam' w m τ)) (R.ofQ (mq (cxM w))) :=
  R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_wofR w _) (R.le_trans (R.mul_le_mul_ofQ
    (ofInt_nonneg _) (R.invC_bound 0 _)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (cxM w))) (.const (mq (0 + 1)))) (e2 := .const (mq (cxM w)))
      fun v => by qr2))))

/-- **`((n + τ)^{−w})' = (n + τ)^{−w} · (−w/(n + τ))`** on `|τ| ≤ 1`. -/
theorem upow_hasDerivR (w : Cx) {m : Nat} (hm : 2 ≤ m) :
    ∃ ω, HasDerivR (upow w m) (fun τ => upow w m τ * gam' w m τ) ω :=
  ⟨_, chainR (D := fun z => R.Le (norm z) (R.ofQ (mq (gamB w m))))
    (fun h ha => R.le_of_eqv_of_le (norm_respects (eqv_symm h)) ha) (exp_hasDerivOnD _)
    (fun h => exp_respects h) (gam_hasDerivR w hm) (fun t => gam_bd w m t)
    (fun t _ => gam'_bd w m t) (fun t => norm_exp_ball (gam_bd w m t))⟩

theorem ofR_respects' {a b : R} (h : R.Eqv a b) : Eqv (ofR a) (ofR b) := ⟨h, R.eqv_refl _⟩

theorem upow_respects (w : Cx) (m : Nat) {x y : R} (h : R.Eqv x y) :
    Eqv (upow w m x) (upow w m y) := by
  unfold upow
  have e : R.Eqv (lg m x) (lg m y) :=
    R.logC_respects 0 (R.add_respects (R.eqv_refl _) (R.clampQ_respects _ _ h))
  exact exp_respects (neg_respects (mul_respects (eqv_refl w) (ofR_respects' e)))

theorem upow_wrespects {w w' : Cx} (h : Eqv w w') (m : Nat) (x : R) :
    Eqv (upow w m x) (upow w' m x) :=
  exp_respects (neg_respects (mul_respects h (eqv_refl _)))

/-- `log(n + τ)` at an integer point is `lnat`. -/
theorem lg_nat {m : Nat} (hm : 2 ≤ m) {x : R} {k : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq 2)))
    (hk : R.Eqv (R.ofQ (mq (m + 1)) + x) (R.ofQ (mq (k + 1)))) : R.Eqv (lg m x) (R.lnat k) :=
  R.log_respects (R.clampPB 0 (uarg m x)) (R.natPB k) (R.eqv_trans (R.clamp_eqv (uarg_ge hm x))
    (R.eqv_trans (R.add_respects (R.eqv_refl _) (clamp2_eqv hx)) hk))

/-- **`P_w(0) = n^{−w}`** (`npow w m = (m+1)^{−w}`). -/
theorem upow_zero (w : Cx) {m : Nat} (hm : 2 ≤ m) : Eqv (upow w m (R.ofQ 0)) (npow w m) := by
  unfold upow npow
  have e : R.Eqv (lg m (R.ofQ 0)) (R.lnat m) := lg_nat hm (R.ofQ_le (by
    unfold Q.Le mq ofInt; decide)) (RE.eqv [] (e1 := .add (.const (mq (m + 1))) (.const 0))
      (e2 := .const (mq (m + 1))) fun v => by qr2)
  exact exp_respects (neg_respects (mul_respects (eqv_refl w) (ofR_respects' e)))

/-- **`P_w(1) = (n+1)^{−w}`.** -/
theorem upow_one (w : Cx) {m : Nat} (hm : 2 ≤ m) : Eqv (upow w m (R.ofQ 1)) (npow w (m + 1)) := by
  unfold upow npow
  have e : R.Eqv (lg m (R.ofQ 1)) (R.lnat (m + 1)) := lg_nat hm (R.ofQ_le (by
    unfold Q.Le mq ofInt; decide)) (RE.eqv [] (e1 := .add (.const (mq (m + 1))) (.const 1))
      (e2 := .const (mq (m + 1 + 1))) fun v => by qr2)
  exact exp_respects (neg_respects (mul_respects (eqv_refl w) (ofR_respects' e)))

/-! ## Derivative rules along the reals -/

theorem hasDerivR_congr {G g g' : R → Cx} {ω : Nat → Nat} (h : HasDerivR G g ω)
    (e : ∀ t, Eqv (g t) (g' t)) : HasDerivR G g' ω :=
  fun k x hx' hx hh hs => R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _)
    (neg_respects (mul_respects (eqv_symm (e x)) (eqv_refl _))))) (h k x hx' hx hh hs)

theorem hasDerivR_add {G1 G2 g1 g2 : R → Cx} {ω1 ω2 : Nat → Nat} (h1 : HasDerivR G1 g1 ω1)
    (h2 : HasDerivR G2 g2 ω2) :
    HasDerivR (fun t => G1 t + G2 t) (fun t => g1 t + g2 t)
      (fun k => ω1 (2 * k + 1) + ω2 (2 * k + 1)) := by
  intro k x h hx hh hs
  have e1 := h1 (2 * k + 1) x h hx hh (R.le_trans hs (R.ofQ_le (invSucc_anti
    (Nat.le_add_right _ _))))
  have e2 := h2 (2 * k + 1) x h hx hh (R.le_trans hs (R.ofQ_le (invSucc_anti
    (Nat.le_add_left _ _))))
  refine R.le_of_eqv_of_le (norm_respects (addr_alg _ _ _ _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add e1 e2) (R.le_of_eqv ?_)))
  exact RE.eqv [R.abs h] (e1 := .add (.mul (.const (invSucc (2 * k + 1))) (.var 0))
    (.mul (.const (invSucc (2 * k + 1))) (.var 0))) (e2 := .mul (.const (invSucc k)) (.var 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring)

theorem cmulr_alg (c A1 A0 g h : Cx) :
    Eqv (c * A1 + -(c * A0) + -((c * g) * h)) (c * (A1 + -A0 + -(g * h))) :=
  ⟨RE.eqv [c.re, c.im, A1.re, A1.im, A0.re, A0.im, g.re, g.im, h.re, h.im]
    (e1 := .add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
      (.neg (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 8))
        (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 9))))))
    (e2 := .add (.mul (.var 0) (.add (.add (.var 2) (.neg (.var 4))) (.neg (.add (.mul (.var 6)
      (.var 8)) (.neg (.mul (.var 7) (.var 9))))))) (.neg (.mul (.var 1) (.add (.add (.var 3)
        (.neg (.var 5))) (.neg (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))))))
    fun v => by qring,
   RE.eqv [c.re, c.im, A1.re, A1.im, A0.re, A0.im, g.re, g.im, h.re, h.im]
    (e1 := .add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
      (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
      (.neg (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 9))
        (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 8)))))
    (e2 := .add (.mul (.var 0) (.add (.add (.var 3) (.neg (.var 5))) (.neg (.add (.mul (.var 6)
      (.var 9)) (.mul (.var 7) (.var 8)))))) (.mul (.var 1) (.add (.add (.var 2) (.neg (.var 4)))
        (.neg (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))))))
    fun v => by qring⟩

theorem hasDerivR_cmul (c : Cx) {G g : R → Cx} {ω : Nat → Nat} (h : HasDerivR G g ω) :
    HasDerivR (fun t => c * G t) (fun t => c * g t) (fun k => ω (cxM c * (k + 1))) := by
  intro k x hx' hx hh hs
  have e := h (cxM c * (k + 1)) x hx' hx hh hs
  refine R.le_of_eqv_of_le (norm_respects (cmulr_alg _ _ _ _ _)) (R.le_trans (norm_mul_le_of
    (norm_le_cxM c)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) e) ?_))
  have ha := R.abs_nonneg hx'
  generalize R.abs hx' = n at ha ⊢
  exact R.le_trans (R.le_of_eqv (RE.eqv [n]
    (e1 := .mul (.const (mq (cxM c))) (.mul (.const (invSucc (cxM c * (k + 1)))) (.var 0)))
    (e2 := .mul (.const (ofInt ((cxM c : Nat) : Int) * invSucc (cxM c * (k + 1)))) (.var 0))
    fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)))
    (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))) ha)

/-! ## `(n + τ) · (n + τ)^{−w−1} = (n + τ)^{−w}` -/

theorem R.inv_unique' {x a b : R} (ha : R.Eqv (x * a) (R.ofQ 1)) (hb : R.Eqv (x * b) (R.ofQ 1)) :
    R.Eqv a b :=
  R.eqv_trans (RE.eqv [a] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qr2)
    (R.eqv_trans (R.mul_respects (R.eqv_refl a) (R.eqv_symm hb)) (R.eqv_trans
      (RE.eqv [x, a, b] (e1 := .mul (.var 1) (.mul (.var 0) (.var 2)))
        (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qring)
      (R.eqv_trans (R.mul_respects ha (R.eqv_refl b)) (RE.eqv [b]
        (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qr2))))

theorem uarg_eL {m : Nat} (hm : 2 ≤ m) (τ : R) :
    R.Eqv (uarg m τ * R.exp (-lg m τ)) (R.ofQ 1) :=
  R.eqv_trans (R.mul_respects (R.eqv_symm (R.eqv_trans (R.exp_log _ _) (R.clamp_eqv
    (uarg_ge hm τ)))) (R.eqv_refl _)) (R.exp_mul_exp_neg _)

/-- `1/(n + τ) = e^{−log(n + τ)}`. -/
theorem invC_eL {m : Nat} (hm : 2 ≤ m) (τ : R) :
    R.Eqv (R.invC 0 (uarg m τ)) (R.exp (-lg m τ)) :=
  R.inv_unique' (R.eqv_trans (R.mul_respects (R.eqv_symm (R.clamp_eqv (uarg_ge hm τ)))
    (R.eqv_refl _)) (R.mul_inv _ _)) (uarg_eL hm τ)

theorem exp_negofR (L : R) : Eqv (exp (-ofR L)) (ofR (R.exp (-L))) :=
  ⟨R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.cos_respects (RE.eqv []
    (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide)) R.cos_zero)) (RE.eqv [R.exp (-L)]
        (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qr2),
   R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.sin_respects (RE.eqv []
    (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide)) R.sin_zero)) (RE.eqv [R.exp (-L)]
        (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by qr2)⟩

theorem succ_alg (w X : Cx) : Eqv (-((w + ofR (R.ofQ 1)) * X)) (-(w * X) + -X) :=
  ⟨RE.eqv [w.re, w.im, X.re, X.im]
    (e1 := .neg (.add (.mul (.add (.var 0) (.const 1)) (.var 2))
      (.neg (.mul (.add (.var 1) (.const 0)) (.var 3)))))
    (e2 := .add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))
      (.neg (.var 2))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring,
   RE.eqv [w.re, w.im, X.re, X.im]
    (e1 := .neg (.add (.mul (.add (.var 0) (.const 1)) (.var 3))
      (.mul (.add (.var 1) (.const 0)) (.var 2))))
    (e2 := .add (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))
      (.neg (.var 3))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring⟩

/-- **`(n + τ)^{−(w+1)} = (n + τ)^{−w} · e^{−log(n + τ)}`.** -/
theorem upow_succ (w : Cx) (m : Nat) (τ : R) :
    Eqv (upow (w + ofR (R.ofQ 1)) m τ) (upow w m τ * ofR (R.exp (-lg m τ))) := by
  unfold upow
  exact eqv_trans (exp_respects (succ_alg w _)) (eqv_trans (exp_add _ _)
    (mul_respects (eqv_refl _) (exp_negofR _)))

theorem ofRmul_alg (u E : R) (P : Cx) :
    Eqv (ofR u * (P * ofR E)) (P * ofR (u * E)) :=
  ⟨RE.eqv [u, E, P.re, P.im]
    (e1 := .add (.mul (.var 0) (.add (.mul (.var 2) (.var 1)) (.neg (.mul (.var 3) (.const 0)))))
      (.neg (.mul (.const 0) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.var 1))))))
    (e2 := .add (.mul (.var 2) (.mul (.var 0) (.var 1))) (.neg (.mul (.var 3) (.const 0))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
   RE.eqv [u, E, P.re, P.im]
    (e1 := .add (.mul (.var 0) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.var 1))))
      (.mul (.const 0) (.add (.mul (.var 2) (.var 1)) (.neg (.mul (.var 3) (.const 0))))))
    (e2 := .add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.mul (.var 0) (.var 1))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

/-- **`(n + τ) · (n + τ)^{−(w+1)} = (n + τ)^{−w}`.** -/
theorem upow_mul_u (w : Cx) {m : Nat} (hm : 2 ≤ m) (τ : R) :
    Eqv (ofR (uarg m τ) * upow (w + ofR (R.ofQ 1)) m τ) (upow w m τ) :=
  eqv_trans (mul_respects (eqv_refl _) (upow_succ w m τ)) (eqv_trans (ofRmul_alg _ _ _)
    (eqv_trans (mul_respects (eqv_refl _) (ofR_respects' (uarg_eL hm τ))) (mul_one_eqv _)))

theorem dneg_alg (P w E : Cx) : Eqv (P * -(w * E)) (-(w * (P * E))) :=
  ⟨RE.eqv [P.re, P.im, w.re, w.im, E.re, E.im]
    (e1 := .add (.mul (.var 0) (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3)
      (.var 5)))))) (.neg (.mul (.var 1) (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3)
      (.var 4)))))))
    (e2 := .neg (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1)
      (.var 5))))) (.neg (.mul (.var 3) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1)
      (.var 4))))))) fun v => by qring,
   RE.eqv [P.re, P.im, w.re, w.im, E.re, E.im]
    (e1 := .add (.mul (.var 0) (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))
      (.mul (.var 1) (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
    (e2 := .neg (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))
      (.mul (.var 3) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
    fun v => by qring⟩

/-- **`((n + τ)^{−w})' = −w (n + τ)^{−(w+1)}`.** -/
theorem upow_deriv_eq (w : Cx) {m : Nat} (hm : 2 ≤ m) (τ : R) :
    Eqv (upow w m τ * gam' w m τ) (-(w * upow (w + ofR (R.ofQ 1)) m τ)) :=
  eqv_trans (dneg_alg _ _ _) (neg_respects (mul_respects (eqv_refl _) (eqv_trans
    (mul_respects (eqv_refl _) (ofR_respects' (invC_eL hm τ))) (eqv_symm (upow_succ w m τ)))))

end Cx

end TDLean.Constructive
