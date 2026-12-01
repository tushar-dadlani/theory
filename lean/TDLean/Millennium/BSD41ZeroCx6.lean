/-
  TDLean.Millennium.BSD41ZeroCx6 -- **the Eichler integral `R(w)` of `32a2` is holomorphic on `Re w ≥ 1/(k+1)`**,
  choice-free.

  The terms `tₘ(w) = a(m+1)/(m+1) e^{−Λₘ w}` (`Λₘ = π(m+1)/2`) have derivatives `−Λₘ tₘ(w)` bounded by
  `54B(k+1)³(m+1)^{−2}` and second-order remainders bounded by `‖h‖²·8192B(k+1)⁴(m+1)^{−2}` for `‖h‖ ≤ 1/(2(k+1))`
  (`rtZ41_rem`, from `exp_rem_sharp` and `e^{−y}y⁴ ≤ 256`). Term-by-term differentiation (`series_hasDeriv`)
  gives **`RZ41_hasDeriv`**: `R` (clamped at `1/(k+1)`) has the derivative `R′ = Σ −Λₘ tₘ` on `Re w ≥ 1/(k+1)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41ZeroCx1

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## Real estimates -/

theorem LamZ41_le (m : Nat) : R.Le (LamZ41 m) (R.ofQ (mq (2 * (m + 1)))) := by
  refine R.le_trans (R.mul_le_mul_nonneg R.pi_le_four (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
    (invSucc_nonneg 1)))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const 4) (.const (mq (m + 1) * invSucc 1))) (e2 := .const (mq (2 * (m + 1))))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
      show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; push_cast; ring

/-- `e^{−y}y⁴ ≤ 256` for `y ≥ 0`. -/
theorem exp_neg_four {y : R} (hy : R.Le (R.ofQ 0) y) : R.Le (R.exp (-y) * (y * y * (y * y))) (R.ofQ 256) := by
  have hh : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * y) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) hy
  have h1 := exp_neg_sq hh
  have h0 : R.Le (R.ofQ 0) (R.exp (-(R.ofQ (invSucc 1) * y)) * (R.ofQ (invSucc 1) * y * (R.ofQ (invSucc 1) * y))) :=
    R.mul_nonneg (R.exp_nonneg _) (R.mul_self_nonneg _)
  have h2 := rmul_le2 h1 h1 (R.ofQ_le (show Q.Le 0 4 by unfold Q.Le; decide)) h0
  have e : R.Eqv (R.exp (-y)) (R.exp (-(R.ofQ (invSucc 1) * y)) * R.exp (-(R.ofQ (invSucc 1) * y))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [y] (e1 := .neg (.var 0)) (e2 := .add (.neg (.mul (.const (invSucc 1)) (.var 0)))
      (.neg (.mul (.const (invSucc 1)) (.var 0)))) fun v => by simp only [RE.ev]; qeq)) (R.exp_add _ _)
  refine R.le_trans (R.le_of_eqv (R.mul_respects e (R.eqv_refl _))) (R.le_trans (R.le_of_eqv ?_)
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 16)) h2) (R.le_of_eqv ?_)))
  · exact RE.eqv [R.exp (-(R.ofQ (invSucc 1) * y)), y]
      (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.mul (.var 1) (.var 1)) (.mul (.var 1) (.var 1))))
      (e2 := .mul (.const (mq 16)) (.mul (.mul (.var 0) (.mul (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const (invSucc 1)) (.var 1))))
        (.mul (.var 0) (.mul (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const (invSucc 1)) (.var 1))))))
      fun v => by simp only [RE.ev]; qeq
  · exact RE.eqv [] (e1 := .mul (.const (mq 16)) (.mul (.const 4) (.const 4))) (e2 := .const 256) fun v => by
      simp only [RE.ev]; decide

/-- Multiplying by `y^p/y₀^p ≥ 1`: `e^{−y}y^q ≤ (e^{−y}y^{q+p}) / y₀^p` for `y ≥ y₀ > 0`, here with the factor
  `X ≥ 1` given explicitly. -/
theorem le_mul_ge_one {A X : R} (hA : R.Le (R.ofQ 0) A) (hX : R.Le (R.ofQ 1) X) : R.Le A (A * X) :=
  R.le_trans (R.le_of_eqv (RE.eqv [A] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by
    simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num, mul_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; ring)) (R.mul_le_mul_left' hA hX)

/-- `y ≥ y₀ = (m+1)/(K+1)` gives `y·y·((K+1)/(m+1))² ≥ 1`. -/
theorem sq_ratio_ge (m K : Nat) {y : R} (hy : R.Le (R.ofQ (mq (m + 1) * invSucc K)) y) :
    R.Le (R.ofQ 1) (y * y * R.ofQ (mq ((K + 1) * (K + 1)) * (invSucc m * invSucc m))) := by
  have h0 : Q.Le 0 (mq (m + 1) * invSucc K) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hsq := rmul_le2 hy hy (R.le_trans (R.ofQ_le h0) hy) (R.ofQ_le h0)
  have hc : Q.Le 0 (mq ((K + 1) * (K + 1)) * (invSucc m * invSucc m)) :=
    Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
  refine R.le_trans ?_ (R.mul_le_mul_nonneg hsq (R.ofQ_le hc))
  exact R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.mul (.const (mq (m + 1) * invSucc K))
    (.const (mq (m + 1) * invSucc K))) (.const (mq ((K + 1) * (K + 1)) * (invSucc m * invSucc m)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; ring)

theorem yZ41_ge (m k : Nat) : R.Le (R.ofQ (mq (m + 1) * invSucc k)) (LamZ41 m * R.ofQ (invSucc k)) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))) (R.mul_le_mul_nonneg (LamZ41_ge m)
    (R.ofQ_le (invSucc_nonneg k)))

theorem coefZ41_bd {a : Nat → Int} {B : Nat} (hc : CBd a B) (m : Nat) :
    R.Le (norm (ofZ (a (m + 1)) * ofR (R.ofQ (invSucc m)))) (R.ofQ (mq B)) := by
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (norm_ofZ_le hc m) (norm_ofRinv m)
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.mul (.const (mq B)) (.const (mq (m + 1)))) (.const (invSucc m)))
    (e2 := .const (mq B)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; ring

/-! ## The derivative terms -/

/-- The derivative `−Λₘ tₘ(w)` of a term. -/
abbrev rdZ41 (a : Nat → Int) (m : Nat) (w : Cx) : Cx := (-(ofR (LamZ41 m))) * rtZ41 a m w

theorem norm_LamZ41 (m : Nat) : R.Eqv (norm (-(ofR (LamZ41 m)))) (LamZ41 m) :=
  R.eqv_trans (norm_neg _) (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (LamZ41_nonneg m)))

theorem rtZ41_norm' {a : Nat → Int} {B : Nat} (hc : CBd a B) (m : Nat) (w : Cx) :
    R.Le (norm (rtZ41 a m w)) (R.ofQ (mq B) * (R.ofQ (mq 2) * R.exp (-(LamZ41 m * w.re)))) :=
  R.le_trans (norm_mul_le _ _) (rmul_le2 (coefZ41_bd hc m) (norm_expZ41 _ w) (R.ofQ_le (ofInt_nonneg _))
    (norm_nonneg _))

abbrev KdZ41 (B k : Nat) : Nat := 54 * B * ((k + 1) * (k + 1) * (k + 1))

/-- **The derivative terms**: `‖Λₘ tₘ(w)‖ ≤ 54B(k+1)³(m+1)^{−2}` on `Re w ≥ 1/(k+1)`. -/
theorem rdZ41_norm {a : Nat → Int} {B : Nat} (hc : CBd a B) (m k : Nat) {w : Cx}
    (hw : R.Le (R.ofQ (invSucc k)) w.re) :
    R.Le (norm (rdZ41 a m w)) (R.ofQ (mq (KdZ41 B k)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) := by
  have hy := yZ41_ge m k
  have hy0 : R.Le (R.ofQ 0) (LamZ41 m * R.ofQ (invSucc k)) :=
    R.mul_nonneg (LamZ41_nonneg m) (R.ofQ_le (invSucc_nonneg k))
  have hE : R.Le (R.exp (-(LamZ41 m * w.re))) (R.exp (-(LamZ41 m * R.ofQ (invSucc k)))) :=
    R.exp_mono (R.neg_le_neg (R.mul_le_mul_left' (LamZ41_nonneg m) hw))
  have hL : R.Eqv (LamZ41 m) ((LamZ41 m * R.ofQ (invSucc k)) * R.ofQ (mq (k + 1))) :=
    RE.eqv [LamZ41 m] (e1 := .var 0) (e2 := .mul (.mul (.var 0) (.const (invSucc k))) (.const (mq (k + 1))))
      fun v => by simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
        invSucc]; push_cast; ring
  have h1 : R.Le (norm (rdZ41 a m w)) (LamZ41 m * (R.ofQ (mq B) * (R.ofQ (mq 2) *
      R.exp (-(LamZ41 m * R.ofQ (invSucc k)))))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_of_eqv (norm_LamZ41 m)) (R.le_trans (rtZ41_norm' hc m w)
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hE)))
      (LamZ41_nonneg m) (norm_nonneg _))
  refine R.le_trans h1 (R.le_trans (R.le_of_eqv (R.mul_respects hL (R.eqv_refl _))) ?_)
  have hX := sq_ratio_ge m k hy
  have h3 := exp_neg_cube hy0
  generalize LamZ41 m * R.ofQ (invSucc k) = Y at hy0 hX h3 ⊢
  have hE0 := R.exp_nonneg (-Y)
  generalize R.exp (-Y) = E at hE0 h3 ⊢
  have hEY : R.Le (R.ofQ 0) (E * Y) := R.mul_nonneg hE0 hy0
  have h4 := le_mul_ge_one hEY hX
  have hc0 : Q.Le 0 (mq ((k + 1) * (k + 1)) * (invSucc m * invSucc m)) :=
    Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
  have h5 : R.Le (E * Y * (Y * Y * R.ofQ (mq ((k + 1) * (k + 1)) * (invSucc m * invSucc m))))
      (R.ofQ (mq ((k + 1) * (k + 1)) * (invSucc m * invSucc m)) * R.ofQ 27) :=
    R.le_trans (R.le_of_eqv (RE.eqv [E, Y] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 1) (.var 1))
      (.const (mq ((k + 1) * (k + 1)) * (invSucc m * invSucc m)))))
      (e2 := .mul (.const (mq ((k + 1) * (k + 1)) * (invSucc m * invSucc m))) (.mul (.var 0)
        (.mul (.mul (.var 1) (.var 1)) (.var 1)))) fun v => by qring)) (R.mul_le_mul_left' (R.ofQ_le hc0) h3)
  have h6 := R.mul_le_mul_left' (R.ofQ_le (show Q.Le 0 (mq (2 * B * (k + 1))) from ofInt_nonneg _))
    (R.le_trans h4 h5)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h6 (R.le_of_eqv ?_))
  · exact RE.eqv [E, Y] (e1 := .mul (.mul (.var 1) (.const (mq (k + 1)))) (.mul (.const (mq B))
      (.mul (.const (mq 2)) (.var 0)))) (e2 := .mul (.const (mq (2 * B * (k + 1)))) (.mul (.var 0) (.var 1)))
      fun v => by simp only [RE.ev]; generalize v 0 = x; generalize v 1 = y; unfold Q.Eqv; simp only [mul_num,
        mul_den, mq, ofInt]; push_cast; ring
  · refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rpow2 m)))
    exact RE.eqv [] (e1 := .mul (.const (mq (2 * B * (k + 1)))) (.mul (.const (mq ((k + 1) * (k + 1)) *
      (invSucc m * invSucc m))) (.const 27))) (e2 := .mul (.const (mq (KdZ41 B k))) (.mul (.const (invSucc m))
        (.const (invSucc m)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc KdZ41; simp only [mul_num, mul_den,
        show (27 : Q).num = 27 from rfl, show (27 : Q).den = 1 from rfl]; push_cast; ring

/-! ## The second-order remainder -/

abbrev K2Z41 (B k : Nat) : Nat := 8192 * B * ((k + 1) * (k + 1) * ((k + 1) * (k + 1)))

/-- The real estimate behind the remainder bound. -/
theorem remZ41_real (m k B : Nat) {L x η : R} (hL : R.Le (R.ofQ (mq (m + 1))) L) (hL0 : R.Le (R.ofQ 0) L)
    (hx : R.Le (R.ofQ (invSucc k)) x) (hη0 : R.Le (R.ofQ 0) η) (hη : R.Le η (R.ofQ (invSucc (2 * k + 1)))) :
    R.Le (R.ofQ (mq B) * (R.ofQ (mq 2) * R.exp (-(L * x))) * ((L * η) * (L * η) * R.exp (L * η)))
      ((η * η * R.ofQ (mq (K2Z41 B k))) * (R.ofQ (invSucc m) * R.ofQ (invSucc m))) := by
  have hEE : R.Le (R.exp (-(L * x)) * R.exp (L * η)) (R.exp (-(L * R.ofQ (invSucc (2 * k + 1))))) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_add _ _))) (R.exp_mono (R.le_trans (R.add_le_add
      (R.neg_le_neg (R.mul_le_mul_left' hL0 hx)) (R.mul_le_mul_left' hL0 hη)) (R.le_of_eqv ?_)))
    exact RE.eqv [L] (e1 := .add (.neg (.mul (.var 0) (.const (invSucc k)))) (.mul (.var 0) (.const (invSucc (2 * k + 1)))))
      (e2 := .neg (.mul (.var 0) (.const (invSucc (2 * k + 1))))) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          mul_num, mul_den, invSucc]; push_cast; ring
  have hL' : R.Eqv L ((L * R.ofQ (invSucc (2 * k + 1))) * R.ofQ (mq (2 * k + 1 + 1))) :=
    RE.eqv [L] (e1 := .var 0) (e2 := .mul (.mul (.var 0) (.const (invSucc (2 * k + 1)))) (.const (mq (2 * k + 1 + 1))))
      fun v => by simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
        invSucc]; push_cast; ring
  have hy : R.Le (R.ofQ (mq (m + 1) * invSucc (2 * k + 1))) (L * R.ofQ (invSucc (2 * k + 1))) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))) (R.mul_le_mul_nonneg hL (R.ofQ_le (invSucc_nonneg _)))
  have hy0 : R.Le (R.ofQ 0) (L * R.ofQ (invSucc (2 * k + 1))) := R.mul_nonneg hL0 (R.ofQ_le (invSucc_nonneg _))
  have hBη : R.Le (R.ofQ 0) (R.ofQ (mq (2 * B)) * (η * η)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_self_nonneg _)
  have s1 : R.Eqv (R.ofQ (mq B) * (R.ofQ (mq 2) * R.exp (-(L * x))) * ((L * η) * (L * η) * R.exp (L * η)))
      ((R.ofQ (mq (2 * B)) * (η * η)) * ((L * L) * (R.exp (-(L * x)) * R.exp (L * η)))) :=
    RE.eqv [R.exp (-(L * x)), R.exp (L * η), L, η]
      (e1 := .mul (.mul (.const (mq B)) (.mul (.const (mq 2)) (.var 0))) (.mul (.mul (.mul (.var 2) (.var 3))
        (.mul (.var 2) (.var 3))) (.var 1)))
      (e2 := .mul (.mul (.const (mq (2 * B))) (.mul (.var 3) (.var 3))) (.mul (.mul (.var 2) (.var 2))
        (.mul (.var 0) (.var 1)))) fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d
        unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; ring
  refine R.le_trans (R.le_of_eqv s1) (R.le_trans (R.mul_le_mul_left' hBη (R.mul_le_mul_left'
    (R.mul_self_nonneg L) hEE)) ?_)
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.mul_respects hL' hL')
    (R.eqv_refl _)))) ?_
  have hX := sq_ratio_ge m (2 * k + 1) hy
  have h4 := exp_neg_four hy0
  generalize L * R.ofQ (invSucc (2 * k + 1)) = Y at hX h4 hy0 ⊢
  have hE0 := R.exp_nonneg (-Y)
  generalize R.exp (-Y) = E at h4 hE0 ⊢
  have hc0 : Q.Le 0 (mq ((2 * k + 1 + 1) * (2 * k + 1 + 1)) * (invSucc m * invSucc m)) :=
    Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
  have h5 := le_mul_ge_one (R.mul_nonneg hE0 (R.mul_self_nonneg Y)) hX
  have h6 : R.Le (E * (Y * Y) * (Y * Y * R.ofQ (mq ((2 * k + 1 + 1) * (2 * k + 1 + 1)) * (invSucc m * invSucc m))))
      (R.ofQ (mq ((2 * k + 1 + 1) * (2 * k + 1 + 1)) * (invSucc m * invSucc m)) * R.ofQ 256) :=
    R.le_trans (R.le_of_eqv (RE.eqv [E, Y] (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.mul (.mul (.var 1) (.var 1))
      (.const (mq ((2 * k + 1 + 1) * (2 * k + 1 + 1)) * (invSucc m * invSucc m)))))
      (e2 := .mul (.const (mq ((2 * k + 1 + 1) * (2 * k + 1 + 1)) * (invSucc m * invSucc m))) (.mul (.var 0)
        (.mul (.mul (.var 1) (.var 1)) (.mul (.var 1) (.var 1))))) fun v => by qring)) (R.mul_le_mul_left' (R.ofQ_le hc0) h4)
  have h7 : R.Le ((Y * R.ofQ (mq (2 * k + 1 + 1))) * (Y * R.ofQ (mq (2 * k + 1 + 1))) * E)
      (R.ofQ (mq ((2 * k + 1 + 1) * (2 * k + 1 + 1))) * (R.ofQ (mq ((2 * k + 1 + 1) * (2 * k + 1 + 1)) *
        (invSucc m * invSucc m)) * R.ofQ 256)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [E, Y] (e1 := .mul (.mul (.mul (.var 1) (.const (mq (2 * k + 1 + 1))))
      (.mul (.var 1) (.const (mq (2 * k + 1 + 1))))) (.var 0))
      (e2 := .mul (.const (mq ((2 * k + 1 + 1) * (2 * k + 1 + 1)))) (.mul (.var 0) (.mul (.var 1) (.var 1))))
      fun v => by simp only [RE.ev]; generalize v 0 = x; generalize v 1 = y; unfold Q.Eqv; simp only [mul_num,
        mul_den, mq, ofInt]; push_cast; ring))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans h5 h6))
  refine R.le_trans (R.mul_le_mul_left' hBη h7) (R.le_of_eqv ?_)
  generalize η * η = H
  exact RE.eqv [H] (e1 := .mul (.mul (.const (mq (2 * B))) (.var 0)) (.mul (.const (mq ((2 * k + 1 + 1) * (2 * k + 1 + 1))))
      (.mul (.const (mq ((2 * k + 1 + 1) * (2 * k + 1 + 1)) * (invSucc m * invSucc m))) (.const 256))))
    (e2 := .mul (.mul (.var 0) (.const (mq (K2Z41 B k)))) (.mul (.const (invSucc m)) (.const (invSucc m)))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, K2Z41,
        show (256 : Q).num = 256 from rfl, show (256 : Q).den = 1 from rfl]; push_cast; ring

theorem rem_algZ41 (C E X L h : Cx) :
    Eqv ((C * E) * X + -(C * E) + -(((-L) * (C * E)) * h)) ((C * E) * (X + -(ofR (R.ofQ 1) + (-L) * h))) :=
  CE.eqv [C, E, X, L, h]
    (e1 := .add (.add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.neg (.mul (.var 0) (.var 1))))
      (.neg (.mul (.mul (.neg (.var 3)) (.mul (.var 0) (.var 1))) (.var 4))))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.add (.var 2) (.neg (.add (.const 1) (.mul (.neg (.var 3)) (.var 4))))))
    (fun v => by cering) (fun v => by cering)

theorem exp_shiftZ41 (L : R) (w h : Cx) :
    Eqv (exp (-(ofR L) * (w + h))) (exp (-(ofR L) * w) * exp (-(ofR L) * h)) :=
  eqv_trans (exp_respects (CE.eqv [ofR L, w, h] (e1 := .mul (.neg (.var 0)) (.add (.var 1) (.var 2)))
    (e2 := .add (.mul (.neg (.var 0)) (.var 1)) (.mul (.neg (.var 0)) (.var 2))) (fun v => by cering)
    (fun v => by cering))) (exp_add _ _)

/-- **The remainder of one term**: `≤ ‖h‖²·8192B(k+1)⁴(m+1)^{−2}` for `Re w ≥ 1/(k+1)`, `‖h‖ ≤ 1/(2k+2)`. -/
theorem rtZ41_rem {a : Nat → Int} {B : Nat} (hc : CBd a B) (m k : Nat) {w h : Cx}
    (hw : R.Le (R.ofQ (invSucc k)) w.re) (hh : R.Le (norm h) (R.ofQ (invSucc (2 * k + 1)))) :
    R.Le (norm (rtZ41 a m (w + h) + -rtZ41 a m w + -(rdZ41 a m w * h)))
      ((norm h * norm h * R.ofQ (mq (K2Z41 B k))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) := by
  have e1 : Eqv (rtZ41 a m (w + h)) ((ofZ (a (m + 1)) * ofR (R.ofQ (invSucc m)) * exp (-(ofR (LamZ41 m)) * w)) *
      exp (-(ofR (LamZ41 m)) * h)) :=
    eqv_trans (mul_respects (eqv_refl _) (exp_shiftZ41 _ w h)) (eqv_symm (mul_assoc _ _ _))
  have e2 := rem_algZ41 (ofZ (a (m + 1)) * ofR (R.ofQ (invSucc m))) (exp (-(ofR (LamZ41 m)) * w))
    (exp (-(ofR (LamZ41 m)) * h)) (ofR (LamZ41 m)) h
  have hW : R.Le (norm (-(ofR (LamZ41 m)) * h)) (LamZ41 m * norm h) :=
    R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg (R.le_of_eqv (norm_LamZ41 m)) (norm_nonneg _))
  have hr := exp_rem_sharp (-(ofR (LamZ41 m)) * h)
  have hr' : R.Le (norm (exp (-(ofR (LamZ41 m)) * h) + -(ofR (R.ofQ 1) + -(ofR (LamZ41 m)) * h)))
      ((LamZ41 m * norm h) * (LamZ41 m * norm h) * R.exp (LamZ41 m * norm h)) :=
    R.le_trans hr (rmul_le2 (rmul_le2 hW hW (R.mul_nonneg (LamZ41_nonneg m) (norm_nonneg _)) (norm_nonneg _))
      (R.exp_mono hW) (R.mul_self_nonneg _) (R.exp_nonneg _))
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (add_respects e1 (eqv_refl _)) (eqv_refl _)) e2))
    (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (rtZ41_norm' hc m w) hr'
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)))
      (norm_nonneg _)) ?_))
  refine R.le_trans (remZ41_real m k B (LamZ41_ge m) (LamZ41_nonneg m) hw (norm_nonneg _) hh) (R.le_of_eqv ?_)
  exact R.mul_respects (R.eqv_refl _) (R.eqv_symm (rpow2 m))

/-! ## Term-by-term differentiation -/

/-- The half-plane `Re w ≥ 1/(k+1)`. -/
abbrev DZ41 (k : Nat) (w : Cx) : Prop := R.Le (R.ofQ (invSucc k)) w.re

/-- The derivative `R′(w) = Σ −Λₘ tₘ(w)` at the clamped point. -/
def RdZ41 (a : Nat → Int) {B : Nat} (hc : CBd a B) (k : Nat) (w : Cx) : Cx :=
  dLim (fun m => rdZ41 a m (clZ41 k w)) (fun m => rdZ41_norm hc m k (clZ41_re k w))

theorem rdZ41_respects (a : Nat → Int) (m : Nat) {w w' : Cx} (h : Eqv w w') : Eqv (rdZ41 a m w) (rdZ41 a m w') :=
  mul_respects (eqv_refl _) (rtZ41_respects a m h)

theorem RdZ41_respects (a : Nat → Int) {B : Nat} (hc : CBd a B) (k : Nat) {w w' : Cx} (h : Eqv w w') :
    Eqv (RdZ41 a hc k w) (RdZ41 a hc k w') :=
  dLim_congr _ _ fun m => rdZ41_respects a m (clZ41_respects k h)

/-- The modulus of `R′`. -/
abbrev ωRZ41 (B k : Nat) : Nat → Nat := fun k' => K2Z41 B k * (0 + 2) * (k' + 1) + (2 * k + 1)

/-- **`R` is holomorphic on `Re w ≥ 1/(k+1)`**, with derivative `R′`. -/
theorem RZ41_hasDeriv {a : Nat → Int} {B : Nat} (hc : CBd a B) (k : Nat) :
    HasDerivOnD (DZ41 k) (fun w _ => RZ41 a hc k w) (fun w _ => RdZ41 a hc k w) (ωRZ41 B k) := by
  have hs := series_hasDeriv (D := DZ41 k) (fun n w => rtZ41 a n w) (fun n w => rdZ41 a n w)
    (fun w hw => fun m => rtZ41_norm hc m k hw) (fun w hw => fun m => rdZ41_norm hc m k hw)
    (fun n s h hs _ hh => rtZ41_rem hc n k hs hh)
  refine hasDerivOnD_congrG (hasDerivOnD_congr hs fun w hw => eqv_symm (RZ41_eq hc hw)) fun w hw => ?_
  exact dLim_congr _ _ fun m => rdZ41_respects a m (eqv_symm (clZ41_fix hw))

theorem RZ41_bd {a : Nat → Int} {B : Nat} (hc : CBd a B) (k : Nat) (w : Cx) :
    R.Le (norm (RZ41 a hc k w)) (R.ofQ (mq (KZ41 B k * (0 + 2) + 2))) := dLim_bd _

theorem RdZ41_bd {a : Nat → Int} {B : Nat} (hc : CBd a B) (k : Nat) (w : Cx) :
    R.Le (norm (RdZ41 a hc k w)) (R.ofQ (mq (KdZ41 B k * (0 + 2) + 2))) := dLim_bd _

end TDLean.Millennium.BSD.MCx
