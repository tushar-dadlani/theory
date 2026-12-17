/-
  TDLean.Constructive.Tagged -- Riemann sums on arbitrary tagged partitions.

  A tagged partition of `[a, b]` (`R.TagPart`): strictly increasing rational points
  `a = x₀ < x₁ < ⋯ < x_{n+1} = b` and tags `tᵢ ∈ [xᵢ, xᵢ₊₁]`, steps of any length. For `f`
  uniformly continuous on `[−M, M]` (respecting equality):

  * **splitting**: `∫ₐᵇ f = Σᵢ ∫_{xᵢ}^{xᵢ₊₁} f` (`integral_add`, by induction);
  * each piece: `|∫_{xᵢ}^{xᵢ₊₁} f − f(tᵢ) Lᵢ| ≤ Lᵢ/(k+1)` (the local estimate at `xᵢ`, and uniform
    continuity from `xᵢ` to `tᵢ`);
  * **`R.integral_tagged`**: on every tagged partition of mesh `≤ 1/(δ k + 1)`, the tagged Riemann
    sum is within `(b − a)/(k+1)` of the integral, since the lengths telescope to `b − a`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.FTCPos
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-- **A tagged partition of `[a, b]`**: points `x₀ = a < ⋯ < x_{n+1} = b`, tags
  `tᵢ ∈ [xᵢ, xᵢ₊₁]`. -/
structure R.TagPart (a b : Q) where
  n : Nat
  x : Nat → Q
  t : Nat → Q
  x0 : x 0 = a
  xn : x (n + 1) = b
  mono : ∀ i, i ≤ n → Q.Lt (x i) (x (i + 1))
  tag : ∀ i, i ≤ n → Q.Le (x i) (t i) ∧ Q.Le (t i) (x (i + 1))

/-- The tagged Riemann sum `Σᵢ f(tᵢ)(xᵢ₊₁ − xᵢ)`. -/
def R.RSt (f : R → R) {a b : Q} (P : R.TagPart a b) : R :=
  R.sumR (fun i => f (R.ofQ (P.t i)) * R.ofQ (P.x (i + 1) - P.x i)) P.n

theorem R.TagPart.lt0 {a b : Q} (P : R.TagPart a b) : ∀ m, m ≤ P.n → Q.Lt (P.x 0) (P.x (m + 1))
  | 0, h => P.mono 0 h
  | m + 1, h => Q.lt_trans (P.lt0 m (by omega)) (P.mono (m + 1) h)

theorem R.sumR_ofQ (g : Nat → Q) : ∀ n, R.Eqv (R.sumR (fun i => R.ofQ (g i)) n) (R.ofQ (sumTo g n))
  | 0 => R.eqv_refl _
  | n + 1 => R.eqv_trans (R.add_respects (R.sumR_ofQ g n) (R.eqv_refl _)) R.ofQ_add

theorem tel_step (o p q : Q) : Q.Eqv ((p - o) + (q - p)) (q - o) := by
  unfold Q.Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

theorem sumTo_telescope (x : Nat → Q) : ∀ n,
    Q.Eqv (sumTo (fun i => x (i + 1) - x i) n) (x (n + 1) - x 0)
  | 0 => Q.eqv_refl _
  | n + 1 => Q.eqv_trans (Q.add_respects (sumTo_telescope x n) (Q.eqv_refl _)) (tel_step _ _ _)

theorem sumTo_mul_left (c : Q) (g : Nat → Q) (n : Nat) :
    Q.Eqv (sumTo (fun i => c * g i) n) (c * sumTo g n) := Q.eqv_symm (mul_sumTo c g n)

/-! ## Splitting the integral over a partition -/

theorem R.integral_eq_of_eq {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω)
    {a a' b b' : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    (ha' : Q.Le (Q.abs a') (mq M)) (hb' : Q.Le (Q.abs b') (mq M)) (h1 : a' = a) (h2 : b' = b) :
    R.integral hf ha hb = R.integral hf ha' hb' := by
  subst h1; subst h2; rfl

/-- **Splitting**: `∫_{x₀}^{x_{m+1}} f = Σ_{i ≤ m} ∫_{xᵢ}^{xᵢ₊₁} f`. -/
theorem R.integral_split {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω)
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y)) {a b : Q} (P : R.TagPart a b)
    (hxM : ∀ i, Q.Le (Q.abs (P.x i)) (mq M)) : ∀ m, m ≤ P.n →
    R.Eqv (R.integral hf (hxM 0) (hxM (m + 1)))
      (R.sumR (fun i => R.integral hf (hxM i) (hxM (i + 1))) m)
  | 0, _ => R.eqv_refl _
  | m + 1, h => R.eqv_trans (R.integral_add hf hfe (hxM 0) (hxM (m + 1)) (hxM (m + 1 + 1))
      (P.lt0 m (by omega)) (P.mono (m + 1) h))
      (R.add_respects (R.integral_split hf hfe P hxM m (by omega)) (R.eqv_refl _))

theorem Q.neg_le_of_abs_le {t c : Q} (h : Le (abs t) c) : Le (-c) t := by
  have := Q.le_trans (le_abs_self (-t)) (Q.le_of_eqv_of_le (Q.eqv_symm (abs_neg t)) h)
  have s := Q.add_le_add this (Q.le_refl (t + -c))
  refine Q.le_of_eqv_of_le ?_ (Q.le_of_le_of_eqv s ?_)
  · unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring
  · unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring

/-! ## Riemann sums on tagged partitions -/

/-- **Tagged Riemann sums converge to the integral**: on every tagged partition of `[a, b]` with
  mesh `≤ 1/(δ k + 1)`, `δ k = ω(2(2k+1)+1) + ω(2k+1)`, the tagged sum is within `(b − a)/(k+1)`
  of `∫ₐᵇ f`. -/
theorem R.integral_tagged {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω)
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y)) {a b : Q} (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) (P : R.TagPart a b) (hxM : ∀ i, Q.Le (Q.abs (P.x i)) (mq M))
    {k : Nat} (hmesh : ∀ i, i ≤ P.n →
      Q.Le (P.x (i + 1) - P.x i) (invSucc (ω (2 * (2 * k + 1) + 1) + ω (2 * k + 1)))) :
    R.Le (R.abs (R.integral hf ha hb + -R.RSt f P)) (R.ofQ (invSucc k * (b - a))) := by
  rw [R.integral_eq_of_eq hf ha hb (hxM 0) (hxM (P.n + 1)) P.x0 P.xn]
  have sp := R.integral_split hf hfe P hxM P.n (Nat.le_refl _)
  unfold R.RSt
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (R.add_respects sp (R.eqv_refl _))
    (R.sumR_sub _ _ _))) (R.le_trans (R.abs_sumR_le _ _) (R.le_trans (R.sumR_le
      (c := fun i => R.ofQ (invSucc k * (P.x (i + 1) - P.x i))) fun i hi => ?_) ?_))
  · -- one piece: `|∫ − f(tᵢ) Lᵢ| ≤ |∫ − f(xᵢ) Lᵢ| + |f(xᵢ) − f(tᵢ)| Lᵢ`
    have hL0 : Q.Le 0 (P.x (i + 1) - P.x i) :=
      le_sub_of_add_le (Q.le_of_eqv_of_le (Q.eqv_symm (add_zero' (P.x i) 0 rfl))
        (Q.le_of_lt (P.mono i hi)))
    have aL : Q.Eqv (Q.abs (P.x (i + 1) - P.x i)) (P.x (i + 1) - P.x i) := Q.abs_of_nonneg hL0
    have hm := hmesh i hi
    have hsL : Q.Le (Q.abs (P.x (i + 1) - P.x i)) (invSucc (ω (2 * (2 * k + 1) + 1))) :=
      Q.le_trans (Q.le_of_eqv aL) (Q.le_trans hm (invSucc_anti (Nat.le_add_right _ _)))
    have loc := R.integral_local hf hfe (hxM i) (hxM (i + 1)) (k := 2 * k + 1) hsL
    obtain ⟨ht1, ht2⟩ := P.tag i hi
    have htM : Q.Le (Q.abs (P.t i)) (mq M) := Q.abs_le_of_bounds
      (Q.le_trans ht2 (Q.le_trans (le_abs_self _) (hxM (i + 1))))
      (Q.le_trans (Q.neg_le_of_abs_le (hxM i)) ht1)
    have hxt : Q.Le (Q.abs (P.x i - P.t i)) (P.x (i + 1) - P.x i) := by
      refine abs_sub_le_of (Q.le_trans ht1 (Q.le_add_of_nonneg_right hL0)) ?_
      exact Q.le_trans ht2 (Q.le_of_eqv (Q.eqv_symm (add_sub_cancel' _ _)))
    have uc := hf (2 * k + 1) (R.ofQ (P.x i)) (R.ofQ (P.t i)) (R.abs_ofQ_le (hxM i))
      (R.abs_ofQ_le htM) (R.abs_ofQ_sub_le (Q.le_trans hxt (Q.le_trans hm
        (invSucc_anti (Nat.le_add_left _ _)))))
    have e : R.Eqv (R.integral hf (hxM i) (hxM (i + 1)) +
        -(f (R.ofQ (P.t i)) * R.ofQ (P.x (i + 1) - P.x i)))
        ((R.integral hf (hxM i) (hxM (i + 1)) + -(f (R.ofQ (P.x i)) *
          R.ofQ (P.x (i + 1) - P.x i))) + (f (R.ofQ (P.x i)) + -f (R.ofQ (P.t i))) *
            R.ofQ (P.x (i + 1) - P.x i)) :=
      RE.eqv [R.integral hf (hxM i) (hxM (i + 1)), f (R.ofQ (P.t i)), f (R.ofQ (P.x i))]
        (e1 := .add (.var 0) (.neg (.mul (.var 1) (.const (P.x (i + 1) - P.x i)))))
        (e2 := .add (.add (.var 0) (.neg (.mul (.var 2) (.const (P.x (i + 1) - P.x i)))))
          (.mul (.add (.var 2) (.neg (.var 1))) (.const (P.x (i + 1) - P.x i)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          mul_num, mul_den, Int.natCast_mul]; iring
    have p2 := R.le_trans (R.abs_mul_le_of (invSucc_nonneg _) uc) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (invSucc (2 * k + 1))) (.abs (.const (P.x (i + 1) - P.x i))))
      (e2 := .const (invSucc (2 * k + 1) * Q.abs (P.x (i + 1) - P.x i))) fun _ => Q.eqv_refl _))
    refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _)
      (R.le_trans (R.add_le_add loc p2) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_of_eqv ?_)))))
    exact Q.eqv_trans (half_err k _) (Q.mul_respects (Q.eqv_refl _) aL)
  · -- the lengths telescope to `b − a`
    refine R.le_of_eqv (R.eqv_trans (R.sumR_ofQ _ _) (R.ofQ_eqv ?_))
    refine Q.eqv_trans (sumTo_mul_left _ _ _) (Q.mul_respects (Q.eqv_refl _) ?_)
    have := sumTo_telescope P.x P.n
    rw [P.x0, P.xn] at this
    exact this

end TDLean.Constructive
