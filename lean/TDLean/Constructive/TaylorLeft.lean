/-
  TDLean.Constructive.TaylorLeft -- Taylor's theorem to the left of `x`, by reflection.

  `t ↦ F (−t)` has derivative `t ↦ −F' (−t)` (`R.HasDerivOnR.comp_neg`). The reflected family
  `E k t = (−1)ᵏ D k (−t)` (`R.alt`) is again a family of derivatives. Applied at `−x`, Taylor's
  theorem gives the case `y ≤ x`: the factors `(−1)ᵏ` of `E k (−x)` and of
  `((−y) − (−x))ᵏ/k! = (−1)ᵏ (y − x)ᵏ/k!` cancel term by term:

      |F y − Σ_{k ≤ n} D k x · (y − x)ᵏ/k!| ≤ B (x − y)ⁿ⁺¹/(n+1)!.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.PiFacts

namespace TDLean.Constructive

open Q

/-! ## Reflection -/

/-- **`(F (−t))' = −F' (−t)`.** -/
theorem R.HasDerivOnR.comp_neg {F F' : R → R} {M : Nat} {ω : Nat → Nat}
    (hD : R.HasDerivOnR F F' M ω) (hFr : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v)) :
    R.HasDerivOnR (fun t => F (-t)) (fun t => -F' (-t)) M ω := by
  intro k x h hx hh hsm
  have D := hD k (-x) (-h) (R.abs_neg_mq hx) (R.abs_neg_mq hh)
    (R.le_of_eqv_of_le (R.abs_neg_eqv h) hsm)
  refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.add_respects
    (hFr (RE.eqv [x, h] (e1 := .neg (.add (.var 0) (.var 1)))
      (e2 := .add (.neg (.var 0)) (.neg (.var 1))) fun v => by qring)) (R.eqv_refl _))
    (RE.eqv [F' (-x), h] (e1 := .neg (.mul (.neg (.var 0)) (.var 1)))
      (e2 := .neg (.mul (.var 0) (.neg (.var 1)))) fun v => by qring)))
    (R.le_of_le_of_eqv D (R.mul_respects (R.eqv_refl _) (R.abs_neg_eqv h)))

/-- `(−1)ᵏ z`. -/
def R.alt : Nat → R → R
  | 0, z => z
  | k + 1, z => -R.alt k z

theorem R.alt_respects : ∀ (k : Nat) {u v : R}, R.Eqv u v → R.Eqv (R.alt k u) (R.alt k v)
  | 0, _, _, h => h
  | k + 1, _, _, h => R.neg_respects (R.alt_respects k h)

theorem R.HasDerivOnR.alt {f f' : R → R} {M : Nat} {ω : Nat → Nat}
    (hD : R.HasDerivOnR f f' M ω) :
    ∀ k, R.HasDerivOnR (fun t => R.alt k (f t)) (fun t => R.alt k (f' t)) M ω
  | 0 => hD
  | k + 1 => R.HasDerivOnR.neg (R.HasDerivOnR.alt hD k)

theorem R.abs_alt (k : Nat) (z : R) : R.Eqv (R.abs (R.alt k z)) (R.abs z) := by
  induction k with
  | zero => exact R.eqv_refl _
  | succ k ih => exact R.eqv_trans (R.abs_neg_eqv _) ih

theorem R.alt_neg : ∀ (k : Nat) (z : R), R.Eqv (R.alt k (-z)) (-R.alt k z)
  | 0, _ => R.eqv_refl _
  | k + 1, z => R.neg_respects (R.alt_neg k z)

theorem R.alt_mul_left : ∀ (k : Nat) (a b : R), R.Eqv (R.alt k a * b) (R.alt k (a * b))
  | 0, _, _ => R.eqv_refl _
  | k + 1, a, b => R.eqv_trans (RE.eqv [R.alt k a, b] (e1 := .mul (.neg (.var 0)) (.var 1))
      (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qring)
      (R.neg_respects (R.alt_mul_left k a b))

theorem R.alt_mul_alt : ∀ (k : Nat) (a b : R), R.Eqv (R.alt k a * R.alt k b) (a * b)
  | 0, _, _ => R.eqv_refl _
  | k + 1, a, b => R.eqv_trans (RE.eqv [R.alt k a, R.alt k b]
      (e1 := .mul (.neg (.var 0)) (.neg (.var 1))) (e2 := .mul (.var 0) (.var 1))
      fun v => by qring) (R.alt_mul_alt k a b)

/-- `(−u)ᵏ/k! = (−1)ᵏ uᵏ/k!`. -/
theorem R.tq_neg : ∀ (k : Nat) (u : R), R.Eqv (R.tq k (-u)) (R.alt k (R.tq k u))
  | 0, _ => R.eqv_refl _
  | k + 1, u => by
    refine R.eqv_trans (R.mul_respects (R.tq_neg k u) (RE.eqv [u]
      (e1 := .mul (.neg (.var 0)) (.const (invSucc k)))
      (e2 := .neg (.mul (.var 0) (.const (invSucc k)))) fun v => by qring)) ?_
    refine R.eqv_trans (R.alt_mul_left k _ _) (R.eqv_trans (R.alt_respects k (RE.eqv
      [R.tq k u, u * R.ofQ (invSucc k)] (e1 := .mul (.var 0) (.neg (.var 1)))
      (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qring)) (R.alt_neg k _))

/-! ## The reflected family -/

/-- `E k t = (−1)ᵏ D k (−t)`. -/
def R.reflD (D : Nat → R → R) (k : Nat) (t : R) : R := R.alt k (D k (-t))

theorem R.reflD_hasDeriv {D : Nat → R → R} {M : Nat} {ωD : Nat → Nat → Nat}
    (hD : ∀ k, R.HasDerivOnR (D k) (D (k + 1)) M (ωD k))
    (hDr : ∀ k {u v : R}, R.Eqv u v → R.Eqv (D k u) (D k v)) (k : Nat) :
    R.HasDerivOnR (R.reflD D k) (R.reflD D (k + 1)) M (ωD k) :=
  R.HasDerivOnR.congr (R.HasDerivOnR.alt (R.HasDerivOnR.comp_neg (hD k) (hDr k)) k)
    fun _ => R.alt_neg k _

theorem R.reflD_respects {D : Nat → R → R}
    (hDr : ∀ k {u v : R}, R.Eqv u v → R.Eqv (D k u) (D k v)) (k : Nat) {u v : R}
    (h : R.Eqv u v) : R.Eqv (R.reflD D k u) (R.reflD D k v) :=
  R.alt_respects k (hDr k (R.neg_respects h))

theorem R.neg_sub_neg_eqv (x y : R) : R.Eqv (-y + -(-x)) (-(y + -x)) :=
  RE.eqv [x, y] (e1 := .add (.neg (.var 1)) (.neg (.neg (.var 0))))
    (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qring

/-- The reflected Taylor sum at `−y` about `−x` is the Taylor sum at `y` about `x`. -/
theorem R.tsum_refl {D : Nat → R → R}
    (hDr : ∀ k {u v : R}, R.Eqv u v → R.Eqv (D k u) (D k v)) (x y : R) :
    ∀ n, R.Eqv (R.tsum (R.reflD D) (-x) n (-y)) (R.tsum D x n y) := by
  have term : ∀ k, R.Eqv (R.reflD D k (-x) * R.tp (-x) k (-y)) (D k x * R.tp x k y) := fun k =>
    R.eqv_trans (R.mul_respects (R.alt_respects k (hDr k (R.neg_neg_eqv x)))
      (R.eqv_trans (R.tq_respects k (R.neg_sub_neg_eqv x y)) (R.tq_neg k _)))
      (R.alt_mul_alt k _ _)
  intro n
  induction n with
  | zero => exact term 0
  | succ n ih => exact R.add_respects ih (term (n + 1))

/-! ## Taylor's theorem to the left -/

/-- **Taylor's theorem for `y ≤ x`**: with `|D (n+1) t| ≤ B` for `t ≤ x`,
  `|D 0 y − Σ_{k ≤ n} D k x · (y − x)ᵏ/k!| ≤ B (x − y)ⁿ⁺¹/(n+1)!`. -/
theorem R.taylor_left {M : Nat} (hM : 1 ≤ M) {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    (n : Nat) (D : Nat → R → R) (ωD : Nat → Nat → Nat) {B : Q} (hB : Q.Le 0 B)
    (hD : ∀ k, R.HasDerivOnR (D k) (D (k + 1)) M (ωD k))
    (hDr : ∀ k {u v : R}, R.Eqv u v → R.Eqv (D k u) (D k v))
    (hb : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le t x → R.Le (R.abs (D (n + 1) t)) (R.ofQ B))
    (y : R) (hy : R.Le (R.abs y) (R.ofQ (mq M))) (hyx : R.Le y x) :
    R.Le (R.abs (R.trem D x n y)) (R.ofQ B * R.tp y (n + 1) x) := by
  have T := R.taylor hM (R.abs_neg_mq hx) n (R.reflD D) ωD hB (R.reflD_hasDeriv hD hDr)
    (fun k _ _ h => R.reflD_respects hDr k h)
    (fun t ht hxt => R.le_of_eqv_of_le (R.abs_alt _ _) (hb (-t) (R.abs_neg_mq ht)
      (R.le_of_le_of_eqv (R.neg_le_neg hxt) (R.neg_neg_eqv x))))
    (-y) (R.abs_neg_mq hy) (R.neg_le_neg hyx)
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (R.add_respects
    (R.alt_respects 0 (hDr 0 (R.neg_neg_eqv y))) (R.neg_respects (R.tsum_refl hDr x y n)))))
    (R.le_of_le_of_eqv T (R.mul_respects (R.eqv_refl _) (R.tq_respects (n + 1) ?_)))
  exact RE.eqv [x, y] (e1 := .add (.neg (.var 1)) (.neg (.neg (.var 0))))
    (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qring

/-- **Taylor for `exp`, to the left.** -/
theorem R.exp_taylor_left {M : Nat} (hM : 1 ≤ M) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    (hy : R.Le (R.abs y) (R.ofQ (mq M))) (hyx : R.Le y x) (n : Nat) :
    R.Le (R.abs (R.trem (fun _ => R.exp) x n y))
      (R.ofQ (ofInt (Cbd (M + 2) : Int)) * R.tp y (n + 1) x) :=
  R.taylor_left hM hx n (fun _ => R.exp) (fun _ k => dC M * dC M * (k + 1)) (ofInt_nonneg _)
    (fun _ => R.exp_hasDerivR M) (fun _ _ _ h => R.exp_respects h)
    (fun _ ht _ => R.ofSeries_abs_le (S := expSeries) (fun hq K => abs_tay_le_Cbd hq K) ht)
    y hy hyx

/-- **Taylor for `sin`, to the left.** -/
theorem R.sin_taylor_left {M : Nat} (hM : 1 ≤ M) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    (hy : R.Le (R.abs y) (R.ofQ (mq M))) (hyx : R.Le y x) (n : Nat) :
    R.Le (R.abs (R.trem R.sinD x n y)) (R.ofQ (ofInt (Cbd (M + 2) : Int)) * R.tp y (n + 1) x) :=
  R.taylor_left hM hx n R.sinD (fun _ => trigω M) (ofInt_nonneg _) (R.sinD_hasDeriv M)
    (fun k _ _ h => R.sinD_respects k h) (fun _ ht _ => R.sinD_bound ht (n + 1)) y hy hyx

end TDLean.Constructive
