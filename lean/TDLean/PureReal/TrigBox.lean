/-
  TDLean.PureReal.TrigBox -- **D3: `cos`, `sin` enclosed on intervals and after removing periods, with no
  axioms at all** (the trigonometric part of a term check).

  * `|sin t| ≤ 1`, `|cos t| ≤ 1` for every real `t` (`R.abs_sin_le_one`, `R.abs_cos_le_one`):
    `|s| ≤ (1 + s²)/2` from `(|s| − 1)² ≥ 0`, and `s² ≤ cos² + sin² = 1`;
  * **Lipschitz constant `1`** on every `[−M, M]` (`R.cos_lip1`, `R.sin_lip1`, mean value inequality);
  * **interval enclosures**: for a real `y ∈ [y₁, y₂] ⊆ [0, 7]` and `K ≥ 14`,
    `cos y ∈ [T − e − (y₂ − y₁), T + e + (y₂ − y₁)]` with `T` the degree-`K` Taylor sum at `y₁` and
    `e = 7^K/K!` (`R.cos_box`, `R.sin_box`) — a pure rational computation at `y₁`;
  * **removing periods**: `cos(τℓ) = cos(τℓ − k·2π)` and the reduced argument lies in
    `[τℓ₁ − k·tpU, τℓ₂ − k·tpL]` for `ℓ ∈ [ℓ₁, ℓ₂]`, `τ ≥ 0` (`R.red_lo`, `R.red_hi`, `R.cos_red`, `R.sin_red`),
    with the brackets `tpL ≤ 2π ≤ tpU` of D2c.

  Guards: `TDLean/Audit/PureRealWave22.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PiDef

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### `|sin|, |cos| ≤ 1` -/

theorem Q.sq_nonneg (x : Q) : Q.Le 0 (x * x) :=
  match Q.decLe 0 x with
  | isTrue h => Q.mul_nonneg h h
  | isFalse h => Q.le_of_le_of_eqv (Q.mul_nonneg (neg_nonneg_of_not h) (neg_nonneg_of_not h))
      (show Q.Eqv (-x * -x) (x * x) by generalize x = X; pring)

/-- `|v| ≤ (1 + v²)/2`. -/
theorem Q.abs_le_half_sq (v : Q) : Q.Le (Q.abs v) ((1 + v * v) * Q.frac 1 1) := by
  have h := Q.sq_nonneg (Q.abs v + -1)
  have hv : Q.Eqv (Q.abs v * Q.abs v) (v * v) :=
    Q.eqv_trans' (Q.eqv_symm' (Q.abs_mul v v)) (Q.abs_of_nonneg (Q.sq_nonneg v))
  refine Q.le_of_sub_nonneg (Q.le_of_le_of_eqv (Q.mul_nonneg h (by decide : Q.Le 0 (Q.frac 1 1))) ?_)
  refine Q.eqv_trans' (show Q.Eqv ((Q.abs v + -1) * (Q.abs v + -1) * Q.frac 1 1)
    ((1 + Q.abs v * Q.abs v) * Q.frac 1 1 - Q.abs v) by generalize Q.abs v = a; pring) ?_
  exact Q.add_respects (Q.mul_respects (Q.add_respects (Q.eqv_refl' _) hv) (Q.eqv_refl' _)) (Q.eqv_refl' _)

theorem R.sq_nonneg (s : R) : R.Le (R.ofQ 0) (s * s) :=
  RE.le [s] (e1 := .const 0) (e2 := .mul (.var 0) (.var 0)) fun v => Q.sq_nonneg (v 0)

theorem R.abs_le_one_of {s c : R} (h : R.Eqv (c * c + s * s) (R.ofQ 1)) : R.Le (R.abs s) (R.ofQ 1) := by
  have a := RE.le [s] (e1 := .abs (.var 0)) (e2 := .mul (.add (.const 1) (.mul (.var 0) (.var 0))) (.const (Q.frac 1 1)))
    fun v => Q.abs_le_half_sq (v 0)
  have ss : R.Le (s * s) (R.ofQ 1) :=
    R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqv [s] (e1 := .mul (.var 0) (.var 0))
      (e2 := .add (.const 0) (.mul (.var 0) (.var 0))) fun _ => by pring))
      (R.add_le_add (R.sq_nonneg c) (R.le_refl _))) h
  refine R.le_trans a ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [s] (e1 := .mul (.add (.const 1) (.mul (.var 0) (.var 0))) (.const (Q.frac 1 1)))
    (e2 := .mul (.const (Q.frac 1 1)) (.add (.const 1) (.mul (.var 0) (.var 0)))) fun _ => by pring))
    (R.le_trans (R.mul_le_mul_ofQ (by decide) (R.add_le_add (R.le_refl _) ss)) ?_)
  exact R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (Q.frac 1 1)) (.add (.const 1) (.const 1))) (e2 := .const 1) fun _ => by pring)

/-- **`|sin t| ≤ 1`.** -/
theorem R.abs_sin_le_one (t : R) : R.Le (R.abs (R.sin t)) (R.ofQ 1) := R.abs_le_one_of (R.cos_sq_add_sin_sq t)

/-- **`|cos t| ≤ 1`.** -/
theorem R.abs_cos_le_one (t : R) : R.Le (R.abs (R.cos t)) (R.ofQ 1) :=
  R.abs_le_one_of (R.eqv_trans (R.add_comm _ _) (R.cos_sq_add_sin_sq t))

/-! ### Lipschitz constant `1` -/

theorem R.cos_lip1 {M : Nat} (hM : 1 ≤ M) {u v : R} (hu : R.Le (R.abs u) (R.ofQ (qn M))) (hv : R.Le (R.abs v) (R.ofQ (qn M))) :
    R.Le (R.abs (R.cos v + -R.cos u)) (R.ofQ 1 * R.abs (v + -u)) :=
  R.mean_value_le (R.cos_hasDerivR M) R.cos_respects (fun z _ => R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.abs_sin_le_one z))
    (by decide) hM hu hv

theorem R.sin_lip1 {M : Nat} (hM : 1 ≤ M) {u v : R} (hu : R.Le (R.abs u) (R.ofQ (qn M))) (hv : R.Le (R.abs v) (R.ofQ (qn M))) :
    R.Le (R.abs (R.sin v + -R.sin u)) (R.ofQ 1 * R.abs (v + -u)) :=
  R.mean_value_le (R.sin_hasDerivR M) R.sin_respects (fun z _ => R.abs_cos_le_one z) (by decide) hM hu hv

/-! ### Enclosures on intervals -/

/-- `−c ≤ X ≤ c` gives `|X| ≤ c`. -/
theorem R.abs_le_of_two {X : R} {c : Q} (h1 : R.Le (R.ofQ (-c)) X) (h2 : R.Le X (R.ofQ c)) : R.Le (R.abs X) (R.ofQ c) :=
  fun n => by
    show Q.Le (Q.abs (X.seq n)) (c + (invSucc n + invSucc n))
    have a := h2 n
    have b := h1 n
    have u : Q.Le (X.seq n) (0 + (c + (invSucc n + invSucc n))) :=
      Q.le_of_le_of_eqv a (show Q.Eqv ((R.ofQ c).seq n + (invSucc n + invSucc n)) (0 + (c + (invSucc n + invSucc n))) from
        show Q.Eqv (c + (invSucc n + invSucc n)) (0 + (c + (invSucc n + invSucc n))) by generalize invSucc n = i; pring)
    have l : Q.Le 0 (X.seq n + (c + (invSucc n + invSucc n))) :=
      Q.le_of_eqv_of_le (show Q.Eqv ((R.ofQ (-c)).seq n + c) 0 from show Q.Eqv (-c + c) 0 by pring)
        (Q.le_trans (Q.add_le_add b (Q.le_refl c)) (Q.le_of_eqv (by generalize X.seq n = x; generalize invSucc n = i; pring)))
    exact Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv (X.seq n - 0) (X.seq n) by generalize X.seq n = x; pring))
      (Q.abs_sub_le_of (a := X.seq n) (b := 0) (c := c + (invSucc n + invSucc n)) u l)

/-- For `y ∈ [y₁, y₂]`: `|y − y₁| ≤ y₂ − y₁`. -/
theorem R.abs_sub_iv {y : R} {y1 y2 : Q} (h1 : R.Le (R.ofQ y1) y) (h2 : R.Le y (R.ofQ y2)) :
    R.Le (R.abs (y + -R.ofQ y1)) (R.ofQ (y2 - y1)) := by
  have h12 := R.le_of_ofQ_le (R.le_trans h1 h2)
  have up : R.Le (y + -R.ofQ y1) (R.ofQ (y2 - y1)) :=
    R.le_of_le_of_eqv (R.add_le_add h2 (R.le_refl _))
      (RE.eqv [] (e1 := .add (.const y2) (.neg (.const y1))) (e2 := .const (y2 - y1)) fun _ =>
        show Q.Eqv (y2 + -y1) (y2 - y1) by pring)
  have lo : R.Le (R.ofQ (-(y2 - y1))) (y + -R.ofQ y1) :=
    R.le_trans (R.ofQ_le (Q.neg_nonpos (Q.sub_nonneg_of_le h12)))
      (R.le_of_eqv_of_le (R.eqv_symm (R.add_neg _)) (R.add_le_add h1 (R.le_refl _)))
  exact R.abs_le_of_two lo up

theorem abs7 {y : Q} (h0 : Q.Le 0 y) (h7 : Q.Le y 7) : Q.Le (Q.abs y) (qn 7) :=
  Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_of_nonneg h0)) h7

theorem R.abs_in7 {y : R} {y1 y2 : Q} (h0 : Q.Le 0 y1) (h7 : Q.Le y2 7) (h1 : R.Le (R.ofQ y1) y)
    (h2 : R.Le y (R.ofQ y2)) : R.Le (R.abs y) (R.ofQ (qn 7)) :=
  R.abs_le_of_two (R.le_trans (R.ofQ_le (Q.le_trans (Q.neg_nonpos (by decide : Q.Le 0 (qn 7))) h0)) h1)
    (R.le_trans h2 (R.ofQ_le h7))

/-- **`cos y` on an interval**: `|cos y − T| ≤ e + (y₂ − y₁)` for `y ∈ [y₁, y₂] ⊆ [0, 7]`, `T` the Taylor
sum at `y₁`. -/
theorem R.cos_box {y : R} {y1 y2 : Q} {K : Nat} (hK : 2 * 7 ≤ K) (h0 : Q.Le 0 y1) (h7 : Q.Le y2 7)
    (h1 : R.Le (R.ofQ y1) y) (h2 : R.Le y (R.ofQ y2)) :
    R.Le (R.abs (R.cos y + -R.ofQ (tys cosC y1 K))) (R.ofQ (tm (qn 7) K + (y2 - y1))) := by
  have h12 := R.le_of_ofQ_le (R.le_trans h1 h2)
  have hy1 : Q.Le (Q.abs y1) (qn 7) := abs7 h0 (Q.le_trans h12 h7)
  have enc := R.cos_encl hy1 hK
  have lip := R.cos_lip1 (M := 7) (by decide) (R.abs_ofQ_le hy1) (R.abs_in7 h0 h7 h1 h2)
  have tri := RE.le [R.cos y, R.cos (R.ofQ y1), R.ofQ (tys cosC y1 K)]
    (e1 := .abs (.add (.var 0) (.neg (.var 2))))
    (e2 := .add (.abs (.add (.var 1) (.neg (.var 2)))) (.abs (.add (.var 0) (.neg (.var 1))))) fun v => by
      show Q.Le (Q.abs (v 0 + -v 2)) (Q.abs (v 1 + -v 2) + Q.abs (v 0 + -v 1))
      exact Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv ((v 1 + -v 2) + (v 0 + -v 1)) (v 0 + -v 2) by
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)) (Q.abs_add_le _ _)
  refine R.le_trans tri (R.le_of_le_of_eqv (R.add_le_add enc (R.le_trans lip (R.le_trans (R.mul_le_mul_ofQ (by decide)
    (R.abs_sub_iv h1 h2)) (R.le_of_eqv (R.ofQ_mulE _ _))))) ?_)
  exact RE.eqv [] (e1 := .add (.const (tm (qn 7) K)) (.const (1 * (y2 - y1)))) (e2 := .const (tm (qn 7) K + (y2 - y1)))
    fun _ => show Q.Eqv (tm (qn 7) K + 1 * (y2 - y1)) (tm (qn 7) K + (y2 - y1)) by
      generalize tm (qn 7) K = t; generalize y2 - y1 = d; pring

/-- **`sin y` on an interval.** -/
theorem R.sin_box {y : R} {y1 y2 : Q} {K : Nat} (hK : 2 * 7 ≤ K) (h0 : Q.Le 0 y1) (h7 : Q.Le y2 7)
    (h1 : R.Le (R.ofQ y1) y) (h2 : R.Le y (R.ofQ y2)) :
    R.Le (R.abs (R.sin y + -R.ofQ (tys sinC y1 K))) (R.ofQ (tm (qn 7) K + (y2 - y1))) := by
  have h12 := R.le_of_ofQ_le (R.le_trans h1 h2)
  have hy1 : Q.Le (Q.abs y1) (qn 7) := abs7 h0 (Q.le_trans h12 h7)
  have enc := R.sin_encl hy1 hK
  have lip := R.sin_lip1 (M := 7) (by decide) (R.abs_ofQ_le hy1) (R.abs_in7 h0 h7 h1 h2)
  have tri := RE.le [R.sin y, R.sin (R.ofQ y1), R.ofQ (tys sinC y1 K)]
    (e1 := .abs (.add (.var 0) (.neg (.var 2))))
    (e2 := .add (.abs (.add (.var 1) (.neg (.var 2)))) (.abs (.add (.var 0) (.neg (.var 1))))) fun v => by
      show Q.Le (Q.abs (v 0 + -v 2)) (Q.abs (v 1 + -v 2) + Q.abs (v 0 + -v 1))
      exact Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv ((v 1 + -v 2) + (v 0 + -v 1)) (v 0 + -v 2) by
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)) (Q.abs_add_le _ _)
  refine R.le_trans tri (R.le_of_le_of_eqv (R.add_le_add enc (R.le_trans lip (R.le_trans (R.mul_le_mul_ofQ (by decide)
    (R.abs_sub_iv h1 h2)) (R.le_of_eqv (R.ofQ_mulE _ _))))) ?_)
  exact RE.eqv [] (e1 := .add (.const (tm (qn 7) K)) (.const (1 * (y2 - y1)))) (e2 := .const (tm (qn 7) K + (y2 - y1)))
    fun _ => show Q.Eqv (tm (qn 7) K + 1 * (y2 - y1)) (tm (qn 7) K + (y2 - y1)) by
      generalize tm (qn 7) K = t; generalize y2 - y1 = d; pring

/-! ### Removing periods -/

/-- `tpL ≤ 2π ≤ tpU` with the certificates' brackets. -/
abbrev tpL : Q := qpiL2 + qpiL2 + (qpiL2 + qpiL2)
abbrev tpU : Q := qpiU2 + qpiU2 + (qpiU2 + qpiU2)

/-- The reduced argument `τℓ − k·2π`. -/
def R.red (τ : Q) (L : R) (k : Nat) : R := R.ofQ τ * L + -(R.ofQ (qn k) * R.twoPi)

theorem R.cos_red (τ : Q) (L : R) (k : Nat) : R.Eqv (R.cos (R.ofQ τ * L)) (R.cos (R.red τ L k)) :=
  R.eqv_trans (R.cos_respects (RE.eqv [R.ofQ τ * L, R.ofQ (qn k) * R.twoPi]
    (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun _ => by pring))
    (R.cos_period (R.red τ L k) k)

theorem R.sin_red (τ : Q) (L : R) (k : Nat) : R.Eqv (R.sin (R.ofQ τ * L)) (R.sin (R.red τ L k)) :=
  R.eqv_trans (R.sin_respects (RE.eqv [R.ofQ τ * L, R.ofQ (qn k) * R.twoPi]
    (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun _ => by pring))
    (R.sin_period (R.red τ L k) k)

theorem R.twoPi_nonneg : R.Le (R.ofQ 0) R.twoPi := R.le_trans (R.ofQ_le (by decide)) R.twoPi_lo

/-- `τℓ₁ − k·tpU ≤ τℓ − k·2π`. -/
theorem R.red_lo {τ l1 : Q} {L : R} (hτ : Q.Le 0 τ) (hl : R.Le (R.ofQ l1) L) (k : Nat) :
    R.Le (R.ofQ (τ * l1 + -(qn k * tpU))) (R.red τ L k) := by
  have a := R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE τ l1))) (R.mul_le_mul_ofQ hτ hl)
  have b := R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg k) R.twoPi_hi) (R.le_of_eqv (R.ofQ_mulE _ _))
  refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (τ * l1 + -(qn k * tpU))) (e2 := .add (.const (τ * l1)) (.neg (.const (qn k * tpU))))
    fun _ => Q.eqv_refl' _) (R.add_le_add a (R.neg_le_neg b))

/-- `τℓ − k·2π ≤ τℓ₂ − k·tpL`. -/
theorem R.red_hi {τ l2 : Q} {L : R} (hτ : Q.Le 0 τ) (hl : R.Le L (R.ofQ l2)) (k : Nat) :
    R.Le (R.red τ L k) (R.ofQ (τ * l2 + -(qn k * tpL))) := by
  have a := R.le_trans (R.mul_le_mul_ofQ hτ hl) (R.le_of_eqv (R.ofQ_mulE τ l2))
  have b := R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _))) (R.mul_le_mul_ofQ (Q.ofNat_nonneg k) R.twoPi_lo)
  refine R.le_of_le_of_eqv (R.add_le_add a (R.neg_le_neg b)) (RE.eqv [] (e1 := .add (.const (τ * l2)) (.neg (.const (qn k * tpL))))
    (e2 := .const (τ * l2 + -(qn k * tpL))) fun _ => Q.eqv_refl' _)

end TDLean.PureReal
