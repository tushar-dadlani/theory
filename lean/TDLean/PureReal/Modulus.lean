/-
  TDLean.PureReal.Modulus -- **D4: the logarithm and modulus brackets of a term `(n+1)^{−s}`, with no axioms
  at all.**

  `log(n+1)` is the log-height of the factor graph of `n + 1` (`Chi.ell`, C8), with `exp(log(n+1)) = n+1`.
  * `R.not_le_of_lt`: a witness of `x < y` refutes `y ≤ x`;
  * **log brackets** from rational exponential enclosures (`R.log_lo`, `R.log_hi`): `exp ℓ₁ ≤ n+1` gives
    `ℓ₁ ≤ log(n+1)` and `n+1 ≤ exp ℓ₂` gives `log(n+1) ≤ ℓ₂` (strict monotonicity, D1); `log(n+1) ≥ 0`;
  * **the modulus bracket uniformly in `σ`** (`R.mod_lo`, `R.mod_hi`): for every real `x ∈ [σ₁, σ₂]`,
    `σ₁ ≥ 0`, `p₁ · exp(σ₂ℓ₂) ≤ 1` gives `p₁ ≤ exp(−x log(n+1))` and `1 ≤ p₂ · exp(σ₁ℓ₁)` gives
    `exp(−x log(n+1)) ≤ p₂` — via `exp q · exp(−q) = 1`, no sign condition on `ℓ₁`.

  Guards: `TDLean/Audit/PureRealWave23.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.TrigBox

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- **A witness of `x < y` refutes `y ≤ x`.** -/
theorem R.not_le_of_lt {x y : R} (h : R.Lt x y) (h' : R.Le y x) : False :=
  Q.not_lt_of_le (h' h.n) h.witness

/-- `log(n+1)`: the log-height of the graph of `n + 1`. -/
def R.lnatP (n : Nat) : R := Chi.ell (TDLean.Factor.Pure.ofNat (n + 1))

theorem R.exp_lnatP (n : Nat) : R.Eqv (R.exp (R.lnatP n)) (R.ofQ (qn (n + 1))) := C.exp_ell_ofNat (Nat.succ_pos n)

/-- `exp a ≤ exp b` forces `a ≤ b`. -/
theorem R.le_of_exp_le {a b : R} (h : R.Le (R.exp a) (R.exp b)) : R.Le a b :=
  R.le_of_not_lt fun hlt => R.not_le_of_lt (R.exp_lt_real hlt) h

/-- **`ℓ₁ ≤ log(n+1)`** from `exp ℓ₁ ≤ n + 1`. -/
theorem R.log_lo {n : Nat} {l1 : Q} (h : R.Le (R.exp (R.ofQ l1)) (R.ofQ (qn (n + 1)))) : R.Le (R.ofQ l1) (R.lnatP n) :=
  R.le_of_exp_le (R.le_of_le_of_eqv h (R.eqv_symm (R.exp_lnatP n)))

/-- **`log(n+1) ≤ ℓ₂`** from `n + 1 ≤ exp ℓ₂`. -/
theorem R.log_hi {n : Nat} {l2 : Q} (h : R.Le (R.ofQ (qn (n + 1))) (R.exp (R.ofQ l2))) : R.Le (R.lnatP n) (R.ofQ l2) :=
  R.le_of_exp_le (R.le_of_eqv_of_le (R.exp_lnatP n) h)

/-- `log(n+1) ≥ 0`. -/
theorem R.lnatP_nonneg (n : Nat) : R.Le (R.ofQ 0) (R.lnatP n) :=
  R.le_of_exp_le (R.le_of_eqv_of_le R.exp_zero (R.le_of_le_of_eqv (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.succ_pos n))))
    (R.eqv_symm (R.exp_lnatP n))))

/-! ### The modulus -/

theorem R.exp_mul_neg (q : Q) : R.Eqv (R.exp (R.ofQ q) * R.exp (-R.ofQ q)) (R.ofQ 1) := R.exp_mul_exp_neg _

/-- `p · exp q ≤ 1` gives `p ≤ exp(−q)`. -/
theorem R.le_exp_neg {p q : Q} (h : R.Le (R.ofQ p * R.exp (R.ofQ q)) (R.ofQ 1)) :
    R.Le (R.ofQ p) (R.exp (-R.ofQ q)) := by
  have E0 := R.exp_nonneg (-R.ofQ q)
  have m := R.mul_le_mul_left E0 h
  have e1 : R.Eqv (R.ofQ p) (R.exp (-R.ofQ q) * (R.ofQ p * R.exp (R.ofQ q))) :=
    R.eqv_trans (RE.eqv [R.ofQ p] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun _ => by pring)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_mul_neg q)))
        (RE.eqv [R.ofQ p, R.exp (R.ofQ q), R.exp (-R.ofQ q)]
          (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 2) (.mul (.var 0) (.var 1))) fun _ => by pring))
  refine R.le_of_eqv_of_le e1 (R.le_of_le_of_eqv m ?_)
  exact RE.eqv [R.exp (-R.ofQ q)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun _ => by pring

/-- `1 ≤ p · exp q` gives `exp(−q) ≤ p`. -/
theorem R.exp_neg_le {p q : Q} (h : R.Le (R.ofQ 1) (R.ofQ p * R.exp (R.ofQ q))) : R.Le (R.exp (-R.ofQ q)) (R.ofQ p) := by
  have E0 := R.exp_nonneg (-R.ofQ q)
  have m := R.mul_le_mul_left E0 h
  refine R.le_of_eqv_of_le (RE.eqv [R.exp (-R.ofQ q)] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun _ => by pring)
    (R.le_of_le_of_eqv m ?_)
  refine R.eqv_trans (RE.eqv [R.ofQ p, R.exp (R.ofQ q), R.exp (-R.ofQ q)]
    (e1 := .mul (.var 2) (.mul (.var 0) (.var 1))) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun _ => by pring) ?_
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.exp_mul_neg q))
    (RE.eqv [R.ofQ p] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun _ => by pring)

/-- `σ₁ ℓ₁ ≤ x L` and `x L ≤ σ₂ ℓ₂` for `x ∈ [σ₁, σ₂]`, `L ∈ [ℓ₁, ℓ₂]`, `σ₁ ≥ 0`, `L ≥ 0`. -/
theorem R.prod_lo {x L : R} {σ1 l1 : Q} (hσ : Q.Le 0 σ1) (hx : R.Le (R.ofQ σ1) x) (hL0 : R.Le (R.ofQ 0) L)
    (hl : R.Le (R.ofQ l1) L) : R.Le (R.ofQ (σ1 * l1)) (x * L) :=
  R.le_trans (R.le_of_eqv_of_le (R.ofQ_mulE σ1 l1) (R.mul_le_mul_ofQ hσ hl))
    (R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.mul_le_mul_left hL0 hx) (R.mul_comm _ _)))

theorem R.prod_hi {x L : R} {σ2 l2 : Q} (hσ : Q.Le 0 σ2) (hx : R.Le x (R.ofQ σ2)) (hL0 : R.Le (R.ofQ 0) L)
    (hl : R.Le L (R.ofQ l2)) : R.Le (x * L) (R.ofQ (σ2 * l2)) :=
  R.le_trans (R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.mul_le_mul_left hL0 hx) (R.mul_comm _ _)))
    (R.le_of_le_of_eqv (R.mul_le_mul_ofQ hσ hl) (R.ofQ_mulE σ2 l2))

/-- **The modulus, lower bound**: `p₁ ≤ exp(−x log(n+1))` for every real `x ≤ σ₂`. -/
theorem R.mod_lo {n : Nat} {x : R} {σ1 σ2 l2 p1 : Q} (hσ1 : Q.Le 0 σ1) (hx1 : R.Le (R.ofQ σ1) x)
    (hx2 : R.Le x (R.ofQ σ2)) (hl : R.Le (R.lnatP n) (R.ofQ l2))
    (h : R.Le (R.ofQ p1 * R.exp (R.ofQ (σ2 * l2))) (R.ofQ 1)) :
    R.Le (R.ofQ p1) (R.exp (-(x * R.lnatP n))) :=
  have hσ2 : Q.Le 0 σ2 := Q.le_trans hσ1 (R.le_of_ofQ_le (R.le_trans hx1 hx2))
  R.le_trans (R.le_exp_neg h) (R.exp_le_exp (R.neg_le_neg (R.prod_hi hσ2 hx2 (R.lnatP_nonneg n) hl)))

/-- **The modulus, upper bound**: `exp(−x log(n+1)) ≤ p₂` for every real `x ≥ σ₁`. -/
theorem R.mod_hi {n : Nat} {x : R} {σ1 l1 p2 : Q} (hσ1 : Q.Le 0 σ1) (hx1 : R.Le (R.ofQ σ1) x)
    (hl : R.Le (R.ofQ l1) (R.lnatP n)) (h : R.Le (R.ofQ 1) (R.ofQ p2 * R.exp (R.ofQ (σ1 * l1)))) :
    R.Le (R.exp (-(x * R.lnatP n))) (R.ofQ p2) :=
  R.le_trans (R.exp_le_exp (R.neg_le_neg (R.prod_lo hσ1 hx1 (R.lnatP_nonneg n) hl))) (R.exp_neg_le h)

end TDLean.PureReal
