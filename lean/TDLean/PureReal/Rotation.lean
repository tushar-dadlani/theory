/-
  TDLean.PureReal.Rotation -- **C4: `cos² + sin² = 1` and the rotation, with no axioms at all.**

  * **The sum rule** for Bishop derivatives (`R.HasDerivOnR.add`), with `ω k = ω₁(2k+1) + ω₂(2k+1)`;
  * **`cos² + sin² = 1`** (`R.cos_sq_add_sin_sq`), by the flow argument: `f = cos·cos + sin·sin` has
    `f' = (−sin)cos + cos(−sin) + cos·sin + sin·cos = 0` on `[−M, M]` (product and sum rules, the
    factors bounded on `[−2M, 2M]`), so `f` is constant (`R.const_of_deriv_zero`) and `f 0 = 1`;
    `M` is the bound of the point, so no case split is needed;
  * **the rotation** `rot t = cos t + i sin t` (`C.rot`): `rot 0 = 1`, **`|rot t|² = 1`**,
    `rot t · conj (rot t) = 1` (so `conj (rot t)` is its inverse, no apartness evidence needed),
    and **`rot` is the flow `F' = iF`** (`C.rot_flow`: the parts of `rot` have the parts of `i · rot`
    as derivatives, `i · rot t = −sin t + i cos t`).

  Guards: `TDLean/Audit/PureRealWave12.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.TrigDeriv

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- **The sum rule**: `(F₁ + F₂)' = G₁ + G₂`. -/
theorem R.HasDerivOnR.add {F1 G1 F2 G2 : R → R} {M : Nat} {ω1 ω2 : Nat → Nat}
    (h1 : R.HasDerivOnR F1 G1 M ω1) (h2 : R.HasDerivOnR F2 G2 M ω2) :
    R.HasDerivOnR (fun x => F1 x + F2 x) (fun x => G1 x + G2 x) M
      (fun k => ω1 (2 * k + 1) + ω2 (2 * k + 1)) := by
  intro k x h hx hh hsm
  have D1 := h1 (2 * k + 1) x h hx hh (R.small_mono hsm (Nat.le_add_right _ _))
  have D2 := h2 (2 * k + 1) x h hx hh (R.small_mono hsm (Nat.le_add_left _ _))
  have E := RE.eqv [F1 (x + h), F1 x, G1 x, F2 (x + h), F2 x, G2 x, h]
    (e1 := .add (.add (.add (.var 0) (.var 3)) (.neg (.add (.var 1) (.var 4))))
      (.neg (.mul (.add (.var 2) (.var 5)) (.var 6))))
    (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 6))))
      (.add (.add (.var 3) (.neg (.var 4))) (.neg (.mul (.var 5) (.var 6))))) fun _ => by pring
  refine R.le_of_eqv_of_le (R.abs_respects E) (R.le_trans (R.abs_add_le _ _) ?_)
  refine R.le_of_le_of_eqv (R.add_le_add D1 D2) ?_
  exact RE.eqv [R.abs h] (e1 := .add (.mul (.const (invSucc (2 * k + 1))) (.var 0)) (.mul (.const (invSucc (2 * k + 1))) (.var 0)))
    (e2 := .mul (.const (invSucc k)) (.var 0)) fun _ => by pring

/-! ### `cos² + sin² = 1` -/

/-- The bound used for every factor: `cos` and `sin` on `[−2M, 2M]`. -/
def rB (M : Nat) : Nat := Cbd (2 * M + 2)

theorem nle_two_mul (M : Nat) : M ≤ 2 * M := Nat.le_mul_of_pos_left M (by decide : 0 < 2)

theorem R.abs_add_mq {x h : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (qn M))) (hh : R.Le (R.abs h) (R.ofQ (qn M))) :
    R.Le (R.abs (x + h)) (R.ofQ (qn (2 * M))) :=
  R.le_of_le_of_eqv (R.le_trans (R.abs_add_le x h) (R.add_le_add hx hh))
    (RE.eqv [] (e1 := .add (.const (qn M)) (.const (qn M))) (e2 := .const (qn (2 * M))) fun _ => by pring)

theorem R.cos_rB {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (qn M))) : R.Le (R.abs (R.cos x)) (R.ofQ (qn (rB M))) :=
  R.cos_bounded (2 * M) x (R.le_mq hx (nle_two_mul M))
theorem R.sin_rB {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (qn M))) : R.Le (R.abs (R.sin x)) (R.ofQ (qn (rB M))) :=
  R.sin_bounded (2 * M) x (R.le_mq hx (nle_two_mul M))

/-- `f = cos·cos + sin·sin`. -/
def R.cs2 (t : R) : R := R.cos t * R.cos t + R.sin t * R.sin t

theorem R.cs2_respects {u v : R} (h : R.Eqv u v) : R.Eqv (R.cs2 u) (R.cs2 v) :=
  R.add_respects (R.mul_respects (R.cos_respects h) (R.cos_respects h))
    (R.mul_respects (R.sin_respects h) (R.sin_respects h))

/-- **`(cos² + sin²)' = 0`** on `[−M, M]`. -/
theorem R.cs2_deriv (M : Nat) : ∃ ω : Nat → Nat, R.HasDerivOnR R.cs2 (fun _ => R.ofQ 0) M ω := by
  have dc := R.HasDerivOnR.mul (B := rB M) (R.cos_hasDerivR M) (R.cos_hasDerivR M)
    (fun _ _ hx hh => R.cos_bounded (2 * M) _ (R.abs_add_mq hx hh)) (fun _ hx => R.cos_rB hx)
    (fun _ hx => R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.sin_rB hx)) (fun _ hx => R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.sin_rB hx))
  have ds := R.HasDerivOnR.mul (B := rB M) (R.sin_hasDerivR M) (R.sin_hasDerivR M)
    (fun _ _ hx hh => R.sin_bounded (2 * M) _ (R.abs_add_mq hx hh)) (fun _ hx => R.sin_rB hx)
    (fun _ hx => R.cos_rB hx) (fun _ hx => R.cos_rB hx)
  exact ⟨_, R.HasDerivOnR.congr (R.HasDerivOnR.add dc ds) fun t =>
    RE.eqv [R.cos t, R.sin t]
      (e1 := .add (.add (.mul (.neg (.var 1)) (.var 0)) (.mul (.var 0) (.neg (.var 1))))
        (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))))
      (e2 := .const 0) fun _ => by pring⟩

/-- **`cos² t + sin² t = 1`** for every real `t`. -/
theorem R.cos_sq_add_sin_sq (y : R) : R.Eqv (R.cos y * R.cos y + R.sin y * R.sin y) (R.ofQ 1) := by
  obtain ⟨ω, hD⟩ := R.cs2_deriv (R.bound y)
  have h0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (qn (R.bound y))) :=
    R.abs_ofQ_le (Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg (Q.le_refl 0))) (Q.ofNat_nonneg _))
  have c := R.const_of_deriv_zero hD R.cs2_respects (R.one_le_bound y) h0 (R.abs_le_bound y)
  refine R.eqv_trans c (R.eqv_trans (R.add_respects (R.mul_respects R.cos_zero R.cos_zero)
    (R.mul_respects R.sin_zero R.sin_zero)) ?_)
  exact RE.eqv [] (e1 := .add (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 0))) (e2 := .const 1)
    fun _ => by pring

/-! ### The rotation -/

namespace C

/-- **The rotation** `rot t = cos t + i sin t`. -/
def rot (t : R) : C := ⟨R.cos t, R.sin t⟩

theorem rot_respects {u v : R} (h : R.Eqv u v) : Eqv (rot u) (rot v) := ⟨R.cos_respects h, R.sin_respects h⟩

/-- `rot 0 = 1`. -/
theorem rot_zero : Eqv (rot (R.ofQ 0)) one := ⟨R.cos_zero, R.sin_zero⟩

/-- **`|rot t|² = 1`**: the rotation stays on the unit circle. -/
theorem normSq_rot (t : R) : R.Eqv (normSq (rot t)) (R.ofQ 1) := R.cos_sq_add_sin_sq t

/-- **`rot t · conj (rot t) = 1`**: the inverse of a rotation is its conjugate. -/
theorem rot_mul_conj (t : R) : Eqv (rot t * conj (rot t)) one :=
  eqv_trans (mul_conj _) (ofR_respects (normSq_rot t))

/-- `i · rot t = −sin t + i cos t`. -/
theorem I_mul_rot (t : R) : Eqv (I * rot t) ⟨-R.sin t, R.cos t⟩ :=
  ⟨RE.eqv [R.cos t, R.sin t] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1))))
      (e2 := .neg (.var 1)) fun _ => by pring,
   RE.eqv [R.cos t, R.sin t] (e1 := .add (.mul (.const 0) (.var 1)) (.mul (.const 1) (.var 0)))
      (e2 := .var 0) fun _ => by pring⟩

/-- **`rot` is the flow `F' = iF`**: on `[−M, M]` the real and imaginary parts of `rot` have the real
and imaginary parts of `i · rot` as derivatives. -/
theorem rot_flow (M : Nat) :
    R.HasDerivOnR (fun t => (rot t).re) (fun t => (I * rot t).re) M (fun k => dC M * (k + 1)) ∧
    R.HasDerivOnR (fun t => (rot t).im) (fun t => (I * rot t).im) M (fun k => dC M * (k + 1)) :=
  ⟨R.HasDerivOnR.congr (R.cos_hasDerivR M) fun t => R.eqv_symm (I_mul_rot t).1,
   R.HasDerivOnR.congr (R.sin_hasDerivR M) fun t => R.eqv_symm (I_mul_rot t).2⟩

end C

end TDLean.PureReal
