/-
  TDLean.PureReal.RotAdd -- **C7: the addition law of the rotation, with no axioms at all.**

  `cos(t + b) = cos t cos b − sin t sin b`, `sin(t + b) = sin t cos b + cos t sin b`, so
  **`rot (t + b) = rot t · rot b`**. By the flow argument, without squares:
  * the translation rule for Bishop derivatives (`R.HasDerivOnR.shift`): `F' = G` on `[−(M+K), M+K]`
    gives `(F(· + b))' = G(· + b)` on `[−M, M]` for `|b| ≤ K`;
  * for fixed `b`, `P(t) = cos(t+b) cos t + sin(t+b) sin t` and `Q(t) = sin(t+b) cos t − cos(t+b) sin t`
    have derivative `0` (four product rules), so `P ≡ P(0) = cos b`, `Q ≡ Q(0) = sin b`;
  * `P cos t − Q sin t = cos(t+b)(cos² t + sin² t) = cos(t+b)` and `Q cos t + P sin t = sin(t+b)` (C4).
  `−sin` enters as the series of the negated coefficients (`ser (−sinC)`), whose derivative is
  `ser (−cosC) = −cos` (C3).

  Guards: `TDLean/Audit/PureRealWave15.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.Log

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- **The translation rule**: `(F(· + b))' = G(· + b)`. -/
theorem R.HasDerivOnR.shift {F G : R → R} {M K : Nat} {ω : Nat → Nat} (hD : R.HasDerivOnR F G (M + K) ω)
    (hF : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v)) {b : R} (hb : R.Le (R.abs b) (R.ofQ (qn K))) :
    R.HasDerivOnR (fun t => F (t + b)) (fun t => G (t + b)) M ω := by
  intro k x h hx hh hsm
  have hxb : R.Le (R.abs (x + b)) (R.ofQ (qn (M + K))) :=
    R.le_of_le_of_eqv (R.le_trans (R.abs_add_le x b) (R.add_le_add hx hb))
      (RE.eqv [] (e1 := .add (.const (qn M)) (.const (qn K))) (e2 := .const (qn (M + K))) fun _ => by pring)
  have D := hD k (x + b) h hxb (R.le_mq hh (Nat.le_add_right M K)) hsm
  have e : R.Eqv (F ((x + h) + b)) (F ((x + b) + h)) :=
    hF (RE.eqv [x, h, b] (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.add (.var 0) (.var 2)) (.var 1))
      fun _ => by pring)
  exact R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.add_respects e (R.eqv_refl _)) (R.eqv_refl _))) D

namespace RotT

/-- One bound for every factor: `cos`, `sin` and their negated series on `[−(2M+K), 2M+K]`. -/
def Bc (M K : Nat) : Nat := Cbd (2 * M + K + 2)

theorem le_sum3 (M K : Nat) : M + K ≤ 2 * M + K :=
  Nat.add_le_add_right (Nat.le_mul_of_pos_left M (by decide)) K

theorem bnd {c : Nat → Q} (hc : CB c) {M K : Nat} {z : R} {N : Nat} (hz : R.Le (R.abs z) (R.ofQ (qn N)))
    (hN : N ≤ 2 * M + K) : R.Le (R.abs (R.ser c hc z)) (R.ofQ (qn (Bc M K))) :=
  R.ser_bounded hc (2 * M + K) z (R.le_mq hz hN)

theorem abs_add_K {x b : R} {M K : Nat} (hx : R.Le (R.abs x) (R.ofQ (qn M))) (hb : R.Le (R.abs b) (R.ofQ (qn K))) :
    R.Le (R.abs (x + b)) (R.ofQ (qn (M + K))) :=
  R.le_of_le_of_eqv (R.le_trans (R.abs_add_le x b) (R.add_le_add hx hb))
    (RE.eqv [] (e1 := .add (.const (qn M)) (.const (qn K))) (e2 := .const (qn (M + K))) fun _ => by pring)

theorem abs_add2_K {x h b : R} {M K : Nat} (hx : R.Le (R.abs x) (R.ofQ (qn M))) (hh : R.Le (R.abs h) (R.ofQ (qn M)))
    (hb : R.Le (R.abs b) (R.ofQ (qn K))) : R.Le (R.abs ((x + h) + b)) (R.ofQ (qn (2 * M + K))) :=
  R.le_of_le_of_eqv (R.le_trans (R.abs_add_le _ b) (R.add_le_add (R.abs_add_mq hx hh) hb))
    (RE.eqv [] (e1 := .add (.const (qn (2 * M))) (.const (qn K))) (e2 := .const (qn (2 * M + K))) fun _ => by pring)

/-- The negated series: `−sin` and `−cos`. -/
def nsin (t : R) : R := R.ser (fun k => -sinC k) (negC_bd sinC_bd) t
def ncos (t : R) : R := R.ser (shiftC (fun k => -sinC k)) (shiftC_bd (negC_bd sinC_bd)) t

theorem nsin_eqv (t : R) : R.Eqv (nsin t) (-R.sin t) := R.ser_neg sinC_bd t
theorem ncos_eqv (t : R) : R.Eqv (ncos t) (-R.cos t) := R.ser_neg cosC_bd t

/-- `P(t) = cos(t+b) cos t + sin(t+b) sin t`. -/
def P (b t : R) : R := R.cos (t + b) * R.cos t + R.sin (t + b) * R.sin t
/-- `Q(t) = sin(t+b) cos t + cos(t+b)(−sin t)`. -/
def Qf (b t : R) : R := R.sin (t + b) * R.cos t + R.cos (t + b) * nsin t

theorem add_resp {u v b : R} (h : R.Eqv u v) : R.Eqv (u + b) (v + b) := R.add_respects h (R.eqv_refl b)

theorem P_respects (b : R) {u v : R} (h : R.Eqv u v) : R.Eqv (P b u) (P b v) :=
  R.add_respects (R.mul_respects (R.cos_respects (add_resp h)) (R.cos_respects h))
    (R.mul_respects (R.sin_respects (add_resp h)) (R.sin_respects h))

theorem Q_respects (b : R) {u v : R} (h : R.Eqv u v) : R.Eqv (Qf b u) (Qf b v) :=
  R.add_respects (R.mul_respects (R.sin_respects (add_resp h)) (R.cos_respects h))
    (R.mul_respects (R.cos_respects (add_resp h)) (R.ser_respects _ h))

/-- **`P' = 0`.** -/
theorem P_deriv (b : R) (M K : Nat) (hb : R.Le (R.abs b) (R.ofQ (qn K))) :
    ∃ ω : Nat → Nat, R.HasDerivOnR (P b) (fun _ => R.ofQ 0) M ω := by
  have dcb := R.HasDerivOnR.shift (R.cos_hasDerivR (M + K)) R.cos_respects hb
  have dsb := R.HasDerivOnR.shift (R.sin_hasDerivR (M + K)) R.sin_respects hb
  have t1 := R.HasDerivOnR.mul (B := Bc M K) dcb (R.cos_hasDerivR M)
    (fun _ _ hx hh => bnd cosC_bd (abs_add2_K hx hh hb) (Nat.le_refl _))
    (fun _ hx => bnd cosC_bd hx (Nat.le_trans (Nat.le_add_right M K) (le_sum3 M K)))
    (fun _ hx => R.abs_neg_mq (bnd sinC_bd (abs_add_K hx hb) (le_sum3 M K)))
    (fun _ hx => R.abs_neg_mq (bnd sinC_bd hx (Nat.le_trans (Nat.le_add_right M K) (le_sum3 M K))))
  have t2 := R.HasDerivOnR.mul (B := Bc M K) dsb (R.sin_hasDerivR M)
    (fun _ _ hx hh => bnd sinC_bd (abs_add2_K hx hh hb) (Nat.le_refl _))
    (fun _ hx => bnd sinC_bd hx (Nat.le_trans (Nat.le_add_right M K) (le_sum3 M K)))
    (fun _ hx => bnd cosC_bd (abs_add_K hx hb) (le_sum3 M K))
    (fun _ hx => bnd cosC_bd hx (Nat.le_trans (Nat.le_add_right M K) (le_sum3 M K)))
  exact ⟨_, R.HasDerivOnR.congr (R.HasDerivOnR.add t1 t2) fun t =>
    RE.eqv [R.cos (t + b), R.sin (t + b), R.cos t, R.sin t]
      (e1 := .add (.add (.mul (.neg (.var 1)) (.var 2)) (.mul (.var 0) (.neg (.var 3))))
        (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))
      (e2 := .const 0) fun _ => by pring⟩

/-- **`Q' = 0`.** -/
theorem Q_deriv (b : R) (M K : Nat) (hb : R.Le (R.abs b) (R.ofQ (qn K))) :
    ∃ ω : Nat → Nat, R.HasDerivOnR (Qf b) (fun _ => R.ofQ 0) M ω := by
  have dcb := R.HasDerivOnR.shift (R.cos_hasDerivR (M + K)) R.cos_respects hb
  have dsb := R.HasDerivOnR.shift (R.sin_hasDerivR (M + K)) R.sin_respects hb
  have dns := R.ser_hasDerivR (negC_bd sinC_bd) M
  have t1 := R.HasDerivOnR.mul (B := Bc M K) dsb (R.cos_hasDerivR M)
    (fun _ _ hx hh => bnd sinC_bd (abs_add2_K hx hh hb) (Nat.le_refl _))
    (fun _ hx => bnd cosC_bd hx (Nat.le_trans (Nat.le_add_right M K) (le_sum3 M K)))
    (fun _ hx => bnd cosC_bd (abs_add_K hx hb) (le_sum3 M K))
    (fun _ hx => R.abs_neg_mq (bnd sinC_bd hx (Nat.le_trans (Nat.le_add_right M K) (le_sum3 M K))))
  have t2 := R.HasDerivOnR.mul (B := Bc M K) dcb dns
    (fun _ _ hx hh => bnd cosC_bd (abs_add2_K hx hh hb) (Nat.le_refl _))
    (fun _ hx => bnd (negC_bd sinC_bd) hx (Nat.le_trans (Nat.le_add_right M K) (le_sum3 M K)))
    (fun _ hx => R.abs_neg_mq (bnd sinC_bd (abs_add_K hx hb) (le_sum3 M K)))
    (fun _ hx => bnd (shiftC_bd (negC_bd sinC_bd)) hx (Nat.le_trans (Nat.le_add_right M K) (le_sum3 M K)))
  refine ⟨_, R.HasDerivOnR.congr (R.HasDerivOnR.add t1 t2) fun t => ?_⟩
  have e := R.add_respects (R.add_respects (R.eqv_refl (R.cos (t + b) * R.cos t))
      (R.eqv_refl (R.sin (t + b) * -R.sin t)))
    (R.add_respects (R.mul_respects (R.eqv_refl (-R.sin (t + b))) (nsin_eqv t))
      (R.mul_respects (R.eqv_refl (R.cos (t + b))) (ncos_eqv t)))
  refine R.eqv_trans e ?_
  exact RE.eqv [R.cos (t + b), R.sin (t + b), R.cos t, R.sin t]
    (e1 := .add (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.neg (.var 3))))
      (.add (.mul (.neg (.var 1)) (.neg (.var 3))) (.mul (.var 0) (.neg (.var 2)))))
    (e2 := .const 0) fun _ => by pring

/-- A zero derivative on `[−M, M]` with `M = bound t` makes `F t = F 0`. -/
theorem const_at {F : R → R} (hF : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v))
    (hD : ∀ M, ∃ ω : Nat → Nat, R.HasDerivOnR F (fun _ => R.ofQ 0) M ω) (t : R) :
    R.Eqv (F t) (F (R.ofQ 0)) := by
  obtain ⟨ω, h⟩ := hD (R.bound t)
  exact R.const_of_deriv_zero h hF (R.one_le_bound t)
    (R.abs_ofQ_le (Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg (Q.le_refl 0))) (Q.ofNat_nonneg _))) (R.abs_le_bound t)

theorem zero_add_eqv (b : R) : R.Eqv (R.ofQ 0 + b) b :=
  RE.eqv [b] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun _ => by pring

theorem P_zero (b : R) : R.Eqv (P b (R.ofQ 0)) (R.cos b) :=
  R.eqv_trans (R.add_respects (R.mul_respects (R.cos_respects (zero_add_eqv b)) R.cos_zero)
    (R.mul_respects (R.sin_respects (zero_add_eqv b)) R.sin_zero))
    (RE.eqv [R.cos b, R.sin b] (e1 := .add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0))) (e2 := .var 0)
      fun _ => by pring)

theorem Q_zero (b : R) : R.Eqv (Qf b (R.ofQ 0)) (R.sin b) :=
  R.eqv_trans (R.add_respects (R.mul_respects (R.sin_respects (zero_add_eqv b)) R.cos_zero)
    (R.mul_respects (R.cos_respects (zero_add_eqv b)) (R.eqv_trans (nsin_eqv _) (R.neg_respects R.sin_zero))))
    (RE.eqv [R.cos b, R.sin b] (e1 := .add (.mul (.var 1) (.const 1)) (.mul (.var 0) (.neg (.const 0)))) (e2 := .var 1)
      fun _ => by pring)

theorem P_const (b t : R) : R.Eqv (P b t) (R.cos b) :=
  R.eqv_trans (const_at (P_respects b) (fun M => P_deriv b M (R.bound b) (R.abs_le_bound b)) t) (P_zero b)

theorem Q_const (b t : R) : R.Eqv (Qf b t) (R.sin b) :=
  R.eqv_trans (const_at (Q_respects b) (fun M => Q_deriv b M (R.bound b) (R.abs_le_bound b)) t) (Q_zero b)

end RotT

open RotT in
/-- **`cos(t + b) = cos t cos b − sin t sin b`.** -/
theorem R.cos_add (t b : R) : R.Eqv (R.cos (t + b)) (R.cos t * R.cos b + -(R.sin t * R.sin b)) := by
  -- `P cos t − Q sin t = cos(t+b)(cos² t + sin² t)`
  have e1 : R.Eqv (P b t * R.cos t + -(Qf b t * R.sin t))
      (R.cos (t + b) * (R.cos t * R.cos t + R.sin t * R.sin t)) := by
    have e := R.add_respects (R.eqv_refl (P b t * R.cos t))
      (R.neg_respects (R.mul_respects (R.add_respects (R.eqv_refl (R.sin (t + b) * R.cos t))
        (R.mul_respects (R.eqv_refl (R.cos (t + b))) (nsin_eqv t))) (R.eqv_refl (R.sin t))))
    exact R.eqv_trans e (RE.eqv [R.cos (t + b), R.sin (t + b), R.cos t, R.sin t]
      (e1 := .add (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.var 2))
        (.neg (.mul (.add (.mul (.var 1) (.var 2)) (.mul (.var 0) (.neg (.var 3)))) (.var 3))))
      (e2 := .mul (.var 0) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))) fun _ => by pring)
  have e2 : R.Eqv (R.cos (t + b) * (R.cos t * R.cos t + R.sin t * R.sin t)) (R.cos (t + b)) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.cos_sq_add_sin_sq t))
      (RE.eqv [R.cos (t + b)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun _ => by pring)
  refine R.eqv_trans (R.eqv_symm (R.eqv_trans e1 e2)) ?_
  refine R.eqv_trans (R.add_respects (R.mul_respects (P_const b t) (R.eqv_refl _))
    (R.neg_respects (R.mul_respects (Q_const b t) (R.eqv_refl _)))) ?_
  exact RE.eqv [R.cos t, R.sin t, R.cos b, R.sin b]
    (e1 := .add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1))))
    (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) fun _ => by pring

open RotT in
/-- **`sin(t + b) = sin t cos b + cos t sin b`.** -/
theorem R.sin_add (t b : R) : R.Eqv (R.sin (t + b)) (R.sin t * R.cos b + R.cos t * R.sin b) := by
  -- `Q cos t + P sin t = sin(t+b)(cos² t + sin² t)`
  have e1 : R.Eqv (Qf b t * R.cos t + P b t * R.sin t)
      (R.sin (t + b) * (R.cos t * R.cos t + R.sin t * R.sin t)) := by
    have e := R.add_respects (R.mul_respects (R.add_respects (R.eqv_refl (R.sin (t + b) * R.cos t))
        (R.mul_respects (R.eqv_refl (R.cos (t + b))) (nsin_eqv t))) (R.eqv_refl (R.cos t)))
      (R.eqv_refl (P b t * R.sin t))
    exact R.eqv_trans e (RE.eqv [R.cos (t + b), R.sin (t + b), R.cos t, R.sin t]
      (e1 := .add (.mul (.add (.mul (.var 1) (.var 2)) (.mul (.var 0) (.neg (.var 3)))) (.var 2))
        (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.var 3)))
      (e2 := .mul (.var 1) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))) fun _ => by pring)
  have e2 : R.Eqv (R.sin (t + b) * (R.cos t * R.cos t + R.sin t * R.sin t)) (R.sin (t + b)) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.cos_sq_add_sin_sq t))
      (RE.eqv [R.sin (t + b)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun _ => by pring)
  refine R.eqv_trans (R.eqv_symm (R.eqv_trans e1 e2)) ?_
  refine R.eqv_trans (R.add_respects (R.mul_respects (Q_const b t) (R.eqv_refl _))
    (R.mul_respects (P_const b t) (R.eqv_refl _))) ?_
  exact RE.eqv [R.cos t, R.sin t, R.cos b, R.sin b]
    (e1 := .add (.mul (.var 3) (.var 0)) (.mul (.var 2) (.var 1)))
    (e2 := .add (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3))) fun _ => by pring

/-- **`rot (t + b) = rot t · rot b`**: the rotation is a homomorphism from `(ℝ, +)` to the unit circle. -/
theorem C.rot_add (t b : R) : C.Eqv (C.rot (t + b)) (C.rot t * C.rot b) :=
  ⟨R.cos_add t b, R.eqv_trans (R.sin_add t b) (R.add_comm _ _)⟩

end TDLean.PureReal
