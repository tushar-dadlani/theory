/-
  TDLean.Constructive.CxZetaLineZero -- **exact zeros of `ζ` on the critical line from a sign
  change of Hardy's `Z`**: if `Z(a)`, `Z(b)` have opposite signs and `Ξ` is locally non-vanishing on
  `[a, b]` (`Cx.LocNZ`, the constructive substitute for deciding signs), the bisection of
  `Cx.exact_ivt` converges to a real `t ∈ [a, b]` with `Ξ(t) = 0` and **`ζ(1/2 + it) = 0`**
  (`Cx.zeta_line_zero`). Local non-vanishing of `Ξ` is a hypothesis here.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxExactIVT
import TDLean.Constructive.CxXiIVT
import TDLean.Constructive.CxFTA
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem q_half_inv (k : Nat) : Q.Eqv ((mq 2 * invSucc k) * (mq (k + 1) * invSucc 1)) 1 := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem q_sq_half (k : Nat) : Q.Eqv (invSucc k * invSucc k * (mq (k + 1) * invSucc 1)) (invSucc (2 * k + 1)) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

/-- **`x² ≤ 0 ⇒ x ≤ 0`**, via `2εx ≤ x² + ε²`. -/
theorem le_zero_of_sq {x : R} (h : R.Le (x * x) (R.ofQ 0)) : R.Le x (R.ofQ 0) := by
  refine R.le_of_le_add_small (c := 1) fun k => ?_
  have s1 := R.mul_self_nonneg (x + -R.ofQ (invSucc k))
  have A : R.Le (R.ofQ (mq 2 * invSucc k) * x) (x * x + R.ofQ (invSucc k * invSucc k)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .mul (.const (mq 2 * invSucc k)) (.var 0))
      (e2 := .add (.mul (.const (mq 2 * invSucc k)) (.var 0)) (.const 0)) fun v => by qr2))
      (R.le_trans (R.add_le_add (R.le_refl _) s1) (R.le_of_eqv (RE.eqv [x]
        (e1 := .add (.mul (.const (mq 2 * invSucc k)) (.var 0))
          (.mul (.add (.var 0) (.neg (.const (invSucc k)))) (.add (.var 0) (.neg (.const (invSucc k))))))
        (e2 := .add (.mul (.var 0) (.var 0)) (.const (invSucc k * invSucc k))) fun v => by
          simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt invSucc
          simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring)))
  have B : R.Le (R.ofQ (mq 2 * invSucc k) * x) (R.ofQ (invSucc k * invSucc k)) :=
    R.le_trans A (R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 0) (.const (invSucc k * invSucc k))) (e2 := .const (invSucc k * invSucc k))
      fun v => by qr2)))
  have C := R.mul_le_mul_nonneg B (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg (k + 1)) (invSucc_nonneg 1)))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans C (R.le_trans
    (R.le_of_eqv (y := R.ofQ (invSucc k * invSucc k * (mq (k + 1) * invSucc 1))) ?_) ?_))
  · exact R.eqv_trans (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qr2)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (Q.eqv_symm (q_half_inv k))))
        (RE.eqv [x] (e1 := .mul (.var 0) (.const ((mq 2 * invSucc k) * (mq (k + 1) * invSucc 1))))
          (e2 := .mul (.mul (.const (mq 2 * invSucc k)) (.var 0)) (.const (mq (k + 1) * invSucc 1)))
          fun v => by simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv mq ofInt invSucc
                      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring))
  · exact RE.eqv [] (e1 := .mul (.const (invSucc k * invSucc k)) (.const (mq (k + 1) * invSucc 1)))
      (e2 := .const (invSucc k * invSucc k * (mq (k + 1) * invSucc 1))) fun _ => Q.eqv_refl _
  · exact R.le_trans (R.ofQ_le (Q.le_trans (Q.le_of_eqv (q_sq_half k)) (Q.le_trans
      (invSucc_anti (by omega)) (one_mul_inv k)))) (R.le_of_eqv (RE.eqv []
        (e1 := .const (ofInt ((1 : Nat) : Int) * invSucc k))
        (e2 := .add (.const 0) (.const (ofInt ((1 : Nat) : Int) * invSucc k))) fun v => by qr2))

/-- **`|z|² = 0 ⇒ z = 0`.** -/
theorem eqv_zero_of_normSq {z : Cx} (h : R.Eqv (normSq z) (R.ofQ 0)) : Eqv z (ofR (R.ofQ 0)) := by
  have h1 : R.Le (norm z * norm z) (R.ofQ 0) :=
    R.le_trans (norm_sq_le_two z) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg 2) (R.le_of_eqv h))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const 0)) (e2 := .const 0) fun v => by qr2)))
  refine eqv_of_norm_sub (R.le_of_eqv_of_le (norm_respects ?_) (le_zero_of_sq h1))
  exact ⟨RE.eqv [z.re] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qr2,
    RE.eqv [z.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qr2⟩

/-- `Ξ(t) = 0 ⇒ ζ(1/2 + it) = 0`. -/
theorem zeta_of_xi {t : R} (h : R.Eqv (RXi t) (R.ofQ 0)) : Eqv (zLine t) (ofR (R.ofQ 0)) := by
  have e : R.Eqv (normSq (zLine t)) (RXi t * RXi t * (hzc t * hzc t)) :=
    R.eqv_trans (R.eqv_symm (HZ_sq t)) (RE.eqv [RXi t, hzc t]
      (e1 := .mul (.mul (.neg (.var 0)) (.var 1)) (.mul (.neg (.var 0)) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qringc)
  refine eqv_zero_of_normSq (R.eqv_trans e (R.eqv_trans (R.mul_respects (R.mul_respects h h) (R.eqv_refl _))
    (RE.eqv [hzc t] (e1 := .mul (.mul (.const 0) (.const 0)) (.mul (.var 0) (.var 0))) (e2 := .const 0)
      fun v => by qringc)))

theorem zInv {a b : Q} (hab : Q.Lt 0 (b + -a)) (hZa : R.Le (R.ofQ 0) (HZ (R.ofQ a)))
    (hZb : R.Le (HZ (R.ofQ b)) (R.ofQ 0)) : BInv RXi a b (a, b) :=
  ⟨hab, RXi_nonpos_of hZa, RXi_nonneg_of hZb, Q.le_refl _, Q.le_refl _⟩

theorem zInv' {a b : Q} (hab : Q.Lt 0 (b + -a)) (hZa : R.Le (HZ (R.ofQ a)) (R.ofQ 0))
    (hZb : R.Le (R.ofQ 0) (HZ (R.ofQ b))) : BInv (fun t => -RXi t) a b (a, b) :=
  ⟨hab, R.le_trans (R.neg_le_neg (RXi_nonneg_of hZa)) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2)),
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qr2))
      (R.neg_le_neg (RXi_nonpos_of hZb)), Q.le_refl _, Q.le_refl _⟩

/-- The zero for `Z(a) ≥ 0 ≥ Z(b)`. -/
def zZero {a b : Q} (hab : Q.Lt 0 (b + -a)) (hZa : R.Le (R.ofQ 0) (HZ (R.ofQ a)))
    (hZb : R.Le (HZ (R.ofQ b)) (R.ofQ 0)) (H : LocNZ RXi a b) {L : Nat} (hL : Q.Le (b + -a) (mq (L + 1))) : R :=
  exactZ RXi H (zInv hab hZa hZb) hL

/-- **A sign change of Hardy's `Z` with `Ξ` locally non-vanishing gives an exact zero of `ζ` on the
critical line**: `t ∈ [a, b]` with `Ξ(t) = 0` and `ζ(1/2 + it) = 0` (here `Z(a) ≥ 0 ≥ Z(b)`). -/
theorem zeta_line_zero {T L : Nat} {a b : Q} (hab : Q.Lt 0 (b + -a)) (hTa : Q.Le (-(mq T)) a)
    (hTb : Q.Le b (mq T)) (hL : Q.Le (b + -a) (mq (L + 1)))
    (hZa : R.Le (R.ofQ 0) (HZ (R.ofQ a))) (hZb : R.Le (HZ (R.ofQ b)) (R.ofQ 0)) (H : LocNZ RXi a b) :
    R.Eqv (RXi (zZero hab hZa hZb H hL)) (R.ofQ 0) ∧ Eqv (zLine (zZero hab hZa hZb H hL)) (ofR (R.ofQ 0)) ∧
      R.Le (R.ofQ a) (zZero hab hZa hZb H hL) ∧ R.Le (zZero hab hZa hZb H hL) (R.ofQ b) := by
  obtain ⟨h1, h2, h3⟩ := exact_ivt RXi H (zInv hab hZa hZb) hL hTa hTb (xiω (T + 1)) (fun k x y hx hy h => RXi_uc k hx hy h)
  exact ⟨h1, zeta_of_xi h1, h2, h3⟩

theorem eqv0_of_neg {x : R} (h : R.Eqv (-x) (R.ofQ 0)) : R.Eqv x (R.ofQ 0) :=
  R.eqv_trans (RE.eqv [x] (e1 := .var 0) (e2 := .neg (.neg (.var 0))) fun v => by qringc)
    (R.eqv_trans (R.neg_respects h) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2))

/-- The zero for `Z(a) ≤ 0 ≤ Z(b)`. -/
def zZero' {a b : Q} (hab : Q.Lt 0 (b + -a)) (hZa : R.Le (HZ (R.ofQ a)) (R.ofQ 0))
    (hZb : R.Le (R.ofQ 0) (HZ (R.ofQ b))) (H : LocNZ (fun t => -RXi t) a b) {L : Nat}
    (hL : Q.Le (b + -a) (mq (L + 1))) : R :=
  exactZ (fun t => -RXi t) H (zInv' hab hZa hZb) hL

/-- **The same for `Z(a) ≤ 0 ≤ Z(b)`.** -/
theorem zeta_line_zero' {T L : Nat} {a b : Q} (hab : Q.Lt 0 (b + -a)) (hTa : Q.Le (-(mq T)) a)
    (hTb : Q.Le b (mq T)) (hL : Q.Le (b + -a) (mq (L + 1)))
    (hZa : R.Le (HZ (R.ofQ a)) (R.ofQ 0)) (hZb : R.Le (R.ofQ 0) (HZ (R.ofQ b)))
    (H : LocNZ (fun t => -RXi t) a b) :
    R.Eqv (RXi (zZero' hab hZa hZb H hL)) (R.ofQ 0) ∧ Eqv (zLine (zZero' hab hZa hZb H hL)) (ofR (R.ofQ 0)) ∧
      R.Le (R.ofQ a) (zZero' hab hZa hZb H hL) ∧ R.Le (zZero' hab hZa hZb H hL) (R.ofQ b) := by
  have hneg : ∀ u v : R, R.Eqv (R.abs (-u + -(-v))) (R.abs (u + -v)) := fun u v =>
    R.eqv_trans (R.abs_respects (RE.eqv [u, v] (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qringc)) (R.abs_neg_eqv _)
  obtain ⟨h1, h2, h3⟩ := exact_ivt (fun t => -RXi t) H (zInv' hab hZa hZb) hL hTa hTb (xiω (T + 1))
    (fun k x y hx hy h => R.le_of_eqv_of_le (hneg _ _) (RXi_uc k hx hy h))
  have h1' : R.Eqv (-RXi (zZero' hab hZa hZb H hL)) (R.ofQ 0) := h1
  have hx := eqv0_of_neg h1'
  exact ⟨hx, zeta_of_xi hx, h2, h3⟩

end Cx

end TDLean.Constructive
