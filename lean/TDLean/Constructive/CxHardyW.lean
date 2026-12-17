/-
  TDLean.Constructive.CxHardyW -- **G7g (Hardy): the weight bounds**.

  `w(t) = e^{−at²}λ(t)ⁿe^{βt}`, `λ = cosh(ht) − cos(h/2)`: `w ≥ 0`; `|w| ≤ (e^{hT₀}+1)ⁿe^{|β|T₀}` on `[−T₀, T₀]`;
  `|w| ≤ (h²(c_Q T² + 1/8))ⁿ e^{|β|T}` on `[−T, T]` (`hT ≤ 1`); `w ≥ e^{−ab²}((ha)²/8)ⁿe^{βa}` on `[a, b]`, `a ≥ 0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyPB
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`λ(t) ≥ 0`**: `cosh x ≥ 1 ≥ cos(h/2)`. -/
theorem lam_nonneg (h : Q) (t : R) : R.Le (R.ofQ 0) (lamHR h t) := by
  let x : R := R.ofQ h * t
  let a : R := R.exp (R.ofQ (invSucc 1) * x)
  let b : R := R.exp (-(R.ofQ (invSucc 1) * x))
  have ea : R.Eqv (R.exp x) (a * a) := R.eqv_trans (R.exp_respects (RE.eqv [x] (e1 := .var 0)
    (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0))) fun v => by simp only [RE.ev]; qeq))
    (R.exp_add _ _)
  have eb : R.Eqv (R.exp (-x)) (b * b) := R.eqv_trans (R.exp_respects (RE.eqv [x] (e1 := .neg (.var 0))
    (e2 := .add (.neg (.mul (.const (invSucc 1)) (.var 0))) (.neg (.mul (.const (invSucc 1)) (.var 0)))) fun v => by
      simp only [RE.ev]; qeq)) (R.exp_add _ _)
  have ab : R.Eqv (a * b) (R.ofQ 1) := R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects
    (RE.eqv [x] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const (invSucc 1)) (.var 0)))) (e2 := .const 0)
      fun v => by simp only [RE.ev]; qeq)) R.exp_zero)
  have sq := R.mul_self_nonneg (a + -b)
  have cl := cos_le1 (R.ofQ (invSucc 1) * R.ofQ h)
  -- `λ = ½(a − b)² + (ab − cos) ≥ 0 + (1 − cos)`
  have alg : R.Eqv (lamHR h t) (R.ofQ (invSucc 1) * ((a + -b) * (a + -b)) + (a * b + -R.cos (R.ofQ (invSucc 1) * R.ofQ h))) := by
    refine R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) ea) (R.mul_respects (R.eqv_refl _) eb))
      (R.eqv_refl _)) ?_
    exact RE.eqv [a, b, R.cos (R.ofQ (invSucc 1) * R.ofQ h)]
      (e1 := .add (.add (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 0))) (.mul (.const (invSucc 1)) (.mul (.var 1) (.var 1))))
        (.neg (.var 2)))
      (e2 := .add (.mul (.const (invSucc 1)) (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1)))))
        (.add (.mul (.var 0) (.var 1)) (.neg (.var 2)))) fun v => by simp only [RE.ev]; qeq
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm alg)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.add (.const 1) (.neg (.const 1)))) fun v => by
    simp only [RE.ev]; decide)) (R.add_le_add (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) sq)
      (R.add_le_add (R.le_of_eqv (R.eqv_symm ab)) (R.neg_le_neg cl)))

theorem wHR_nonneg {a : R} (h α : Q) (n : Nat) (t : R) : R.Le (R.ofQ 0) (wHR a h α n t) :=
  R.mul_nonneg (R.mul_nonneg (R.exp_nonneg _) (R.pw_nonneg (lam_nonneg h t) n)) (R.exp_nonneg _)

theorem exp_gauss_le1 {a : R} (ha : R.Le (R.ofQ 0) a) (t : R) : R.Le (R.exp (-(a * (t * t)))) (R.ofQ 1) :=
  R.le_trans (R.exp_mono (R.le_trans (R.neg_le_neg (R.mul_nonneg ha (R.mul_self_nonneg t))) (R.le_of_eqv (RE.eqv []
    (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)))) (R.le_of_eqv R.exp_zero)

theorem abs_qmul_le {h : Q} (h0 : Q.Le 0 h) {t : R} {T : Q} (ht : R.Le (R.abs t) (R.ofQ T)) :
    R.Le (R.abs (R.ofQ h * t)) (R.ofQ h * R.ofQ T) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le h0)) (R.eqv_refl _))))
    (R.mul_le_mul_left' (R.ofQ_le h0) ht)

theorem exp_beta_le {β : Q} {t : R} {T : Q} (ht : R.Le (R.abs t) (R.ofQ T)) :
    R.Le (R.exp (R.ofQ β * t)) (R.exp (R.ofQ (Q.abs β) * R.ofQ T)) :=
  R.exp_mono (R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _)
    (R.mul_respects (R.abs_ofQ_eqv _) (R.eqv_refl _)))) (R.mul_le_mul_left' (R.ofQ_le (abs_nonneg _)) ht)))

/-- **`|w| ≤ (e^{hT₀}+1)ⁿe^{|β|T₀}`** on `[−T₀, T₀]`. -/
theorem wHR_max {a : R} (ha : R.Le (R.ofQ 0) a) {h : Q} (h0 : Q.Le 0 h) (α : Q) (n : Nat) {T0 : Q} {t : R}
    (ht : R.Le (R.abs t) (R.ofQ T0)) :
    R.Le (R.abs (wHR a h α n t)) (R.pw (R.exp (R.ofQ h * R.ofQ T0) + R.ofQ 1) n * R.exp (R.ofQ (Q.abs (bJ α h 0)) * R.ofQ T0)) := by
  refine R.le_trans (R.le_of_eqv (R.abs_of_nonneg (wHR_nonneg h α n t))) ?_
  have l := R.le_trans (R.le_of_eqv (R.eqv_symm (R.abs_of_nonneg (lam_nonneg h t)))) (R.le_trans (lam_crude h t)
    (R.add_le_add (R.exp_mono (abs_qmul_le h0 ht)) (R.le_refl _)))
  have pl := R.pw_mono (lam_nonneg h t) l n
  refine rmul_le2 (R.le_trans (R.mul_le_mul_nonneg (exp_gauss_le1 ha t) (R.pw_nonneg (lam_nonneg h t) n)) (R.le_trans (R.le_of_eqv
    (RE.eqv [R.pw (lamHR h t) n] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by simp only [RE.ev]; qeq)) pl))
    (exp_beta_le ht) (R.pw_nonneg (R.add_nonneg' (R.exp_nonneg _) (R.ofQ_le (by decide))) n) (R.exp_nonneg _)

/-- **`|w| ≤ (h²(c_Q T² + 1/8))ⁿe^{|β|T}`** on `[−T, T]` when `hT ≤ 1`, `h ≤ 2`. -/
theorem wHR_small {a : R} (ha : R.Le (R.ofQ 0) a) {h : Q} (h0 : Q.Le 0 h) (α : Q) (n : Nat) {T : Q} {t : R}
    (ht : R.Le (R.abs t) (R.ofQ T)) (hT1 : Q.Le (h * T) (mq 1)) (h2 : Q.Le (invSucc 1 * h) (mq 1)) :
    R.Le (R.abs (wHR a h α n t))
      (R.pw (R.ofQ (h * h) * (cQ * R.ofQ (T * T) + R.ofQ (invSucc 7))) n * R.exp (R.ofQ (Q.abs (bJ α h 0)) * R.ofQ T)) := by
  refine R.le_trans (R.le_of_eqv (R.abs_of_nonneg (wHR_nonneg h α n t))) ?_
  have hx := abs_qmul_le h0 ht
  have hx1 : R.Le (R.abs (R.ofQ h * t)) (R.ofQ (mq 1)) := R.le_trans hx (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le hT1))
  have hh0 : Q.Le 0 (invSucc 1 * h) := by
    unfold Q.Le at h0 ⊢; unfold invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl] at h0 ⊢
    push_cast at h0 ⊢; omega
  have hy1 : R.Le (R.abs (R.ofQ (invSucc 1) * R.ofQ h)) (R.ofQ (mq 1)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (ofQ_mulE _ _)) (R.abs_of_nonneg (R.ofQ_le hh0)))) (R.ofQ_le h2)
  have la := lam_abs hx1 hy1
  have sq : R.Le (R.abs ((R.ofQ h * t) * (R.ofQ h * t))) (R.ofQ (h * h) * R.ofQ (T * T)) := by
    refine R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (rmul_le2 hx hx (R.mul_nonneg (R.ofQ_le h0)
      (R.le_trans (R.abs_nonneg _) ht)) (R.abs_nonneg _)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.mul (.const h) (.const T)) (.mul (.const h) (.const T)))
      (e2 := .mul (.mul (.const h) (.const h)) (.mul (.const T) (.const T))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den]; push_cast; iring
  have lb : R.Le (lamHR h t) (R.ofQ (h * h) * (cQ * R.ofQ (T * T) + R.ofQ (invSucc 7))) := by
    refine R.le_trans (R.le_abs_self' _) (R.le_trans la (R.le_trans (R.add_le_add (R.mul_le_mul_left' cQ_nonneg sq) (R.le_refl _))
      (R.le_of_eqv ?_)))
    exact RE.eqv [cQ] (e1 := .add (.mul (.var 0) (.mul (.const (h * h)) (.const (T * T))))
        (.mul (.const (invSucc 1)) (.mul (.mul (.const (invSucc 1)) (.const h)) (.mul (.const (invSucc 1)) (.const h)))))
      (e2 := .mul (.const (h * h)) (.add (.mul (.var 0) (.const (T * T))) (.const (invSucc 7)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring
  have pl := R.pw_mono (lam_nonneg h t) lb n
  refine rmul_le2 (R.le_trans (R.mul_le_mul_nonneg (exp_gauss_le1 ha t) (R.pw_nonneg (lam_nonneg h t) n)) (R.le_trans (R.le_of_eqv
    (RE.eqv [R.pw (lamHR h t) n] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by simp only [RE.ev]; qeq)) pl))
    (exp_beta_le ht) (R.pw_nonneg (R.le_trans (lam_nonneg h t) lb) n) (R.exp_nonneg _)

/-- **`w ≥ e^{−ab²}((ha)²/8)ⁿe^{βa}`** on `[a₁, b₁]`, `a₁ ≥ 0`, `h, β ≥ 0`. -/
theorem wHR_min {a : R} {h : Q} (h0 : Q.Le 0 h) (α : Q) (hβ : Q.Le 0 (bJ α h 0)) (n : Nat) {a1 b1 : Q} (ha1 : Q.Le 0 a1)
    {t : R} (hta : R.Le (R.ofQ a1) t) (htb : R.Le t (R.ofQ b1)) (ha : R.Le (R.ofQ 0) a) :
    R.Le ((R.exp (-(a * (R.ofQ b1 * R.ofQ b1))) * R.pw (R.ofQ (invSucc 7) * ((R.ofQ h * R.ofQ a1) * (R.ofQ h * R.ofQ a1))) n) *
      R.exp (R.ofQ (bJ α h 0) * R.ofQ a1)) (wHR a h α n t) := by
  have t0 : R.Le (R.ofQ 0) t := R.le_trans (R.ofQ_le ha1) hta
  have b0 : R.Le (R.ofQ 0) (R.ofQ b1) := R.le_trans t0 htb
  have e1 : R.Le (R.exp (-(a * (R.ofQ b1 * R.ofQ b1)))) (R.exp (-(a * (t * t)))) :=
    R.exp_mono (R.neg_le_neg (R.mul_le_mul_left' ha (rmul_le2 htb htb b0 t0)))
  have hh := R.ofQ_le h0
  have xa : R.Le (R.ofQ h * R.ofQ a1) (R.ofQ h * t) := R.mul_le_mul_left' hh hta
  have xa0 : R.Le (R.ofQ 0) (R.ofQ h * R.ofQ a1) := R.mul_nonneg hh (R.ofQ_le ha1)
  have base0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 7) * ((R.ofQ h * R.ofQ a1) * (R.ofQ h * R.ofQ a1))) :=
    R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.mul_self_nonneg _)
  have bl : R.Le (R.ofQ (invSucc 7) * ((R.ofQ h * R.ofQ a1) * (R.ofQ h * R.ofQ a1))) (lamHR h t) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) (rmul_le2 xa xa (R.le_trans xa0 xa) xa0))
      (lam_lo (R.le_trans xa0 xa))
  have p1 := R.pw_mono base0 bl n
  have x1 : R.Le (R.exp (R.ofQ (bJ α h 0) * R.ofQ a1)) (R.exp (R.ofQ (bJ α h 0) * t)) :=
    R.exp_mono (R.mul_le_mul_left' (R.ofQ_le hβ) hta)
  exact rmul_le2 (rmul_le2 e1 p1 (R.exp_nonneg _) (R.pw_nonneg base0 n)) x1
    (R.mul_nonneg (R.exp_nonneg _) (R.pw_nonneg (lam_nonneg h t) n)) (R.exp_nonneg _)

end Cx

end TDLean.Constructive
