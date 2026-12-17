/-
Constructive analysis, wave 788: **the three-lines theorem for a vertical strip** (unconditional tool).

Let `F` be holomorphic on every rectangle `[a, X] × [−(T+1), T+1]`, of exponential type in the strip
(`|F|² ≤ exp (A·k + B)` on `|Im z| ≤ k`), with `|F|² ≤ 1` on the line `Re z = a` and
`exp(2κ(X − a))·|F|² ≤ 1` on the line `Re z = X`, for a rational `κ` of either sign. Then
`exp(2κ(Re z − a))·|F(z)|² ≤ 1` on the whole strip (`Cx.strip_three`): the bound interpolates linearly in the
exponent between the two lines. `2κ` is written `κ + κ`.

Route: the strip principle `strip_pl` (wave 787) for `F(z)·exp(κ(z − a))`, whose modulus squared is
`|F|²·exp(2κ(x − a))`; the linear weight is bounded on the strip, so the product is again of exponential type.

* `Cx.plLns` — the modulus of the weighted function.
* `Cx.plLinBd` — the linear weight is bounded on the strip.
* `Cx.strip_three` — **the three-lines theorem**.

Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPLStrip
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- Twice the real part of `κ(z − a)`. -/
theorem plLre (κ a : Q) (z : Cx) :
    R.Eqv ((ofR (R.ofQ κ) * (z + -ofR (R.ofQ a))).re + (ofR (R.ofQ κ) * (z + -ofR (R.ofQ a))).re)
      (R.ofQ (κ + κ) * (z.re + -R.ofQ a)) := by
  change R.Eqv ((R.ofQ κ * (z.re + -R.ofQ a) + -(R.ofQ 0 * (z.im + -R.ofQ 0))) +
    (R.ofQ κ * (z.re + -R.ofQ a) + -(R.ofQ 0 * (z.im + -R.ofQ 0)))) _
  exact RE.eqv [z.re, z.im]
    (e1 := .add (.add (.mul (.const κ) (.add (.var 0) (.neg (.const a))))
        (.neg (.mul (.const 0) (.add (.var 1) (.neg (.const 0))))))
      (.add (.mul (.const κ) (.add (.var 0) (.neg (.const a))))
        (.neg (.mul (.const 0) (.add (.var 1) (.neg (.const 0)))))))
    (e2 := .mul (.const (κ + κ)) (.add (.var 0) (.neg (.const a)))) fun v => by qr2

/-- `|u · exp(κ(z − a))|² = |u|² · exp(2κ(x − a))`. -/
theorem plLns (u : Cx) (κ a : Q) (z : Cx) :
    R.Eqv (normSq (u * exp (ofR (R.ofQ κ) * (z + -ofR (R.ofQ a)))))
      (normSq u * R.exp (R.ofQ (κ + κ) * (z.re + -R.ofQ a))) :=
  R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _)
    (R.eqv_trans (normSq_exp _) (R.exp_respects (plLre κ a z))))

/-- The linear weight is bounded on the strip (no sign condition on `c`). -/
theorem plLinBd (c a X : Q) : ∃ D : Nat, ∀ x : R, R.Le (R.ofQ a) x → R.Le x (R.ofQ X) →
    R.Le (R.ofQ c * (x + -R.ofQ a)) (R.ofQ (mq D)) := by
  have hC : R.Le (R.abs (R.ofQ c)) (R.ofQ (mq (R.bound (R.ofQ c)))) := R.abs_le_bound _
  have hD : R.Le (R.abs (R.ofQ X + -R.ofQ a)) (R.ofQ (mq (R.bound (R.ofQ X + -R.ofQ a)))) :=
    R.abs_le_bound _
  generalize R.bound (R.ofQ c) = C at hC
  generalize R.bound (R.ofQ X + -R.ofQ a) = D at hD
  refine ⟨C * D, fun x h1 h2 => ?_⟩
  have habs : R.Le (R.abs (x + -R.ofQ a)) (R.ofQ (mq D)) :=
    R.abs_le_of_both (R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_trans (R.le_abs_self' _) hD))
      (R.le_of_sub_nonneg (R.le_of_le_of_eqv
        (R.add_nonneg' (R.sub_nonneg h1) (R.ofQ_le (ofInt_nonneg D)))
        (RE.eqv [x] (e1 := .add (.add (.var 0) (.neg (.const a))) (.const (mq D)))
          (e2 := .add (.const (mq D)) (.neg (.neg (.add (.var 0) (.neg (.const a)))))) fun v => by qr2)))
  exact R.le_trans (R.le_abs_self' _) (R.le_trans (R.abs_mul_le_of (ofInt_nonneg C) hC)
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg C)) habs) (R.le_of_eqv (mq_mul C D))))

/-- **The three-lines theorem for a vertical strip**: `F` holomorphic on every rectangle
`[a, X] × [−(T+1), T+1]` and of exponential type in the strip, `|F|² ≤ 1` on `Re z = a`, and
`exp(2κ(X − a)) |F|² ≤ 1` on `Re z = X`. Then `exp(2κ(Re z − a)) |F(z)|² ≤ 1` on the strip. -/
theorem strip_three {a X : Q} (haX : Q.Lt a X) {F : Cx → Cx}
    (hFe : ∀ {u v : Cx}, Eqv u v → Eqv (F u) (F v))
    (hH : ∀ T : Nat, HoloOn (plRct a X haX T).In (fun z _ => F z)) {κ : Q}
    (hL : ∀ y : R, R.Le (normSq (F ⟨R.ofQ a, y⟩)) (R.ofQ 1))
    (hR : ∀ y : R, R.Le (R.exp (R.ofQ ((κ + κ) * (X + -a))) * normSq (F ⟨R.ofQ X, y⟩)) (R.ofQ 1))
    {A B : Nat} (hg : ∀ (k : Nat) (z : Cx), R.Le (R.ofQ a) z.re → R.Le z.re (R.ofQ X) →
      R.Le (R.abs z.im) (R.ofQ (mq k)) → R.Le (normSq (F z)) (R.exp (R.ofQ (mq (A * k + B))))) :
    ∀ z : Cx, R.Le (R.ofQ a) z.re → R.Le z.re (R.ofQ X) →
      R.Le (R.exp (R.ofQ (κ + κ) * (z.re + -R.ofQ a)) * normSq (F z)) (R.ofQ 1) := by
  obtain ⟨D, hD⟩ := plLinBd (κ + κ) a X
  have hGe : ∀ {u v : Cx}, Eqv u v → Eqv (F u * exp (ofR (R.ofQ κ) * (u + -ofR (R.ofQ a))))
      (F v * exp (ofR (R.ofQ κ) * (v + -ofR (R.ofQ a)))) :=
    fun h => mul_respects (hFe h) (exp_respects (mul_respects (eqv_refl _) (add_respects h (eqv_refl _))))
  have hGH : ∀ T : Nat, HoloOn (plRct a X haX T).In
      (fun z _ => F z * exp (ofR (R.ofQ κ) * (z + -ofR (R.ofQ a)))) := fun T => by
    obtain ⟨Mr, hMr, _⟩ := plBd (plRct a X haX T)
    have hball : ∀ z, (plRct a X haX T).In z → R.Le (norm z) (R.ofQ (mq (Mr + Mr))) :=
      fun z hz => in_ball hMr hz
    exact holo_mul (hH T) (holo_exp (holo_mul (holo_const (ofR (R.ofQ κ)) (norm_le_cxM _))
      (holo_add (holo_id hball) (holo_const (-ofR (R.ofQ a)) (norm_le_cxM _)))))
  have eL : R.Eqv (R.ofQ 0 + R.ofQ (κ + κ) * (R.ofQ a + -R.ofQ a)) (R.ofQ 0) :=
    RE.eqv [] (e1 := .add (.const 0) (.mul (.const (κ + κ)) (.add (.const a) (.neg (.const a)))))
      (e2 := .const 0) fun v => by qr2
  have hGL : ∀ y : R, R.Le (normSq (F ⟨R.ofQ a, y⟩ *
      exp (ofR (R.ofQ κ) * ((⟨R.ofQ a, y⟩ : Cx) + -ofR (R.ofQ a))))) (R.ofQ 1) := fun y =>
    have h1 : R.Le (normSq (F ⟨R.ofQ a, y⟩) * R.exp (R.ofQ (κ + κ) * (R.ofQ a + -R.ofQ a)))
        (R.exp (R.ofQ 0)) :=
      plSide (R.le_of_le_of_eqv (hL y) (R.eqv_symm R.exp_zero)) (R.le_of_eqv eL)
    R.le_of_eqv_of_le (plLns (F ⟨R.ofQ a, y⟩) κ a ⟨R.ofQ a, y⟩) (R.le_of_le_of_eqv h1 R.exp_zero)
  have eR : R.Eqv (R.ofQ (κ + κ) * (R.ofQ X + -R.ofQ a)) (R.ofQ ((κ + κ) * (X + -a))) :=
    RE.eqv [] (e1 := .mul (.const (κ + κ)) (.add (.const X) (.neg (.const a))))
      (e2 := .const ((κ + κ) * (X + -a))) fun v => by qr2
  have hGR : ∀ y : R, R.Le (normSq (F ⟨R.ofQ X, y⟩ *
      exp (ofR (R.ofQ κ) * ((⟨R.ofQ X, y⟩ : Cx) + -ofR (R.ofQ a))))) (R.ofQ 1) := fun y =>
    have e1 : R.Eqv (normSq (F ⟨R.ofQ X, y⟩) * R.exp (R.ofQ (κ + κ) * (R.ofQ X + -R.ofQ a)))
        (R.exp (R.ofQ ((κ + κ) * (X + -a))) * normSq (F ⟨R.ofQ X, y⟩)) :=
      R.eqv_trans (R.mul_comm _ _) (R.mul_respects (R.exp_respects eR) (R.eqv_refl _))
    R.le_of_eqv_of_le (R.eqv_trans (plLns (F ⟨R.ofQ X, y⟩) κ a ⟨R.ofQ X, y⟩) e1) (hR y)
  have hGg : ∀ (k : Nat) (z : Cx), R.Le (R.ofQ a) z.re → R.Le z.re (R.ofQ X) →
      R.Le (R.abs z.im) (R.ofQ (mq k)) →
      R.Le (normSq (F z * exp (ofR (R.ofQ κ) * (z + -ofR (R.ofQ a)))))
        (R.exp (R.ofQ (mq (A * k + (B + D))))) := fun k z h1 h2 h3 =>
    have hE : R.Le (R.ofQ (mq (A * k + B)) + R.ofQ (κ + κ) * (z.re + -R.ofQ a))
        (R.ofQ (mq (A * k + (B + D)))) :=
      R.le_trans (R.add_le_add (R.le_refl _) (hD z.re h1 h2))
        (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by
          unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt]; push_cast; iring))))
    R.le_of_eqv_of_le (plLns (F z) κ a z) (plSide (hg k z h1 h2 h3) hE)
  intro z hz1 hz2
  have hfin : R.Le (normSq (F z * exp (ofR (R.ofQ κ) * (z + -ofR (R.ofQ a))))) (R.ofQ 1) :=
    strip_pl haX (F := fun z => F z * exp (ofR (R.ofQ κ) * (z + -ofR (R.ofQ a)))) hGe hGH hGL hGR
      (A := A) (B := B + D) hGg z hz1 hz2
  exact R.le_of_eqv_of_le (R.eqv_trans (R.mul_comm _ _) (R.eqv_symm (plLns (F z) κ a z))) hfin

end Cx

end TDLean.Constructive
