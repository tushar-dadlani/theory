/-
  TDLean.Constructive.ExpInjWide -- `exp` is injective on every strip of width `< 2π`.

  * **`sin e = 0` and `|e| ≤ π − δ` give `e = 0`** (`δ = 1/(j+1)`): for `e ≥ 0`, one reading of
    `e` is compared with `8/5` (decidably). If it is below, `|e| ≤ 2` and the zeros of `sin`
    near `0` apply; if above, `e' = π − e ∈ [δ, 2]` has `sin e' = sin e = 0`, so `e' = 0`,
    contradicting `e' ≥ δ`. The case `e ≤ 0` is the same for `−e`.
  * **`cis d = 1` and `|d| ≤ 2π − 2δ` give `d = 0`**, through `e = d/2`
    (`sin e cos e = 0`, `cos² e = 1`).
  * **`Cx.exp_inj_wide`**: `exp w₁ = exp w₂` with `|im w₁ − im w₂| ≤ 2π − 2/(j+1)` gives `w₁ = w₂`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTrig
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## The zeros of `sin` on `(−π, π)` -/

theorem R.sin_pi_sub (e : R) : R.Eqv (R.sin (R.pi + -e)) (R.sin e) := by
  refine R.eqv_trans (R.sin_sub _ _) (R.eqv_trans (R.add_respects (R.mul_respects R.sin_pi
    (R.eqv_refl _)) (R.neg_respects (R.mul_respects R.cos_pi (R.eqv_refl _)))) ?_)
  generalize R.cos e = c; generalize R.sin e = s
  exact RE.eqv [c, s] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.neg (.const 1))
    (.var 1)))) (e2 := .var 1) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring

theorem R.pi_le_165 : R.Le R.pi (R.ofQ (q85 + q85)) :=
  R.le_trans (R.add_le_add R.piHalf_le_85 R.piHalf_le_85) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const q85) (.const q85)) (e2 := .const (q85 + q85)) fun _ => Q.eqv_refl _))

/-- The nonnegative case: `sin e = 0`, `0 ≤ e ≤ π − δ` give `e ≤ 0`. -/
theorem R.le_zero_of_sin {e : R} {j : Nat} (hs : R.Eqv (R.sin e) (R.ofQ 0))
    (h0 : R.Le (R.ofQ 0) e) (hb : R.Le e (R.pi + -R.ofQ (invSucc j))) : R.Le e (R.ofQ 0) := by
  have rd := R.abs_sub_reading e 9
  cases (inferInstance : Decidable (Q.Le (e.seq 9) q85)) with
  | isTrue h =>
    -- `e ≤ 8/5 + 1/10 ≤ 2`
    have up := R.le_trans (R.le_of_abs_add rd) (R.le_trans (R.add_le_add (R.ofQ_le h)
      (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const q85)
        (.const (invSucc 9))) (e2 := .const (q85 + invSucc 9)) fun _ => Q.eqv_refl _))
        (R.ofQ_le (show Q.Le (q85 + invSucc 9) 2 by unfold Q.Le q85 invSucc; decide))))
    have he : R.Le (R.abs e) (R.ofQ (mq 2)) := R.abs_le_of_both up (R.le_trans
      (R.neg_le_neg h0) (R.le_of_eqv_of_le (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
        fun v => by simp only [RE.ev]; unfold Q.Eqv; decide) (R.ofQ_le (by unfold Q.Le; decide))))
    exact R.le_of_eqv (R.eqv_zero_of_sin he hs)
  | isFalse h =>
    exfalso
    -- `e ≥ 8/5 − 1/10`, so `e' = π − e ∈ [δ, 2]`
    have lo : R.Le (R.ofQ (q85 + -invSucc 9)) e :=
      R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (q85 + -invSucc 9))
        (e2 := .add (.const q85) (.neg (.const (invSucc 9)))) fun _ => Q.eqv_refl _)
        (R.le_of_le_of_eqv (R.add_le_add (R.le_trans (R.ofQ_le (Q.le_of_not_le' h))
          (R.ge_of_abs_add rd)) (R.le_refl _)) (RE.eqv [e]
            (e1 := .add (.add (.var 0) (.const (invSucc 9))) (.neg (.const (invSucc 9))))
            (e2 := .var 0) fun v => by qring))
    have e1 : R.Le (R.ofQ (invSucc j)) (R.pi + -e) :=
      R.le_of_eqv_of_le (RE.eqv [R.pi] (e1 := .const (invSucc j))
        (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.const (invSucc j)))))) fun v => by
          qring) (R.add_le_add (R.le_refl _) (R.neg_le_neg hb))
    have e2 : R.Le (R.pi + -e) (R.ofQ 2) :=
      R.le_trans (R.add_le_add R.pi_le_165 (R.neg_le_neg lo)) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (q85 + q85)) (.neg (.const (q85 + -invSucc 9))))
        (e2 := .const (q85 + q85 + -(q85 + -invSucc 9))) fun _ => Q.eqv_refl _))
        (R.ofQ_le (by unfold Q.Le q85 invSucc; decide)))
    have hz : R.Le (R.abs (R.pi + -e)) (R.ofQ (mq 2)) := R.abs_le_of_both e2 (R.le_trans
      (R.neg_le_neg (R.le_trans (R.ofQ_le (invSucc_nonneg j)) e1)) (R.le_of_eqv_of_le (RE.eqv []
        (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; decide) (R.ofQ_le (by unfold Q.Le; decide))))
    have z := R.eqv_zero_of_sin hz (R.eqv_trans (R.sin_pi_sub e) hs)
    have k := R.ofQ_le_reflect (R.le_trans e1 (R.le_of_eqv z))
    unfold Q.Le invSucc at k
    simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at k
    push_cast at k; omega

/-- **`sin e = 0` and `|e| ≤ π − 1/(j+1)` give `e = 0`.** -/
theorem R.eqv_zero_of_sin_wide {e : R} {j : Nat} (hs : R.Eqv (R.sin e) (R.ofQ 0))
    (hb : R.Le (R.abs e) (R.pi + -R.ofQ (invSucc j))) : R.Eqv e (R.ofQ 0) := by
  have n0 : R.Eqv (-R.ofQ 0) (R.ofQ 0) := RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
    fun v => by simp only [RE.ev]; unfold Q.Eqv; decide
  have pos : R.Le e (R.ofQ 0) := R.le_of_le_imp fun h0 =>
    R.le_zero_of_sin hs h0 (R.le_trans (R.le_abs_self' e) hb)
  have neg : R.Le (-e) (R.ofQ 0) := R.le_of_le_imp fun h0 =>
    R.le_zero_of_sin (R.eqv_trans (R.sin_neg e) (R.eqv_trans (R.neg_respects hs) n0)) h0
      (R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_neg_eqv e) hb))
  exact R.le_antisymm pos (R.le_of_eqv_of_le (R.eqv_symm n0) (R.le_of_le_of_eqv
    (R.neg_le_neg neg) (R.neg_neg_eqv e)))

/-! ## `cis d = 1` on `|d| < 2π` -/

/-- **`cos d = 1`, `sin d = 0` and `|d| ≤ 2π − 2/(j+1)` give `d = 0`**, through `e = d/2`. -/
theorem R.eqv_zero_of_cis_one_wide {d : R} {j : Nat}
    (hd : R.Le (R.abs d) (R.pi + R.pi + -R.ofQ (invSucc j + invSucc j)))
    (hc : R.Eqv (R.cos d) (R.ofQ 1)) (hs : R.Eqv (R.sin d) (R.ofQ 0)) : R.Eqv d (R.ofQ 0) := by
  have de : R.Eqv d (R.ofQ qhalf * d + R.ofQ qhalf * d) :=
    RE.eqv [d] (e1 := .var 0) (e2 := .add (.mul (.const qhalf) (.var 0))
      (.mul (.const qhalf) (.var 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv qhalf; simp only [add_num, add_den, mul_num, mul_den,
        Int.natCast_mul]; iring
  have he : R.Le (R.abs (R.ofQ qhalf * d)) (R.pi + -R.ofQ (invSucc j)) := by
    refine R.le_trans (R.abs_mul_le_of (c := qhalf) (by unfold Q.Le qhalf; decide)
      (R.abs_ofQ_le (show Q.Le (Q.abs qhalf) qhalf by unfold Q.Le qhalf; decide)))
      (R.le_trans (R.mul_le_mul_ofQ
        (by unfold Q.Le qhalf; decide) hd) (R.le_of_eqv ?_))
    exact RE.eqv [R.pi] (e1 := .mul (.const qhalf) (.add (.add (.var 0) (.var 0))
      (.neg (.const (invSucc j + invSucc j))))) (e2 := .add (.var 0) (.neg (.const (invSucc j))))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv qhalf; simp only [add_num, add_den, neg_num, neg_den,
          mul_num, mul_den, Int.natCast_mul]; iring
  have s2 := R.eqv_trans (R.eqv_symm (R.sin_two _)) (R.eqv_trans (R.eqv_symm
    (R.sin_respects de)) hs)
  have c2 := R.eqv_trans (R.eqv_symm (R.cos_two_cos _)) (R.eqv_trans (R.eqv_symm
    (R.cos_respects de)) hc)
  generalize R.ofQ qhalf * d = e at de he s2 c2
  have sc0 : R.Eqv (R.sin e * R.cos e) (R.ofQ 0) :=
    R.eqv_trans (RE.eqv [R.sin e * R.cos e] (e1 := .var 0)
      (e2 := .mul (.const qhalf) (.mul (.const 2) (.var 0))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv qhalf; simp only [mul_num, mul_den, Int.natCast_mul,
          show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; iring)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) s2) (RE.eqv []
        (e1 := .mul (.const qhalf) (.const 0)) (e2 := .const 0) fun v => by
          simp only [RE.ev]; unfold Q.Eqv qhalf; decide))
  -- `cos² e = 1 ≥ 1/4`, so `|cos e| ≥ 1/2`
  have cc1 : R.Eqv (R.cos e * R.cos e) (R.ofQ 1) := by
    refine R.eqv_trans (RE.eqv [R.cos e * R.cos e] (e1 := .var 0)
      (e2 := .mul (.const qhalf) (.add (.add (.mul (.const 2) (.var 0)) (.neg (.const 1)))
        (.const 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv qhalf; simp only [add_num, add_den, neg_num, neg_den,
          mul_num, mul_den, Int.natCast_mul, show (2 : Q).num = 2 from rfl,
          show (2 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; iring)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects c2 (R.eqv_refl _)))
        (RE.eqv [] (e1 := .mul (.const qhalf) (.add (.const 1) (.const 1))) (e2 := .const 1)
          fun v => by simp only [RE.ev]; unfold Q.Eqv qhalf; decide))
  have cc : R.Le (R.ofQ (invSucc 1 * invSucc 1)) (R.abs (R.cos e) * R.abs (R.cos e)) :=
    R.le_trans (R.ofQ_le (show Q.Le (invSucc 1 * invSucc 1) 1 by unfold Q.Le invSucc; decide))
      (R.le_of_eqv (R.eqv_trans (R.eqv_symm cc1) (RE.eqv [R.cos e]
        (e1 := .mul (.var 0) (.var 0)) (e2 := .mul (.abs (.var 0)) (.abs (.var 0))) fun v => by
          simp only [RE.ev]
          exact Q.eqv_symm (Q.eqv_trans (Q.eqv_symm (abs_mul _ _))
            (Q.abs_of_nonneg (Q.mul_self_nonneg _))))))
  have hce := R.ge_of_sq (R.abs_nonneg _) cc
  have p := R.mul_le_mul_nonneg hce (R.abs_nonneg (R.sin e))
  have z : R.Eqv (R.abs (R.cos e) * R.abs (R.sin e)) (R.ofQ 0) :=
    R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.eqv_trans (R.abs_respects
      (R.eqv_trans (R.mul_comm _ _) sc0)) R.abs_zero_eqv)
  have s0 : R.Le (R.abs (R.sin e)) (R.ofQ 0) :=
    R.le_of_eqv_of_le (RE.eqv [R.sin e] (e1 := .abs (.var 0))
      (e2 := .mul (.const 2) (.mul (.const (invSucc 1)) (.abs (.var 0)))) fun v => by
        simp only [RE.ev]; generalize Q.abs (v 0) = A; unfold Q.Eqv
        simp only [mul_num, mul_den, invSucc, Int.natCast_mul, show (2 : Q).num = 2 from rfl,
          show (2 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))
      (R.le_of_le_of_eqv (R.mul_le_mul_ofQ (by unfold Q.Le; decide) (R.le_of_le_of_eqv p z))
        (RE.eqv [] (e1 := .mul (.const 2) (.const 0)) (e2 := .const 0) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; decide))
  have e0 := R.eqv_zero_of_sin_wide (R.eqv_zero_of_abs_le s0) he
  exact R.eqv_trans de (R.eqv_trans (R.add_respects e0 e0) (RE.eqv []
    (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide))

/-- **`exp` is injective on every strip of width `< 2π`**: `exp w₁ = exp w₂` and
  `|im w₁ − im w₂| ≤ 2π − 2/(j+1)` give `w₁ = w₂`. -/
theorem Cx.exp_inj_wide {w₁ w₂ : Cx} {j : Nat}
    (hd : R.Le (R.abs (w₁.im + -w₂.im)) (R.pi + R.pi + -R.ofQ (invSucc j + invSucc j)))
    (h : Cx.Eqv (Cx.exp w₁) (Cx.exp w₂)) : Cx.Eqv w₁ w₂ := by
  have mod : R.Eqv (R.exp (w₁.re + w₁.re)) (R.exp (w₂.re + w₂.re)) :=
    R.eqv_trans (R.eqv_symm (R.exp_sq_norm w₁.re w₁.im)) (R.eqv_trans
      (R.add_respects (R.mul_respects h.1 h.1) (R.mul_respects h.2 h.2))
      (R.exp_sq_norm w₂.re w₂.im))
  have re2 := R.eqv_of_exp_eqv mod
  have re : R.Eqv w₁.re w₂.re := R.eqv_trans (RE.eqv [w₁.re] (e1 := .var 0)
    (e2 := .mul (.const qhalf) (.add (.var 0) (.var 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv qhalf; simp only [add_num, add_den, mul_num, mul_den,
        Int.natCast_mul]; iring) (R.eqv_trans (R.mul_respects (R.eqv_refl _) re2) (RE.eqv [w₂.re]
      (e1 := .mul (.const qhalf) (.add (.var 0) (.var 0))) (e2 := .var 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv qhalf; simp only [add_num, add_den, mul_num, mul_den,
          Int.natCast_mul]; iring))
  refine ⟨re, ?_⟩
  have hE := (R.expPosBound w₁.re).ge
  have E12 := R.exp_respects re
  have c12 : R.Eqv (R.cos w₁.im) (R.cos w₂.im) := R.eqv_of_mul_eqv hE
    (R.eqv_trans h.1 (R.mul_respects (R.eqv_symm E12) (R.eqv_refl _)))
  have s12 : R.Eqv (R.sin w₁.im) (R.sin w₂.im) := R.eqv_of_mul_eqv hE
    (R.eqv_trans h.2 (R.mul_respects (R.eqv_symm E12) (R.eqv_refl _)))
  have py := R.pyth w₂.im
  have hc : R.Eqv (R.cos (w₁.im + -w₂.im)) (R.ofQ 1) := by
    refine R.eqv_trans (R.cos_sub _ _) (R.eqv_trans (R.add_respects (R.mul_respects c12
      (R.eqv_refl _)) (R.mul_respects s12 (R.eqv_refl _))) (R.eqv_trans ?_ py))
    exact RE.eqv [R.sin w₂.im, R.cos w₂.im]
      (e1 := .add (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0)))
      (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qring
  have hs : R.Eqv (R.sin (w₁.im + -w₂.im)) (R.ofQ 0) := by
    refine R.eqv_trans (R.sin_sub _ _) (R.eqv_trans (R.add_respects (R.mul_respects s12
      (R.eqv_refl _)) (R.neg_respects (R.mul_respects c12 (R.eqv_refl _)))) ?_)
    exact RE.eqv [R.sin w₂.im, R.cos w₂.im]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 1) (.var 0)))) (e2 := .const 0)
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring
  have d0 := R.eqv_zero_of_cis_one_wide hd hc hs
  exact R.eqv_trans (RE.eqv [w₁.im, w₂.im] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring)
    (R.eqv_trans (R.add_respects d0 (R.eqv_refl _)) (RE.eqv [w₂.im]
      (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
        simp only [RE.ev]; exact Q.zero_add_eqv _))

end TDLean.Constructive
