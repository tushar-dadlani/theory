/-
  TDLean.Constructive.CxBSDpFour2 -- **BSD for `E_p : y² = x³ − p²x`: `Σ_{t<p} e(t/p) = 0`, uniform in `p`**,
  choice-free.

  * `e(1/q) − 1` is apart from `0` (`Cx.apP_big`, `Cx.apP_three`, `Cx.apP_five`): `‖e(1/q) − 1‖ ≥ Im e(1/q) = sin θ`,
    `θ = 2π/q`, and `sin θ ≥ θ/2 ≥ 3/q` for `q ≥ 7` (`θ ≤ 1`), `sin θ ≥ 1/3` for `q = 5` (`1 ≤ θ ≤ 2`) and for `q = 3`
    (`sin θ = sin(π − θ)`, `π − θ = π/3 ∈ [1, 2]`);
  * **`Cx.sum_eP`**: `Σ_{t<q} e(t/q) = 0` for `q = 3`, `q = 5` and every `q ≥ 7`, so for every odd prime;
  * **`Cx.sum_fconstP`**: `Σ_{t<q} f(t) e(t/q) = f(0) − f(1)` when `f` is constant on `[1, q)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD41Four1
import TDLean.Constructive.ExpInjWide
import TDLean.Constructive.PiFacts
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qlePN" : tactic =>
  `(tactic| (unfold Q.Le; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc,
    qhalf, qpiU, Int.natCast_mul, Int.natCast_add, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
    show (2 : Q).den = 1 from rfl]; omega))


/-- Rational inequalities with a variable denominator. -/
macro "qleP" : tactic =>
  `(tactic| (unfold Q.Le; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc,
    qhalf, qpiU, Int.natCast_mul, Int.natCast_add, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
    show (2 : Q).den = 1 from rfl]; push_cast; omega))

/-- A ring identity on rational readings, with `mq`, `invSucc` and the numerals `0, 1, 2`. -/
macro "qringP" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring))

/-- The angle `2π/(q + 1)`. -/
abbrev thP (q : Nat) : R := R.ofQ 2 * R.pi * R.ofQ (mq 1 * invSucc q)

theorem thP_eqv (q : Nat) : R.Eqv (R.ofQ (2 * (mq 1 * invSucc q)) * R.pi) (thP q) :=
  RE.eqv [R.pi] (e1 := .mul (.const (2 * (mq 1 * invSucc q))) (.var 0))
    (e2 := .mul (.mul (.const 2) (.var 0)) (.const (mq 1 * invSucc q))) fun v => by qringc

theorem cpi_geP {c : Q} (hc : Q.Le 0 c) : R.Le (R.ofQ (c * mq 3)) (R.ofQ c * R.pi) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (c * mq 3)) (e2 := .mul (.const c) (.const (mq 3)))
    fun _ => Q.eqv_refl _)) (R.mul_le_mul_ofQ hc three_le_pi)

theorem cpi_leP {c : Q} (hc : Q.Le 0 c) : R.Le (R.ofQ c * R.pi) (R.ofQ (c * (qpiU + qpiU))) :=
  R.le_trans (R.mul_le_mul_ofQ hc pi_le_cert)
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const c) (.const (qpiU + qpiU))) (e2 := .const (c * (qpiU + qpiU)))
      fun _ => Q.eqv_refl _))

/-- `e(1/(q+1)) − 1` is apart from `0` once `sin θ` is bounded below. -/
def apP_sin (q k : Nat) (hs : R.Le (R.ofQ (invSucc k)) (R.sin (thP q))) : Apart0 (eQ q 1 + -ofR (R.ofQ 1)) := by
  have he : Eqv ((⟨R.cos (thP q), R.sin (thP q)⟩ : Cx) + -ofR (R.ofQ 1)) (eQ q 1 + -ofR (R.ofQ 1)) :=
    add_respects (eqv_symm (ee_trig (R.ofQ (mq 1 * invSucc q)))) (eqv_refl _)
  refine Apart0.congr ⟨k, ?_⟩ he
  refine R.le_trans hs ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.sin (thP q)] (e1 := .var 0)
    (e2 := .add (.const 0) (.add (.var 0) (.neg (.const 0)))) fun v => by qringc))
    (R.add_le_add (R.abs_nonneg _) (R.le_abs_self' _))

/-- `q + 1 ≥ 7`: `sin θ ≥ θ/2 ≥ 3/(q + 1)`. -/
def apP_big (q : Nat) (hq : 6 ≤ q) : Apart0 (eQ q 1 + -ofR (R.ofQ 1)) := by
  have hc : Q.Le 0 (2 * (mq 1 * invSucc q)) := by qleP
  have h1 : R.Le (R.ofQ (2 * (mq 1 * invSucc q) * mq 3)) (thP q) := R.le_of_le_of_eqv (cpi_geP hc) (thP_eqv q)
  have h2 : R.Le (thP q) (R.ofQ 1) :=
    R.le_of_eqv_of_le (R.eqv_symm (thP_eqv q)) (R.le_trans (cpi_leP hc) (R.ofQ_le (by qlePN)))
  have hs := R.sin_ge_half_real (a := 2 * (mq 1 * invSucc q) * mq 3) (by qleP) (by qleP) h1 h2
  exact apP_sin q q (R.le_trans (R.ofQ_le (by qleP)) hs)

/-- `q + 1 = 5`: `1 ≤ θ ≤ 2`, `sin θ ≥ 1/3`. -/
def apP_five : Apart0 (eQ 4 1 + -ofR (R.ofQ 1)) := by
  have hc : Q.Le 0 (2 * (mq 1 * invSucc 4)) := by unfold Q.Le mq ofInt invSucc; decide
  have h1 : R.Le (R.ofQ 1) (thP 4) :=
    R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)) (R.le_of_le_of_eqv (cpi_geP hc) (thP_eqv 4))
  have h2 : R.Le (thP 4) (R.ofQ 2) :=
    R.le_of_eqv_of_le (R.eqv_symm (thP_eqv 4)) (R.le_trans (cpi_leP hc)
      (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)))
  exact apP_sin 4 2 (R.le_trans (R.ofQ_le (by unfold Q.Le invSucc qthird; decide)) (R.sin_ge_third_real h1 h2))

/-- `q + 1 = 3`: `sin θ = sin(π − θ)`, `π − θ = π/3 ∈ [1, 2]`. -/
def apP_three : Apart0 (eQ 2 1 + -ofR (R.ofQ 1)) := by
  have hc : Q.Le 0 (mq 1 * invSucc 2) := by unfold Q.Le mq ofInt invSucc; decide
  have e : R.Eqv (R.ofQ (mq 1 * invSucc 2) * R.pi) (R.pi + -thP 2) :=
    RE.eqv [R.pi] (e1 := .mul (.const (mq 1 * invSucc 2)) (.var 0))
      (e2 := .add (.var 0) (.neg (.mul (.mul (.const 2) (.var 0)) (.const (mq 1 * invSucc 2))))) fun v => by qringP
  have h1 : R.Le (R.ofQ 1) (R.pi + -thP 2) :=
    R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)) (R.le_of_le_of_eqv (cpi_geP hc) e)
  have h2 : R.Le (R.pi + -thP 2) (R.ofQ 2) :=
    R.le_of_eqv_of_le (R.eqv_symm e) (R.le_trans (cpi_leP hc)
      (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)))
  exact apP_sin 2 2 (R.le_trans (R.ofQ_le (by unfold Q.Le invSucc qthird; decide))
    (R.le_of_le_of_eqv (R.sin_ge_third_real h1 h2) (R.sin_pi_sub _)))

/-- `e(1/q) S = S` for `S = Σ_{t<q} e(t/q)`. -/
theorem rot_eP (q : Nat) : Eqv (eQ q 1 * esum (eQ q) (q + 1)) (esum (eQ q) (q + 1)) := by
  refine eqv_trans (mul_esum' _ _ (q + 1)) (eqv_trans (esum_respects' (g := fun i => eQ q (i + 1)) fun i _ => ?_) ?_)
  · show Eqv _ (eQ q (i + 1)); rw [show i + 1 = 1 + i from Nat.add_comm _ _]; exact eQ_mul41 q 1 i
  · have hm := eQ_mod q (q + 1)
    rw [Nat.mod_self] at hm
    exact sh_alg41 _ _ _ _ (esum_shift1 (eQ q) (q + 1)) hm

theorem sum_e_apP (q : Nat) (a : Apart0 (eQ q 1 + -ofR (R.ofQ 1))) : Eqv (esum (eQ q) (q + 1)) (ofR (R.ofQ 0)) :=
  eqv_trans (inv_alg41 _ _ _ (mul_inv _ a)) (eqv_trans (mul_respects (eqv_refl _) (zero_alg41 _ _ (rot_eP q)))
    (mul_zero_eqv _))

/-- **`Σ_{t<q+1} e(t/(q+1)) = 0`** for `q + 1 = 3`, `5` or `≥ 7`. -/
theorem sum_eP (q : Nat) (hq : q = 2 ∨ q = 4 ∨ 6 ≤ q) : Eqv (esum (eQ q) (q + 1)) (ofR (R.ofQ 0)) := by
  rcases hq with h | h | h
  · subst h; exact sum_e_apP 2 apP_three
  · subst h; exact sum_e_apP 4 apP_five
  · exact sum_e_apP q (apP_big q h)

theorem eQ_zeroP (q : Nat) : Eqv (eQ q 0) (ofR (R.ofQ 1)) :=
  eqv_trans (ee_respects (R.ofQ_eqv (by
    unfold Q.Eqv mq ofInt invSucc
    simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
    push_cast; iring))) ee_zero

/-- **`Σ_{t<q+1} f(t) e(t/(q+1)) = f(0) − f(1)`** when `f` is constant on `[1, q + 1)`. -/
theorem sum_fconstP (q : Nat) (hq : q = 2 ∨ q = 4 ∨ 6 ≤ q) (f : Nat → Int)
    (hf : ∀ t, t < q + 1 → 0 < t → f t = f 1) :
    Eqv (esum (fun t => ofZ (f t) * eQ q t) (q + 1)) (ofZ (f 0 - f 1)) := by
  have e1 : Eqv (esum (fun t => ofZ (f t) * eQ q t) (q + 1))
      (esum (fun t => ofZ ((if 0 = t then f 0 - f 1 else 0) + f 1) * eQ q t) (q + 1)) :=
    esum_respects' fun t ht => by
      rcases Nat.eq_zero_or_pos t with h | h
      · subst h; rw [if_pos rfl, Int.sub_add_cancel]; exact eqv_refl _
      · rw [if_neg (Nat.ne_of_lt h), Int.zero_add, hf t ht h]; exact eqv_refl _
  refine eqv_trans e1 (eqv_trans (esum_ofZ_add _ _ _ (q + 1)) (eqv_trans (add_respects
    (esum_ofZ_delta (f 0 - f 1) (eQ q) (q + 1) (by omega)) (eqv_symm (mul_esum' _ _ (q + 1)))) ?_))
  exact fc_alg41 _ _ _ (sum_eP q hq) _ (eQ_zeroP q)

end Cx

end TDLean.Constructive
