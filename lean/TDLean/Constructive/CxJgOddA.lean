/-
  TDLean.Constructive.CxJgOddA -- **W1082: termwise derivatives of the theta functional equation** (move 15, P4).

  With `λₙ = π(n+1)²` (`Cx.lamN`) and `φ_a(n, v) = e^{a v − λₙ eᵛ}` (`Cx.joPh`), the basis terms
  `B_{d,a}(n, v) = λₙ^d φ_a(n, v)` (`Cx.joB`) satisfy, for `0 ≤ a ≤ 7`, `|v| ≤ 1/4`, `|h| ≤ 1/32`:

  * `Cx.jo_B_bd`: `0 ≤ B_{d,a}(n, v) ≤ 6·2^d (d+1)!/(n+1)²`;
  * **`Cx.jo_B_rem`**: `|B(v+h) − B(v) − (a B_{d,a}(v) − B_{d+1,a+1}(v)) h| ≤ h²·KR_d/(n+1)²`, i.e. the derivative of
    `B_{d,a}` is `a B_{d,a} − B_{d+1,a+1}` with a summable second-order remainder.

  Finite combinations `Σ q·B_{d,a}(n, ±v)` are lists of entries `(q, s, d, a)` (`Cx.joC`); their derivative is the
  list `Cx.joDl` (each entry `(q, s, d, a)` becomes `(±q a, s, d, a)` and `(∓q, s, d+1, a+1)`), with remainder
  `Cx.joC_rem` and bound `Cx.joC_bd`. The series `Σₙ` of such a combination, plus `c·e^{v/2} + d`, is the function of
  the level lemma **`Cx.jo_step`**: if it vanishes for `|v| ≤ ρ`, then its termwise derivative vanishes for
  `|v| ≤ ρ − 1/32`. Applied five times to the theta functional equation this gives the odd derivatives of
  `e^{u/4}(1 + 2ψ(eᵘ))` at `0` (next module).

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgTur2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- A ring identity on rational readings with literals and `invSucc`. -/
macro "joqr" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
    invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

namespace Cx

/-! ## The basis terms -/

/-- `φ_a(n, v) = e^{a v − λₙ eᵛ}`. -/
abbrev joPh (a : Q) (n : Nat) (v : R) : R := R.exp (R.ofQ a * v + -(lamN n * R.exp v))

/-- The basis term `B_{d,a}(n, v) = λₙ^d φ_a(n, v)`. -/
abbrev joB (d : Nat) (a : Q) (n : Nat) (v : R) : R := R.pw (lamN n) d * joPh a n v

/-- `(F X) Y = F` when `Y X = 1`. -/
theorem jo_canc {F X Y : R} (h : R.Eqv (Y * X) (R.ofQ 1)) : R.Eqv ((F * X) * Y) F :=
  R.eqv_trans (RE.eqv [F, X, Y] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.var 0) (.mul (.var 2) (.var 1))) fun v => by joqr)
    (R.eqv_trans (R.mul_respects (R.eqv_refl _) h) (RE.eqv [F] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
      fun v => by joqr))

/-- **`λ^k e^{−λ/2} ≤ 2^k (k+1)!/(n+1)²`.** -/
theorem jo_lpe (k n : Nat) :
    R.Le (R.pw (lamN n) k * R.exp (-(R.ofQ (invSucc 1) * lamN n)))
      (R.ofQ (mq (2 ^ k * fact (k + 1))) * (R.ofQ (invSucc n) * R.ofQ (invSucc n))) := by
  refine div_sq n ?_
  have hge := lamN_ge n
  have hl0 := lamN_nonneg n
  generalize lamN n = L at hge hl0 ⊢
  have hy0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * L) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) hl0
  have hE0 := R.exp_nonneg (-(R.ofQ (invSucc 1) * L))
  have h1 := pw_le_fact_exp hy0 (k + 1)
  have h2 : R.Le (R.pw (R.ofQ (invSucc 1) * L) (k + 1) * R.exp (-(R.ofQ (invSucc 1) * L))) (R.ofQ (mq (fact (k + 1)))) :=
    R.le_trans (R.mul_le_mul_nonneg h1 hE0) (R.le_of_eqv (jo_canc (exp_neg_inv _)))
  have e3 := R.pw_mul (R.ofQ (invSucc 1)) L (k + 1)
  have hg := pw_g_G 1 (k + 1)
  -- `λ^{k+1} e^{−y} ≤ 2^{k+1} (k+1)!`
  have h3 : R.Le (R.pw L (k + 1) * R.exp (-(R.ofQ (invSucc 1) * L)))
      (R.ofQ (mq (fact (k + 1))) * R.ofQ (mq ((1 + 1) ^ (k + 1)))) := by
    refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_nonneg (R.le_trans (R.le_of_eqv
      (R.mul_respects (R.eqv_symm e3) (R.eqv_refl _))) h2) (R.ofQ_le (ofInt_nonneg _)))
    refine R.eqv_symm (R.eqv_trans (RE.eqv [R.pw (R.ofQ (invSucc 1)) (k + 1), R.pw L (k + 1),
      R.exp (-(R.ofQ (invSucc 1) * L)), R.ofQ (mq ((1 + 1) ^ (k + 1)))]
      (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3))
      (e2 := .mul (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3))) fun v => by joqr) ?_)
    exact R.eqv_trans (R.mul_respects (R.eqv_refl _) hg) (RE.eqv [R.pw L (k + 1) * R.exp (-(R.ofQ (invSucc 1) * L))]
      (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by joqr)
  have hn2 : R.Le (R.ofQ (mq ((n + 1) * (n + 1)))) (R.ofQ (invSucc 1) * L) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq ((n + 1) * (n + 1))))
      (e2 := .mul (.const (invSucc 1)) (.const (mq (2 * ((n + 1) * (n + 1)))))) fun v => by simp only [RE.ev]; qeq))
      (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hge)
  have hP0 : R.Le (R.ofQ 0) (R.pw L k * R.exp (-(R.ofQ (invSucc 1) * L))) := R.mul_nonneg (R.pw_nonneg hl0 k) hE0
  refine R.le_trans (R.mul_le_mul_left' hP0 hn2) (R.le_trans (R.le_of_eqv ?_)
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) h3) (R.le_of_eqv ?_)))
  · exact RE.eqv [R.pw L k, R.exp (-(R.ofQ (invSucc 1) * L)), L]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.const (invSucc 1)) (.var 2)))
      (e2 := .mul (.const (invSucc 1)) (.mul (.mul (.var 0) (.var 2)) (.var 1))) fun v => by joqr
  · rw [Nat.pow_succ]
    exact RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq (fact (k + 1)))) (.const (mq ((1 + 1) ^ k * (1 + 1))))))
      (e2 := .const (mq (2 ^ k * fact (k + 1)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; try iring

/-! ## Numerical facts on the window `|v| ≤ 1/4`, `|h| ≤ 1/32` -/

theorem jo_neg_q (q : Q) : R.Eqv (R.ofQ (-q)) (-R.ofQ q) :=
  RE.eqv [] (e1 := .const (-q)) (e2 := .neg (.const q)) fun _ => Q.eqv_refl _

theorem jo_ev_ge {v : R} (hv : R.Le (R.abs v) (R.ofQ (invSucc 3))) :
    R.Le (R.ofQ (mq 3 * invSucc 3)) (R.exp v) := by
  have hlo : R.Le (R.ofQ (-(invSucc 3))) v :=
    R.le_trans (R.le_of_eqv (jo_neg_q _)) (R.le_trans (R.neg_le_neg hv) (R.neg_abs_le_self' v))
  exact R.le_trans (R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge (-(invSucc 3)) (K := 12) (by decide)))
    (R.exp_mono hlo)

theorem jo_ev_le {v : R} (hv : R.Le (R.abs v) (R.ofQ (invSucc 3))) :
    R.Le (R.exp v) (R.ofQ (mq 13 * invSucc 9)) :=
  R.le_trans (R.exp_mono (R.le_trans (R.le_abs_self' v) hv))
    (R.le_trans (R.exp_ofQ_le (invSucc 3) (K := 12) (by decide)) (R.ofQ_le (by decide +kernel)))

theorem jo_eh_le {h : R} (hh : R.Le (R.abs h) (R.ofQ (invSucc 31))) :
    R.Le (R.exp (R.abs h)) (R.ofQ (mq 21 * invSucc 19)) :=
  R.le_trans (R.exp_mono hh) (R.le_trans (R.exp_ofQ_le (invSucc 31) (K := 12) (by decide)) (R.ofQ_le (by decide +kernel)))

theorem jo_e74 : R.Le (R.exp (R.ofQ (mq 7 * invSucc 3))) (R.ofQ (mq 6)) :=
  R.le_trans (R.exp_ofQ_le (mq 7 * invSucc 3) (K := 20) (by decide)) (R.ofQ_le (by decide +kernel))

theorem jo_e2 : R.Le (R.exp (R.ofQ (mq 2))) (R.ofQ (mq 8)) := jm_e2_le8

/-- `a v ≤ 7/4` for `0 ≤ a ≤ 7`, `|v| ≤ 1/4`. -/
theorem jo_av {a : Q} (ha0 : Q.Le 0 a) (ha7 : Q.Le a (mq 7)) {v : R} (hv : R.Le (R.abs v) (R.ofQ (invSucc 3))) :
    R.Le (R.ofQ a * v) (R.ofQ (mq 7 * invSucc 3)) :=
  R.le_trans (R.mul_le_mul_left' (R.ofQ_le ha0) (R.le_abs_self' v)) (R.le_trans
    (rmul_le2 (R.ofQ_le ha7) hv (R.ofQ_le (by decide)) (R.abs_nonneg _)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq 7)) (.const (invSucc 3))) (e2 := .const (mq 7 * invSucc 3)) fun v => by joqr)))

theorem jo_Ph_nonneg (a : Q) (n : Nat) (v : R) : R.Le (R.ofQ 0) (joPh a n v) := R.exp_nonneg _

theorem jo_B_nonneg (d : Nat) (a : Q) (n : Nat) (v : R) : R.Le (R.ofQ 0) (joB d a n v) :=
  R.mul_nonneg (R.pw_nonneg (lamN_nonneg n) d) (R.exp_nonneg _)

/-- `x + −y ≤ c + −z` from `x ≤ c`, `z ≤ y`, written out. -/
theorem jo_sub_le {x y c z : R} (h1 : R.Le x c) (h2 : R.Le z y) : R.Le (x + -y) (c + -z) :=
  R.add_le_add h1 (R.neg_le_neg h2)

/-- **`φ_a(n, v) ≤ 6 e^{−λ/2}`.** -/
theorem jo_Ph_le {a : Q} (ha0 : Q.Le 0 a) (ha7 : Q.Le a (mq 7)) (n : Nat) {v : R}
    (hv : R.Le (R.abs v) (R.ofQ (invSucc 3))) :
    R.Le (joPh a n v) (R.ofQ (mq 6) * R.exp (-(R.ofQ (invSucc 1) * lamN n))) := by
  have hl0 := lamN_nonneg n
  have hLE : R.Le (R.ofQ (invSucc 1) * lamN n) (lamN n * R.exp v) :=
    R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.mul_le_mul_left' hl0
      (R.le_trans (R.ofQ_le (by decide)) (jo_ev_ge hv)))
  refine R.le_trans (R.exp_mono (jo_sub_le (jo_av ha0 ha7 hv) hLE)) ?_
  exact R.le_trans (R.le_of_eqv (R.exp_add _ _)) (R.mul_le_mul_nonneg jo_e74 (R.exp_nonneg _))

/-- `KB_d = 6·2^d (d+1)!`. -/
abbrev joKB (d : Nat) : Nat := 6 * (2 ^ d * fact (d + 1))

/-- **`0 ≤ B_{d,a}(n, v) ≤ 6·2^d (d+1)!/(n+1)²`.** -/
theorem jo_B_bd {a : Q} (ha0 : Q.Le 0 a) (ha7 : Q.Le a (mq 7)) (d n : Nat) {v : R}
    (hv : R.Le (R.abs v) (R.ofQ (invSucc 3))) :
    R.Le (joB d a n v) (R.ofQ (mq (joKB d)) * (R.ofQ (invSucc n) * R.ofQ (invSucc n))) := by
  have hp0 := R.pw_nonneg (lamN_nonneg n) d
  refine R.le_trans (R.mul_le_mul_left' hp0 (jo_Ph_le ha0 ha7 n hv)) (R.le_trans (R.le_of_eqv ?_)
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 6)) (jo_lpe d n)) (R.le_of_eqv ?_)))
  · exact RE.eqv [R.pw (lamN n) d, R.exp (-(R.ofQ (invSucc 1) * lamN n))]
      (e1 := .mul (.var 0) (.mul (.const (mq 6)) (.var 1))) (e2 := .mul (.const (mq 6)) (.mul (.var 0) (.var 1)))
      fun v => by joqr
  · exact RE.eqv [R.ofQ (invSucc n) * R.ofQ (invSucc n)]
      (e1 := .mul (.const (mq 6)) (.mul (.const (mq (2 ^ d * fact (d + 1)))) (.var 0)))
      (e2 := .mul (.const (mq (joKB d))) (.var 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt joKB; simp only [mul_num, mul_den]; push_cast; iring


/-! ## The remainder of a basis term -/

/-- `Δ = a h − λ eᵛ (eʰ − 1)`. -/
abbrev joDel (a : Q) (n : Nat) (v h : R) : R := R.ofQ a * h + -(lamN n * R.exp v * (R.exp h + -R.ofQ 1))

/-- `φ_a(n, v + h) = φ_a(n, v) e^Δ`. -/
theorem jo_Phh (a : Q) (n : Nat) (v h : R) : R.Eqv (joPh a n (v + h)) (joPh a n v * R.exp (joDel a n v h)) := by
  have eE := R.exp_add v h
  refine R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _)
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) eE))) ?_
  exact RE.eqv [v, h, lamN n, R.exp v, R.exp h]
    (e1 := .add (.mul (.const a) (.add (.var 0) (.var 1))) (.neg (.mul (.var 2) (.mul (.var 3) (.var 4)))))
    (e2 := .add (.add (.mul (.const a) (.var 0)) (.neg (.mul (.var 2) (.var 3))))
      (.add (.mul (.const a) (.var 1)) (.neg (.mul (.mul (.var 2) (.var 3)) (.add (.var 4) (.neg (.const 1)))))))
    fun v => by joqr

/-- `φ_{a+1}(n, v) = φ_a(n, v) eᵛ`. -/
theorem jo_Ph1 (a : Q) (n : Nat) (v : R) : R.Eqv (joPh (a + 1) n v) (joPh a n v * R.exp v) :=
  R.eqv_trans (R.exp_respects (RE.eqv [v, lamN n, R.exp v]
    (e1 := .add (.mul (.const (a + 1)) (.var 0)) (.neg (.mul (.var 1) (.var 2))))
    (e2 := .add (.add (.mul (.const a) (.var 0)) (.neg (.mul (.var 1) (.var 2)))) (.var 0)) fun v => by joqr))
    (R.exp_add _ _)

/-- The algebra of the remainder. -/
theorem jo_rem_alg (a : Q) (Pd L P E H h eD : R) :
    R.Eqv (Pd * (P * eD) + -(Pd * P) + -((R.ofQ a * (Pd * P) + -((Pd * L) * (P * E))) * h))
      (Pd * (P * ((eD + -(R.ofQ 1 + (R.ofQ a * h + -(L * E * (H + -R.ofQ 1))))) +
        -(L * E * (H + -(R.ofQ 1 + h)))))) :=
  RE.eqv [Pd, L, P, E, H, h, eD]
    (e1 := .add (.add (.mul (.var 0) (.mul (.var 2) (.var 6))) (.neg (.mul (.var 0) (.var 2))))
      (.neg (.mul (.add (.mul (.const a) (.mul (.var 0) (.var 2))) (.neg (.mul (.mul (.var 0) (.var 1))
        (.mul (.var 2) (.var 3))))) (.var 5))))
    (e2 := .mul (.var 0) (.mul (.var 2) (.add (.add (.var 6) (.neg (.add (.const 1) (.add (.mul (.const a) (.var 5))
      (.neg (.mul (.mul (.var 1) (.var 3)) (.add (.var 4) (.neg (.const 1))))))))) (.neg (.mul (.mul (.var 1) (.var 3))
        (.add (.var 4) (.neg (.add (.const 1) (.var 5)))))))))
    fun v => by joqr

/-- `|Δ| ≤ |h| (7 + 2λ)`. -/
theorem jo_Del_bd {a : Q} (ha0 : Q.Le 0 a) (ha7 : Q.Le a (mq 7)) (n : Nat) {v h : R}
    (hv : R.Le (R.abs v) (R.ofQ (invSucc 3))) (hh : R.Le (R.abs h) (R.ofQ (invSucc 31))) :
    R.Le (R.abs (joDel a n v h)) (R.abs h * (R.ofQ (mq 7) + R.ofQ (mq 2) * lamN n)) := by
  have hl0 := lamN_nonneg n
  have hE0 := R.exp_nonneg v
  have hLE0 : R.Le (R.ofQ 0) (lamN n * R.exp v) := R.mul_nonneg hl0 hE0
  have hS0 := R.abs_nonneg h
  have t1 : R.Le (R.abs (R.ofQ a * h)) (R.ofQ (mq 7) * R.abs h) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le ha0))
      (R.eqv_refl _)))) (R.mul_le_mul_nonneg (R.ofQ_le ha7) hS0)
  have hEe : R.Le (R.exp v * R.exp (R.abs h)) (R.ofQ (mq 2)) :=
    R.le_trans (rmul_le2 (jo_ev_le hv) (jo_eh_le hh) (R.ofQ_le (by decide)) (R.exp_nonneg _))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 13 * invSucc 9)) (.const (mq 21 * invSucc 19)))
        (e2 := .const (mq 13 * invSucc 9 * (mq 21 * invSucc 19))) fun v => by joqr)) (R.ofQ_le (by decide)))
  have t2 : R.Le (R.abs (lamN n * R.exp v * (R.exp h + -R.ofQ 1))) (R.ofQ (mq 2) * lamN n * R.abs h) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg hLE0)
      (R.eqv_refl _)))) (R.le_trans (R.mul_le_mul_left' hLE0 (rexp_rem0 h)) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [lamN n, R.exp v, R.abs h, R.exp (R.abs h)]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) fun v => by joqr)) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hl0 hS0) hEe) (R.le_of_eqv ?_)
    exact RE.eqv [lamN n, R.abs h] (e1 := .mul (.mul (.var 0) (.var 1)) (.const (mq 2)))
      (e2 := .mul (.mul (.const (mq 2)) (.var 0)) (.var 1)) fun v => by joqr
  refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add t1 (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) t2))
    (R.le_of_eqv ?_))
  exact RE.eqv [R.abs h, lamN n] (e1 := .add (.mul (.const (mq 7)) (.var 0)) (.mul (.mul (.const (mq 2)) (.var 1)) (.var 0)))
    (e2 := .mul (.var 0) (.add (.const (mq 7)) (.mul (.const (mq 2)) (.var 1)))) fun v => by joqr

/-- **`φ_a(n, v) e^{|Δ|} ≤ 8 e^{−λ/2}`.** -/
theorem jo_Pe {a : Q} (ha0 : Q.Le 0 a) (ha7 : Q.Le a (mq 7)) (n : Nat) {v h : R}
    (hv : R.Le (R.abs v) (R.ofQ (invSucc 3))) (hh : R.Le (R.abs h) (R.ofQ (invSucc 31))) :
    R.Le (joPh a n v * R.exp (R.abs (joDel a n v h))) (R.ofQ (mq 8) * R.exp (-(R.ofQ (invSucc 1) * lamN n))) := by
  have hl0 := lamN_nonneg n
  have hd := jo_Del_bd ha0 ha7 n hv hh
  have hd2 : R.Le (R.abs (joDel a n v h)) (R.ofQ (mq 7 * invSucc 31) + R.ofQ (invSucc 15) * lamN n) := by
    refine R.le_trans hd (R.le_trans (R.mul_le_mul_nonneg hh (R.add_nn (R.ofQ_le (by decide))
      (R.mul_nonneg (R.ofQ_le (by decide)) hl0))) (R.le_of_eqv ?_))
    exact RE.eqv [lamN n] (e1 := .mul (.const (invSucc 31)) (.add (.const (mq 7)) (.mul (.const (mq 2)) (.var 0))))
      (e2 := .add (.const (mq 7 * invSucc 31)) (.mul (.const (invSucc 15)) (.var 0))) fun v => by joqr
  have hLE : R.Le (R.ofQ (mq 3 * invSucc 3) * lamN n) (lamN n * R.exp v) :=
    R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.mul_le_mul_left' hl0 (jo_ev_ge hv))
  have hsum : R.Le (R.ofQ a * v + -(lamN n * R.exp v) + R.abs (joDel a n v h))
      (R.ofQ (mq 7 * invSucc 3) + -(R.ofQ (mq 3 * invSucc 3) * lamN n) + (R.ofQ (mq 7 * invSucc 31) + R.ofQ (invSucc 15) * lamN n)) :=
    R.add_le_add (jo_sub_le (jo_av ha0 ha7 hv) hLE) hd2
  have hfin : R.Le (R.ofQ (mq 7 * invSucc 3) + -(R.ofQ (mq 3 * invSucc 3) * lamN n) + (R.ofQ (mq 7 * invSucc 31) + R.ofQ (invSucc 15) * lamN n))
      (R.ofQ (mq 2) + -(R.ofQ (invSucc 1) * lamN n)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [lamN n]
      (e1 := .add (.add (.const (mq 7 * invSucc 3)) (.neg (.mul (.const (mq 3 * invSucc 3)) (.var 0))))
        (.add (.const (mq 7 * invSucc 31)) (.mul (.const (invSucc 15)) (.var 0))))
      (e2 := .add (.const (mq 7 * invSucc 3 + mq 7 * invSucc 31)) (.neg (.mul (.const (mq 3 * invSucc 3 + -(invSucc 15))) (.var 0))))
      fun v => by joqr)) (R.add_le_add (R.ofQ_le (by decide)) (R.neg_le_neg (R.mul_le_mul_nonneg (R.ofQ_le (by decide)) hl0)))
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_add _ _))) (R.le_trans (R.exp_mono (R.le_trans hsum hfin))
    (R.le_trans (R.le_of_eqv (R.exp_add _ _)) (R.mul_le_mul_nonneg jo_e2 (R.exp_nonneg _))))

/-- `KR_d`. -/
abbrev joKR (d : Nat) : Nat :=
  8 * (25 * (2 ^ d * fact (d + 1)) + 15 * (2 ^ (d + 1) * fact (d + 1 + 1)) + 2 * (2 ^ (d + 2) * fact (d + 2 + 1)))

theorem jo_poly_alg (Q8 S L : R) :
    R.Eqv (Q8 * (S * S * (R.ofQ (mq 25) + R.ofQ (mq 15) * L + R.ofQ (mq 2) * (L * L))))
      (Q8 * (R.ofQ (invSucc 1) * ((S * (R.ofQ (mq 7) + R.ofQ (mq 2) * L)) * (S * (R.ofQ (mq 7) + R.ofQ (mq 2) * L)))) +
        Q8 * (L * S * S) + Q8 * (S * S * R.ofQ (invSucc 1))) :=
  RE.eqv [Q8, S, L]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 1)) (.add (.add (.const (mq 25)) (.mul (.const (mq 15)) (.var 2)))
      (.mul (.const (mq 2)) (.mul (.var 2) (.var 2))))))
    (e2 := .add (.add (.mul (.var 0) (.mul (.const (invSucc 1)) (.mul (.mul (.var 1) (.add (.const (mq 7)) (.mul (.const (mq 2)) (.var 2))))
      (.mul (.var 1) (.add (.const (mq 7)) (.mul (.const (mq 2)) (.var 2)))))))
      (.mul (.var 0) (.mul (.mul (.var 2) (.var 1)) (.var 1)))) (.mul (.var 0) (.mul (.mul (.var 1) (.var 1)) (.const (invSucc 1)))))
    fun v => by joqr

/-- **The remainder of a basis term**: `|B(v+h) − B(v) − (a B_{d,a}(v) − B_{d+1,a+1}(v)) h| ≤ h² KR_d/(n+1)²`. -/
theorem jo_B_rem {a : Q} (ha0 : Q.Le 0 a) (ha7 : Q.Le a (mq 7)) (d n : Nat) {v h : R}
    (hv : R.Le (R.abs v) (R.ofQ (invSucc 3))) (hh : R.Le (R.abs h) (R.ofQ (invSucc 31))) :
    R.Le (R.abs (joB d a n (v + h) + -joB d a n v + -((R.ofQ a * joB d a n v + -joB (d + 1) (a + 1) n v) * h)))
      (R.abs h * R.abs h * R.ofQ (mq (joKR d)) * (R.ofQ (invSucc n) * R.ofQ (invSucc n))) := by
  have hl0 := lamN_nonneg n
  have hp0 := R.pw_nonneg hl0 d
  have hP0 := jo_Ph_nonneg a n v
  have hS0 := R.abs_nonneg h
  have hE0 := R.exp_nonneg v
  have hPe := jo_Pe ha0 ha7 n hv hh
  have hd := jo_Del_bd ha0 ha7 n hv hh
  have hQ0 : R.Le (R.ofQ 0) (R.ofQ (mq 8) * R.exp (-(R.ofQ (invSucc 1) * lamN n))) :=
    R.mul_nonneg (R.ofQ_le (by decide)) (R.exp_nonneg _)
  -- the expression
  have eX : R.Eqv (joB d a n (v + h) + -joB d a n v + -((R.ofQ a * joB d a n v + -joB (d + 1) (a + 1) n v) * h))
      (R.pw (lamN n) d * (joPh a n v * ((R.exp (joDel a n v h) + -(R.ofQ 1 + joDel a n v h)) +
        -(lamN n * R.exp v * (R.exp h + -(R.ofQ 1 + h)))))) := by
    refine R.eqv_trans ?_ (jo_rem_alg a (R.pw (lamN n) d) (lamN n) (joPh a n v) (R.exp v) (R.exp h) h
      (R.exp (joDel a n v h)))
    exact R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (jo_Phh a n v h)) (R.eqv_refl _))
      (R.neg_respects (R.mul_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _)
        (jo_Ph1 a n v)))) (R.eqv_refl _)))
  -- `|T1| ≤ ½|Δ|² e^{|Δ|}`, `|T2| ≤ λ h²`
  have hT1 := rexp_rem1 (joDel a n v h)
  have hT2 : R.Le (R.abs (lamN n * R.exp v * (R.exp h + -(R.ofQ 1 + h)))) (lamN n * R.abs h * R.abs h) := by
    have hLE0 : R.Le (R.ofQ 0) (lamN n * R.exp v) := R.mul_nonneg hl0 hE0
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg hLE0)
      (R.eqv_refl _)))) (R.le_trans (R.mul_le_mul_left' hLE0 (rexp_rem1 h)) ?_)
    have hSS0 : R.Le (R.ofQ 0) (R.abs h * R.abs h) := R.mul_nonneg hS0 hS0
    have h3 : R.Le (R.exp v * (R.ofQ (invSucc 1) * R.exp (R.abs h))) (R.ofQ 1) :=
      R.le_trans (rmul_le2 (jo_ev_le hv) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (jo_eh_le hh))
        (R.ofQ_le (by decide)) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.exp_nonneg _)))
        (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 13 * invSucc 9)) (.mul (.const (invSucc 1)) (.const (mq 21 * invSucc 19))))
          (e2 := .const (mq 13 * invSucc 9 * (invSucc 1 * (mq 21 * invSucc 19)))) fun v => by joqr)) (R.ofQ_le (by decide)))
    refine R.le_trans (R.le_of_eqv (RE.eqv [lamN n, R.exp v, R.abs h, R.exp (R.abs h)]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.const (invSucc 1)) (.mul (.mul (.var 2) (.var 2)) (.var 3))))
      (e2 := .mul (.mul (.var 0) (.mul (.var 2) (.var 2))) (.mul (.var 1) (.mul (.const (invSucc 1)) (.var 3))))
      fun v => by joqr)) (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hl0 hSS0) h3) (R.le_of_eqv ?_))
    exact RE.eqv [lamN n, R.abs h] (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.const 1))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.var 1)) fun v => by joqr
  -- `φ ≤ 8 e^{−λ/2}`
  have hPQ : R.Le (joPh a n v) (R.ofQ (mq 8) * R.exp (-(R.ofQ (invSucc 1) * lamN n))) :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [joPh a n v] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
      fun v => by joqr)) (R.mul_le_mul_left' hP0 (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
        (e2 := .add (.const 1) (.const 0)) fun v => by joqr)) (R.le_trans (R.add_le_add (R.le_refl _) (R.abs_nonneg _))
          (R.one_add_le_exp (R.abs_nonneg _)))))) hPe
  generalize hQ8 : R.ofQ (mq 8) * R.exp (-(R.ofQ (invSucc 1) * lamN n)) = Q8 at hPe hQ0 hPQ
  -- `φ(|T1| + |T2|) ≤ Q8 h² (25 + 15λ + 2λ²)`
  have hD2 : R.Le (R.abs (joDel a n v h) * R.abs (joDel a n v h))
      ((R.abs h * (R.ofQ (mq 7) + R.ofQ (mq 2) * lamN n)) * (R.abs h * (R.ofQ (mq 7) + R.ofQ (mq 2) * lamN n))) :=
    rmul_le2 hd hd (R.mul_nonneg hS0 (R.add_nn (R.ofQ_le (by decide)) (R.mul_nonneg (R.ofQ_le (by decide)) hl0)))
      (R.abs_nonneg _)
  have hA1 : R.Le (joPh a n v * R.abs (R.exp (joDel a n v h) + -(R.ofQ 1 + joDel a n v h)))
      (Q8 * (R.ofQ (invSucc 1) * ((R.abs h * (R.ofQ (mq 7) + R.ofQ (mq 2) * lamN n)) *
        (R.abs h * (R.ofQ (mq 7) + R.ofQ (mq 2) * lamN n))))) := by
    refine R.le_trans (R.mul_le_mul_left' hP0 hT1) (R.le_trans (R.le_of_eqv (RE.eqv [joPh a n v,
      R.abs (joDel a n v h), R.exp (R.abs (joDel a n v h))]
      (e1 := .mul (.var 0) (.mul (.const (invSucc 1)) (.mul (.mul (.var 1) (.var 1)) (.var 2))))
      (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.const (invSucc 1)) (.mul (.var 1) (.var 1)))) fun v => by joqr)) ?_)
    exact rmul_le2 hPe (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hD2) hQ0
      (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.mul_self_nonneg _))
  have hA2 : R.Le (joPh a n v * R.abs (lamN n * R.exp v * (R.exp h + -(R.ofQ 1 + h)))) (Q8 * (lamN n * R.abs h * R.abs h)) :=
    rmul_le2 hPQ hT2 hQ0 (R.abs_nonneg _)
  have hB : R.Le (R.abs ((R.exp (joDel a n v h) + -(R.ofQ 1 + joDel a n v h)) + -(lamN n * R.exp v * (R.exp h + -(R.ofQ 1 + h)))))
      (R.abs (R.exp (joDel a n v h) + -(R.ofQ 1 + joDel a n v h)) + R.abs (lamN n * R.exp v * (R.exp h + -(R.ofQ 1 + h)))) :=
    R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (R.abs_neg_eqv _)))
  have hC : R.Le (joPh a n v * R.abs ((R.exp (joDel a n v h) + -(R.ofQ 1 + joDel a n v h)) + -(lamN n * R.exp v * (R.exp h + -(R.ofQ 1 + h)))))
      (Q8 * (R.abs h * R.abs h * (R.ofQ (mq 25) + R.ofQ (mq 15) * lamN n + R.ofQ (mq 2) * (lamN n * lamN n)))) := by
    refine R.le_trans (R.mul_le_mul_left' hP0 hB) (R.le_trans (R.le_of_eqv (RE.eqv [joPh a n v,
      R.abs (R.exp (joDel a n v h) + -(R.ofQ 1 + joDel a n v h)), R.abs (lamN n * R.exp v * (R.exp h + -(R.ofQ 1 + h)))]
      (e1 := .mul (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
      fun v => by joqr)) ?_)
    refine R.le_trans (R.add_le_add hA1 hA2) (R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (jo_poly_alg Q8 (R.abs h) (lamN n)))))
    refine R.le_trans (R.le_of_eqv (RE.eqv [Q8 * (R.ofQ (invSucc 1) * ((R.abs h * (R.ofQ (mq 7) + R.ofQ (mq 2) * lamN n)) *
        (R.abs h * (R.ofQ (mq 7) + R.ofQ (mq 2) * lamN n)))) + Q8 * (lamN n * R.abs h * R.abs h)]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by joqr)) (R.add_le_add (R.le_refl _)
        (R.mul_nonneg hQ0 (R.mul_nonneg (R.mul_nonneg hS0 hS0) (R.ofQ_le (invSucc_nonneg 1)))))
  -- assemble
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects eX) (R.eqv_trans (R.abs_mul_eqv _ _)
    (R.mul_respects (R.abs_of_nonneg hp0) (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg hP0)
      (R.eqv_refl _))))))) (R.le_trans (R.mul_le_mul_left' hp0 hC) ?_)
  rw [← hQ8]
  have l0 := jo_lpe d n
  have l1 := jo_lpe (d + 1) n
  have l2 := jo_lpe (d + 2) n
  generalize R.exp (-(R.ofQ (invSucc 1) * lamN n)) = e at l0 l1 l2 ⊢
  generalize R.ofQ (invSucc n) * R.ofQ (invSucc n) = w at l0 l1 l2 ⊢
  have e1 : R.Eqv (R.pw (lamN n) (d + 1)) (R.pw (lamN n) d * lamN n) := R.eqv_refl _
  have e2 : R.Eqv (R.pw (lamN n) (d + 2)) (R.pw (lamN n) d * lamN n * lamN n) := R.eqv_refl _
  generalize R.pw (lamN n) (d + 1) = p1 at l1 e1
  generalize R.pw (lamN n) (d + 2) = p2 at l2 e2
  generalize R.pw (lamN n) d = p0 at l0 e1 e2 ⊢
  generalize lamN n = L at e1 e2 ⊢
  have hS2 : R.Le (R.ofQ 0) (R.abs h * R.abs h * R.ofQ (mq 8)) := R.mul_nonneg (R.mul_nonneg hS0 hS0) (R.ofQ_le (by decide))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' hS2 (R.add_le_add (R.add_le_add
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 25)) l0) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 15)) l1))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) l2))) (R.le_of_eqv ?_))
  · refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _)
      (R.eqv_refl _)) (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_symm e1) (R.eqv_refl _))))
        (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_symm e2) (R.eqv_refl _)))))
    exact RE.eqv [p0, L, e, R.abs h]
      (e1 := .mul (.var 0) (.mul (.mul (.const (mq 8)) (.var 2)) (.mul (.mul (.var 3) (.var 3))
        (.add (.add (.const (mq 25)) (.mul (.const (mq 15)) (.var 1))) (.mul (.const (mq 2)) (.mul (.var 1) (.var 1)))))))
      (e2 := .mul (.mul (.mul (.var 3) (.var 3)) (.const (mq 8))) (.add (.add (.mul (.const (mq 25)) (.mul (.var 0) (.var 2)))
        (.mul (.const (mq 15)) (.mul (.mul (.var 0) (.var 1)) (.var 2))))
          (.mul (.const (mq 2)) (.mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.var 2)))))
      fun v => by joqr
  · exact RE.eqv [R.abs h, w]
      (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq 8))) (.add (.add (.mul (.const (mq 25))
        (.mul (.const (mq (2 ^ d * fact (d + 1)))) (.var 1))) (.mul (.const (mq 15)) (.mul (.const (mq (2 ^ (d + 1) * fact (d + 1 + 1)))) (.var 1))))
          (.mul (.const (mq 2)) (.mul (.const (mq (2 ^ (d + 2) * fact (d + 2 + 1)))) (.var 1)))))
      (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (joKR d)))) (.var 1)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt joKR; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-! ## Finite combinations -/

/-- An entry `(q, s, d, a)`: the term `q·B_{d,a}(n, ±v)` (`+v` for `s = true`). -/
abbrev JoE := Q × Bool × Nat × Q

/-- `±u`. -/
def joArg : Bool → R → R
  | true, u => u
  | false, u => -u

/-- `±1`. -/
def joSg : Bool → Q
  | true => 1
  | false => -1

/-- One term `q·B_{d,a}(n, ±u)`. -/
abbrev joT (e : JoE) (n : Nat) (u : R) : R := R.ofQ e.1 * joB e.2.2.1 e.2.2.2 n (joArg e.2.1 u)

/-- **A combination** `Σ_{e ∈ L} q_e B_{d_e,a_e}(n, ±u)`. -/
def joC : List JoE → Nat → R → R
  | [], _, _ => R.ofQ 0
  | e :: L, n, u => joT e n u + joC L n u

/-- The derivative of one entry: `(±q a, s, d, a)` and `(∓q, s, d+1, a+1)`. -/
def joD1 (e : JoE) : List JoE :=
  [(joSg e.2.1 * e.1 * e.2.2.2, e.2.1, e.2.2.1, e.2.2.2), (-(joSg e.2.1 * e.1), e.2.1, e.2.2.1 + 1, e.2.2.2 + 1)]

/-- **The derivative of a combination.** -/
def joDl : List JoE → List JoE
  | [] => []
  | e :: L => joD1 e ++ joDl L

/-- All exponents in `[0, 7]`. -/
def joOKb : List JoE → Bool
  | [] => true
  | e :: L => (decide (Q.Le 0 e.2.2.2) && decide (Q.Le e.2.2.2 (mq 7))) && joOKb L

theorem jo_ok_cons {e : JoE} {L : List JoE} (h : joOKb (e :: L) = true) :
    Q.Le 0 e.2.2.2 ∧ Q.Le e.2.2.2 (mq 7) ∧ joOKb L = true := by
  simp only [joOKb, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- `Σ |q| KB_d`. -/
def joSB : List JoE → Q
  | [] => 0
  | e :: L => Q.abs e.1 * mq (joKB e.2.2.1) + joSB L

/-- `Σ |q| KR_d`. -/
def joSR : List JoE → Q
  | [] => 0
  | e :: L => Q.abs e.1 * mq (joKR e.2.2.1) + joSR L

theorem jo_C_app (L1 L2 : List JoE) (n : Nat) (u : R) :
    R.Eqv (joC (L1 ++ L2) n u) (joC L1 n u + joC L2 n u) := by
  induction L1 with
  | nil => exact RE.eqv [joC L2 n u] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by joqr
  | cons e L ih =>
    show R.Eqv (joT e n u + joC (L ++ L2) n u) (joT e n u + joC L n u + joC L2 n u)
    exact R.eqv_trans (R.add_respects (R.eqv_refl _) ih) (RE.eqv [joT e n u, joC L n u, joC L2 n u]
      (e1 := .add (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.add (.var 0) (.var 1)) (.var 2)) fun v => by joqr)

theorem jo_B_resp (d : Nat) (a : Q) (n : Nat) {v w : R} (h : R.Eqv v w) : R.Eqv (joB d a n v) (joB d a n w) :=
  R.mul_respects (R.eqv_refl _) (R.exp_respects (R.add_respects (R.mul_respects (R.eqv_refl _) h)
    (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.exp_respects h)))))

theorem jo_abs_arg (s : Bool) (u : R) : R.Eqv (R.abs (joArg s u)) (R.abs u) := by
  cases s
  · exact R.abs_neg_eqv u
  · exact R.eqv_refl _

/-- `w = (n+1)^{−2}`. -/
abbrev joW (n : Nat) : R := R.ofQ (invSucc n) * R.ofQ (invSucc n)

theorem jo_W_nonneg (n : Nat) : R.Le (R.ofQ 0) (joW n) := R.mul_self_nonneg _

/-- **The bound of a combination**: `|Σ q B| ≤ (Σ |q| KB_d)/(n+1)²`. -/
theorem jo_C_bd : ∀ (L : List JoE), joOKb L = true → ∀ (n : Nat) {u : R}, R.Le (R.abs u) (R.ofQ (invSucc 3)) →
    R.Le (R.abs (joC L n u)) (R.ofQ (joSB L) * joW n)
  | [], _, n, u, _ => R.le_trans (R.le_of_eqv (R.abs_zero_eqv)) (R.le_of_eqv (RE.eqv [joW n] (e1 := .const 0)
      (e2 := .mul (.const 0) (.var 0)) fun v => by joqr))
  | e :: L, hok, n, u, hu => by
    obtain ⟨ha0, ha7, hL⟩ := jo_ok_cons hok
    have ih := jo_C_bd L hL n hu
    have hb := jo_B_bd ha0 ha7 e.2.2.1 n (R.le_of_eqv_of_le (jo_abs_arg e.2.1 u) hu)
    have hB0 := jo_B_nonneg e.2.2.1 e.2.2.2 n (joArg e.2.1 u)
    have t : R.Le (R.abs (joT e n u)) (R.ofQ (Q.abs e.1 * mq (joKB e.2.2.1)) * joW n) := by
      refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_ofQ_eqv _)
        (R.abs_of_nonneg hB0)))) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.abs_nonneg _)) hb) (R.le_of_eqv ?_))
      exact RE.eqv [joW n] (e1 := .mul (.const (Q.abs e.1)) (.mul (.const (mq (joKB e.2.2.1))) (.var 0)))
        (e2 := .mul (.const (Q.abs e.1 * mq (joKB e.2.2.1))) (.var 0)) fun v => by joqr
    show R.Le (R.abs (joT e n u + joC L n u)) (R.ofQ (Q.abs e.1 * mq (joKB e.2.2.1) + joSB L) * joW n)
    refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add t ih) (R.le_of_eqv ?_))
    exact RE.eqv [joW n] (e1 := .add (.mul (.const (Q.abs e.1 * mq (joKB e.2.2.1))) (.var 0)) (.mul (.const (joSB L)) (.var 0)))
      (e2 := .mul (.const (Q.abs e.1 * mq (joKB e.2.2.1) + joSB L)) (.var 0)) fun v => by joqr

theorem jo_T_alg (q a B0 B1 B2 h : R) :
    R.Eqv (q * B0 + -(q * B1) + -((q * a * B1 + (-q * B2 + R.ofQ 0)) * h))
      (q * (B0 + -B1 + -((a * B1 + -B2) * h))) :=
  RE.eqv [q, a, B0, B1, B2, h]
    (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 0) (.var 3))))
      (.neg (.mul (.add (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.add (.mul (.neg (.var 0)) (.var 4)) (.const 0))) (.var 5))))
    (e2 := .mul (.var 0) (.add (.add (.var 2) (.neg (.var 3))) (.neg (.mul (.add (.mul (.var 1) (.var 3)) (.neg (.var 4))) (.var 5)))))
    fun v => by joqr

theorem jo_T_alg' (q a B0 B1 B2 h : R) :
    R.Eqv (q * B0 + -(q * B1) + -((-q * a * B1 + (-(-q) * B2 + R.ofQ 0)) * h))
      (q * (B0 + -B1 + -((a * B1 + -B2) * -h))) :=
  RE.eqv [q, a, B0, B1, B2, h]
    (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 0) (.var 3))))
      (.neg (.mul (.add (.mul (.mul (.neg (.var 0)) (.var 1)) (.var 3)) (.add (.mul (.neg (.neg (.var 0))) (.var 4)) (.const 0))) (.var 5))))
    (e2 := .mul (.var 0) (.add (.add (.var 2) (.neg (.var 3))) (.neg (.mul (.add (.mul (.var 1) (.var 3)) (.neg (.var 4))) (.neg (.var 5))))))
    fun v => by joqr

theorem jo_ofQ_mul (p q : Q) : R.Eqv (R.ofQ (p * q)) (R.ofQ p * R.ofQ q) :=
  RE.eqv [] (e1 := .const (p * q)) (e2 := .mul (.const p) (.const q)) fun _ => Q.eqv_refl _

/-- **The remainder of one entry.** -/
theorem jo_T_rem (e : JoE) (ha0 : Q.Le 0 e.2.2.2) (ha7 : Q.Le e.2.2.2 (mq 7)) (n : Nat) {u h : R}
    (hu : R.Le (R.abs u) (R.ofQ (invSucc 3))) (hh : R.Le (R.abs h) (R.ofQ (invSucc 31))) :
    R.Le (R.abs (joT e n (u + h) + -joT e n u + -(joC (joD1 e) n u * h)))
      (R.abs h * R.abs h * R.ofQ (Q.abs e.1 * mq (joKR e.2.2.1)) * joW n) := by
  obtain ⟨q, s, d, a⟩ := e
  have fin : ∀ X : R, R.Le (R.abs X) (R.abs h * R.abs h * R.ofQ (mq (joKR d)) * joW n) →
      R.Le (R.abs (R.ofQ q * X)) (R.abs h * R.abs h * R.ofQ (Q.abs q * mq (joKR d)) * joW n) := fun X hX => by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_ofQ_eqv _) (R.eqv_refl _))))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.abs_nonneg _)) hX) (R.le_of_eqv ?_))
    exact RE.eqv [R.abs h, joW n] (e1 := .mul (.const (Q.abs q)) (.mul (.mul (.mul (.var 0) (.var 0)) (.const (mq (joKR d)))) (.var 1)))
      (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (Q.abs q * mq (joKR d)))) (.var 1)) fun v => by joqr
  cases s
  · -- `−u`
    have hu' : R.Le (R.abs (-u)) (R.ofQ (invSucc 3)) := R.le_of_eqv_of_le (R.abs_neg_eqv u) hu
    have hh' : R.Le (R.abs (-h)) (R.ofQ (invSucc 31)) := R.le_of_eqv_of_le (R.abs_neg_eqv h) hh
    have r := jo_B_rem ha0 ha7 d n hu' hh'
    have earg : R.Eqv (-(u + h)) (-u + -h) := RE.eqv [u, h] (e1 := .neg (.add (.var 0) (.var 1)))
      (e2 := .add (.neg (.var 0)) (.neg (.var 1))) fun v => by joqr
    have eX : R.Eqv (joT (q, false, d, a) n (u + h) + -joT (q, false, d, a) n u + -(joC (joD1 (q, false, d, a)) n u * h))
        (R.ofQ q * (joB d a n (-u + -h) + -joB d a n (-u) + -((R.ofQ a * joB d a n (-u) + -joB (d + 1) (a + 1) n (-u)) * -h))) := by
      show R.Eqv (R.ofQ q * joB d a n (-(u + h)) + -(R.ofQ q * joB d a n (-u)) +
        -((R.ofQ (-1 * q * a) * joB d a n (-u) + (R.ofQ (-(-1 * q)) * joB (d + 1) (a + 1) n (-u) + R.ofQ 0)) * h)) _
      refine R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (jo_B_resp d a n earg)) (R.eqv_refl _))
        (R.neg_respects (R.mul_respects (R.add_respects (R.mul_respects (RE.eqv [] (e1 := .const (-1 * q * a))
          (e2 := .mul (.neg (.const q)) (.const a)) fun v => by joqr) (R.eqv_refl _)) (R.add_respects (R.mul_respects
            (RE.eqv [] (e1 := .const (-(-1 * q))) (e2 := .neg (.neg (.const q))) fun v => by joqr) (R.eqv_refl _))
              (R.eqv_refl _))) (R.eqv_refl _)))) ?_
      exact jo_T_alg' (R.ofQ q) (R.ofQ a) _ _ _ h
    refine R.le_trans (R.le_of_eqv (R.abs_respects eX)) (fin _ ?_)
    refine R.le_trans r (R.le_of_eqv ?_)
    exact R.mul_respects (R.mul_respects (R.mul_respects (R.abs_neg_eqv h) (R.abs_neg_eqv h)) (R.eqv_refl _)) (R.eqv_refl _)
  · have r := jo_B_rem ha0 ha7 d n hu hh
    have eX : R.Eqv (joT (q, true, d, a) n (u + h) + -joT (q, true, d, a) n u + -(joC (joD1 (q, true, d, a)) n u * h))
        (R.ofQ q * (joB d a n (u + h) + -joB d a n u + -((R.ofQ a * joB d a n u + -joB (d + 1) (a + 1) n u) * h))) := by
      show R.Eqv (R.ofQ q * joB d a n (u + h) + -(R.ofQ q * joB d a n u) +
        -((R.ofQ (1 * q * a) * joB d a n u + (R.ofQ (-(1 * q)) * joB (d + 1) (a + 1) n u + R.ofQ 0)) * h)) _
      refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.add_respects (R.mul_respects
        (RE.eqv [] (e1 := .const (1 * q * a)) (e2 := .mul (.const q) (.const a)) fun v => by joqr) (R.eqv_refl _))
          (R.add_respects (R.mul_respects (RE.eqv [] (e1 := .const (-(1 * q))) (e2 := .neg (.const q)) fun v => by joqr)
            (R.eqv_refl _)) (R.eqv_refl _))) (R.eqv_refl _)))) ?_
      exact jo_T_alg (R.ofQ q) (R.ofQ a) _ _ _ h
    exact R.le_trans (R.le_of_eqv (R.abs_respects eX)) (fin _ r)

theorem jo_rem_split (A1 A0 B1 B0 D1 D2 h : R) :
    R.Eqv (A1 + B1 + -(A0 + B0) + -((D1 + D2) * h)) ((A1 + -A0 + -(D1 * h)) + (B1 + -B0 + -(D2 * h))) :=
  RE.eqv [A1, A0, B1, B0, D1, D2, h]
    (e1 := .add (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 3)))) (.neg (.mul (.add (.var 4) (.var 5)) (.var 6))))
    (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 4) (.var 6))))
      (.add (.add (.var 2) (.neg (.var 3))) (.neg (.mul (.var 5) (.var 6))))) fun v => by joqr

/-- **The remainder of a combination**: `≤ h² (Σ |q| KR_d)/(n+1)²`. -/
theorem jo_C_rem : ∀ (L : List JoE), joOKb L = true → ∀ (n : Nat) {u h : R}, R.Le (R.abs u) (R.ofQ (invSucc 3)) →
    R.Le (R.abs h) (R.ofQ (invSucc 31)) →
    R.Le (R.abs (joC L n (u + h) + -joC L n u + -(joC (joDl L) n u * h))) (R.abs h * R.abs h * R.ofQ (joSR L) * joW n)
  | [], _, n, u, h, _, _ => by
    show R.Le (R.abs (R.ofQ 0 + -R.ofQ 0 + -(R.ofQ 0 * h))) _
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [h] (e1 := .add (.add (.const 0) (.neg (.const 0)))
      (.neg (.mul (.const 0) (.var 0)))) (e2 := .const 0) fun v => by joqr)) R.abs_zero_eqv)) (R.le_of_eqv ?_)
    exact RE.eqv [R.abs h, joW n] (e1 := .const 0) (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const 0)) (.var 1))
      fun v => by joqr
  | e :: L, hok, n, u, h, hu, hh => by
    obtain ⟨ha0, ha7, hL⟩ := jo_ok_cons hok
    have ih := jo_C_rem L hL n hu hh
    have t := jo_T_rem e ha0 ha7 n hu hh
    have ed : R.Eqv (joC (joDl (e :: L)) n u) (joC (joD1 e) n u + joC (joDl L) n u) := jo_C_app _ _ n u
    show R.Le (R.abs (joT e n (u + h) + joC L n (u + h) + -(joT e n u + joC L n u) + -(joC (joDl (e :: L)) n u * h)))
      (R.abs h * R.abs h * R.ofQ (Q.abs e.1 * mq (joKR e.2.2.1) + joSR L) * joW n)
    refine R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects
      (R.mul_respects ed (R.eqv_refl _)))) (jo_rem_split _ _ _ _ _ _ h)))) (R.le_trans (R.abs_add_le _ _)
        (R.le_trans (R.add_le_add t ih) (R.le_of_eqv ?_)))
    exact RE.eqv [R.abs h, joW n]
      (e1 := .add (.mul (.mul (.mul (.var 0) (.var 0)) (.const (Q.abs e.1 * mq (joKR e.2.2.1)))) (.var 1))
        (.mul (.mul (.mul (.var 0) (.var 0)) (.const (joSR L))) (.var 1)))
      (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.const (Q.abs e.1 * mq (joKR e.2.2.1) + joSR L))) (.var 1))
      fun v => by joqr

/-! ## Series of combinations on a real segment -/

/-- The real segment `Im z = 0`, `|Re z| ≤ ρ`. -/
def joDom (ρ : Q) (z : Cx) : Prop := R.Eqv z.im (R.ofQ 0) ∧ R.Le (R.abs z.re) (R.ofQ ρ)

/-- The terms `n ↦ Σ_{e ∈ L} q B(n, ±Re z)`. -/
abbrev joF (L : List JoE) (n : Nat) (z : Cx) : Cx := ofR (joC L n z.re)

theorem jo_F_db (L : List JoE) (hok : joOKb L = true) {K : Nat} (hK : Q.Le (joSB L) (mq K)) {ρ : Q}
    (hρ : Q.Le ρ (invSucc 3)) : ∀ z, joDom ρ z → DBound (fun n => joF L n z) K 0 := fun z hz n => by
  refine R.le_trans (R.le_of_eqv (norm_ofR _)) (R.le_trans (jo_C_bd L hok n (R.le_trans hz.2 (R.ofQ_le hρ)))
    (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hK) (jo_W_nonneg n)) (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
      (R.eqv_symm (rpow2 n))))))

/-- A complex step along the real axis is real. -/
theorem jo_im_step {ρ : Q} {s h : Cx} (hs : joDom ρ s) (hsh : joDom ρ (s + h)) : R.Eqv h.im (R.ofQ 0) := by
  have e : R.Eqv h.im ((s + h).im + -s.im) := RE.eqv [s.im, h.im] (e1 := .var 1)
    (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) fun v => by joqr
  exact R.eqv_trans e (R.eqv_trans (R.add_respects hsh.1 (R.neg_respects hs.1)) (RE.eqv []
    (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by joqr))

theorem jo_cx_real (A B c : R) (h : Cx) (him : R.Eqv h.im (R.ofQ 0)) :
    Eqv (ofR A + -ofR B + -(ofR c * h)) (ofR (A + -B + -(c * h.re))) := by
  refine ⟨?_, ?_⟩
  · show R.Eqv (A + -B + -(c * h.re + -(R.ofQ 0 * h.im))) (A + -B + -(c * h.re))
    exact RE.eqv [A, B, c, h.re, h.im] (e1 := .add (.add (.var 0) (.neg (.var 1)))
      (.neg (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.const 0) (.var 4))))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3)))) fun v => by joqr
  · show R.Eqv (R.ofQ 0 + -R.ofQ 0 + -(c * h.im + R.ofQ 0 * h.re)) (R.ofQ 0)
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.add_respects (R.mul_respects (R.eqv_refl _) him)
      (R.eqv_refl _)))) ?_
    exact RE.eqv [c, h.re] (e1 := .add (.add (.const 0) (.neg (.const 0))) (.neg (.add (.mul (.var 0) (.const 0))
      (.mul (.const 0) (.var 1))))) (e2 := .const 0) fun v => by joqr

theorem jo_re_le_norm (h : Cx) : R.Le (R.abs h.re) (norm h) :=
  R.le_trans (R.le_of_eqv (RE.eqv [R.abs h.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by joqr))
    (R.add_le_add (R.le_refl _) (R.abs_nonneg _))

theorem jo_SR_nonneg : ∀ L : List JoE, Q.Le 0 (joSR L)
  | [] => Q.le_refl _
  | e :: L => Q.add_nonneg (Q.mul_nonneg (Q.abs_nonneg _) (ofInt_nonneg _)) (jo_SR_nonneg L)

theorem jo_F_rem (L : List JoE) (hok : joOKb L = true) {K2 : Nat} (hK : Q.Le (joSR L) (mq K2)) {ρ : Q}
    (hρ : Q.Le ρ (invSucc 3)) : ∀ n s h, joDom ρ s → joDom ρ (s + h) → R.Le (norm h) (R.ofQ (invSucc 31)) →
      R.Le (norm (joF L n (s + h) + -joF L n s + -(joF (joDl L) n s * h)))
        ((norm h * norm h * R.ofQ (mq K2)) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) n) := fun n s h hs hsh hh => by
  have him := jo_im_step hs hsh
  have hre := jo_re_le_norm h
  have hu : R.Le (R.abs s.re) (R.ofQ (invSucc 3)) := R.le_trans hs.2 (R.ofQ_le hρ)
  have r := jo_C_rem L hok n hu (R.le_trans hre hh)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects (jo_cx_real _ _ _ h him)) (norm_ofR _))) ?_
  refine R.le_trans r (R.le_trans (R.mul_le_mul_nonneg (rmul_le2 (rmul_le2 hre hre (norm_nonneg _) (R.abs_nonneg _))
    (R.ofQ_le hK) (R.mul_self_nonneg _) (R.ofQ_le (jo_SR_nonneg L))) (jo_W_nonneg n))
      (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rpow2 n)))))

/-! ## The level lemma -/

/-- `X(u) = c e^{u/2} + d`. -/
abbrev joX (c d : Q) (u : R) : R := R.ofQ c * R.exp (R.ofQ (invSucc 1) * u) + R.ofQ d

theorem jo_X_alg (c d E Eh h : R) :
    R.Eqv (c * (E * Eh) + d + -(c * E + d) + -((c * R.ofQ (invSucc 1) * E + R.ofQ 0) * h))
      (c * E * (Eh + -(R.ofQ 1 + R.ofQ (invSucc 1) * h))) :=
  RE.eqv [c, d, E, Eh, h]
    (e1 := .add (.add (.add (.mul (.var 0) (.mul (.var 2) (.var 3))) (.var 1)) (.neg (.add (.mul (.var 0) (.var 2)) (.var 1))))
      (.neg (.mul (.add (.mul (.mul (.var 0) (.const (invSucc 1))) (.var 2)) (.const 0)) (.var 4))))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.add (.var 3) (.neg (.add (.const 1) (.mul (.const (invSucc 1)) (.var 4))))))
    fun v => by joqr

/-- **The remainder of `X`**: `|X(u+h) − X(u) − X'(u) h| ≤ |c| h²`. -/
theorem jo_X_rem (c d : Q) {u h : R} (hu : R.Le (R.abs u) (R.ofQ (invSucc 3))) (hh : R.Le (R.abs h) (R.ofQ (invSucc 31))) :
    R.Le (R.abs (joX c d (u + h) + -joX c d u + -(joX (c * invSucc 1) 0 u * h)))
      (R.ofQ (Q.abs c * invSucc 1) * (R.abs h * R.abs h)) := by
  have eh : R.Eqv (R.exp (R.ofQ (invSucc 1) * (u + h))) (R.exp (R.ofQ (invSucc 1) * u) * R.exp (R.ofQ (invSucc 1) * h)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [u, h] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 1)))
      (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 1))) fun v => by joqr)) (R.exp_add _ _)
  have eX : R.Eqv (joX c d (u + h) + -joX c d u + -(joX (c * invSucc 1) 0 u * h))
      (R.ofQ c * R.exp (R.ofQ (invSucc 1) * u) * (R.exp (R.ofQ (invSucc 1) * h) + -(R.ofQ 1 + R.ofQ (invSucc 1) * h))) := by
    refine R.eqv_trans ?_ (jo_X_alg (R.ofQ c) (R.ofQ d) _ _ h)
    exact R.add_respects (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) eh) (R.eqv_refl _)) (R.eqv_refl _))
      (R.neg_respects (R.mul_respects (R.add_respects (R.mul_respects (jo_ofQ_mul c (invSucc 1)) (R.eqv_refl _))
        (R.eqv_refl _)) (R.eqv_refl _)))
  have hy : R.Eqv (R.abs (R.ofQ (invSucc 1) * h)) (R.ofQ (invSucc 1) * R.abs h) :=
    R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))) (R.eqv_refl _))
  have hy1 : R.Le (R.abs (R.ofQ (invSucc 1) * h)) (R.ofQ (invSucc 31)) :=
    R.le_trans (R.le_of_eqv hy) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hh)
      (R.le_trans (R.le_of_eqv (R.eqv_symm (jo_ofQ_mul (invSucc 1) (invSucc 31)))) (R.ofQ_le (by decide))))
  have hey : R.Le (R.exp (R.abs (R.ofQ (invSucc 1) * h))) (R.ofQ (mq 2)) :=
    R.le_trans (jo_eh_le hy1) (R.ofQ_le (by decide))
  have hE : R.Le (R.exp (R.ofQ (invSucc 1) * u)) (R.ofQ (mq 2)) := by
    refine R.le_trans (R.exp_mono (R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _)
      (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))) (R.eqv_refl _)))) (R.le_trans
        (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hu) (R.le_of_eqv (R.eqv_symm (jo_ofQ_mul (invSucc 1) (invSucc 3)))))))) ?_
    exact R.le_trans (R.exp_ofQ_le (invSucc 1 * invSucc 3) (K := 12) (by decide)) (R.ofQ_le (by decide +kernel))
  have hT := rexp_rem1 (R.ofQ (invSucc 1) * h)
  have hS0 := R.abs_nonneg h
  have hT2 : R.Le (R.abs (R.exp (R.ofQ (invSucc 1) * h) + -(R.ofQ 1 + R.ofQ (invSucc 1) * h)))
      (R.ofQ (invSucc 3) * (R.abs h * R.abs h)) := by
    refine R.le_trans hT (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.mul_le_mul_left'
      (R.mul_self_nonneg _) hey)) (R.le_of_eqv ?_))
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.mul_respects hy hy) (R.eqv_refl _))) ?_
    exact RE.eqv [R.abs h] (e1 := .mul (.const (invSucc 1)) (.mul (.mul (.mul (.const (invSucc 1)) (.var 0))
      (.mul (.const (invSucc 1)) (.var 0))) (.const (mq 2)))) (e2 := .mul (.const (invSucc 3)) (.mul (.var 0) (.var 0)))
      fun v => by joqr
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects eX) (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects
    (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_ofQ_eqv c) (R.abs_of_nonneg (R.exp_nonneg _)))) (R.eqv_refl _)))))
    (R.le_trans (rmul_le2 (R.mul_le_mul_left' (R.ofQ_le (Q.abs_nonneg c)) hE) hT2
      (R.mul_nonneg (R.ofQ_le (Q.abs_nonneg c)) (R.ofQ_le (by decide))) (R.abs_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [R.abs h] (e1 := .mul (.mul (.const (Q.abs c)) (.const (mq 2))) (.mul (.const (invSucc 3)) (.mul (.var 0) (.var 0))))
    (e2 := .mul (.const (Q.abs c * invSucc 1)) (.mul (.var 0) (.var 0))) fun v => by joqr

theorem jo_Y_alg (A1 A0 S1 S0 X S h : Cx) :
    Eqv ((X + S) * h) ((A1 + S1) + -(A0 + S0) + -((A1 + -A0 + -(X * h)) + (S1 + -S0 + -(S * h)))) :=
  CE.eqv [A1, A0, S1, S0, X, S, h]
    (e1 := .mul (.add (.var 4) (.var 5)) (.var 6))
    (e2 := .add (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 3))))
      (.neg (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 4) (.var 6))))
        (.add (.add (.var 2) (.neg (.var 3))) (.neg (.mul (.var 5) (.var 6)))))))
    (fun v => by cering) (fun v => by cering)

theorem jo_sub0 (Y : Cx) : Eqv (Y + -ofR (R.ofQ 0)) Y :=
  ⟨RE.eqv [Y.re] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by joqr,
   RE.eqv [Y.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by joqr⟩

theorem jo_norm_zero {Z : Cx} (h : Eqv Z (ofR (R.ofQ 0))) : R.Eqv (norm Z) (R.ofQ 0) :=
  R.eqv_trans (norm_respects h) (R.eqv_trans (norm_ofR _) R.abs_zero_eqv)

/-- **The level lemma**: if `c e^{u/2} + d + Σₙ Σ_{e∈L} q B(n, ±u)` vanishes for `|u| ≤ ρ`, then its termwise derivative
  `(c/2) e^{u/2} + Σₙ Σ_{e ∈ L'} q B(n, ±u)`, `L' = joDl L`, vanishes for `|u| ≤ ρ − 1/32`. -/
theorem jo_step (L : List JoE) (hok : joOKb L = true) (hok' : joOKb (joDl L) = true) {K K' K2 CX : Nat}
    (hK : Q.Le (joSB L) (mq K)) (hK' : Q.Le (joSB (joDl L)) (mq K')) (hK2 : Q.Le (joSR L) (mq K2))
    {ρ : Q} (hρ : Q.Le ρ (invSucc 3)) (c d : Q) (hc : Q.Le (Q.abs c * invSucc 1) (mq CX))
    (h0 : ∀ z, joDom ρ z → ∀ hb : DBound (fun n => joF L n z) K 0, Eqv (ofR (joX c d z.re) + dLim _ hb) (ofR (R.ofQ 0))) :
    ∀ z, joDom (ρ + -invSucc 31) z → ∀ hb : DBound (fun n => joF (joDl L) n z) K' 0,
      Eqv (ofR (joX (c * invSucc 1) 0 z.re) + dLim _ hb) (ofR (R.ofQ 0)) := by
  intro z hz hb
  have hf := jo_F_db L hok hK hρ
  have hf' := jo_F_db (joDl L) hok' hK' hρ
  have hrem := jo_F_rem L hok hK2 hρ
  have hρ' : R.Le (R.ofQ (ρ + -invSucc 31)) (R.ofQ ρ) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (ρ + -invSucc 31)) (e2 := .add (.const ρ) (.neg (.const (invSucc 31))))
      fun _ => Q.eqv_refl _)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (invSucc_nonneg 31))))
        (R.le_of_eqv (RE.eqv [] (e1 := .add (.const ρ) (.neg (.const 0))) (e2 := .const ρ) fun v => by joqr)))
  have hzρ : joDom ρ z := ⟨hz.1, R.le_trans hz.2 hρ'⟩
  have hu : R.Le (R.abs z.re) (R.ofQ (invSucc 3)) := R.le_trans hzρ.2 (R.ofQ_le hρ)
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := CX + 2 * K2) fun N => ?_)
  -- the step `h = 1/(N+32)`
  have hq0 : R.Le (R.ofQ 0) (R.ofQ (invSucc (N + 31))) := R.ofQ_le (invSucc_nonneg _)
  have hqa : R.Eqv (R.abs (R.ofQ (invSucc (N + 31)))) (R.ofQ (invSucc (N + 31))) := R.abs_of_nonneg hq0
  have hq31 : R.Le (R.ofQ (invSucc (N + 31))) (R.ofQ (invSucc 31)) := R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))
  have hqN : R.Le (R.ofQ (invSucc (N + 31))) (R.ofQ (invSucc N)) := R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))
  have hz1 : joDom ρ (z + ofR (R.ofQ (invSucc (N + 31)))) := by
    refine ⟨?_, ?_⟩
    · show R.Eqv (z.im + R.ofQ 0) (R.ofQ 0)
      exact R.eqv_trans (R.add_respects hz.1 (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0)
        fun v => by joqr)
    · show R.Le (R.abs (z.re + R.ofQ (invSucc (N + 31)))) (R.ofQ ρ)
      refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hz.2 (R.le_trans (R.le_of_eqv hqa) hq31))
        (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (ρ + -invSucc 31)) (.const (invSucc 31))) (e2 := .const ρ)
          fun v => by joqr)))
  have hh : R.Le (norm (ofR (R.ofQ (invSucc (N + 31))))) (R.ofQ (invSucc 31)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) hqa)) hq31
  have hqN' := hqN
  have sr := series_rem (joF L) (joF (joDl L)) hf hf' hrem hzρ hz1 hh
  have e1 := h0 _ hz1 (hf _ hz1)
  have e0 := h0 z hzρ (hf z hzρ)
  have xr := jo_X_rem c d hu (R.le_trans (R.le_of_eqv hqa) hq31)
  generalize hr : R.ofQ (invSucc (N + 31)) = r at hq0 hqa hq31 hqN hz1 hh sr e1 xr
  -- the combination
  have eY := jo_Y_alg (ofR (joX c d (z.re + r))) (ofR (joX c d z.re)) (sF (joF L) hf (z + ofR r) hz1) (sF (joF L) hf z hzρ)
    (ofR (joX (c * invSucc 1) 0 z.re)) (dLim _ hb) (ofR r)
  have hA : R.Le (norm (ofR (joX c d (z.re + r)) + -ofR (joX c d z.re) + -(ofR (joX (c * invSucc 1) 0 z.re) * ofR r)))
      (R.ofQ (Q.abs c * invSucc 1) * (r * r)) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects (jo_cx_real _ _ _ (ofR r) (R.eqv_refl _))) (norm_ofR _))) ?_
    exact R.le_trans xr (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.mul_respects hqa hqa)))
  have hS : R.Le (norm (sF (joF L) hf (z + ofR r) hz1 + -sF (joF L) hf z hzρ + -(dLim _ hb * ofR r)))
      (r * r * R.ofQ (mq K2) * R.ofQ (mq 2)) :=
    R.le_trans sr (R.le_of_eqv (R.mul_respects (R.mul_respects (R.mul_respects (R.eqv_trans (norm_ofR _) hqa)
      (R.eqv_trans (norm_ofR _) hqa)) (R.eqv_refl _)) (R.eqv_refl _)))
  have hYh : R.Le (r * norm (ofR (joX (c * invSucc 1) 0 z.re) + dLim _ hb))
      (R.ofQ (mq (CX + 2 * K2)) * (r * r)) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_symm hqa) (R.eqv_refl _))
      (R.eqv_symm (norm_mul_ofR' _ r)))) ?_
    refine R.le_trans (R.le_of_eqv (norm_respects eY)) (R.le_trans (norm_add_le _ _) ?_)
    refine R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv (jo_norm_zero e1))
      (R.le_of_eqv (R.eqv_trans (norm_neg _) (jo_norm_zero e0))))) (R.le_trans (R.le_of_eqv (norm_neg _))
        (R.le_trans (norm_add_le _ _) (R.add_le_add hA hS)))) (R.le_trans (R.le_of_eqv (RE.eqv [r * r]
          (e1 := .add (.add (.const 0) (.const 0)) (.add (.mul (.const (Q.abs c * invSucc 1)) (.var 0)) (.mul (.mul (.var 0) (.const (mq K2))) (.const (mq 2)))))
          (e2 := .mul (.add (.const (Q.abs c * invSucc 1)) (.mul (.const (mq 2)) (.const (mq K2)))) (.var 0)) fun v => by joqr))
            (R.mul_le_mul_nonneg (R.le_trans (R.add_le_add (R.ofQ_le hc) (R.le_refl _)) (R.le_of_eqv (RE.eqv []
              (e1 := .add (.const (mq CX)) (.mul (.const (mq 2)) (.const (mq K2)))) (e2 := .const (mq (CX + 2 * K2)))
                fun v => by joqr))) (R.mul_self_nonneg _)))
  -- divide by `r`
  rw [← hr] at hYh
  refine R.le_trans (R.le_of_eqv (norm_respects (jo_sub0 _))) ?_
  generalize norm (ofR (joX (c * invSucc 1) 0 z.re) + dLim _ hb) = nY at hYh ⊢
  have hm : R.Eqv (R.ofQ (invSucc (N + 31)) * R.ofQ (mq (N + 32))) (R.ofQ 1) :=
    RE.eqv [] (e1 := .mul (.const (invSucc (N + 31))) (.const (mq (N + 32)))) (e2 := .const 1) fun v => by joqr
  have hm0 : R.Le (R.ofQ 0) (R.ofQ (mq (N + 32))) := R.ofQ_le (ofInt_nonneg _)
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (jo_canc (F := nY) (X := R.ofQ (invSucc (N + 31))) (Y := R.ofQ (mq (N + 32)))
    (R.eqv_trans (R.mul_comm _ _) hm)))) ?_
  refine R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.le_of_eqv (R.mul_comm _ _)) hYh) hm0) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (CX + 2 * K2)), R.ofQ (invSucc (N + 31)), R.ofQ (mq (N + 32))]
    (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.var 2)) (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 2)))
    fun v => by joqr)) ?_
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) hm)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (CX + 2 * K2)) * R.ofQ (invSucc (N + 31))] (e1 := .mul (.var 0) (.const 1))
    (e2 := .var 0) fun v => by joqr)) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hqN') (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq (CX + 2 * K2))) (.const (invSucc N)))
    (e2 := .add (.const 0) (.const (ofInt ((CX + 2 * K2 : Nat) : Int) * invSucc N))) fun v => by joqr

end Cx

end TDLean.Constructive
