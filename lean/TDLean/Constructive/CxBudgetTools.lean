/-
  TDLean.Constructive.CxBudgetTools -- **numeric tools for discharging the ζ budget**.

  * `R.Lt` from a rational gap (`R.lt_of_le_q`, by `Lt.cotrans`), bit lengths `n < 2^{blen n}` (`Cx.lt_blen`).
  * `2^L ≤ e^L ≤ E₁^L` (`Cx.exp_ge_two_pow`, `Cx.exp_le_E1`), `log(k+1) ≤ t` when `k + 1 ≤ 2^t` (`Cx.lnat_le_pow2`).
  * **Taylor terms are small**: `xⁿ/n! ≤ 2^{−n}` once `n ≥ 2E₁x` (`Cx.taylor_small`).
  * **Bernoulli above**: `(1+ε)ⁿ(1 − nε) ≤ 1`, so `(1+ε)ⁿ − 1 ≤ ½` when `nε ≤ 1/3` (`Cx.bern_half`).
  * **The tail decay**: `(n+1)^{−1/16} ≤ 1/Y` when `Y^{16} ≤ n + 1` (`Cx.rpow16_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaAvg

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`R.Lt` from a rational gap**: `a ≤ p`, `p + 1/(d+1) ≤ q`, `q ≤ b` give `a < b`. -/
def R.lt_of_le_q {a b : R} {p q : Q} {d : Nat} (hp : R.Le a (R.ofQ p)) (hd : Q.Le (p + invSucc d) q)
    (hq : R.Le (R.ofQ q) b) : R.Lt a b :=
  have base : R.Lt (R.ofQ p) (R.ofQ q) := ⟨4 * d + 3, by
    show Q.Lt (p + (invSucc (4 * d + 3) + invSucc (4 * d + 3))) q
    refine Q.lt_of_lt_of_le ?_ (Q.le_trans (Q.le_refl _) hd)
    have : Q.Lt (invSucc (4 * d + 3) + invSucc (4 * d + 3)) (invSucc d) := by
      unfold Q.Lt invSucc; simp only [add_num, add_den]; push_cast
      have e : ((4 * (d : Int) + 3 + 1) * (4 * d + 3 + 1)) = 16 * ((d + 1) * (d + 1)) := by ring
      rw [show (1 * ((4 * (d : Int) + 3 + 1)) + 1 * (4 * d + 3 + 1)) * (d + 1) = 8 * ((d + 1) * (d + 1)) by ring, e]
      have hP : (0 : Int) < ((d : Int) + 1) * (d + 1) := Int.mul_pos (by omega) (by omega)
      generalize ((d : Int) + 1) * (d + 1) = P at *; omega
    have h2 := Q.add_lt_add_of_lt_of_le this (Q.le_refl p)
    exact Q.lt_of_lt_of_le (Q.lt_of_le_of_lt (Q.le_of_eqv (Q.add_comm _ _)) h2) (Q.le_of_eqv (Q.add_comm _ _))⟩
  match base.cotrans a with
  | .inl h => (R.not_lt_of_le hp h).elim
  | .inr h => match h.cotrans b with
    | .inl h2 => h2
    | .inr h2 => (R.not_lt_of_le hq h2).elim

/-- Bit length. -/
abbrev blen (n : Nat) : Nat := n.log2 + 1

theorem lt_blen (n : Nat) : n < 2 ^ blen n := Nat.lt_log2_self

abbrev E1 : Nat := eN1 + 1

theorem exp_one_le_E1 : R.Le (R.exp (R.ofQ 1)) (R.ofQ (mq E1)) := R.le_trans e_le (mq_cast_le (Nat.le_succ _))

theorem exp_mq_eqv (L : Nat) : R.Eqv (R.exp (R.ofQ (mq L))) (R.pw (R.exp (R.ofQ 1)) L) :=
  R.eqv_symm (R.eqv_trans (R.pw_exp _ L) (R.exp_respects (RE.eqv [] (e1 := .mul (.const (mq L)) (.const 1))
    (e2 := .const (mq L)) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; ring)))

theorem exp_le_E1 (L : Nat) : R.Le (R.exp (R.ofQ (mq L))) (R.pw (R.ofQ (mq E1)) L) :=
  R.le_of_eqv_of_le (exp_mq_eqv L) (R.pw_mono (R.exp_nonneg _) exp_one_le_E1 L)

theorem exp_ge_two_pow (L : Nat) : R.Le (R.ofQ (mq (2 ^ L))) (R.exp (R.ofQ (mq L))) := by
  have h2 : R.Le (R.ofQ (mq 2)) (R.exp (R.ofQ 1)) := R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (mq 2))
    (e2 := .add (.const 1) (.const 1)) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl] <;> (try push_cast) <;> (try ring))
    (R.one_add_le_exp (R.ofQ_le (by unfold Q.Le; decide)))
  exact R.le_of_eqv_of_le (mq_pow 2 L) (R.le_of_le_of_eqv (R.pw_mono (R.ofQ_le (ofInt_nonneg _)) h2 L)
    (R.eqv_symm (exp_mq_eqv L)))

/-- `log(k+1) ≤ t` when `k + 1 ≤ 2^t`. -/
theorem lnat_le_pow2 {k t : Nat} (h : k + 1 ≤ 2 ^ t) : R.Le (R.lnat k) (R.ofQ (mq t)) :=
  R.le_of_exp_le (R.le_of_eqv_of_le (R.exp_lnat k) (R.le_trans (mq_cast_le h) (exp_ge_two_pow t)))

/-- **`xⁿ/n! ≤ 2^{−n}` once `2E₁x ≤ n`.** -/
theorem taylor_small {x n : Nat} (h : 2 * E1 * x ≤ n) :
    R.Le (R.ofQ (tm (mq 1) n) * R.pw (R.ofQ (mq x)) n) (R.pw (R.ofQ (invSucc 1)) n) := by
  have hE : 1 ≤ E1 := Nat.le_add_left 1 eN1
  have hx : R.Le (R.ofQ (mq x)) (R.ofQ (mq n) * R.ofQ (invSucc (2 * E1 - 1))) :=
    R.le_of_le_of_eqv (R.ofQ_le (by
      unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
      have : ((2 * E1 - 1 : Nat) : Int) + 1 = 2 * E1 := by omega
      rw [this]; have h' := Int.ofNat_le.mpr h; push_cast at h'
      calc (x : Int) * (1 * (2 * (E1 : Int))) = 2 * ((eN1 : Int) + 1) * x := by simp only [E1]; push_cast; ring
        _ ≤ n := h'
        _ = n * 1 * 1 := by ring)) (R.eqv_symm (ofQ_mulE _ _))
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (invSucc (2 * E1 - 1))) := R.ofQ_le (invSucc_nonneg _)
  have hn0 : R.Le (R.ofQ 0) (R.ofQ (mq n)) := R.ofQ_le (ofInt_nonneg _)
  have h1 := R.mul_le_mul_left' (R.ofQ_le (tm_nonneg 1 n)) (R.le_trans (R.pw_mono (R.ofQ_le (ofInt_nonneg _)) hx n)
    (R.le_of_eqv (R.pw_mul _ _ n)))
  refine R.le_trans h1 (R.le_trans (R.le_of_eqv (RE.eqv [R.pw (R.ofQ (mq n)) n, R.pw (R.ofQ (invSucc (2 * E1 - 1))) n]
    (e1 := .mul (.const (tm (mq 1) n)) (.mul (.var 0) (.var 1))) (e2 := .mul (.mul (.const (tm (mq 1) n)) (.var 0)) (.var 1))
    fun v => by qringc)) (R.le_trans (R.mul_le_mul_nonneg (R.le_trans (term_le_exp hn0 n) (exp_le_E1 n))
      (R.pw_nonneg hc0 n)) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.pw_mul _ _ n)) (R.pw_respects ?_ n)))))
  refine R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv ?_)
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  have : ((2 * E1 - 1 : Nat) : Int) + 1 = 2 * E1 := by omega
  rw [this]; simp only [E1]; push_cast; ring

/-- **Bernoulli above**: `(1+ε)ⁿ(1 − nε) ≤ 1` for `ε ≥ 0`. -/
theorem bern {ε : R} (hε : R.Le (R.ofQ 0) ε) : ∀ n,
    R.Le (R.pw (R.ofQ 1 + ε) n * (R.ofQ 1 + -(R.ofQ (mq n) * ε))) (R.ofQ 1)
  | 0 => R.le_of_eqv (RE.eqv [ε] (e1 := .mul (.const 1) (.add (.const 1) (.neg (.mul (.const (mq 0)) (.var 0)))))
      (e2 := .const 1) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; ring)
  | n + 1 => by
    have ih := bern hε n
    have hP := R.pw_nonneg (R.add_nn (R.ofQ_le (show Q.Le 0 1 by unfold Q.Le; decide)) hε) n
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' hP (show R.Le ((R.ofQ 1 + -(R.ofQ (mq n) * ε)) +
      -(R.ofQ (mq (n + 1)) * (ε * ε))) (R.ofQ 1 + -(R.ofQ (mq n) * ε)) from R.le_of_le_of_eqv (R.add_le_add (R.le_refl _)
        (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_self_nonneg ε)))) (RE.eqv [R.ofQ 1 + -(R.ofQ (mq n) * ε)]
          (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qringc))) ih)
    show R.Eqv (R.pw (R.ofQ 1 + ε) n * (R.ofQ 1 + ε) * (R.ofQ 1 + -(R.ofQ (mq (n + 1)) * ε))) _
    exact RE.eqv [R.pw (R.ofQ 1 + ε) n, ε]
      (e1 := .mul (.mul (.var 0) (.add (.const 1) (.var 1))) (.add (.const 1) (.neg (.mul (.const (mq (n + 1))) (.var 1)))))
      (e2 := .mul (.var 0) (.add (.add (.const 1) (.neg (.mul (.const (mq n)) (.var 1))))
        (.neg (.mul (.const (mq (n + 1))) (.mul (.var 1) (.var 1)))))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; ring

/-- `(1+ε)ⁿ − 1 ≤ ½` when `nε ≤ 1/3`. -/
theorem bern_half {ε : R} (hε : R.Le (R.ofQ 0) ε) {n : Nat} (hn : R.Le (R.ofQ (mq n) * ε) (R.ofQ (invSucc 2))) :
    R.Le (R.pw (R.ofQ 1 + ε) n + -R.ofQ 1) (R.ofQ (invSucc 1)) := by
  have hb := bern hε n
  have hP := R.pw_nonneg (R.add_nn (R.ofQ_le (show Q.Le 0 1 by unfold Q.Le; decide)) hε) n
  have h23 : R.Le (R.ofQ (mq 2 * invSucc 2)) (R.ofQ 1 + -(R.ofQ (mq n) * ε)) :=
    R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (mq 2 * invSucc 2)) (e2 := .add (.const 1) (.neg (.const (invSucc 2))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl] <;> (try push_cast) <;> (try ring))
      (R.add_le_add (R.le_refl _) (R.neg_le_neg hn))
  have h1 : R.Le (R.ofQ (mq 2 * invSucc 2) * R.pw (R.ofQ 1 + ε) n) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans (R.mul_le_mul_left' hP h23) hb)
  have h2 := R.mul_le_mul_left' (R.ofQ_le (show Q.Le 0 (invSucc 1 * mq 3) by unfold Q.Le invSucc mq ofInt; decide)) h1
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg h2) ?_)
  exact RE.eqv [R.pw (R.ofQ 1 + ε) n] (e1 := .add (.mul (.const (invSucc 1 * mq 3)) (.const 1))
    (.neg (.mul (.const (invSucc 1 * mq 3)) (.mul (.const (mq 2 * invSucc 2)) (.var 0)))))
    (e2 := .add (.const (invSucc 1)) (.neg (.add (.var 0) (.neg (.const 1))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; ring

/-- `(1/(a+1))^m = 1/(a+1)^m`. -/
theorem inv_pow (a : Nat) : ∀ m, R.Eqv (R.pw (R.ofQ (invSucc a)) m) (R.ofQ (invSucc ((a + 1) ^ m - 1)))
  | 0 => by rw [Nat.pow_zero]; exact R.ofQ_eqv (by unfold Q.Eqv invSucc; decide)
  | m + 1 => by
    refine R.eqv_trans (R.mul_respects (inv_pow a m) (R.eqv_refl _)) (R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv ?_))
    have h1 : 1 ≤ (a + 1) ^ m := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ (a + 1) ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
    unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast
    rw [show (((a + 1) ^ m - 1 : Nat) : Int) + 1 = ((a + 1 : Nat) : Int) ^ m by push_cast [Nat.cast_sub h1]; ring,
      show (((a + 1) ^ (m + 1) - 1 : Nat) : Int) + 1 = ((a + 1 : Nat) : Int) ^ (m + 1) by push_cast [Nat.cast_sub h2]; ring]
    push_cast; ring

/-- **The tail decay**: `(n+1)^{−1/16} ≤ 1/Y` when `Y^{16} ≤ n + 1`. -/
theorem rpow16_le {n Y : Nat} (hY : 1 ≤ Y) (h : Y ^ 16 ≤ n + 1) :
    R.Le (R.rpowNeg (R.ofQ (invSucc 15)) n) (R.ofQ (invSucc (Y - 1))) := by
  have e16 : R.Eqv (R.pw (R.rpowNeg (R.ofQ (invSucc 15)) n) 16) (R.ofQ (invSucc n)) :=
    R.eqv_trans (R.pw_exp _ 16) (R.eqv_trans (R.exp_respects (RE.eqv [R.lnat n]
      (e1 := .mul (.const (mq 16)) (.neg (.mul (.const (invSucc 15)) (.var 0)))) (e2 := .neg (.var 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; ring))
      (R.exp_neg_lnat n))
  have hY1 : Y - 1 + 1 = Y := by omega
  have hle : R.Le (R.ofQ (invSucc n)) (R.pw (R.ofQ (invSucc (Y - 1))) 16) :=
    R.le_trans (R.ofQ_le (invSucc_anti (show (Y - 1 + 1) ^ 16 - 1 ≤ n by rw [hY1]; omega)))
      (R.le_of_eqv (R.eqv_symm (inv_pow (Y - 1) 16)))
  exact R.le_of_pw_le (R.rpow_nonneg _ _) (R.posBound_of_ge (Y - 1) (R.le_refl _)) 15
    (R.le_of_eqv_of_le e16 hle)

end Cx

end TDLean.Constructive
