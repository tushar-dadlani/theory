/-
  TDLean.Constructive.CxZeta -- `ζ(s) = Σ n^{−s}` on `Re s ≥ 1 + 1/(j+1)`.

  * Partial sums `Z_N(s) = Σ_{n ≤ N} (n+1)^{−s}` (`Cx.zsum`).
  * **The tail**: with `δ = 1/(j+1)` and `P N = (N+1)^{−δ}`, the telescoping bound gives
    `‖Z_{N+d} − Z_N‖ ≤ 2(j+1) (P N − P (N+d))` (`Cx.zeta_tail`), uniformly in `s`.
  * **The decay**: `exp ((j+1) log (k+1)) = (k+1)^{j+1}`, so `P N ≤ 1/(k+1)` once
    `N + 1 ≥ (k+1)^{j+1}` (`R.rpow_small`); the modulus is `μ k = (2(j+1)(k+1) + 1)^{j+1}`.
  * **`Cx.zeta j s hs`**, for a witness `hs : 1 + 1/(j+1) ≤ Re s`: the limit, independent of the
    witness and of `j` (`zeta_eqv`), with `‖ζ(s)‖ ≤ 2(j+1) + 3` (`zeta_norm_le`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.DirichletTerm
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-! ## The decay of `(N+1)^{−δ}` -/

/-- `exp (m log (k+1)) = (k+1)^m`. -/
theorem R.exp_mul_lnat (k : Nat) : ∀ m, R.Eqv (R.exp (R.ofQ (mq m) * R.lnat k))
    (R.ofQ (mq ((k + 1) ^ m)))
  | 0 => R.eqv_trans (R.exp_respects (RE.eqv [R.lnat k] (e1 := .mul (.const (mq 0)) (.var 0))
      (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; simp))
      (R.eqv_trans R.exp_zero (R.ofQ_eqv (by
        unfold Q.Eqv; simp only [mq, ofInt, Nat.pow_zero, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; decide)))
  | m + 1 => R.eqv_trans (R.exp_respects (RE.eqv [R.lnat k]
      (e1 := .mul (.const (mq (m + 1))) (.var 0))
      (e2 := .add (.mul (.const (mq m)) (.var 0)) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = u
        unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul]
        first | iring | (push_cast; iring)))
      (R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_mul_lnat k m)
        (R.exp_lnat k)) (RE.eqv [] (e1 := .mul (.const (mq ((k + 1) ^ m))) (.const (mq (k + 1))))
          (e2 := .const (mq ((k + 1) ^ (m + 1)))) fun v => by
            simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Nat.pow_succ,
              Int.natCast_mul]; first | iring | (push_cast; iring))))

/-- **`(N+1)^{−1/(j+1)} ≤ 1/(k+1)`** once `(k+1)^{j+1} ≤ N + 1`. -/
theorem R.rpow_small (j k N : Nat) (h : (k + 1) ^ (j + 1) ≤ N + 1) :
    R.Le (R.rpowNeg (R.ofQ (invSucc j)) N) (R.ofQ (invSucc k)) := by
  have h1 : R.Le (R.ofQ (mq (j + 1)) * R.lnat k) (R.lnat N) :=
    R.le_of_exp_le (R.le_of_eqv_of_le (R.exp_mul_lnat k (j + 1)) (R.le_of_le_of_eqv
      (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr h))) (R.eqv_symm (R.exp_lnat N))))
  have h2 : R.Le (R.lnat k) (R.ofQ (invSucc j) * R.lnat N) :=
    R.le_of_eqv_of_le (RE.eqv [R.lnat k] (e1 := .var 0)
      (e2 := .mul (.const (invSucc j)) (.mul (.const (mq (j + 1))) (.var 0))) fun v => by
        simp only [RE.ev]; generalize v 0 = u
        unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]
        first | iring | (push_cast; iring)) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg j)) h1)
  exact R.le_of_le_of_eqv (R.exp_mono (R.neg_le_neg h2)) (R.exp_neg_lnat k)

/-- `δ X ≤ D` with `δ = 1/(j+1)` gives `X ≤ (j+1) D`. -/
theorem R.rpow_tele' (j m : Nat) :
    R.Le (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) (m + 1))
      (R.ofQ (mq (j + 1)) * (R.rpowNeg (R.ofQ (invSucc j)) m +
        -R.rpowNeg (R.ofQ (invSucc j)) (m + 1))) := by
  have T := R.rpow_telescope (R.ofQ_le (invSucc_nonneg j)) m
  generalize R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) (m + 1) = X at T ⊢
  generalize R.rpowNeg (R.ofQ (invSucc j)) m + -R.rpowNeg (R.ofQ (invSucc j)) (m + 1) = D at T ⊢
  exact R.le_of_eqv_of_le (RE.eqv [X] (e1 := .var 0)
    (e2 := .mul (.const (mq (j + 1))) (.mul (.const (invSucc j)) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = u
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]
      first | iring | (push_cast; iring)) (R.mul_le_mul_ofQ (ofInt_nonneg _) T)

namespace Cx

/-! ## Partial sums and the tail -/

/-- `Z_N(s) = Σ_{n ≤ N} (n+1)^{−s}`. -/
def zsum (s : Cx) : Nat → Cx
  | 0 => npow s 0
  | N + 1 => zsum s N + npow s (N + 1)

/-- The half-plane witness `1 + 1/(j+1) ≤ Re s`. -/
abbrev ZHalf (j : Nat) (s : Cx) : Prop := R.Le (R.ofQ 1 + R.ofQ (invSucc j)) s.re

theorem zsum_respects {s s' : Cx} (h : Eqv s s') : ∀ N, Eqv (zsum s N) (zsum s' N)
  | 0 => npow_respects h 0
  | N + 1 => add_respects (zsum_respects h N) (npow_respects h _)

theorem zterm_le {j : Nat} {s : Cx} (hs : ZHalf j s) (n : Nat) :
    R.Le (norm (npow s n)) (R.ofQ (mq 2) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n) :=
  R.le_trans (norm_npow_le s n) (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.rpow_anti hs n))

/-- **The tail**: `‖Z_{N+d} − Z_N‖ ≤ 2(j+1) (P N − P (N+d))`, `P N = (N+1)^{−1/(j+1)}`. -/
theorem zeta_tail {j : Nat} {s : Cx} (hs : ZHalf j s) (N : Nat) : ∀ d,
    R.Le (norm (zsum s (N + d) + -zsum s N))
      (R.ofQ (mq (2 * (j + 1))) * (R.rpowNeg (R.ofQ (invSucc j)) N +
        -R.rpowNeg (R.ofQ (invSucc j)) (N + d)))
  | 0 => by
    rw [Nat.add_zero]
    exact R.le_of_eqv_of_le (norm_zero_eqv ⟨R.sub_self_eqv _, R.sub_self_eqv _⟩) (R.le_of_eqv
      (RE.eqv [R.rpowNeg (R.ofQ (invSucc j)) N] (e1 := .const 0)
        (e2 := .mul (.const (mq (2 * (j + 1)))) (.add (.var 0) (.neg (.var 0)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
            mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
            show (0 : Q).den = 1 from rfl]; iring))
  | d + 1 => by
    refine R.le_of_eqv_of_le (norm_respects (psum_step_eqv _ _ _)) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add (zeta_tail hs N d) (R.le_trans (zterm_le hs (N + d + 1))
        (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.rpow_tele' j (N + d))))) (R.le_of_eqv ?_)))
    exact RE.eqv [R.rpowNeg (R.ofQ (invSucc j)) N, R.rpowNeg (R.ofQ (invSucc j)) (N + d),
        R.rpowNeg (R.ofQ (invSucc j)) (N + d + 1)]
      (e1 := .add (.mul (.const (mq (2 * (j + 1)))) (.add (.var 0) (.neg (.var 1))))
        (.mul (.const (mq 2)) (.mul (.const (mq (j + 1))) (.add (.var 1) (.neg (.var 2))))))
      (e2 := .mul (.const (mq (2 * (j + 1)))) (.add (.var 0) (.neg (.var 2)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem zeta_close {j : Nat} {s : Cx} (hs : ZHalf j s) {N L : Nat} (hNL : N ≤ L) :
    R.Le (norm (zsum s L + -zsum s N))
      (R.ofQ (mq (2 * (j + 1))) * R.rpowNeg (R.ofQ (invSucc j)) N) := by
  obtain ⟨d, rfl⟩ : ∃ d, L = N + d := ⟨L - N, by omega⟩
  refine R.le_trans (zeta_tail hs N d) (R.mul_le_mul_ofQ (ofInt_nonneg _) ?_)
  have hb := R.rpow_nonneg (R.ofQ (invSucc j)) (N + d)
  generalize R.rpowNeg (R.ofQ (invSucc j)) N = a
  generalize R.rpowNeg (R.ofQ (invSucc j)) (N + d) = b at hb
  exact R.le_of_sub_nonneg (R.le_of_le_of_eqv hb (RE.eqv [a, b] (e1 := .var 1)
    (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qring))

/-- The modulus: `μ k = (2(j+1)(k+1) + 1)^{j+1}`. -/
def zμ (j k : Nat) : Nat := (2 * (j + 1) * (k + 1) + 1) ^ (j + 1)

theorem zeta_err {j k N : Nat} (hN : zμ j k ≤ N) :
    R.Le (R.ofQ (mq (2 * (j + 1))) * R.rpowNeg (R.ofQ (invSucc j)) N) (R.ofQ (invSucc k)) :=
  R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.rpow_small j (2 * (j + 1) * (k + 1)) N
    (Nat.le_succ_of_le hN))) (R.le_of_eqv_of_le (RE.eqv []
      (e1 := .mul (.const (mq (2 * (j + 1)))) (.const (invSucc (2 * (j + 1) * (k + 1)))))
      (e2 := .const (mq (2 * (j + 1)) * invSucc (2 * (j + 1) * (k + 1)))) fun _ => Q.eqv_refl _)
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))))

/-! ## `ζ` -/

/-- The partial sums of `ζ(s)` as a Cauchy sequence. -/
def zetaSeq (j : Nat) (s : Cx) (hs : ZHalf j s) : CauchySeq where
  zs := zsum s
  μ := zμ j
  cauchy k a b ha hb := by
    cases Nat.decLe b a with
    | isTrue h => exact R.le_trans (zeta_close hs h) (zeta_err hb)
    | isFalse h =>
      exact R.le_of_eqv_of_le (norm_sub_comm _ _) (R.le_trans (zeta_close hs
        (Nat.le_of_lt (Nat.lt_of_not_le h))) (zeta_err ha))

/-- **`ζ(s) = Σ n^{−s}`** on `Re s ≥ 1 + 1/(j+1)`. -/
def zeta (j : Nat) (s : Cx) (hs : ZHalf j s) : Cx := (zetaSeq j s hs).lim

theorem zeta_spec {j : Nat} {s : Cx} (hs : ZHalf j s) (k N : Nat) (hN : zμ j k ≤ N) :
    R.Le (norm (zsum s N + -zeta j s hs)) (R.ofQ (invSucc k + invSucc k)) :=
  (zetaSeq j s hs).lim_spec k N hN

/-- **`ζ` respects equality, and does not depend on the witness or on `j`.** -/
theorem zeta_eqv {j j' : Nat} {s s' : Cx} (hs : ZHalf j s) (hs' : ZHalf j' s') (h : Eqv s s') :
    Eqv (zeta j s hs) (zeta j' s' hs') :=
  CauchySeq.lim_eqv _ _ (zsum_respects h)

theorem rpow_le_one (δ : R) (hδ : R.Le (R.ofQ 0) δ) (n : Nat) :
    R.Le (R.rpowNeg δ n) (R.ofQ 1) :=
  R.le_of_le_of_eqv (R.exp_mono (R.le_of_le_of_eqv (R.neg_le_neg (R.mul_nonneg hδ
    (R.lnat_nonneg n))) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide))) R.exp_zero

/-- **`‖ζ(s)‖ ≤ 2(j+1) + 3`.** -/
theorem zeta_norm_le {j : Nat} {s : Cx} (hs : ZHalf j s) :
    R.Le (norm (zeta j s hs)) (R.ofQ (mq (2 * (j + 1) + 3))) := by
  have e := zeta_spec hs 0 (zμ j 0) (Nat.le_refl _)
  have t := R.le_trans (zeta_close hs (Nat.zero_le (zμ j 0))) (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (rpow_le_one _ (R.ofQ_le (invSucc_nonneg j)) 0))
  have z0 : R.Le (norm (zsum s 0)) (R.ofQ 1) :=
    R.le_of_eqv (R.eqv_trans (norm_respects (npow_zero s)) norm_ofR_one)
  have hZ : R.Le (norm (zsum s (zμ j 0))) (R.ofQ 1 + R.ofQ (mq (2 * (j + 1))) * R.ofQ 1) :=
    R.le_of_eqv_of_le (norm_respects (sub_back (zsum s 0) (zsum s (zμ j 0))))
      (R.le_trans (norm_add_le _ _) (R.add_le_add z0 (R.le_of_eqv_of_le (norm_neg _)
        (R.le_of_eqv_of_le (norm_sub_comm _ _) t))))
  generalize zsum s (zμ j 0) = S at e hZ
  generalize zeta j s hs = W at e ⊢
  refine R.le_of_eqv_of_le (norm_respects (sub_back S W)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add hZ (R.le_of_eqv_of_le (norm_neg _) e)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.const 1) (.mul (.const (mq (2 * (j + 1)))) (.const 1)))
    (.const (invSucc 0 + invSucc 0))) (e2 := .const (mq (2 * (j + 1) + 3))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

end Cx

end TDLean.Constructive
