/-
  TDLean.PureReal.CZeta -- **H25: `ζ(s) = Σ n^{−s}` on `Re s ≥ 1 + 1/(j+1)`, with no axioms at all** (the port of
  `TDLean.Constructive.CxZeta`).

  * Partial sums `Z_N(s) = Σ_{n ≤ N} (n+1)^{−s}` (`C.zsum`).
  * **The tail**: with `δ = 1/(j+1)` and `P N = (N+1)^{−δ}`, the telescoping bound gives
    `n1 (Z_{N+d} − Z_N) ≤ 2(j+1) (P N − P (N+d))` (`C.zeta_tail`), uniformly in `s`.
  * **The decay**: `exp ((j+1) log (k+1)) = (k+1)^{j+1}`, so `P N ≤ 1/(k+1)` once `N + 1 ≥ (k+1)^{j+1}`
    (`R.rpow_small`); the modulus is `μ k = (2(j+1)(k+1) + 1)^{j+1}`.
  * **`C.zeta j s hs`**, for a witness `hs : 1 + 1/(j+1) ≤ Re s`: the limit, independent of the witness and of `j`
    (`C.zeta_eqv`), with `n1 ζ(s) ≤ 2(j+1) + 3` (`C.zeta_n1_le`).

  Guards: `TDLean/Audit/PureRealWave63.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CDirichlet

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### The decay of `(N+1)^{−δ}` -/

/-- `exp (m log (k+1)) = (k+1)^m`. -/
theorem R.exp_mul_lnat (k : Nat) : ∀ m, R.Eqv (R.exp (R.ofQ (qn m) * R.lnat k)) (R.ofQ (qn ((k + 1) ^ m)))
  | 0 => R.eqv_trans (R.exp_respects (RE.eqv [R.lnat k] (e1 := .mul (.const (qn 0)) (.var 0)) (e2 := .const 0) fun v => by
        show Q.Eqv (qn 0 * v 0) 0
        generalize v 0 = u; pring))
      (R.eqv_trans R.exp_zero (R.ofQ_eqv (show Q.Eqv 1 (qn 1) by decide)))
  | m + 1 => R.eqv_trans (R.exp_respects (RE.eqv [R.lnat k] (e1 := .mul (.const (qn (m + 1))) (.var 0))
      (e2 := .add (.mul (.const (qn m)) (.var 0)) (.var 0)) fun v => by
        show Q.Eqv (qn (m + 1) * v 0) (qn m * v 0 + v 0)
        generalize v 0 = u; pring))
      (R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (R.exp_mul_lnat k m) (R.exp_lnat k))
        (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (show Q.Eqv (qn ((k + 1) ^ m) * qn (k + 1)) (qn ((k + 1) ^ m * (k + 1))) by
          generalize (k + 1) ^ m = p; pring)))))

/-- **`(N+1)^{−1/(j+1)} ≤ 1/(k+1)`** once `(k+1)^{j+1} ≤ N + 1`. -/
theorem R.rpow_small (j k N : Nat) (h : (k + 1) ^ (j + 1) ≤ N + 1) :
    R.Le (R.rpowNeg (R.ofQ (invSucc j)) N) (R.ofQ (invSucc k)) := by
  have h1 : R.Le (R.ofQ (qn (j + 1)) * R.lnat k) (R.lnat N) :=
    R.le_of_exp_le (R.le_of_eqv_of_le (R.exp_mul_lnat k (j + 1)) (R.le_of_le_of_eqv
      (R.ofQ_le (Q.ofZ_le (Z.ofNat_le h))) (R.eqv_symm (R.exp_lnat N))))
  have h2 : R.Le (R.lnat k) (R.ofQ (invSucc j) * R.lnat N) :=
    R.le_of_eqv_of_le (RE.eqv [R.lnat k] (e1 := .var 0) (e2 := .mul (.const (invSucc j)) (.mul (.const (qn (j + 1))) (.var 0)))
      fun v => by
        show Q.Eqv (v 0) (invSucc j * (qn (j + 1) * v 0))
        generalize v 0 = u; pring) (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg j)) h1)
  exact R.le_of_le_of_eqv (R.exp_mono (R.neg_le_neg h2)) (R.exp_neg_lnat k)

/-- `δ X ≤ D` with `δ = 1/(j+1)` gives `X ≤ (j+1) D`. -/
theorem R.rpow_tele' (j m : Nat) :
    R.Le (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) (m + 1))
      (R.ofQ (qn (j + 1)) * (R.rpowNeg (R.ofQ (invSucc j)) m + -R.rpowNeg (R.ofQ (invSucc j)) (m + 1))) := by
  have T := R.rpow_telescope (R.ofQ_le (Q.invSucc_nonneg j)) m
  generalize R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) (m + 1) = X at T ⊢
  generalize R.rpowNeg (R.ofQ (invSucc j)) m + -R.rpowNeg (R.ofQ (invSucc j)) (m + 1) = D at T ⊢
  exact R.le_of_eqv_of_le (RE.eqv [X] (e1 := .var 0) (e2 := .mul (.const (qn (j + 1))) (.mul (.const (invSucc j)) (.var 0)))
    fun v => by
      show Q.Eqv (v 0) (qn (j + 1) * (invSucc j * v 0))
      generalize v 0 = u; pring) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) T)

namespace C

/-! ### Partial sums and the tail -/

/-- `Z_N(s) = Σ_{n ≤ N} (n+1)^{−s}`. -/
def zsum (s : C) : Nat → C
  | 0 => npowN s 0
  | N + 1 => zsum s N + npowN s (N + 1)

/-- The half-plane witness `1 + 1/(j+1) ≤ Re s`. -/
abbrev ZHalf (j : Nat) (s : C) : Prop := R.Le (R.ofQ 1 + R.ofQ (invSucc j)) s.re

theorem zsum_respects {s s' : C} (h : Eqv s s') : ∀ N, Eqv (zsum s N) (zsum s' N)
  | 0 => npowN_respects h 0
  | N + 1 => add_respects (zsum_respects h N) (npowN_respects h _)

theorem zterm_le {j : Nat} {s : C} (hs : ZHalf j s) (n : Nat) :
    R.Le (n1 (npowN s n)) (R.ofQ (qn 2) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n) :=
  R.le_trans (n1_npowN_le s n) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.rpow_anti hs n))

/-- **The tail**: `n1 (Z_{N+d} − Z_N) ≤ 2(j+1) (P N − P (N+d))`, `P N = (N+1)^{−1/(j+1)}`. -/
theorem zeta_tail {j : Nat} {s : C} (hs : ZHalf j s) (N : Nat) : ∀ d,
    R.Le (n1 (zsum s (N + d) + -zsum s N))
      (R.ofQ (qn (2 * (j + 1))) * (R.rpowNeg (R.ofQ (invSucc j)) N + -R.rpowNeg (R.ofQ (invSucc j)) (N + d)))
  | 0 => by
    have e : Eqv (subselfL.toC [zsum s N]) ((CE.ofQ 0).toC [zsum s N]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
    exact R.le_of_eqv_of_le (n1_zero_eqv e) (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ (invSucc j)) N] (e1 := .const 0)
      (e2 := .mul (.const (qn (2 * (j + 1)))) (.add (.var 0) (.neg (.var 0)))) fun v => by
        show Q.Eqv 0 (qn (2 * (j + 1)) * (v 0 + -v 0))
        generalize v 0 = u; pring))
  | d + 1 => by
    refine R.le_of_eqv_of_le (n1_respects (psum_step_eqv _ _ _)) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add (zeta_tail hs N d) (R.le_trans (zterm_le hs (N + d + 1))
        (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.rpow_tele' j (N + d))))) (R.le_of_eqv ?_)))
    exact RE.eqv [R.rpowNeg (R.ofQ (invSucc j)) N, R.rpowNeg (R.ofQ (invSucc j)) (N + d), R.rpowNeg (R.ofQ (invSucc j)) (N + d + 1)]
      (e1 := .add (.mul (.const (qn (2 * (j + 1)))) (.add (.var 0) (.neg (.var 1))))
        (.mul (.const (qn 2)) (.mul (.const (qn (j + 1))) (.add (.var 1) (.neg (.var 2))))))
      (e2 := .mul (.const (qn (2 * (j + 1)))) (.add (.var 0) (.neg (.var 2)))) fun v => by
        show Q.Eqv (qn (2 * (j + 1)) * (v 0 + -v 1) + qn 2 * (qn (j + 1) * (v 1 + -v 2))) (qn (2 * (j + 1)) * (v 0 + -v 2))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring

theorem zeta_close {j : Nat} {s : C} (hs : ZHalf j s) {N L : Nat} (hNL : N ≤ L) :
    R.Le (n1 (zsum s L + -zsum s N)) (R.ofQ (qn (2 * (j + 1))) * R.rpowNeg (R.ofQ (invSucc j)) N) := by
  obtain ⟨d, rfl⟩ := le_split hNL
  refine R.le_trans (zeta_tail hs N d) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) ?_)
  have hb := R.rpow_nonneg (R.ofQ (invSucc j)) (N + d)
  generalize R.rpowNeg (R.ofQ (invSucc j)) N = a
  generalize R.rpowNeg (R.ofQ (invSucc j)) (N + d) = b at hb
  exact R.le_of_sub_nonneg (R.le_of_le_of_eqv hb (RE.eqv [a, b] (e1 := .var 1)
    (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by
      show Q.Eqv (v 1) (v 0 + -(v 0 + -v 1))
      generalize v 0 = x; generalize v 1 = y; pring))

/-- The modulus: `μ k = (2(j+1)(k+1) + 1)^{j+1}`. -/
def zμ (j k : Nat) : Nat := (2 * (j + 1) * (k + 1) + 1) ^ (j + 1)

theorem zeta_err {j k N : Nat} (hN : zμ j k ≤ N) :
    R.Le (R.ofQ (qn (2 * (j + 1))) * R.rpowNeg (R.ofQ (invSucc j)) N) (R.ofQ (invSucc k)) :=
  R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.rpow_small j (2 * (j + 1) * (k + 1)) N (Nat.le_succ_of_le hN)))
    (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _))))

/-! ### `ζ` -/

/-- The partial sums of `ζ(s)` as a Cauchy sequence. -/
def zetaSeq (j : Nat) (s : C) (hs : ZHalf j s) : CauchySeq where
  zs := zsum s
  μ := zμ j
  cauchy k a b ha hb := by
    cases Nat.decLe b a with
    | isTrue h => exact R.le_trans (zeta_close hs h) (zeta_err hb)
    | isFalse h =>
      exact R.le_of_eqv_of_le (n1_sub_comm _ _) (R.le_trans (zeta_close hs (Nat.le_of_lt (Nat.lt_of_not_le h))) (zeta_err ha))

/-- **`ζ(s) = Σ n^{−s}`** on `Re s ≥ 1 + 1/(j+1)`. -/
def zeta (j : Nat) (s : C) (hs : ZHalf j s) : C := (zetaSeq j s hs).lim

theorem zeta_spec {j : Nat} {s : C} (hs : ZHalf j s) (k N : Nat) (hN : zμ j k ≤ N) :
    R.Le (n1 (zsum s N + -zeta j s hs)) (R.ofQ (invSucc k + invSucc k)) :=
  (zetaSeq j s hs).lim_spec k N hN

/-- **`ζ` respects equality, and does not depend on the witness or on `j`.** -/
theorem zeta_eqv {j j' : Nat} {s s' : C} (hs : ZHalf j s) (hs' : ZHalf j' s') (h : Eqv s s') :
    Eqv (zeta j s hs) (zeta j' s' hs') :=
  CauchySeq.lim_eqv _ _ (zsum_respects h)

theorem rpow_le_one (δ : R) (hδ : R.Le (R.ofQ 0) δ) (n : Nat) : R.Le (R.rpowNeg δ n) (R.ofQ 1) :=
  R.le_of_le_of_eqv (R.exp_mono (R.le_of_le_of_eqv (R.neg_le_neg (R.mul_nonneg hδ (R.lnat_nonneg n))) R.neg_zero_eqv'))
    R.exp_zero

/-- **`n1 ζ(s) ≤ 2(j+1) + 3`.** -/
theorem zeta_n1_le {j : Nat} {s : C} (hs : ZHalf j s) : R.Le (n1 (zeta j s hs)) (R.ofQ (qn (2 * (j + 1) + 3))) := by
  have e := zeta_spec hs 0 (zμ j 0) (Nat.le_refl _)
  have t := R.le_trans (zeta_close hs (Nat.zero_le (zμ j 0))) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (rpow_le_one _ (R.ofQ_le (Q.invSucc_nonneg j)) 0))
  have z0 : R.Le (n1 (zsum s 0)) (R.ofQ 1) := R.le_of_eqv (R.eqv_trans (n1_respects (npowN_zero s)) n1_ofR_one)
  have hZ : R.Le (n1 (zsum s (zμ j 0))) (R.ofQ 1 + R.ofQ (qn (2 * (j + 1))) * R.ofQ 1) :=
    R.le_of_eqv_of_le (n1_respects (sub_back (zsum s 0) (zsum s (zμ j 0))))
      (R.le_trans (n1_add_le _ _) (R.add_le_add z0 (R.le_of_eqv_of_le (n1_neg _) (R.le_of_eqv_of_le (n1_sub_comm _ _) t))))
  generalize zsum s (zμ j 0) = S at e hZ
  generalize zeta j s hs = W at e ⊢
  refine R.le_of_eqv_of_le (n1_respects (sub_back S W)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add hZ (R.le_of_eqv_of_le (n1_neg _) e)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.const 1) (.mul (.const (qn (2 * (j + 1)))) (.const 1))) (.const (invSucc 0 + invSucc 0)))
    (e2 := .const (qn (2 * (j + 1) + 3))) fun _ => show Q.Eqv (1 + qn (2 * (j + 1)) * 1 + (invSucc 0 + invSucc 0)) (qn (2 * (j + 1) + 3)) by
      pring

end C

end TDLean.PureReal
