/-
  TDLean.PureReal.CGamAll308 -- **H227: `|Γ(w)|` bounded below at every height, with no axioms at all** (the parts of
  `TDLean.Constructive.CxGamAll` the height-308 chain uses).

  `C.gam_low` needs `n1 w ≥ Z₀` (Stirling's regime). Shifting by `Γ(w + K) = w(w+1)⋯(w+K−1)·Γ(w)` (`C.Gam_shift`, from
  `C.Gam_succ`) with `K = Z₀` puts `w + K` there, and `n1 (w(w+1)⋯(w+K−1)) ≤ (S+K)^K` (`C.wprodK_norm`), so
  **`|Γ(w)|² ≥ 1/(GLA S + 1)`** for every `w` with `Re w ≥ 1/4`, `n1 w ≤ S` (`C.gam_low_all`). The constant is
  `(B² − 1)(A − 1) + (B² − 1) + (A − 1)` with `B = (S+Z₀)^{Z₀}`, `A = E₁^{2K_Γ}`, the same number as the constructive
  `B²A − 1` without a Nat subtraction of a product.

  Guards: `TDLean/Audit/PureRealWave267.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CGamLow
import TDLean.PureReal.CStripH
import TDLean.PureReal.CEMBound308
import TDLean.PureReal.CFdPoint
import TDLean.PureReal.CMisc308
import TDLean.PureReal.CZetaDeriv
import TDLean.PureReal.CZetaMisc
import TDLean.PureReal.CHoloCalc
import TDLean.PureReal.CRootSep308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- `w + k`, by steps of `1`. -/
def shK (w : C) : Nat → C
  | 0 => w
  | k + 1 => shK w k + ofR (R.ofQ 1)

/-- `w(w+1)⋯(w+K−1)`. -/
def wprodK (w : C) : Nat → C
  | 0 => ofR (R.ofQ 1)
  | k + 1 => shK w k * wprodK w k

theorem shK_re (w : C) : ∀ k, R.Le w.re (shK w k).re
  | 0 => R.le_refl _
  | k + 1 => R.le_trans (shK_re w k) (le_add_nn (R.ofQ_le (by decide)))

theorem shK_re_mq {w : C} (h0 : R.Le (R.ofQ 0) w.re) : ∀ k, R.Le (R.ofQ (qn k)) (shK w k).re
  | 0 => R.le_trans (R.ofQ_le (by decide)) h0
  | k + 1 => R.le_trans (R.le_of_eqv (R.eqv_symm (mq_addR k 1))) (R.add_le_add (shK_re_mq h0 k) (R.le_refl _))

theorem shK_norm {w : C} {S : Nat} (hS : R.Le (n1 w) (R.ofQ (qn S))) : ∀ k, R.Le (n1 (shK w k)) (R.ofQ (qn (S + k)))
  | 0 => hS
  | k + 1 => R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (shK_norm hS k) n1_one_le)
      (R.le_of_eqv (mq_addR _ _)))

theorem pow_le_pow_l {a b : Nat} (h : a ≤ b) : ∀ k, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl _
  | k + 1 => Nat.mul_le_mul (pow_le_pow_l h k) h

theorem pow_pos1 {a : Nat} (h : 1 ≤ a) : ∀ k, 1 ≤ a ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (pow_pos1 h k) h

theorem wprodK_norm {w : C} {S : Nat} (hS : R.Le (n1 w) (R.ofQ (qn S))) : ∀ k, R.Le (n1 (wprodK w k)) (R.ofQ (qn ((S + k) ^ k)))
  | 0 => R.le_trans n1_one_le (mq_cast_le (Nat.le_refl 1))
  | k + 1 => by
    have h1 : R.Le (n1 (shK w k)) (R.ofQ (qn (S + (k + 1)))) := R.le_trans (shK_norm hS k) (mq_cast_le (Nat.le_succ _))
    have h2 : R.Le (n1 (wprodK w k)) (R.ofQ (qn ((S + (k + 1)) ^ k))) :=
      R.le_trans (wprodK_norm hS k) (mq_cast_le (pow_le_pow_l (Nat.le_succ _) k))
    exact R.le_trans (bd_mul h1 h2) (mq_cast_le (Nat.le_of_eq (Nat.mul_comm _ _)))

/-- **`Γ(w + K) = w(w+1)⋯(w+K−1)·Γ(w)`.** -/
theorem Gam_shift {j S : Nat} {w : C} (hs : ZStrip j w) (hS : R.Le (n1 w) (R.ofQ (qn S))) : ∀ K,
    Eqv (Gam j (S + K) (shK w K) (R.le_trans hs (shK_re w K)) (shK_norm hS K)) (wprodK w K * Gam j S w hs hS)
  | 0 => eqv_trans (Gam_resp (eqv_refl w) _ _ hs hS) (eqv_symm (one_mul_eqv _))
  | K + 1 => by
    have e := Gam_succ (S := S + K) (S' := S + (K + 1)) (R.le_trans hs (shK_re w K)) (shK_norm hS K)
      (R.le_trans hs (shK_re w (K + 1))) (shK_norm hS (K + 1))
    exact eqv_trans e (eqv_trans (mul_respects (eqv_refl _) (Gam_shift hs hS K)) (eqv_symm (mul_assoc _ _ _)))

theorem qinv_qn (c : Nat) : Q.Eqv (invSucc c * qn (c + 1)) 1 := by
  unfold Q.Eqv; show Z.Eqv (1 * Z.ofNat (c + 1) * 1) (1 * (Z.ofNat (c + 1) * 1)); zring

/-- `1/(L+1) ≤ (c+1)·x` ⇒ `1/((c+1)(L+1)) ≤ x`. -/
theorem inv_divL {c L : Nat} {x : R} (h : R.Le (R.ofQ (invSucc L)) (R.ofQ (qn (c + 1)) * x)) :
    R.Le (R.ofQ (invSucc (c * L + c + L))) x := by
  have h1 := R.mul_le_mul_left' (R.ofQ_le (Q.invSucc_nonneg c)) h
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h1 (R.le_of_eqv ?_))
  · exact R.eqv_trans (R.ofQ_eqv (invSucc_mul c L)) (R.eqv_symm (R.ofQ_mulE _ _))
  · exact RE.eqv [x] (e1 := .mul (.const (invSucc c)) (.mul (.const (qn (c + 1))) (.var 0))) (e2 := .var 0) fun v => by
      show Q.Eqv (invSucc c * (qn (c + 1) * v 0)) (v 0)
      exact Q.eqv_trans' (Q.eqv_symm' (Q.mul_assoc _ _ _)) (Q.eqv_trans' (Q.mul_respects (qinv_qn c) (Q.eqv_refl' _))
        (by generalize v 0 = a; pring))

/-- The generic last step: `1/A ≤ y ≤ M·x` with `M = B²`. -/
theorem gl_gen {M A : Nat} (hM : 1 ≤ M) {x y : R} (gl : R.Le (R.ofQ (invSucc (A - 1))) y)
    (up : R.Le y (R.ofQ (qn M) * x)) : R.Le (R.ofQ (invSucc ((M - 1) * (A - 1) + (M - 1) + (A - 1)))) x := by
  have e : (M - 1) + 1 = M := Nat.succ_pred_eq_of_pos hM
  have up' : R.Le y (R.ofQ (qn ((M - 1) + 1)) * x) := by rw [e]; exact up
  exact inv_divL (R.le_trans gl up')

/-- The constant of `C.gam_low_sh`. -/
abbrev GLK (S K : Nat) : Nat :=
  ((S + K) ^ K * (S + K) ^ K - 1) * (E1 ^ (2 * gK2 1 (S + K)) - 1) + ((S + K) ^ K * (S + K) ^ K - 1) +
    (E1 ^ (2 * gK2 1 (S + K)) - 1)

theorem normSq_le_of_n1 {z : C} {q : Q} (h : R.Le (n1 z) (R.ofQ q)) : R.Le (normSq z) (R.ofQ q * R.ofQ q) :=
  R.le_trans (normSq_le_sq z) (R.sq_le (n1_nonneg z) h)

theorem up_gen {Γ Γ' P : C} {B : Nat} (e : Eqv Γ' (P * Γ)) (hP : R.Le (n1 P) (R.ofQ (qn B))) :
    R.Le (normSq Γ') (R.ofQ (qn (B * B)) * normSq Γ) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (normSq_respects e) (normSq_mul _ _))) (R.le_trans
    (R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans (R.mul_le_mul_left (normSq_nonneg _) (normSq_le_of_n1 hP))
      (R.le_of_eqv (R.mul_comm _ _)))) (R.le_of_eqv (R.mul_respects
      (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (Q.eqv_symm' (Q.qn_mul _ _)))) (R.eqv_refl _))))

/-- `|Γ(w)|² ≥ 1/(GLK+1)` by a shift of `K ≥ Z₀`. -/
theorem gam_low_sh {S K : Nat} (hK : Z0 ≤ K) (hK1 : 1 ≤ K) {w : C} (hd : R.Le (R.ofQ (invSucc 3)) w.re)
    (hS : R.Le (n1 w) (R.ofQ (qn S))) : R.Le (R.ofQ (invSucc (GLK S K))) (normSq (Gam 3 S w hd hS)) := by
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (Q.invSucc_nonneg 3)) hd
  have hZ : R.Le (R.ofQ (qn Z0)) (n1 (shK w K)) :=
    R.le_trans (mq_cast_le hK) (R.le_trans (shK_re_mq h0 K) (R.le_trans (R.le_abs_self' _) (abs_re_le _)))
  have gl := gam_low (j := 1) (R.le_trans hd (shK_re w K)) (shK_norm hS K) hZ
  have up := up_gen (Gam_shift hd hS K) (wprodK_norm hS K)
  have hpos : 0 < S + K := Nat.lt_of_lt_of_le hK1 (Nat.le_add_left K S)
  have hP1 : 1 ≤ (S + K) ^ K * (S + K) ^ K := Nat.mul_le_mul (pow_pos1 hpos K) (pow_pos1 hpos K)
  exact gl_gen hP1 gl up

/-- The constant of `C.gam_low_all`. -/
abbrev GLA (S : Nat) : Nat := GLK S Z0

theorem one_le_Z0 : 1 ≤ Z0 := Nat.le_trans (by decide : 1 ≤ 8) (Nat.le_mul_of_pos_right 8 (Nat.succ_pos l1pK))

/-- **`|Γ(w)|² ≥ 1/(GLA+1)`** for `Re w ≥ 1/4`, `n1 w ≤ S`, at every height. -/
theorem gam_low_all {S : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc 3)) w.re) (hS : R.Le (n1 w) (R.ofQ (qn S))) :
    R.Le (R.ofQ (invSucc (GLA S))) (normSq (Gam 3 S w hd hS)) :=
  gam_low_sh (Nat.le_refl Z0) one_le_Z0 hd hS

end C

end TDLean.PureReal
