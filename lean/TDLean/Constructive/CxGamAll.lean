/-
  TDLean.Constructive.CxGamAll -- **EF7a: `|Γ(w)|` bounded below at every height**.

  `Cx.gam_low` needs `‖w‖ ≥ Z₀` (Stirling's regime). Shifting by `Γ(w + K) = w(w+1)⋯(w+K−1)·Γ(w)` (`Cx.Gam_shift`,
  from `Cx.Gam_succ`) with `K = Z₀` puts `w + K` there, and `‖w(w+1)⋯(w+K−1)‖ ≤ (S+K)^K` (`Cx.wprodK_norm`), so
  **`|Γ(w)|² ≥ 1/((S+Z₀)^{2Z₀} E₁^{2K_Γ})`** for every `w` with `Re w ≥ 1/4`, `‖w‖ ≤ S` (`Cx.gam_low_all`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFZetaC

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `w + k`, by steps of `1`. -/
def shK (w : Cx) : Nat → Cx
  | 0 => w
  | k + 1 => shK w k + ofR (R.ofQ 1)

/-- `w(w+1)⋯(w+K−1)`. -/
def wprodK (w : Cx) : Nat → Cx
  | 0 => ofR (R.ofQ 1)
  | k + 1 => shK w k * wprodK w k

theorem shK_re (w : Cx) : ∀ k, R.Le w.re (shK w k).re
  | 0 => R.le_refl _
  | k + 1 => R.le_trans (shK_re w k) (le_add_nn (R.ofQ_le (by unfold Q.Le; decide)))

theorem shK_re_mq {w : Cx} (h0 : R.Le (R.ofQ 0) w.re) : ∀ k, R.Le (R.ofQ (mq k)) (shK w k).re
  | 0 => R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) h0
  | k + 1 => R.le_trans (R.le_of_eqv (R.eqv_symm (mq_addR k 1))) (R.add_le_add (shK_re_mq h0 k) (R.le_refl _))

theorem shK_norm {w : Cx} {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S))) : ∀ k, R.Le (norm (shK w k)) (R.ofQ (mq (S + k)))
  | 0 => hS
  | k + 1 => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (shK_norm hS k) norm_one_le)
      (R.le_of_eqv (mq_addR _ _)))

theorem wprodK_norm {w : Cx} {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S))) : ∀ k, R.Le (norm (wprodK w k)) (R.ofQ (mq ((S + k) ^ k)))
  | 0 => R.le_trans norm_one_le (mq_cast_le (by simp))
  | k + 1 => by
    have h1 : R.Le (norm (shK w k)) (R.ofQ (mq (S + (k + 1)))) := R.le_trans (shK_norm hS k) (mq_cast_le (by omega))
    have h2 : R.Le (norm (wprodK w k)) (R.ofQ (mq ((S + (k + 1)) ^ k))) :=
      R.le_trans (wprodK_norm hS k) (mq_cast_le (Nat.pow_le_pow_left (by omega) k))
    refine R.le_trans (bd_mul h1 h2) (mq_cast_le ?_)
    rw [Nat.pow_succ, Nat.mul_comm]

/-- **`Γ(w + K) = w(w+1)⋯(w+K−1)·Γ(w)`.** -/
theorem Gam_shift {j S : Nat} {w : Cx} (hs : ZStrip j w) (hS : R.Le (norm w) (R.ofQ (mq S))) : ∀ K,
    Eqv (Gam j (S + K) (shK w K) (R.le_trans hs (shK_re w K)) (shK_norm hS K)) (wprodK w K * Gam j S w hs hS)
  | 0 => eqv_trans (Gam_resp (eqv_refl w) _ _ hs hS) (eqv_symm (one_mul_eqv _))
  | K + 1 => by
    have e := Gam_succ (S := S + K) (S' := S + (K + 1)) (R.le_trans hs (shK_re w K)) (shK_norm hS K)
      (R.le_trans hs (shK_re w (K + 1))) (shK_norm hS (K + 1))
    exact eqv_trans e (eqv_trans (mul_respects (eqv_refl _) (Gam_shift hs hS K)) (eqv_symm (mul_assoc _ _ _)))

/-- The constant of `Cx.gam_low_sh`. -/
abbrev GLK (S K : Nat) : Nat := (S + K) ^ K * (S + K) ^ K * E1 ^ (2 * gK2 1 (S + K)) - 1

/-- `|Γ(w)|² ≥ 1/(GLK+1)` by a shift of `K ≥ Z₀`. -/
theorem gam_low_sh {S K : Nat} (hK : Z0 ≤ K) (hK1 : 1 ≤ K) {w : Cx} (hd : R.Le (R.ofQ (invSucc 3)) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) : R.Le (R.ofQ (invSucc (GLK S K))) (normSq (Gam 3 S w hd hS)) := by
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg 3)) hd
  have hZ : R.Le (R.ofQ (mq Z0)) (norm (shK w K)) :=
    R.le_trans (mq_cast_le hK) (R.le_trans (shK_re_mq h0 K) (R.le_trans (R.le_abs_self' _) (abs_re_le _)))
  have gl := gam_low (j := 1) (R.le_trans hd (shK_re w K)) (shK_norm hS K) hZ
  have e := Gam_shift hd hS K
  have hP := wprodK_norm hS K
  unfold GLK
  generalize Gam 3 S w hd hS = Γ at e ⊢
  generalize Gam (2 * 1 + 1) (S + K) (shK w K) (R.le_trans hd (shK_re w K)) (shK_norm hS K) = Γ' at gl e
  generalize wprodK w K = P at e hP
  have hpos : 0 < S + K := Nat.lt_of_lt_of_le hK1 (Nat.le_add_left K S)
  have hP1 : 1 ≤ (S + K) ^ K * (S + K) ^ K := Nat.mul_pos (Nat.pow_pos hpos) (Nat.pow_pos hpos)
  have hE1 : 1 ≤ E1 ^ (2 * gK2 1 (S + K)) := Nat.pow_pos E1_pos
  generalize (S + K) ^ K = B at hP hP1 ⊢
  generalize E1 ^ (2 * gK2 1 (S + K)) = A at gl hE1 ⊢
  have up : R.Le (normSq Γ') (R.ofQ (mq (B * B)) * normSq Γ) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (normSq_respects e) (normSq_mul _ _))) (R.le_trans
      (R.mul_le_mul_nonneg (normSq_le_of_norm hP) (normSq_nonneg' _)) (R.le_of_eqv (R.mul_respects
        (RE.eqv [] (e1 := .mul (.const (mq B)) (.const (mq B))) (e2 := .const (mq (B * B))) fun v => by qringc)
        (R.eqv_refl _))))
  exact inv_div hP1 hE1 (R.le_trans gl up)

/-- The constant of `Cx.gam_low_all`. -/
abbrev GLA (S : Nat) : Nat := GLK S Z0

/-- **`|Γ(w)|² ≥ 1/(GLA+1)`** for `Re w ≥ 1/4`, `‖w‖ ≤ S`, at every height. -/
theorem gam_low_all {S : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc 3)) w.re) (hS : R.Le (norm w) (R.ofQ (mq S))) :
    R.Le (R.ofQ (invSucc (GLA S))) (normSq (Gam 3 S w hd hS)) :=
  gam_low_sh (Nat.le_refl Z0) (Nat.le_trans (by decide) (Nat.le_mul_of_pos_right 8 (Nat.succ_pos (lgK 1 2)))) hd hS

end Cx

end TDLean.Constructive
