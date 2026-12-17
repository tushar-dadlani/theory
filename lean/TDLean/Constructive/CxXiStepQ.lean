/-
  TDLean.Constructive.CxXiStepQ -- **the constant bookkeeping for one step of the non-vanishing
  chain**: the rational inequalities required by `Cx.fd_main` and `Cx.fd_search`, derived from
  explicit natural-number choices of the step size, the precision and the output level.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiTaylor
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `1/(H+1)ⁿ` as a fraction. -/
abbrev qinvp (H n : Nat) : Q := ⟨1, (H + 1) ^ n, Nat.pow_pos (Nat.succ_pos H)⟩

theorem qpw_invp (H : Nat) : ∀ n, Q.Eqv (qpw (invSucc H) n) (qinvp H n)
  | 0 => by unfold Q.Eqv; simp [qpw]; rfl
  | n + 1 => Q.eqv_trans (Q.mul_respects (qpw_invp H n) (Q.eqv_refl _)) (by
      unfold Q.Eqv invSucc; simp only [mul_num, mul_den, Nat.pow_succ]; push_cast; iring)

/-- `nᵐ/(H+1)ᵐ`. -/
abbrev qfr (n H m : Nat) : Q := ⟨((n ^ m : Nat) : Int), (H + 1) ^ m, Nat.pow_pos (Nat.succ_pos H)⟩

theorem qpw_frac (n H : Nat) : ∀ m, Q.Eqv (qpw (mq n * invSucc H) m) (qfr n H m)
  | 0 => by unfold Q.Eqv; simp [qpw]; rfl
  | m + 1 => Q.eqv_trans (Q.mul_respects (qpw_frac n H m) (Q.eqv_refl _)) (by
      unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, Nat.pow_succ]; push_cast; iring)

/-- **The tail condition** of `Cx.fd_main` from `8A·2ⁿ·nⁿ⁺¹·(Θ+1) ≤ H+1`. -/
theorem hT_of {A n Θ H : Nat} (h : 8 * A * 2 ^ n * n ^ (n + 1) * (Θ + 1) ≤ H + 1) :
    Q.Le (mq A * mq (2 ^ n) * (mq 2 * qpw (mq n * invSucc H) (n + 1))) (invSucc Θ * qpw (invSucc H) n * invSucc 3) := by
  refine Q.le_of_le_of_eqv (Q.le_of_eqv_of_le (Q.mul_respects (Q.eqv_refl _) (Q.mul_respects (Q.eqv_refl _)
    (Q.eqv_symm (qpw_frac n H (n + 1))))) ?_) (Q.mul_respects (Q.mul_respects (Q.eqv_refl _) (Q.eqv_symm (qpw_invp H n)))
      (Q.eqv_refl _))
  have hX : 0 < (H + 1) ^ n := Nat.pow_pos (Nat.succ_pos H)
  have key : 8 * A * 2 ^ n * n ^ (n + 1) * (Θ + 1) * (H + 1) ^ n ≤ (H + 1) * (H + 1) ^ n :=
    Nat.mul_le_mul_right _ h
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, Nat.pow_succ]
  rw [Nat.pow_succ] at key
  generalize (H + 1) ^ n = X at key hX ⊢
  generalize n ^ n = P at key ⊢
  generalize 2 ^ n = W at key ⊢
  have key' : ((8 * A * W * (P * n) * (Θ + 1) * X : Nat) : Int) ≤ (((H + 1) * X : Nat) : Int) := Int.ofNat_le.2 key
  push_cast at key' ⊢
  calc _ = (8 * A * W * (P * n) * (Θ + 1) * X : Int) := by iring
    _ ≤ (H + 1) * X := key'
    _ = _ := by iring

/-- `a/(b+1) ≤ 1/(c+1)` from `a(c+1) ≤ b+1`. -/
theorem frac_leN {a b c : Nat} (h : a * (c + 1) ≤ b + 1) : Q.Le (mq a * invSucc b) (invSucc c) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]
  have h' : ((a * (c + 1) : Nat) : Int) ≤ ((b + 1 : Nat) : Int) := Int.ofNat_le.2 h
  push_cast at h' ⊢
  calc _ = (a : Int) * (c + 1) := by iring
    _ ≤ b + 1 := h'
    _ = _ := by iring

/-- **The error condition** of `Cx.fd_main` from `4·2ⁿ·(Θ+1)(H+1)ⁿ ≤ E+1`. -/
theorem hE_of {n Θ H E : Nat} (h : 4 * 2 ^ n * (Θ + 1) * (H + 1) ^ n ≤ E + 1) :
    Q.Le (mq (2 ^ n) * invSucc E) (invSucc Θ * qpw (invSucc H) n * invSucc 3) := by
  refine Q.le_of_le_of_eqv ?_ (Q.mul_respects (Q.mul_respects (Q.eqv_refl _) (Q.eqv_symm (qpw_invp H n)))
    (Q.eqv_refl _))
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]
  generalize (H + 1) ^ n = X at h ⊢
  generalize 2 ^ n = W at h ⊢
  have h' : ((4 * W * (Θ + 1) * X : Nat) : Int) ≤ ((E + 1 : Nat) : Int) := Int.ofNat_le.2 h
  push_cast at h' ⊢
  calc _ = (4 * W * (Θ + 1) * X : Int) := by iring
    _ ≤ E + 1 := h'
    _ = _ := by iring

/-- **The output condition** of `Cx.fd_search` from `2·2ⁿ·(Θ+1)(H+1)ⁿ ≤ Λ+1`. -/
theorem hΛ_of {n Θ H Λ : Nat} (h : 2 * 2 ^ n * (Θ + 1) * (H + 1) ^ n ≤ Λ + 1) :
    Q.Le (mq (2 ^ n) * invSucc Λ) (invSucc Θ * qpw (invSucc H) n * invSucc 1) := by
  refine Q.le_of_le_of_eqv ?_ (Q.mul_respects (Q.mul_respects (Q.eqv_refl _) (Q.eqv_symm (qpw_invp H n)))
    (Q.eqv_refl _))
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]
  generalize (H + 1) ^ n = X at h ⊢
  generalize 2 ^ n = W at h ⊢
  have h' : ((2 * W * (Θ + 1) * X : Nat) : Int) ≤ ((Λ + 1 : Nat) : Int) := Int.ofNat_le.2 h
  push_cast at h' ⊢
  calc _ = (2 * W * (Θ + 1) * X : Int) := by iring
    _ ≤ Λ + 1 := h'
    _ = _ := by iring

end Cx

end TDLean.Constructive
