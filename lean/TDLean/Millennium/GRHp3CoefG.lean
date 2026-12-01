/-
  TDLean.Millennium.GRHp3CoefG -- **GRH for `E_3`: the first 96 coefficients of `y² = x³ − 9x`** (choice-free).

  **`cP3_ct3`**: `cP 3 (k+1) = ct3 k` for `k ≤ 95`, i.e. the table of `GRHp3EvalG` is `aₙ(E_3)`, `n ≤ 96`: by
  `cP_eq_L` the coefficients are the lattice sums `cPL 3 n`, evaluated by the kernel in four ranges.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.GRHp3EvalG

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option Elab.async false

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cPL3_a : ∀ k, k < 24 → cPL 3 (k + 1) = ct3 k := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cPL3_b : ∀ k, k < 24 → cPL 3 (24 + k + 1) = ct3 (24 + k) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cPL3_c : ∀ k, k < 24 → cPL 3 (48 + k + 1) = ct3 (48 + k) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cPL3_d : ∀ k, k < 24 → cPL 3 (72 + k + 1) = ct3 (72 + k) := by decide +kernel

theorem split4G (k : Nat) (hk : k ≤ 95) :
    k < 24 ∨ (24 ≤ k ∧ k < 48) ∨ (48 ≤ k ∧ k < 72) ∨ (72 ≤ k ∧ k ≤ 95) :=
  match Nat.lt_or_ge k 24 with
  | Or.inl h => Or.inl h
  | Or.inr h1 => match Nat.lt_or_ge k 48 with
    | Or.inl h2 => Or.inr (Or.inl ⟨h1, h2⟩)
    | Or.inr h2 => match Nat.lt_or_ge k 72 with
      | Or.inl h3 => Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
      | Or.inr h3 => Or.inr (Or.inr (Or.inr ⟨h3, hk⟩))

theorem sub_addG {k a : Nat} (h : a ≤ k) : k = a + (k - a) := by omega

theorem lt24G {k a : Nat} (h : k < a + 24) : k - a < 24 := by omega

/-- **The table `ct3` is `aₙ(E_3)`** for `n = k + 1 ≤ 96`. -/
theorem cP3_ct3 : ∀ k, k ≤ 95 → cP 3 (k + 1) = ct3 k := by
  intro k hk
  rw [cP_eq_L (by decide) k]
  rcases split4G k hk with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact cPL3_a k h
  · rw [sub_addG h1]; exact cPL3_b (k - 24) (lt24G (a := 24) h2)
  · rw [sub_addG h1]; exact cPL3_c (k - 48) (lt24G (a := 48) h2)
  · rw [sub_addG h1]; exact cPL3_d (k - 72) (lt24G (a := 72) (by omega))

end TDLean.Millennium.BSD.MCx
