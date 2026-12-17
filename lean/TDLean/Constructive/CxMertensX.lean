/-
  TDLean.Constructive.CxMertensX -- **W364: `M(X) = O(X exp(−c (log X)^{1/10}))`, explicit, unconditional**.

  `Cx.mu_rate` with the parameters of `Cx.psi_X` (`T = 2^m − 8`, `c = 1 + 1/blen(X+H)`, `H·2^r ≤ X ≤ 2H·2^r`):
  * **`Cx.mu_X`**: **`|M(X)| ≤ X (48 K_E W + 1)/2^r`**, `W = blen(X+H)² + (m+1)¹⁹`, for every `m ≥ 4` with
    `2^{12K_d(m+1)¹⁰} ≤ X − H` — the same bound as `|ψ(X) − X|` in `Cx.psi_X`;
  * `Cx.mertN_eq`: the real sum `Σ_{n ≤ X} μ(n)` is the integer `TDLean.Factor.mertens X`;
  * **`Cx.mertens_X`**: the bound for `TDLean.Factor.mertens`.

  With `m ≍ (log X)^{1/10}` and `r = ⌊m/2⌋`: **`M(X) = O(X exp(−c (log X)^{1/10}))`**, every constant explicit. This is
  the form a zero-free region of width `c/log⁹ t` gives; it is `o(X)` but not `O(X^{1−δ})` for any `δ > 0` (a power saving
  is equivalent to a zero-free half-plane, which is open).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMuRate
import TDLean.Constructive.CxPsiX
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem ofInt_add_eqv (a b : Int) : R.Eqv (R.ofQ (ofInt a) + R.ofQ (ofInt b)) (R.ofQ (ofInt (a + b))) :=
  R.eqv_trans R.ofQ_add (R.ofQ_eqv (by unfold Q.Eqv ofInt; simp only [add_num, add_den]; push_cast; iring))

/-- **`Σ_{d ≤ N} μ(d+1) = M(N+1)`** with `M = TDLean.Factor.mertens`. -/
theorem mertN_eq : ∀ N, R.Eqv (mertN N) (R.ofQ (ofInt (TDLean.Factor.mertens (N + 1))))
  | 0 => R.ofQ_eqv (by
      show Q.Eqv (ofInt (TDLean.Factor.FactorGraph.muNat 1)) (ofInt (0 + TDLean.Factor.FactorGraph.muNat 1))
      rw [Int.zero_add]; exact Q.eqv_refl _)
  | N + 1 => R.eqv_trans (R.add_respects (mertN_eq N) (R.eqv_refl _)) (ofInt_add_eqv _ _)

theorem mu_X {B h m r : Nat} (hm : 4 ≤ m) (hr : 2 * r ≤ m) (hHX : (h + 1) * 2 ^ r ≤ B + h + 2)
    (hXH : B + h + 2 ≤ 2 * ((h + 1) * 2 ^ r)) (hB : 2 ^ (12 * gKd * (m + 1) ^ 10) ≤ B + 1) :
    R.Le (R.abs (mertN (B + (h + 1))))
      (R.ofQ ⟨(((B + h + 2) * (48 * gKE * (blen (B + (h + 1) + (h + 1)) ^ 2 + (m + 1) ^ 19) + 1) : Nat) : Int),
        2 ^ r, Nat.two_pow_pos r⟩) := by
  have h16 : 16 ≤ 2 ^ m := Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hm)
  have hT : 2 ^ m - 8 + 8 ≤ 2 ^ m := by omega
  have hR : 2 ^ r * 2 ^ r ≤ 2 * (2 ^ m - 8 + 2) := by
    have : 2 ^ r * 2 ^ r ≤ 2 ^ m := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hj : R.Le (R.lnat (B + (h + 1) + (h + 1))) (R.ofQ (mq (Nat.log2 (B + (h + 1) + (h + 1)) + 1))) :=
    lnat_le_pow2 (lt_blen _)
  have hL : R.Le (R.ofQ (mq (6 * gKd * (m + 1) ^ 10))) (R.lnat B) :=
    R.le_of_eqv_of_le (R.ofQ_eqv (half_eqv gKd ((m + 1) ^ 10))) (lnat_ge_half hB)
  have p := mu_rate (B := B) (h := h) (T := 2 ^ m - 8) hT hj hL
  have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
  have hnum := num_gen eN1 gKq gKd (Nat.log2 (B + (h + 1) + (h + 1))) (2 ^ m - 8) ((m + 1) ^ 19) ((m + 1) ^ 9)
    ((Nat.log2 (B + (h + 1) + (h + 1)) + 1) ^ 2) (SBn (Nat.log2 (B + (h + 1) + (h + 1))))
    (Nat.pow_le_pow_right hm1 (by decide)) (Nat.pow_pos hm1)
    (by generalize Nat.log2 (B + (h + 1) + (h + 1)) = j; unfold SBn; have : 2 * (8 * j + 8) * (2 * j + 3) + 16 * ((j + 1) * j) = 48 * (j + 1) ^ 2 := by iring
        omega)
    (by generalize Nat.log2 (B + (h + 1) + (h + 1)) = j
        have : (j + 1) ^ 2 = (j + 1) * (j + 1) := by iring
        have : j + 1 ≤ (j + 1) * (j + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos j)
        omega)
  have fq := fin_q h (B + h + 2) (B + (h + 1) + (h + 1) + 1) (2 ^ m - 8 + 2) (2 ^ r) gKE
    ((Nat.log2 (B + (h + 1) + (h + 1)) + 1) ^ 2 + (m + 1) ^ 19) _ (by omega) hHX hXH hR hnum (Nat.two_pow_pos r)
    (Nat.mul_pos (by omega) (by omega))
  refine R.le_trans p (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le fq))
  exact RE.eqv [] (e1 := .mul (.const (invSucc h)) (.add (.const (mq (h + 1) * mq (h + 1) * invSucc 1))
      (.const (mq 3 * (mq (B + (h + 1) + (h + 1) + 1) * mq (B + (h + 1) + (h + 1) + 1) *
        EbdG eN1 ((2 ^ m - 8 + 5) * gKq * (m + 1) ^ 19) (4 * gKd * (m + 1) ^ 9 + Nat.log2 (B + (h + 1) + (h + 1)) + 4)
          (Nat.log2 (B + (h + 1) + (h + 1))) (2 ^ m - 8))))))
    (e2 := .const (invSucc h * (mq (h + 1) * mq (h + 1) * invSucc 1 + mq 3 * (mq (B + (h + 1) + (h + 1) + 1) *
      mq (B + (h + 1) + (h + 1) + 1) * EbdG eN1 ((2 ^ m - 8 + 5) * gKq * (m + 1) ^ 19)
        (4 * gKd * (m + 1) ^ 9 + Nat.log2 (B + (h + 1) + (h + 1)) + 4) (Nat.log2 (B + (h + 1) + (h + 1))) (2 ^ m - 8)))))
    fun _ => Q.eqv_refl _


/-- **`|M(X)| ≤ X (48 K_E W + 1)/2^r`** for the Mertens function `M = TDLean.Factor.mertens`, `X = B + H + 1`. -/
theorem mertens_X {B h m r : Nat} (hm : 4 ≤ m) (hr : 2 * r ≤ m) (hHX : (h + 1) * 2 ^ r ≤ B + h + 2)
    (hXH : B + h + 2 ≤ 2 * ((h + 1) * 2 ^ r)) (hB : 2 ^ (12 * gKd * (m + 1) ^ 10) ≤ B + 1) :
    R.Le (R.abs (R.ofQ (ofInt (TDLean.Factor.mertens (B + (h + 1) + 1)))))
      (R.ofQ ⟨(((B + h + 2) * (48 * gKE * (blen (B + (h + 1) + (h + 1)) ^ 2 + (m + 1) ^ 19) + 1) : Nat) : Int),
        2 ^ r, Nat.two_pow_pos r⟩) :=
  R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (mertN_eq _))) (mu_X hm hr hHX hXH hB)

end Cx

end TDLean.Constructive
