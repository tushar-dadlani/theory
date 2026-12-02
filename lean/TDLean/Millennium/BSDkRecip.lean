import TDLean.Millennium.BSDpRecip
import TDLean.Millennium.BSDpMod8

/-!
# Quadratic reciprocity `(q/p) = −(p/q)` for `p ≡ q ≡ 3 (mod 4)`, choice-free

The `q ≡ 3 (mod 4)` half of quadratic reciprocity, completing `legP_recip` (`BSDpRecip`, the
`q ≡ 1 (mod 4)` half). Same Gauss-sum argument in `ℤ[C_q]`: now `(−1/q) = −1`, so the Jacobi sum
changes sign and **`GG3`**: `G² = −(q e₀ − N)`; with `N G = 0`, `G^{2m+1} = (−q)^m G`
(`pow_GP3`). Frobenius mod `p` compares the coefficients of `e₁`:
`(−q)^{(p−1)/2} ≡ (p/q) (mod p)` (`powP_leg3`), so by Euler's criterion `(−q/p) = (p/q)`, and
`(−1/p) = −1` gives

* **`legP_recip3`**: `leg p q = −leg q p` for distinct primes `p, q ≡ 3 (mod 4)`;

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.PureReal (CR)

section Gauss3

variable {q : ℕ} [NeZero q]

open GRP

/-- The Jacobi sum for `q ≡ 3 (mod 4)`: `Σ_s (s/q)((m − s)/q) = −(q[m = 0] − 1)`. -/
theorem jacP3 (hq : IsPrime q) (h4 : q % 4 = 3) (m : ZMod q) :
    zsP q (fun t => leg q (t.val : ℤ) * leg q ((m - t).val : ℤ)) =
      -((if m = 0 then (q : ℤ) else 0) - 1) := by
  have h3 : 3 ≤ q := by have := hq.1; omega
  have hmv := ZMod.val_lt m
  unfold zsP
  rw [gs41_sumZ]
  have e : ∀ i, i < q → leg q (((i : ZMod q)).val : ℤ) * leg q ((m - (i : ZMod q)).val : ℤ)
      = -leg q ((i : ℤ) * ((i : ℤ) + -(m.val : ℤ))) := fun i hi => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, ← leg_mul hq h3]
    rw [show (i : ℤ) * ((i : ℤ) + -(m.val : ℤ)) = (-1) * ((i : ℤ) * ((m.val : ℤ) - i)) by ring,
      leg_mul hq h3 (-1), KM8.CFleg_neg_one hq h3 h4, neg_one_mul, neg_neg]
    exact leg_congr q (cg_mul (cg_refl q _) (valP_sub m hi))
  rw [sumZ_congr q e, KM8.sumZ_neg]
  congr 1
  by_cases hm : m = 0
  · rw [if_pos hm]
    have hv : m.val = 0 := by rw [hm, ZMod.val_zero]
    rw [hv]
    have := sum_leg_sq hq h3 0
    refine Eq.trans (sumZ_congr q fun i _ => ?_) this
    congr 1
  · rw [if_neg hm, zero_sub]
    refine sum_leg_shift hq h3 _ ?_
    intro hd
    have h0 : 0 < m.val := by
      rcases Nat.eq_zero_or_pos m.val with h | h
      · exact absurd ((ZMod.val_eq_zero m).mp h) hm
      · exact h
    obtain ⟨k, hk⟩ := hd
    exact not_dvd_of_lt h0 hmv ⟨-k, by linear_combination -hk⟩

/-- **`G² = −(q e₀ − N)`** for `q ≡ 3 (mod 4)`. -/
theorem GG3 (hq : IsPrime q) (h4 : q % 4 = 3) : GP q * GP q = -(mono (q : ℤ) 0 - NP q) := by
  refine ext' fun s => ?_
  rw [mul_c, neg_c, sub_c, mono_c]
  exact jacP3 hq h4 s

theorem neg_mono3 (c : ℤ) (t : ZMod q) : -(mono c t : GRP q) = mono (-c) t := by
  refine ext' fun s => ?_
  rw [neg_c, mono_c, mono_c]
  split
  · rfl
  · rfl

/-- **`G^{2m+1} = (−q)^m G`** in `ℤ[C_q]`, for `q ≡ 3 (mod 4)`. -/
theorem pow_GP3 (hq : IsPrime q) (h4 : q % 4 = 3) :
    ∀ m : ℕ, GP q ^ (2 * m + 1) = mono ((-(q : ℤ)) ^ m) 0 * GP q
  | 0 => by rw [pow_one, pow_zero, mono_one, one_mul]
  | m + 1 => by
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add, pow_GP3 hq h4 m, pow_two,
      GG3 hq h4, mul_assoc, mul_comm (GP q) _, neg_mul, CG hq]
    rw [mul_neg, ← mul_assoc, mono_mul, zero_add, pow_succ, mul_neg, ← neg_mul, neg_mono3]

end Gauss3

open GRP in
/-- **`(−q)^{(p−1)/2} ≡ (p/q) (mod p)`** for distinct odd primes `p, q`, `q ≡ 3 (mod 4)`. -/
theorem powP_leg3 {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (h4 : q % 4 = 3) (hodd : p % 2 = 1)
    (hpq : ¬ (q : ℤ) ∣ (p : ℤ)) :
    Cg p ((-(q : ℤ)) ^ ((p - 1) / 2)) (leg q (p : ℤ)) := by
  have h3 : 3 ≤ q := by have := hq.1; omega
  haveI : NeZero q := ⟨by omega⟩
  obtain ⟨z, hz⟩ := frob_GP hq h3 hp hodd
  rw [show p = 2 * ((p - 1) / 2) + 1 by omega, pow_GP3 hq h4, ← show p = 2 * ((p - 1) / 2) + 1 by omega]
    at hz
  have h1' := congrArg (fun x : GRP q => x.c 1) hz
  simp only [sub_c, natCast_mul_c, mono_zero_mul_c, GP_c, GmP_one hq h3 hpq] at h1'
  rw [oneP_val (by omega), Nat.cast_one, leg_one hq h3, Int.mul_one] at h1'
  exact ⟨z.c 1, h1'⟩

/-- **Quadratic reciprocity, `p ≡ q ≡ 3 (mod 4)`**: `(q/p) = −(p/q)` for distinct primes. -/
theorem legP_recip3 {p q : ℕ} (hp : IsPrime p) (hq : IsPrime q) (hp4 : p % 4 = 3) (hq4 : q % 4 = 3)
    (hpq : p ≠ q) : leg p (q : ℤ) = -leg q (p : ℤ) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have hq3 : 3 ≤ q := by have := hq.1; omega
  have hodd : p % 2 = 1 := by omega
  have a := powP_leg3 hp hq hq4 hodd (fun h => hpq (eq_of_dvd_primeP hp hq h).symm)
  have b := euler_leg hp hp3 (-(q : ℤ))
  have hm : leg p (-(q : ℤ)) = -leg p (q : ℤ) := by
    rw [show -(q : ℤ) = (-1) * (q : ℤ) by ring, leg_mul hp hp3, KM8.CFleg_neg_one hp hp3 hp4,
      neg_one_mul]
  rw [hm] at b
  have hd : (p : ℤ) ∣ -leg p (q : ℤ) - leg q (p : ℤ) := by
    obtain ⟨x, hx⟩ := a; obtain ⟨y, hy⟩ := b
    exact ⟨x - y, by linear_combination hx - hy⟩
  have l1 := leg_le hp hp3 (q : ℤ)
  have l2 := leg_le hq hq3 (p : ℤ)
  have := small_zero hp3 (by omega) (by omega) hd
  omega

end TDLean.Millennium.BSD.CF
