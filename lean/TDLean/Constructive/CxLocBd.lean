/-
  TDLean.Constructive.CxLocBd -- **A6d (Selberg): the local double sums**.

  With `T(a) = b(a)(4p)^{E−a}` (`b = 1, 2, 4², 4³, …`): `T(a)pᵃ ≤ (4p)^E` (`T_pow_le`), tails `S_k = Σ_{k ≤ a ≤ E} T(a)`
  satisfy `S_k p^k ≤ 2(4p)^E` (`tail_le`), hence for the local double sum `Λ_e = Σ_{a,b ≤ E, a+b ≥ e} T(a)T(b)`:
  **`Λ₁·p² ≤ (4p)^{2E}(p + 7)`** (`loc_one`) and **`Λ_e·pᵉ ≤ (2e+4)(4p)^{2E}`** for `e ≥ 2` (`loc_ge2`).
  Since `loc2(cW ρ M)` is `Λ` at each prime (`loc2_eq`), the product gives
  **`W_ρ ≤ e^{ε log(N+1)}·∏_{p^e∥ρ} N_p(e) / (ρ ∏_{p∥ρ} p)`** with `N_p(1) = p + 7`, `N_p(e) = 2e + 4` (`W_le_loc`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWbound
import TDLean.Core.Ring
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q TDLean.Factor TDLean.Factor.FactorGraph

set_option linter.unusedSimpArgs false

namespace Cx

section
variable (p E : Nat)

/-- `T(a) = b(a)(4p)^{E−a}`. -/
abbrev Tt (a : Nat) : Int := bLoc 0 a * (4 * (p : Int)) ^ (E - a)

/-- `S_k = Σ_{k ≤ a ≤ E} T(a)`. -/
abbrev Stl (k : Nat) : Int := lsum (fun a => if k ≤ a then Tt p E a else 0) (List.range (E + 1))

end

theorem bLoc_le_pow (a : Nat) : bLoc 0 a ≤ 4 ^ a := by
  unfold bLoc
  by_cases h0 : a = 0
  · rw [if_pos h0, h0]; decide
  · rw [if_neg h0]
    by_cases h1 : a = 1
    · rw [if_pos h1, h1]; decide
    · have e : (if a = 1 then (2 : Int) else 4 ^ a) = 4 ^ a := by rw [if_neg h1]
      exact Int.le_of_eq e

theorem bLoc_nonneg' (a : Nat) : 0 ≤ bLoc 0 a := by
  unfold bLoc; split
  · decide
  · split
    · decide
    · exact Int.pow_nonneg (by decide)

theorem Tt_nonneg {p : Nat} (E a : Nat) : 0 ≤ Tt p E a := Int.mul_nonneg (bLoc_nonneg' a) (Int.pow_nonneg (by omega))

/-- **`T(a)pᵃ ≤ (4p)^E`** for `a ≤ E`. -/
theorem T_pow_le {p : Nat} (E a : Nat) (ha : a ≤ E) : Tt p E a * (p : Int) ^ a ≤ (4 * (p : Int)) ^ E := by
  have hp0 : (0 : Int) ≤ (p : Int) := Int.natCast_nonneg _
  have h1 : bLoc 0 a * (p : Int) ^ a ≤ (4 * (p : Int)) ^ a := by
    rw [Int.mul_pow]; exact Int.mul_le_mul_of_nonneg_right (bLoc_le_pow a) (Int.pow_nonneg hp0)
  calc Tt p E a * (p : Int) ^ a = bLoc 0 a * (p : Int) ^ a * (4 * (p : Int)) ^ (E - a) := by unfold Tt; iring
    _ ≤ (4 * (p : Int)) ^ a * (4 * (p : Int)) ^ (E - a) :=
        Int.mul_le_mul_of_nonneg_right h1 (Int.pow_nonneg (by omega))
    _ = (4 * (p : Int)) ^ E := by rw [← Int.pow_add]; congr 1; omega

theorem lsum_range_single (f : Nat → Int) {k : Nat} : ∀ n, lsum (fun a => if a = k then f a else 0) (List.range n) = if k < n then f k else 0
  | 0 => by rw [if_neg (Nat.not_lt_zero k)]; rfl
  | n + 1 => by
    rw [lsum_range_succ, lsum_range_single f n]
    by_cases h1 : k < n
    · rw [if_pos h1, if_neg (show n ≠ k by omega), if_pos (show k < n + 1 by omega), Int.add_zero]
    · by_cases h2 : n = k
      · rw [if_neg h1, if_pos h2, if_pos (show k < n + 1 by omega), h2, Int.zero_add]
      · rw [if_neg h1, if_neg h2, if_neg (show ¬ k < n + 1 by omega)]; rfl

theorem Stl_succ (p E k : Nat) : Stl p E k = (if k ≤ E then Tt p E k else 0) + Stl p E (k + 1) := by
  unfold Stl
  have e1 : (if k ≤ E then Tt p E k else 0) = (if k < E + 1 then Tt p E k else 0) := by
    by_cases h : k ≤ E
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  rw [e1, ← lsum_range_single (fun a => Tt p E a) (E + 1), ← lsum_add]
  refine lsum_range_congr _ fun a _ => ?_
  by_cases h1 : a = k
  · subst h1; rw [if_pos (Nat.le_refl a), if_pos rfl, if_neg (by omega), Int.add_zero]
  · by_cases h2 : k ≤ a
    · rw [if_pos h2, if_neg h1, if_pos (show k + 1 ≤ a by omega), Int.zero_add]
    · rw [if_neg h2, if_neg h1, if_neg (show ¬ k + 1 ≤ a by omega)]; rfl

theorem Stl_beyond (p E k : Nat) (hk : E < k) : Stl p E k = 0 := by
  unfold Stl
  rw [lsum_range_congr (g := fun _ => (0 : Int)) _ fun a ha => by rw [if_neg (by omega)], lsum_range_const, Int.mul_zero]

/-- **`S_k p^k ≤ 2(4p)^E`.** -/
theorem tail_le {p : Nat} (hp : 2 ≤ p) (E : Nat) : ∀ j k, E + 1 - k = j → Stl p E k * (p : Int) ^ k ≤ 2 * (4 * (p : Int)) ^ E
  | 0, k, h => by
    rw [Stl_beyond p E k (by omega), Int.zero_mul]; exact Int.mul_nonneg (by decide) (Int.pow_nonneg (by omega))
  | j + 1, k, h => by
    have ih := tail_le hp E j (k + 1) (by omega)
    have hkE : k ≤ E := by omega
    rw [Stl_succ, if_pos hkE]
    have hT := T_pow_le (p := p) E k hkE
    have hP : (0 : Int) ≤ (4 * (p : Int)) ^ E := Int.pow_nonneg (by omega)
    have hp' : (2 : Int) ≤ (p : Int) := Int.ofNat_le.mpr hp
    -- multiply by p
    have key : (Tt p E k + Stl p E (k + 1)) * (p : Int) ^ k * p ≤ 2 * (4 * (p : Int)) ^ E * p := by
      have e1 : (Tt p E k + Stl p E (k + 1)) * (p : Int) ^ k * p = Tt p E k * (p : Int) ^ k * p + Stl p E (k + 1) * (p : Int) ^ (k + 1) := by
        rw [Int.pow_succ]; iring
      rw [e1]
      have h1 : Tt p E k * (p : Int) ^ k * p ≤ (4 * (p : Int)) ^ E * p := Int.mul_le_mul_of_nonneg_right hT (by omega)
      have h2 : (4 * (p : Int)) ^ E * 2 ≤ (4 * (p : Int)) ^ E * p := Int.mul_le_mul_of_nonneg_left hp' hP
      calc _ ≤ (4 * (p : Int)) ^ E * p + 2 * (4 * (p : Int)) ^ E := Int.add_le_add h1 ih
        _ ≤ (4 * (p : Int)) ^ E * p + (4 * (p : Int)) ^ E * p := by
            have : 2 * (4 * (p : Int)) ^ E = (4 * (p : Int)) ^ E * 2 := Int.mul_comm _ _
            rw [this]; exact Int.add_le_add (Int.le_refl _) h2
        _ = 2 * (4 * (p : Int)) ^ E * p := by iring
    exact Int.le_of_mul_le_mul_right key (by omega)

/-- `Λ_e = Σ_{a,b ≤ E, a+b ≥ e} T(a)T(b)`. -/
abbrev Lam2 (p E e : Nat) : Int :=
  lsum (fun a => lsum (fun b => (if e ≤ a + b then 1 else 0) * (Tt p E a * Tt p E b)) (List.range (E + 1))) (List.range (E + 1))

theorem inner_tail (p E e a : Nat) :
    lsum (fun b => (if e ≤ a + b then 1 else 0) * (Tt p E a * Tt p E b)) (List.range (E + 1)) = Tt p E a * Stl p E (e - a) := by
  unfold Stl
  rw [← lsum_mul_left]
  refine lsum_range_congr _ fun b _ => ?_
  by_cases h : e ≤ a + b
  · rw [if_pos h, if_pos (by omega)]; iring
  · rw [if_neg h, if_neg (by omega)]; iring

theorem Stl_nonneg (p E k : Nat) : 0 ≤ Stl p E k :=
  lsum_range_nonneg _ fun a _ => by split
                                    · exact Tt_nonneg E a
                                    · exact Int.le_refl _

/-- **`Λ_e pᵉ ≤ (2e+4)(4p)^{2E}`** for `e ≥ 2` (in fact any `e`). -/
theorem loc_ge2 {p : Nat} (hp : 2 ≤ p) (E e : Nat) :
    Lam2 p E e * (p : Int) ^ e ≤ (2 * e + 4) * ((4 * (p : Int)) ^ E * (4 * (p : Int)) ^ E) := by
  iset P := (4 * (p : Int)) ^ E
  have hP : 0 ≤ P := Int.pow_nonneg (by omega)
  have hpp : (0 : Int) ≤ (p : Int) := Int.natCast_nonneg _
  unfold Lam2
  rw [lsum_range_congr (g := fun a => Tt p E a * Stl p E (e - a)) _ fun a _ => inner_tail p E e a, ← lsum_mul_right]
  -- each term
  have hterm : ∀ a, a < E + 1 → Tt p E a * Stl p E (e - a) * (p : Int) ^ e ≤
      (if a < e then 2 * (P * P) else 0) + (if e ≤ a then Tt p E a * (2 * P) * (p : Int) ^ e else 0) := by
    intro a ha
    by_cases hae : a < e
    · rw [if_pos hae, if_neg (by omega), Int.add_zero]
      have h1 := T_pow_le (p := p) E a (by omega)
      have h2 := tail_le hp E (E + 1 - (e - a)) (e - a) rfl
      calc Tt p E a * Stl p E (e - a) * (p : Int) ^ e = (Tt p E a * (p : Int) ^ a) * (Stl p E (e - a) * (p : Int) ^ (e - a)) := by
            rw [show (p : Int) ^ e = (p : Int) ^ a * (p : Int) ^ (e - a) by rw [← Int.pow_add]; congr 1; omega]; iring
        _ ≤ P * (2 * P) := Int.mul_le_mul h1 h2 (Int.mul_nonneg (Stl_nonneg _ _ _) (Int.pow_nonneg hpp)) hP
        _ = 2 * (P * P) := by iring
    · rw [if_neg hae, if_pos (by omega), Int.zero_add, show e - a = 0 by omega]
      have h0 := tail_le hp E (E + 1) 0 (by omega)
      rw [Int.pow_zero, Int.mul_one] at h0
      have hT := Tt_nonneg (p := p) E a
      calc Tt p E a * Stl p E 0 * (p : Int) ^ e = (Stl p E 0) * (Tt p E a * (p : Int) ^ e) := by iring
        _ ≤ (2 * P) * (Tt p E a * (p : Int) ^ e) := Int.mul_le_mul_of_nonneg_right h0 (Int.mul_nonneg hT (Int.pow_nonneg hpp))
        _ = Tt p E a * (2 * P) * (p : Int) ^ e := by iring
  refine Int.le_trans (lsum_range_le _ hterm) ?_
  rw [lsum_add]
  -- the first part: at most `e` terms
  have c1 : lsum (fun a => if a < e then 2 * (P * P) else 0) (List.range (E + 1)) ≤ e * (2 * (P * P)) := by
    have : ∀ n, lsum (fun a => if a < e then 2 * (P * P) else 0) (List.range n) ≤ (min n e : Nat) * (2 * (P * P)) := by
      intro n
      induction n with
      | zero => rw [show min 0 e = 0 by omega]; show (0 : Int) ≤ ((0 : Nat) : Int) * _; exact Int.le_of_eq (by rw [Int.ofNat_zero, Int.zero_mul])
      | succ k ih =>
        rw [lsum_range_succ]
        by_cases hk : k < e
        · rw [if_pos hk, show min (k + 1) e = min k e + 1 by omega, show (((min k e + 1 : Nat)) : Int) = ((min k e : Nat) : Int) + 1 by omega, Int.add_mul, Int.one_mul]
          exact Int.add_le_add ih (Int.le_refl _)
        · rw [if_neg hk, Int.add_zero, show min (k + 1) e = min k e by omega]; exact ih
    refine Int.le_trans (this (E + 1)) (Int.mul_le_mul_of_nonneg_right ?_ (Int.mul_nonneg (by decide) (Int.mul_nonneg hP hP)))
    exact Int.ofNat_le.mpr (Nat.min_le_right _ _)
  -- the second part: `2P · S_e pᵉ ≤ 4P²`
  have c2 : lsum (fun a => if e ≤ a then Tt p E a * (2 * P) * (p : Int) ^ e else 0) (List.range (E + 1)) ≤ 4 * (P * P) := by
    have he := tail_le hp E (E + 1 - e) e rfl
    have eq : lsum (fun a => if e ≤ a then Tt p E a * (2 * P) * (p : Int) ^ e else 0) (List.range (E + 1)) =
        Stl p E e * (p : Int) ^ e * (2 * P) := by
      unfold Stl; rw [← lsum_mul_right, ← lsum_mul_right]
      exact lsum_range_congr _ fun a _ => by split <;> iring
    rw [eq]
    calc Stl p E e * (p : Int) ^ e * (2 * P) ≤ (2 * P) * (2 * P) := Int.mul_le_mul_of_nonneg_right he (Int.mul_nonneg (by decide) hP)
      _ = 4 * (P * P) := by iring
  calc _ ≤ (e : Int) * (2 * (P * P)) + 4 * (P * P) := Int.add_le_add c1 c2
    _ = (2 * e + 4) * (P * P) := by iring

theorem Lam1_eq (p E : Nat) : Lam2 p E 1 = Stl p E 1 * (Tt p E 0 + Stl p E 0) := by
  unfold Lam2
  rw [lsum_range_congr (g := fun a => Tt p E a * Stl p E (1 - a)) _ fun a _ => inner_tail p E 1 a, lsum_range_succ',
    lsum_range_congr (g := fun k => Tt p E (k + 1) * Stl p E 0) _ fun k _ => by rw [show 1 - (k + 1) = 0 by omega],
    lsum_mul_right]
  have h1 : Stl p E 1 = lsum (fun k => Tt p E (k + 1)) (List.range E) := by
    unfold Stl; rw [lsum_range_succ', if_neg (by decide), Int.zero_add]
    exact lsum_range_congr _ fun k _ => by rw [if_pos (by omega)]
  rw [← h1, show 1 - 0 = 1 from rfl]; iring

/-- **`Λ₁ p² ≤ (4p)^{2E}(p + 7)`** for `E ≥ 1`. -/
theorem loc_one {p : Nat} (hp : 2 ≤ p) (E : Nat) (hE : 1 ≤ E) :
    Lam2 p E 1 * (p : Int) ^ 2 ≤ ((4 * (p : Int)) ^ E * (4 * (p : Int)) ^ E) * ((p : Int) + 7) := by
  iset P := (4 * (p : Int)) ^ E
  have hP : 0 ≤ P := Int.pow_nonneg (by omega)
  have hp' : (2 : Int) ≤ (p : Int) := Int.ofNat_le.mpr hp
  have hT0 : Tt p E 0 = P := by
    show bLoc 0 0 * (4 * (p : Int)) ^ (E - 0) = P
    rw [show bLoc 0 0 = 1 from rfl, Int.one_mul, Nat.sub_zero]
  have hT1 : 2 * (p : Int) * Tt p E 1 = P := by
    show 2 * (p : Int) * (bLoc 0 1 * (4 * (p : Int)) ^ (E - 1)) = P
    rw [show bLoc 0 1 = 2 from rfl]
    calc 2 * (p : Int) * (2 * (4 * (p : Int)) ^ (E - 1)) = (4 * (p : Int)) ^ (E - 1) * (4 * (p : Int)) ^ 1 := by iring
      _ = P := by rw [← Int.pow_add]; congr 1; omega
  have hS0 : Stl p E 0 = Tt p E 0 + Stl p E 1 := by rw [Stl_succ, if_pos (Nat.zero_le _)]
  have hS1 : Stl p E 1 = Tt p E 1 + Stl p E 2 := by rw [Stl_succ, if_pos hE]
  have h2 := tail_le hp E (E + 1 - 2) 2 rfl
  iset s2 := Stl p E 2
  have hs2 : 0 ≤ s2 := Stl_nonneg _ _ _
  iset t1 := Tt p E 1
  rw [Lam1_eq, hS0, hS1, hT0]
  -- `A = 2p·s·p`, `B = 2(2P + s)p`
  have hA : 2 * (p : Int) * (t1 + s2) * (p : Int) = P * (p : Int) + 2 * (s2 * (p : Int) ^ 2) := by
    rw [← hT1]; iring
  have hsp : 2 * (p : Int) * s2 ≤ 2 * P := by
    calc 2 * (p : Int) * s2 ≤ (p : Int) * (p : Int) * s2 :=
          Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right hp' (by omega)) hs2
      _ = s2 * (p : Int) ^ 2 := by iring
      _ ≤ 2 * P := h2
  have hB : 2 * (P + (P + (t1 + s2))) * (p : Int) = 4 * P * (p : Int) + P + 2 * (p : Int) * s2 := by
    rw [← hT1]; iring
  have hAle : 2 * (p : Int) * (t1 + s2) * (p : Int) ≤ P * (p : Int) + 4 * P := by
    rw [hA]; have := Int.mul_le_mul_of_nonneg_left h2 (show (0 : Int) ≤ 2 by decide); omega
  have hBle : 2 * (P + (P + (t1 + s2))) * (p : Int) ≤ 4 * P * (p : Int) + 3 * P := by rw [hB]; omega
  have ht1 : 0 ≤ t1 := Tt_nonneg E 1
  have hpp : (0 : Int) ≤ (p : Int) := by omega
  have hA0 : 0 ≤ 2 * (p : Int) * (t1 + s2) * (p : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) hpp) (by omega)) hpp
  have hAB := Int.mul_le_mul hAle hBle (Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) hpp)
    (Int.add_nonneg (Int.mul_nonneg hP hpp) (Int.mul_nonneg (by decide) hP))
  have hPP : 0 ≤ P * P := Int.mul_nonneg hP hP
  have hfin : (P * (p : Int) + 4 * P) * (4 * P * (p : Int) + 3 * P) ≤ 4 * (p : Int) * ((P * P) * ((p : Int) + 7)) := by
    have e1 : (P * (p : Int) + 4 * P) * (4 * P * (p : Int) + 3 * P) = (P * P) * (4 * ((p : Int) * (p : Int)) + 19 * (p : Int) + 12) := by iring
    have e2 : 4 * (p : Int) * ((P * P) * ((p : Int) + 7)) = (P * P) * (4 * ((p : Int) * (p : Int)) + 28 * (p : Int)) := by iring
    rw [e1, e2]; exact Int.mul_le_mul_of_nonneg_left (by omega) hPP
  have key : 4 * (p : Int) * ((t1 + s2) * (P + (P + (t1 + s2))) * (p : Int) ^ 2) ≤ 4 * (p : Int) * ((P * P) * ((p : Int) + 7)) := by
    refine Int.le_trans (Int.le_of_eq ?_) (Int.le_trans hAB hfin)
    iring
  exact Int.le_of_mul_le_mul_left key (by omega)

/-- Local numerator `1, p + 7, 2e + 4` for `e = 0, 1, ≥ 2`. -/
abbrev hNl (p e : Nat) : Int := if e = 0 then 1 else if e = 1 then (p : Int) + 7 else 2 * (e : Int) + 4

/-- Local extra denominator `p` for `e = 1`. -/
abbrev hDl (p e : Nat) : Int := if e = 1 then (p : Int) else 1

theorem Lam2_nonneg (p E e : Nat) : 0 ≤ Lam2 p E e :=
  lsum_range_nonneg _ fun a _ => lsum_range_nonneg _ fun b _ =>
    Int.mul_nonneg (by split <;> decide) (Int.mul_nonneg (Tt_nonneg E a) (Tt_nonneg E b))

theorem Lam2_zero (p : Nat) : Lam2 p 0 0 = 1 := rfl

/-- **The local bound** `Λ_e pᵉ D(e) ≤ (4p)^{2E} N(e)`. -/
theorem loc_bd {p : Nat} (hp : 2 ≤ p) (E e : Nat) (h0 : e = 0 → E = 0) (h1 : 0 < e → 1 ≤ E) :
    Lam2 p E e * ((p : Int) ^ e * hDl p e) ≤ ((4 * (p : Int)) ^ E * (4 * (p : Int)) ^ E) * hNl p e := by
  by_cases he0 : e = 0
  · subst he0; rw [h0 rfl, Lam2_zero]; exact Int.le_of_eq rfl
  by_cases he1 : e = 1
  · subst he1
    have := loc_one hp E (h1 (by decide))
    refine Int.le_trans (Int.le_of_eq ?_) (Int.le_trans this (Int.le_of_eq ?_))
    · show Lam2 p E 1 * ((p : Int) ^ 1 * (p : Int)) = _; rw [Int.pow_succ (p : Int) 1, Int.pow_one]
    · show _ = _ * (if 1 = 0 then (1 : Int) else if 1 = 1 then (p : Int) + 7 else 2 * ((1 : Nat) : Int) + 4); rfl
  have h := loc_ge2 hp E e
  refine Int.le_trans (Int.le_of_eq ?_) (Int.le_trans h (Int.le_of_eq ?_))
  · show Lam2 p E e * ((p : Int) ^ e * (if e = 1 then (p : Int) else 1)) = _; rw [if_neg he1, Int.mul_one]
  · show _ = _ * (if e = 0 then (1 : Int) else if e = 1 then (p : Int) + 7 else 2 * (e : Int) + 4)
    rw [if_neg he0, if_neg he1, Int.mul_comm]

/-- The local double sum of `W_ρ` is `Λ`. -/
theorem loc2_eq (ρ M i : Nat) :
    loc2 (cW ρ M) i (FactorGraph.exp (ofNat M) i) =
      Lam2 (nthPrime i) (FactorGraph.exp (ofNat M) i) (FactorGraph.exp (ofNat ρ) i) := by
  unfold loc2 Lam2
  exact lsum_range_congr _ fun a _ => lsum_range_congr _ fun b _ => by
    show _ * (bLoc i a * _) * (bLoc i b * _) = _ * (bLoc 0 a * _ * (bLoc 0 b * _))
    rw [Int.mul_assoc]; rfl

theorem exp_Mρ {ρ : Nat} (hρ : 0 < ρ) (N i : Nat) :
    FactorGraph.exp (ofNat (Mρ ρ N)) i = if 0 < FactorGraph.exp (ofNat ρ) i then N + 1 else 0 := by
  show FactorGraph.exp (ofNat (eval (gOf ρ (expM (Sρ ρ) N)))) i = _
  rw [exp_ofNat_eval, exp_gOf]
  by_cases hi : i < ρ
  · rw [if_pos hi]; show (if decide (0 < FactorGraph.exp (ofNat ρ) i) = true then N + 1 else 0) = _
    by_cases h : 0 < FactorGraph.exp (ofNat ρ) i
    · rw [if_pos (decide_eq_true h), if_pos h]
    · rw [if_neg (fun h' => h (of_decide_eq_true h')), if_neg h]
  · rw [if_neg hi, ofNat_stage hρ i (by omega), if_neg (Nat.lt_irrefl 0)]

/-- **The product of the local bounds**: `∏ loc2 · ρ ∏ D ≤ Z₀² ∏ N`. -/
theorem loc_prod {ρ : Nat} (hρ : 0 < ρ) (N : Nat) :
    zprod (fun i => loc2 (cW ρ (Mρ ρ N)) i (FactorGraph.exp (ofNat (Mρ ρ N)) i)) (Mρ ρ N) *
      ((ρ : Int) * zprod (fun i => hDl (nthPrime i) (FactorGraph.exp (ofNat ρ) i)) (Mρ ρ N)) ≤
    (ZM (Mρ ρ N) * ZM (Mρ ρ N)) * zprod (fun i => hNl (nthPrime i) (FactorGraph.exp (ofNat ρ) i)) (Mρ ρ N) := by
  iset M := Mρ ρ N
  have hst : ∀ i, M ≤ i → FactorGraph.exp (ofNat ρ) i = 0 := fun i hi => by
    have := supp_lt_Mρ (N := N) hρ i
    by_cases h : 0 < FactorGraph.exp (ofNat ρ) i
    · exact absurd (this h) (by omega)
    · omega
  have hρv : (ρ : Int) = zprod (fun i => ((nthPrime i : Nat) : Int) ^ FactorGraph.exp (ofNat ρ) i) M := by
    have h1 := zprod_cast (fun i => nthPrime i ^ FactorGraph.exp (ofNat ρ) i) M
    push_cast at h1
    rw [h1, ← eval_eq (fun i hi => hst i hi), eval_ofNat ρ hρ]
  rw [hρv, ← zprod_mul, ← zprod_mul]
  show _ ≤ zprod (fun i => (4 * (nthPrime i : Int)) ^ FactorGraph.exp (ofNat M) i) M *
    zprod (fun i => (4 * (nthPrime i : Int)) ^ FactorGraph.exp (ofNat M) i) M * _
  rw [← zprod_mul, ← zprod_mul]
  refine zprod_le (fun i => ?_) (fun i => ?_) M
  · rw [loc2_eq]
    refine Int.mul_nonneg (Lam2_nonneg _ _ _) (Int.mul_nonneg (Int.pow_nonneg (Int.natCast_nonneg _)) ?_)
    show 0 ≤ (if _ then _ else _ : Int); split
    · exact Int.natCast_nonneg _
    · decide
  · rw [loc2_eq]
    have hp := nthPrime_two i
    refine loc_bd (Int.ofNat_le.mp hp) _ _ (fun h => ?_) (fun h => ?_)
    · rw [exp_Mρ hρ, if_neg (by omega)]
    · rw [exp_Mρ hρ, if_pos h]; omega

theorem zprod_pos' {f : Nat → Int} (h : ∀ i, 0 < f i) : ∀ n, 0 < zprod f n
  | 0 => show (0 : Int) < 1 by decide
  | n + 1 => Int.mul_pos (zprod_pos' h n) (h n)

theorem hDl_pos (i e : Nat) : 0 < hDl (nthPrime i) e := by
  show 0 < (if e = 1 then ((nthPrime i : Nat) : Int) else 1); split
  · have := nthPrime_two i; omega
  · decide

/-- `ρ ∏_{p ∣∣ ρ} p`, the denominator of the bound. -/
abbrev Dρ (ρ M : Nat) : Int := (ρ : Int) * zprod (fun i => hDl (nthPrime i) (FactorGraph.exp (ofNat ρ) i)) M

theorem Dρ_pos {ρ : Nat} (hρ : 0 < ρ) (M : Nat) : 0 < Dρ ρ M :=
  Int.mul_pos (by omega) (zprod_pos' (fun i => hDl_pos i _) M)

/-- **`W_ρ ≤ e^{ε log(N+1)} ∏_{p^e ∥ ρ} N_p(e) / (ρ ∏_{p ∥ ρ} p)`**, with `N_p(1) = p + 7`, `N_p(e) = 2e + 4`. -/
theorem W_le_loc (ρ : Nat) (hρ : 0 < ρ) {ε : Q} (hε0 : Q.Le 0 ε) (N : Nat) :
    R.Le (Wρ ρ (w0e ε) N) (R.exp (R.ofQ ε * R.lnat N) *
      R.ofQ ⟨zprod (fun i => hNl (nthPrime i) (FactorGraph.exp (ofNat ρ) i)) (Mρ ρ N), (Dρ ρ (Mρ ρ N)).toNat,
        by have := Dρ_pos hρ (Mρ ρ N); omega⟩) := by
  refine R.le_trans (W_le ρ hρ hε0 N) (R.mul_le_mul_left' (R.exp_nonneg _) (R.ofQ_le ?_))
  have hZ := ZM_pos (Mρ ρ N)
  have hD := Dρ_pos hρ (Mρ ρ N)
  have h := loc_prod hρ N
  unfold Q.Le
  show _ * (((Dρ ρ (Mρ ρ N)).toNat : Nat) : Int) ≤ _ * (((ZM (Mρ ρ N) * ZM (Mρ ρ N)).toNat : Nat) : Int)
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (Int.le_of_lt (Int.mul_pos hZ hZ)), Int.mul_comm _ (ZM _ * ZM _)]
  exact h

end Cx

end TDLean.Constructive
