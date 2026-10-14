/-
  TDLean.Spectral.DirichletVonMangoldt -- `∏_{d ∣ n} exp Λ(d) = n`, for every `n ≥ 1`.

  ORACLE: spectral-theory/DirichletVonMangoldt.v

  What the Rocq file proves (5 results). It defines, computably, `vexp n` (the base prime of
  `n` if `n` is a prime power, else `1`) via a fuelled `strip` and a `least_factor` search,
  `vmprod n = ∏_{d ∈ divisors n} vexp d`, and the Boolean check `vm_check N` (`vmprod n = n`
  for `1 ≤ n ≤ N`). Results: four sample evaluations (`vexp_8`, `vexp_12`, `vexp_1`,
  `vmprod_12`) and `vonmangoldt_upto : vm_check 100 = true`, by reflection.

  So the Coq file's headline identity `∏_{d∣n} vexp d = n` is only CHECKED for `n ≤ 100`
  (the header says so). Here it is proved for all `n` (`vmprod_eq`, `vm_check_all`), and
  `vonmangoldt_upto` is derived from it rather than by evaluation.

  mathlib identifications.
  * `vexp_eq_exp_vonMangoldt : (vexp n : ℝ) = Real.exp (Λ n)` for EVERY `n : ℕ` (including
    `0`, `1`), so `vexp = exp ∘ Λ` exactly as the Coq comment claims.
  * `vexp_eq : vexp n = if IsPrimePow n then n.minFac else 1`; behind it
    `least_factor_eq_minFac` (`2 ≤ n`) and `strip_eq_one_iff` (`strip` reaches `1` iff `n` is
    a power of `p`, given enough fuel).
  * `vmprod_eq` is then `exp` of mathlib's `ArithmeticFunction.vonMangoldt_sum`
    (`Σ_{d∣n} Λ d = log n`); `Totient.divisors` has `toFinset = Nat.divisors`.

  Findings. The Coq statements are true. `vonmangoldt_upto` is a finite check while the
  file's title states the general identity; the general identity is true and proved here.
  The Coq `strip`/`least_factor` fuel (`n`) suffices. No `Admitted`.

  AXIOMS: `vexp_*`/`vmprod_12` samples by `decide`/`rfl`; the rest
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Totient
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.IsPrimePow

namespace TDLean.Spectral.DirichletVonMangoldt

open Finset ArithmeticFunction

/-- Coq `strip fuel n p`: divide `n` by `p` while `p ∣ n` (at most `fuel` times). -/
def strip : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => n
  | f + 1, n, p => if n % p = 0 then strip f (n / p) p else n

/-- Coq `least_factor n`: the first `d ∈ [2, n]` dividing `n`, else `n`. -/
def least_factor (n : ℕ) : ℕ :=
  match (List.range' 2 (n - 1)).find? (fun d => n % d == 0) with
  | some d => d
  | none => n

/-- Coq `vexp n`: `p` if `n` is a power of its least factor `p`, else `1`. -/
def vexp (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else
    let p := least_factor n
    if strip n n p = 1 then p else 1

/-- Coq `prodf l f = ∏_{k ∈ l} f k`. -/
def prodf (l : List ℕ) (f : ℕ → ℕ) : ℕ := (l.map f).prod

/-- Coq `vmprod n = ∏_{d ∣ n} vexp d` (over the repository's divisor list). -/
def vmprod (n : ℕ) : ℕ := prodf (Totient.divisors n) vexp

/-- Coq `vm_check N`: `vmprod n = n` for all `1 ≤ n ≤ N`. -/
def vm_check (N : ℕ) : Bool := (List.range' 1 N).all fun n => vmprod n == n

/-- ORACLE: spectral-theory/DirichletVonMangoldt.v : vexp_8. -/
theorem vexp_8 : vexp 8 = 2 := by decide

/-- ORACLE: spectral-theory/DirichletVonMangoldt.v : vexp_12. -/
theorem vexp_12 : vexp 12 = 1 := by decide

/-- ORACLE: spectral-theory/DirichletVonMangoldt.v : vexp_1. -/
theorem vexp_1 : vexp 1 = 1 := by decide

/-- ORACLE: spectral-theory/DirichletVonMangoldt.v : vmprod_12. -/
theorem vmprod_12 : vmprod 12 = 12 := by decide

/-! ### The general identity -/

/-- With enough fuel, `strip` reaches `1` exactly on the powers of `p`. -/
theorem strip_eq_one_iff (p : ℕ) (hp : 2 ≤ p) :
    ∀ fuel n, 1 ≤ n → n ≤ fuel → (strip fuel n p = 1 ↔ ∃ k, n = p ^ k) := by
  intro fuel
  induction fuel with
  | zero => intro n h1 h2; omega
  | succ f ih =>
    intro n h1 h2
    simp only [strip]
    split_ifs with hmod
    · have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hpn : p ≤ n := Nat.le_of_dvd (by omega) hdvd
      have hq1 : 1 ≤ n / p := (Nat.one_le_div_iff (by omega)).2 hpn
      have hqn : n / p < n := Nat.div_lt_self (by omega) (by omega)
      rw [ih (n / p) hq1 (by omega)]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, by rw [pow_succ, ← hk, Nat.div_mul_cancel hdvd]⟩
      · rintro ⟨k, rfl⟩
        rcases k with _ | k
        · simp at hpn; omega
        · exact ⟨k, by rw [pow_succ, Nat.mul_div_cancel _ (by omega)]⟩
    · constructor
      · intro h; exact ⟨0, by simpa using h⟩
      · rintro ⟨k, rfl⟩
        rcases k with _ | k
        · simp
        · exact absurd (Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by omega))) hmod

/-- `least_factor n = n.minFac` for `n ≥ 2`. -/
theorem least_factor_eq_minFac (n : ℕ) (hn : 2 ≤ n) : least_factor n = n.minFac := by
  set m := n.minFac with hm
  have hm2 : 2 ≤ m := (Nat.minFac_prime (by omega)).two_le
  have hmn : m ≤ n := Nat.minFac_le (by omega)
  have hsplit : List.range' 2 (n - 1) =
      List.range' 2 (m - 2) ++ m :: List.range' (m + 1) (n - m) := by
    have h := @List.range'_append_1 2 (m - 2) (n - m + 1)
    rw [show 2 + (m - 2) = m by omega, show m - 2 + (n - m + 1) = n - 1 by omega] at h
    rw [← List.range'_succ, h]
  have hfind : (List.range' 2 (n - 1)).find? (fun d => n % d == 0) = some m := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨by simpa using Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n), _, _, hsplit, ?_⟩
    intro a ha
    rw [List.mem_range'_1] at ha
    have : ¬ a ∣ n := fun h => by
      have := Nat.minFac_le_of_dvd (by omega) h; omega
    simpa [Nat.dvd_iff_mod_eq_zero] using this
  simp [least_factor, hfind]

/-- `vexp n = n.minFac` on prime powers and `1` otherwise. -/
theorem vexp_eq (n : ℕ) : vexp n = if IsPrimePow n then n.minFac else 1 := by
  unfold vexp
  by_cases hn : n ≤ 1
  · have : ¬ IsPrimePow n := fun h => by have := h.one_lt; omega
    simp [hn, this]
  · simp only [hn, if_false]
    rw [least_factor_eq_minFac n (by omega)]
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have key := strip_eq_one_iff _ hp.two_le n n (by omega) le_rfl
    have hiff : (∃ k, n = n.minFac ^ k) ↔ IsPrimePow n := by
      constructor
      · rintro ⟨k, hk⟩
        rcases k with _ | k
        · simp at hk; omega
        · rw [hk]; exact (Nat.minFac_prime (by omega)).isPrimePow.pow (by omega)
      · rintro ⟨p, k, hpr, hk, rfl⟩
        rw [(Nat.prime_iff.2 hpr).pow_minFac hk.ne']
        exact ⟨k, rfl⟩
    by_cases hpp : IsPrimePow n
    · rw [if_pos (key.2 (hiff.2 hpp)), if_pos hpp]
    · rw [if_neg (fun h => hpp (hiff.1 (key.1 h))), if_neg hpp]

/-- **Identification.** `vexp = exp ∘ Λ`, for every `n`. -/
theorem vexp_eq_exp_vonMangoldt (n : ℕ) : (vexp n : ℝ) = Real.exp (Λ n) := by
  rw [vexp_eq, vonMangoldt_apply]
  split_ifs with h
  · rw [Real.exp_log (by exact_mod_cast (Nat.minFac_pos n))]
  · simp

/-- `vmprod n = ∏_{d ∈ n.divisors} vexp d`. -/
theorem vmprod_eq_prod_divisors (n : ℕ) : vmprod n = ∏ d ∈ n.divisors, vexp d := by
  rw [vmprod, prodf, ← Totient.divisors_toFinset, List.prod_toFinset _ (Totient.divisors_nodup n)]

/-- **The multiplicative von Mangoldt identity**, for every `n ≥ 1`:
    `∏_{d ∣ n} vexp d = n` (the exponential of `Σ_{d∣n} Λ d = log n`). -/
theorem vmprod_eq (n : ℕ) (hn : 1 ≤ n) : vmprod n = n := by
  have : (vmprod n : ℝ) = n := by
    rw [vmprod_eq_prod_divisors, Nat.cast_prod]
    simp only [vexp_eq_exp_vonMangoldt]
    rw [← Real.exp_sum, vonMangoldt_sum, Real.exp_log (by exact_mod_cast hn)]
  exact_mod_cast this

/-- The check `vm_check N` succeeds for every `N`. -/
theorem vm_check_all (N : ℕ) : vm_check N = true := by
  simp only [vm_check, List.all_eq_true, List.mem_range'_1, beq_iff_eq]
  intro n hn; exact vmprod_eq n hn.1

/-- ORACLE: spectral-theory/DirichletVonMangoldt.v : vonmangoldt_upto.
    `∏_{d∣n} vexp d = n` for `1 ≤ n ≤ 100` — a finite instance of `vmprod_eq`,
    derived from the general identity rather than by evaluation. -/
theorem vonmangoldt_upto : vm_check 100 = true := vm_check_all 100

end TDLean.Spectral.DirichletVonMangoldt
