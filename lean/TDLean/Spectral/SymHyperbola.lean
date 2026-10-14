/-
  TDLean.Spectral.SymHyperbola

  ORACLE: spectral-theory/SymHyperbola.v

  WHAT IS PROVED. Exact finite rearrangements; no asymptotics.
  * `div_complement_inv`: `n = k d` with `d, k ≥ 1` gives `n / (n / d) = d`;
  * `divisors_involution`: for `n ≥ 1` the divisor list is a permutation of its image under
    `d ↦ n / d`;
  * `dsum_involution`: `Σ_{d∣n} F(d, n/d) = Σ_{d∣n} F(n/d, d)`;
  * `hyperbola_swap_sym`: the Fubini swap over `{(d, m) : d m ≤ N}`,
    `Σ_{d≤N} Σ_{m≤N/d} F(d, m) = Σ_{m≤N} Σ_{d≤N/m} F(d, m)`, every `F : ℕ → ℕ → ℝ`,
    every `N`.
  All 4 Rocq results ported.

  MATHLIB IDENTIFICATIONS. `divisors_involution` is the list form of
  `Nat.sum_div_divisors` (the involution `d ↦ n/d` of `Nat.divisors n`); the Finset forms are
  `dsum_involution_finset` and `hyperbola_swap_sym_finset` (the latter is `Finset.sum_comm'`
  on the lattice points under the hyperbola, `sum_comm_hyperbola` proves it that way directly,
  independently of the divisor route).

  FINDINGS. All true as stated. `dsum_involution` holds also at `n = 0` (both sides empty);
  `hyperbola_swap_sym` needs no hypothesis. The header's application ("turns
  `Σ_d μ(d)/d Σ_{m≤N/d} b(m)` into `Σ_m b(m) Σ_{d≤N/m} μ(d)/d`, making the Selberg defect
  sum
  O(1)") is not carried out here: no Möbius-sum bound (`|Σ_{d≤x} μ(d)/d| ≤ 1` or any other)
  appears in this file, so it adds nothing analytic toward `SelbergRForm.SelbergSummatory`.
  Rocq "Axiom-clean"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SelbergSum

namespace TDLean.Spectral.SymHyperbola

open Finset
open TDLean.Spectral.RealMobius (Rls Rls_ext Rls_perm Rls_divisors)
open TDLean.Spectral.VonMangoldtGlobal (divisors in_divisors divisors_nodup)
open TDLean.Spectral.MuLog (Rls_map)
open TDLean.Spectral.SelbergSum (hyperbola_swap Rls_seq)

/-- ORACLE: spectral-theory/SymHyperbola.v : div_complement_inv. -/
theorem div_complement_inv (n d k : ℕ) (hd : 1 ≤ d) (_hk : 1 ≤ k) (hn : n = k * d) :
    n / (n / d) = d := by
  subst hn
  rw [Nat.mul_div_cancel k (by omega), Nat.mul_comm, Nat.mul_div_cancel d (by omega)]

/-- ORACLE: spectral-theory/SymHyperbola.v : divisors_involution. -/
theorem divisors_involution (n : ℕ) (hn : 1 ≤ n) :
    (divisors n).Perm ((divisors n).map fun d => n / d) := by
  have key : ∀ d ∈ divisors n, n / d ∈ divisors n ∧ n / (n / d) = d := by
    intro d hd
    obtain ⟨⟨hd1, hdn⟩, k, hk⟩ := (in_divisors n d).1 hd
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at hk; omega
      · exact h
    have hq : n / d = k := by rw [hk, Nat.mul_div_cancel_left k (by omega)]
    refine ⟨(in_divisors n _).2 ⟨⟨by omega, ?_⟩, ⟨d, ?_⟩⟩, ?_⟩
    · rw [hq, hk]; exact Nat.le_mul_of_pos_left k (by omega)
    · rw [hq, hk, Nat.mul_comm]
    · exact div_complement_inv n d k hd1 hk1 (by rw [hk, Nat.mul_comm])
  refine (List.perm_ext_iff_of_nodup (divisors_nodup n) ?_).2 fun a => ?_
  · exact List.Nodup.map_on (fun x hx y hy h => by
      rw [← (key x hx).2, ← (key y hy).2, h]) (divisors_nodup n)
  · rw [List.mem_map]
    constructor
    · intro ha; exact ⟨n / a, (key a ha).1, (key a ha).2⟩
    · rintro ⟨d, hd, rfl⟩; exact (key d hd).1

/-- ORACLE: spectral-theory/SymHyperbola.v : dsum_involution.
    `Σ_{d∣n} F(d, n/d) = Σ_{d∣n} F(n/d, d)`. -/
theorem dsum_involution (F : ℕ → ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    Rls (divisors n) (fun d => F d (n / d)) = Rls (divisors n) (fun d => F (n / d) d) := by
  rw [Rls_perm _ _ _ (divisors_involution n hn), Rls_map]
  refine Rls_ext _ _ _ fun e he => ?_
  obtain ⟨⟨he1, -⟩, k, hk⟩ := (in_divisors n e).1 he
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hk; omega
    · exact h
  rw [div_complement_inv n e k he1 hk1 (by rw [hk, Nat.mul_comm])]

/-- mathlib form of `dsum_involution`, every `n` (`Nat.sum_div_divisors`). -/
theorem dsum_involution_finset (F : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ d ∈ n.divisors, F d (n / d) = ∑ d ∈ n.divisors, F (n / d) d := by
  rw [← Nat.sum_div_divisors n (fun e => F (n / e) e)]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (Nat.mem_divisors.1 hd).2]

/-- ORACLE: spectral-theory/SymHyperbola.v : hyperbola_swap_sym.
    `Σ_{d≤N} Σ_{m≤N/d} F(d, m) = Σ_{m≤N} Σ_{d≤N/m} F(d, m)`. -/
theorem hyperbola_swap_sym (F : ℕ → ℕ → ℝ) (N : ℕ) :
    Rls (List.range' 1 N) (fun d => Rls (List.range' 1 (N / d)) (fun m => F d m))
      = Rls (List.range' 1 N) (fun m => Rls (List.range' 1 (N / m)) (fun d => F d m)) := by
  rw [← hyperbola_swap F N, ← hyperbola_swap (fun a b => F b a) N]
  refine Rls_ext _ _ _ fun n hn => ?_
  rw [List.mem_range'_1] at hn
  exact dsum_involution F n (by omega)

/-- Finset form of `hyperbola_swap_sym`. -/
theorem hyperbola_swap_sym_finset (F : ℕ → ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), F d m
      = ∑ m ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / m), F d m := by
  have h := hyperbola_swap_sym F N
  simp only [Rls_seq] at h
  exact h

/-- The same swap directly as `Finset.sum_comm'`: `m ≤ N/d ↔ d m ≤ N ↔ d ≤ N/m`. -/
theorem sum_comm_hyperbola (F : ℕ → ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N / d), F d m
      = ∑ m ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / m), F d m := by
  refine sum_comm' fun d m => ?_
  simp only [mem_Icc]
  constructor
  · rintro ⟨⟨hd1, -⟩, hm1, hm⟩
    have h1 : m * d ≤ N := (Nat.le_div_iff_mul_le (by omega)).1 hm
    refine ⟨⟨hd1, (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; exact h1)⟩,
      hm1, ?_⟩
    exact le_trans (Nat.le_mul_of_pos_right m (by omega)) h1
  · rintro ⟨⟨hd1, hd⟩, hm1, -⟩
    have h1 : d * m ≤ N := (Nat.le_div_iff_mul_le (by omega)).1 hd
    refine ⟨⟨hd1, le_trans (Nat.le_mul_of_pos_right d (by omega)) h1⟩, hm1, ?_⟩
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; exact h1)

end TDLean.Spectral.SymHyperbola
