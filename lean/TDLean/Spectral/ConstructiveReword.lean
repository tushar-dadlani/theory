/-
  TDLean.Spectral.ConstructiveReword -- constructive counterparts (step 2 of
  `docs/constructive/README.md`) of the three non-analytic Spectral rows whose *statement* is
  classical:
  * `CEisensteinSupp2.toQA_ompow`: the statement lives in mathlib's
    `QuadraticAlgebra ℤ (-1) (-1)`, whose ring structure comes through
    `Int.instNormedCommRing`. The counterpart `ompow_eq_epow` states the same identity in the
    repository's choice-free `Eis` (`ompow k = eom ^ (k mod 3)`, with `epow`); transporting it
    along `toQA` gives the original (`toQA_ompow_of_epow`, with choice).
  * `four_fundamental_forces.has_mass_gap_min` (every never-zero `s : ℕ → ℕ` attains its
    minimum) **is equivalent to LPO**: `has_mass_gap_min_of_lpo` and
    `has_mass_gap_min_implies_lpo`.
  * `CZeroFree.bounded_has_max` (a bounded predicate on `ℕ` holding at `0` has a largest
    element) holds for decidable predicates (`bounded_has_max_dec`) and its universal form
    implies excluded middle (`bounded_has_max_implies_em`).
  The other Spectral rows of the list are analytic (ℝ/ℂ, `limsup`, `sInf`, Hadamard products)
  and need step 8/10 work first; they are listed in `docs/constructive/step2_C.tsv`.
-/
import TDLean.Spectral.CEisensteinSupp2
import TDLean.Spectral.four_fundamental_forces

set_option linter.unusedDecidableInType false

namespace TDLean.Spectral.ConstructiveReword

/-! ## `toQA_ompow` -/

section Eisenstein

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinSupp2
open TDLean.Spectral.CEisensteinResidue (epow toQA_epow)

private theorem ompow_eq_epow_aux (r : ℤ) (h0 : 0 ≤ r) (h1 : r < 3) :
    (if r = 0 then eone else if r = 1 then eom else emul eom eom) = epow eom r.toNat := by
  match r, h0, h1 with
  | .ofNat 0, _, _ => rfl
  | .ofNat 1, _, _ => rfl
  | .ofNat 2, _, _ => rfl
  | .ofNat (n + 3), _, h1 => exact absurd h1 (Int.not_lt.2 (Int.ofNat_le.2 (Nat.le_add_left 3 n)))

/-- Counterpart of `toQA_ompow` (explicit-data: in the choice-free `Eis`). -/
theorem ompow_eq_epow (k : ℤ) : ompow k = epow eom (k % 3).toNat :=
  ompow_eq_epow_aux (k % 3) (Int.emod_nonneg k (by decide)) (Int.emod_lt_of_pos k (by decide))

/-- The counterpart implies the original (through `toQA` into mathlib's
  `QuadraticAlgebra`, so with choice). -/
theorem toQA_ompow_of_epow (k : ℤ) :
    toQA (ompow k) = QuadraticAlgebra.omega ^ (k % 3).toNat := by
  rw [ompow_eq_epow, toQA_epow, toQA_eom]

end Eisenstein

/-! ## `has_mass_gap_min` is LPO -/

section MassGap

open TDLean.Spectral.four_fundamental_forces (has_mass_gap)

/-- The limited principle of omniscience. -/
def LPO : Prop := ∀ f : ℕ → Bool, (∃ n, f n = true) ∨ ∀ n, f n = false

private theorem min_below_or_above (lpo : LPO) (s : ℕ → ℕ) :
    ∀ k, (∃ n, s n ≤ k ∧ ∀ m, s n ≤ s m) ∨ ∀ m, k < s m
  | 0 => by
    rcases lpo fun n => decide (s n ≤ 0) with ⟨n, hn⟩ | h
    · have h0 : s n ≤ 0 := of_decide_eq_true hn
      exact Or.inl ⟨n, h0, fun m => Nat.le_trans h0 (Nat.zero_le _)⟩
    · exact Or.inr fun m => Nat.lt_of_not_le (of_decide_eq_false (h m))
  | k + 1 => by
    rcases min_below_or_above lpo s k with ⟨n, hn, hmin⟩ | hall
    · exact Or.inl ⟨n, Nat.le_succ_of_le hn, hmin⟩
    · rcases lpo fun n => decide (s n ≤ k + 1) with ⟨n, hn⟩ | h
      · have h0 : s n ≤ k + 1 := of_decide_eq_true hn
        exact Or.inl ⟨n, h0, fun m => Nat.le_trans h0 (Nat.succ_le_of_lt (hall m))⟩
      · exact Or.inr fun m => Nat.lt_of_not_le (of_decide_eq_false (h m))

/-- Counterpart of `has_mass_gap_min` (principle-hyp: LPO). -/
theorem has_mass_gap_min_of_lpo (lpo : LPO) (s : ℕ → ℕ) (h : ∀ n, s n ≠ 0) :
    ∃ n₀, has_mass_gap s (s n₀) ∧ ∀ κ, has_mass_gap s κ → κ ≤ s n₀ := by
  rcases min_below_or_above lpo s (s 0) with ⟨n₀, -, hmin⟩ | hall
  · exact ⟨n₀, ⟨Nat.pos_of_ne_zero (h n₀), hmin⟩, fun κ hκ => hκ.2 n₀⟩
  · exact absurd (hall 0) (Nat.lt_irrefl _)

/-- **The principle is necessary**: `has_mass_gap_min` for every sequence implies LPO
  (take `s n := 1` if `f n`, else `2`). -/
theorem has_mass_gap_min_implies_lpo
    (H : ∀ s : ℕ → ℕ, (∀ n, s n ≠ 0) →
      ∃ n₀, has_mass_gap s (s n₀) ∧ ∀ κ, has_mass_gap s κ → κ ≤ s n₀) : LPO := by
  intro f
  obtain ⟨n₀, ⟨-, hmin⟩, -⟩ := H (fun n => cond (f n) 1 2) fun n => by
    change cond (f n) 1 2 ≠ 0
    cases f n <;> exact Nat.succ_ne_zero _
  cases h₀ : f n₀ with
  | true => exact Or.inl ⟨n₀, h₀⟩
  | false =>
    refine Or.inr fun n => ?_
    have hn : cond (f n) 1 2 ≥ cond (f n₀) 1 2 := hmin n
    rw [h₀] at hn
    cases hf : f n with
    | false => rfl
    | true => rw [hf] at hn; exact absurd hn (by decide)

end MassGap

/-! ## `bounded_has_max` -/

private theorem bounded_max_aux (P : ℕ → Prop) [DecidablePred P] (H0 : P 0) :
    ∀ N, ∃ m, m ≤ N ∧ P m ∧ ∀ k, k ≤ N → P k → k ≤ m
  | 0 => ⟨0, Nat.le_refl 0, H0, fun _ hk _ => hk⟩
  | N + 1 =>
    if hN : P (N + 1) then ⟨N + 1, Nat.le_refl _, hN, fun _ hk _ => hk⟩ else
      let ⟨m, hm, hPm, hmax⟩ := bounded_max_aux P H0 N
      ⟨m, Nat.le_succ_of_le hm, hPm, fun k hk hPk =>
        (Nat.lt_or_eq_of_le hk).elim (fun hlt => hmax k (Nat.le_of_lt_succ hlt) hPk)
          fun e => absurd (e ▸ hPk) hN⟩

/-- Counterpart of `CZeroFree.bounded_has_max` (dec-hyp). -/
theorem bounded_has_max_dec (P : ℕ → Prop) [DecidablePred P] (N : ℕ) (H0 : P 0)
    (Hbd : ∀ n, P n → n ≤ N) : ∃ m, P m ∧ ∀ k, P k → k ≤ m :=
  let ⟨m, _, hPm, hmax⟩ := bounded_max_aux P H0 N
  ⟨m, hPm, fun k hk => hmax k (Hbd k hk) hk⟩

/-- **The hypothesis is necessary**: `bounded_has_max` for all predicates gives excluded middle
  (`P n := n = 0 ∨ (n = 1 ∧ R)`, `N := 1`). -/
theorem bounded_has_max_implies_em
    (H : ∀ (P : ℕ → Prop) (N : ℕ), P 0 → (∀ n, P n → n ≤ N) → ∃ m, P m ∧ ∀ k, P k → k ≤ m)
    (R : Prop) : R ∨ ¬ R := by
  have hbd : ∀ n, (n = 0 ∨ (n = 1 ∧ R)) → n ≤ 1 := fun n h =>
    h.elim (fun e => e ▸ Nat.zero_le 1) fun h => h.1 ▸ Nat.le_refl 1
  obtain ⟨m, hm, hmax⟩ := H (fun n => n = 0 ∨ (n = 1 ∧ R)) 1 (Or.inl rfl) hbd
  match m, hm, hbd m hm with
  | 0, _, _ => exact Or.inr fun hR => absurd (hmax 1 (Or.inr ⟨rfl, hR⟩)) (by decide)
  | 1, hm, _ => exact hm.elim (fun e => absurd e (by decide)) fun h => Or.inl h.2
  | n + 2, _, hle => exact absurd (Nat.le_of_succ_le_succ hle) (Nat.not_succ_le_zero n)

end TDLean.Spectral.ConstructiveReword
