/-
  TDLean.Millennium.Bogomolny -- the instanton bound `YangMills.v` axiomatizes, pointwise.

  ORACLE: millennium-problems/YangMills.v (self_dual_action, ClassicalMassGap,
          YangMills_quantum_bridge)

  `YangMills.v` posits gauge fields, the action, the topological charge and self-duality as
  uninterpreted `Parameter`s, then `Axiom self_dual_action : IsSelfDual A → S(A) = 8π²|Q(A)|` and
  `Axiom YangMills_quantum_bridge : (∃ A, IsSelfDual A ∧ Q A ≠ 0) → QuantumMassGap`. The second is
  the mass-gap problem posited (circular, and vacuous on uninterpreted symbols); `8π²` is the
  action of the BPST instanton at unit coupling, not a mass gap (classical Yang–Mills is
  massless). The faithful mass-gap statement is `TDLean.Millennium.YangMills.HasMassGap`.

  **The honest core, absent in Rocq: the Bogomolny inequality, pointwise.** For a 2-form `F` on ℝ⁴
  (six components `F₀₁, F₀₂, F₀₃, F₂₃, F₃₁, F₁₂`) with Hodge star `⋆`, `|⟨F, ⋆F⟩| ≤ ‖F‖²`, with
  equality exactly for self-dual or anti-self-dual `F`, since `‖F‖² ∓ ⟨F, ⋆F⟩ = ½‖F ∓ ⋆F‖²`.
  Integrated (with a Lie-algebra index summed) this is `S(A) ≥ 8π²|k|`, with equality iff `A` is
  (anti-)self-dual; the integration and the Chern–Weil identification of `∫⟨F, ⋆F⟩` with `8π²k`
  are not formalized here.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace TDLean.Millennium.Bogomolny

open Finset

/-- The Hodge star on `Λ²ℝ⁴ ≅ ℝ⁶` in the basis `F₀₁, F₀₂, F₀₃, F₂₃, F₃₁, F₁₂`: it swaps
  `F₀ᵢ ↔ F_jk`. -/
def hstar (F : Fin 6 → ℝ) : Fin 6 → ℝ := ![F 3, F 4, F 5, F 0, F 1, F 2]

theorem hstar_hstar (F : Fin 6 → ℝ) : hstar (hstar F) = F := by
  funext i; fin_cases i <;> rfl

/-- `⟨F, ⋆F⟩ = 2(F₀₁F₂₃ + F₀₂F₃₁ + F₀₃F₁₂)`, the topological-charge density. -/
theorem inner_hstar (F : Fin 6 → ℝ) :
    ∑ i, F i * hstar F i = 2 * (F 0 * F 3 + F 1 * F 4 + F 2 * F 5) := by
  simp [Fin.sum_univ_six, hstar]; ring

theorem sum_sq (F : Fin 6 → ℝ) :
    ∑ i, F i ^ 2 = F 0 ^ 2 + F 1 ^ 2 + F 2 ^ 2 + F 3 ^ 2 + F 4 ^ 2 + F 5 ^ 2 := by
  simp [Fin.sum_univ_six]

/-- ORACLE: YangMills.v : self_dual_action -- the pointwise **Bogomolny inequality**
  `|⟨F, ⋆F⟩| ≤ ‖F‖²` (the integrand of `S ≥ 8π²|k|`). -/
theorem bogomolny (F : Fin 6 → ℝ) : |∑ i, F i * hstar F i| ≤ ∑ i, F i ^ 2 := by
  rw [inner_hstar, sum_sq, abs_le]
  constructor <;> nlinarith [sq_nonneg (F 0 + F 3), sq_nonneg (F 1 + F 4), sq_nonneg (F 2 + F 5),
    sq_nonneg (F 0 - F 3), sq_nonneg (F 1 - F 4), sq_nonneg (F 2 - F 5)]

/-- Equality in the Bogomolny bound holds exactly for self-dual or anti-self-dual `F`. -/
theorem bogomolny_eq (F : Fin 6 → ℝ) :
    |∑ i, F i * hstar F i| = ∑ i, F i ^ 2 ↔ hstar F = F ∨ hstar F = -F := by
  rw [inner_hstar, sum_sq]
  constructor
  · intro h
    rcases abs_eq (by positivity) |>.1 h with h' | h'
    · left
      have h0 : (F 0 - F 3) ^ 2 + (F 1 - F 4) ^ 2 + (F 2 - F 5) ^ 2 = 0 := by nlinarith
      have a : F 0 = F 3 := by
        nlinarith [sq_nonneg (F 0 - F 3), sq_nonneg (F 1 - F 4), sq_nonneg (F 2 - F 5)]
      have b : F 1 = F 4 := by
        nlinarith [sq_nonneg (F 0 - F 3), sq_nonneg (F 1 - F 4), sq_nonneg (F 2 - F 5)]
      have c : F 2 = F 5 := by
        nlinarith [sq_nonneg (F 0 - F 3), sq_nonneg (F 1 - F 4), sq_nonneg (F 2 - F 5)]
      funext i; fin_cases i <;> simp [hstar, a, b, c]
    · right
      have h0 : (F 0 + F 3) ^ 2 + (F 1 + F 4) ^ 2 + (F 2 + F 5) ^ 2 = 0 := by nlinarith
      have a : F 3 = -F 0 := by
        nlinarith [sq_nonneg (F 0 + F 3), sq_nonneg (F 1 + F 4), sq_nonneg (F 2 + F 5)]
      have b : F 4 = -F 1 := by
        nlinarith [sq_nonneg (F 0 + F 3), sq_nonneg (F 1 + F 4), sq_nonneg (F 2 + F 5)]
      have c : F 5 = -F 2 := by
        nlinarith [sq_nonneg (F 0 + F 3), sq_nonneg (F 1 + F 4), sq_nonneg (F 2 + F 5)]
      funext i; fin_cases i <;> simp [hstar, a, b, c]
  · rintro (h | h)
    · have a := congrFun h 0; have b := congrFun h 1; have c := congrFun h 2
      simp [hstar] at a b c
      have hnn : 0 ≤ 2 * (F 0 * F 0 + F 1 * F 1 + F 2 * F 2) := by
        nlinarith [mul_self_nonneg (F 0), mul_self_nonneg (F 1), mul_self_nonneg (F 2)]
      rw [a, b, c, abs_of_nonneg hnn]; ring
    · have a := congrFun h 0; have b := congrFun h 1; have c := congrFun h 2
      simp [hstar] at a b c
      rw [a, b, c]
      rw [show 2 * (F 0 * -F 0 + F 1 * -F 1 + F 2 * -F 2) = -(2 * (F 0 ^ 2 + F 1 ^ 2 + F 2 ^ 2))
        by ring, abs_neg, abs_of_nonneg (by positivity)]
      ring

end TDLean.Millennium.Bogomolny
