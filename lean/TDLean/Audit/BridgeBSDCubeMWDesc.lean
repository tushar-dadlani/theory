import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The descent theorem with a multiplicative height (classical)

**`fg_of_descent`**: an abelian group `A` is finitely generated if there are
* a finite set `T` with `A = T + 3A` (`∀ P, ∃ R ∈ T, P + R ∈ 3A`),
* a height `H : A → ℕ` with finitely many elements of height `≤ B` for every `B`,
* for each `R ∈ T` a constant with `H(P + R) ≤ C_R · H(P)²`,
* a constant with `H(Q)⁹ ≤ C · H(3Q)`.

Proof (Silverman–Tate III.2, AEC VIII.3): the elements of height `≤ B := C · max C_R + 1` together
with `T` generate, by strong induction on `H(P)`: for `H(P) > B` write `P + R = 3Q`, then
`H(Q)⁹ ≤ C · C_R · H(P)² < H(P)⁹`, so `H(Q) < H(P)`.

Classical tier.
-/

namespace TDLean.Audit.BridgeBSDCubeMW

theorem fg_of_descent {A : Type*} [AddCommGroup A] (H : A → ℕ) (T : Set A) (hT : T.Finite)
    (hcov : ∀ P : A, ∃ R ∈ T, ∃ Q : A, P + R = Q + Q + Q)
    (hfin : ∀ B : ℕ, {P : A | H P ≤ B}.Finite)
    (hadd : ∀ R ∈ T, ∃ C : ℕ, ∀ P : A, H (P + R) ≤ C * H P ^ 2)
    (htrip : ∃ C : ℕ, ∀ Q : A, H Q ^ 9 ≤ C * H (Q + Q + Q)) : AddGroup.FG A := by
  obtain ⟨Ct, hCt⟩ := htrip
  choose! CR hCR using hadd
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℕ, ∀ R ∈ T, CR R ≤ C0 := by
    obtain ⟨C0, hC0⟩ := (hT.image CR).bddAbove
    exact ⟨C0, fun R hR => hC0 ⟨R, hR, rfl⟩⟩
  set B := Ct * C0 + 1
  set G := AddSubgroup.closure ({P | H P ≤ B} ∪ T)
  have key : ∀ n, ∀ P, H P ≤ n → P ∈ G := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro P hP
      by_cases hB : H P ≤ B
      · exact AddSubgroup.subset_closure (Or.inl hB)
      push_neg at hB
      obtain ⟨R, hR, Q, hQ⟩ := hcov P
      have h1 : H Q ^ 9 ≤ Ct * C0 * H P ^ 2 := by
        calc H Q ^ 9 ≤ Ct * H (Q + Q + Q) := hCt Q
          _ = Ct * H (P + R) := by rw [hQ]
          _ ≤ Ct * (CR R * H P ^ 2) := Nat.mul_le_mul_left _ (hCR R hR P)
          _ ≤ Ct * (C0 * H P ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hC0 R hR))
          _ = Ct * C0 * H P ^ 2 := by ring
      have hlt : H Q < H P := by
        by_contra hge
        push_neg at hge
        have h2 : Ct * C0 * H P ^ 2 < H P ^ 9 := by
          have hpos : 0 < H P ^ 2 := Nat.pow_pos (by omega)
          calc Ct * C0 * H P ^ 2 < H P * H P ^ 2 := mul_lt_mul_of_pos_right (by omega) hpos
            _ ≤ H P ^ 7 * H P ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
            _ = H P ^ 9 := by ring
        have h3 : H P ^ 9 ≤ H Q ^ 9 := Nat.pow_le_pow_left hge 9
        omega
      have hQG : Q ∈ G := ih (H Q) (by omega) Q le_rfl
      have hRG : R ∈ G := AddSubgroup.subset_closure (Or.inr hR)
      have hPQ : P = Q + Q + Q - R := by rw [← hQ]; abel
      rw [hPQ]
      exact G.sub_mem (G.add_mem (G.add_mem hQG hQG) hQG) hRG
  refine ⟨⟨((hfin B).union hT).toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset, eq_top_iff]
  intro P _
  exact key _ P le_rfl

end TDLean.Audit.BridgeBSDCubeMW

/-- info: 'TDLean.Audit.BridgeBSDCubeMW.fg_of_descent' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeMW.fg_of_descent
