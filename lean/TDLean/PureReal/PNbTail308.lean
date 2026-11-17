/-
  TDLean.PureReal.PNbTail308 -- **H466: the tail correction, algebraic part, with no axioms at all** (move 9 of
  `docs/rh_status.md`).

  The classical proof of `N_m = tr A_m − (q − 1) Σ_{1 ≤ k, 2k < m} tr A_{m−2k}` has two parts. Let `C_m = tr A_m`
  (closed non-backtracking walks), `P_m = N_m` (closed tailless ones) and `E_m = C_m − P_m` (closed ones whose last
  step is the reverse of the first).
  * Peeling (combinatorial, **not formalised yet**): removing the first and last step of a walk counted by
    `E_{m+2}` leaves a closed non-backtracking walk of length `m` at the neighbour `a`; it extends in `q − 1` ways if
    it is tailless and in `q` ways if not, so `E_{m+2} = (q−1)·P_m + q·E_m = (q−1)·C_m + E_m` (`m ≥ 1`), with
    `E₁ = E₂ = 0`. Stated as `NB.PeelRec`.
  * **`NB.tail_alg`** (proved): from `C = P + E`, `E₁ = E₂ = 0` and the peeling recursion,
    `P_m + (q−1)·ts C m = C_m` for every `m ≥ 1`, where `NB.ts C m = Σ_{1 ≤ k, 2k < m} C_{m−2k}`.
  * **`NB.tail_of_peel`**: for a good graph, if `PeelRec` holds for `C = Σ_x walkC m x x` and `P = trB` then
    `trB N m + (q−1)·ts C m = C m` for all `m ≥ 1`; and `C m` is `trAL N q m` (`NB.trAL_eq`, `NB.aPair_walk`).

  Guards: every declaration "does not depend on any axioms".
-/
import TDLean.PureReal.PNbLink308

set_option autoImplicit false

namespace TDLean.PureReal

namespace NB

/-- `Σ_{1 ≤ k, 2k < m} C_{m−2k}`. -/
def ts (C : Nat → Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | m + 3 => C (m + 1) + ts C (m + 1)

/-- The peeling recursion (with `C = P + E`). -/
def PeelRec (C P : Nat → Nat) (q : Nat) : Prop :=
  ∃ E : Nat → Nat, (∀ m, C m = P m + E m) ∧ E 1 = 0 ∧ E 2 = 0 ∧ ∀ m, 1 ≤ m → E (m + 2) = (q - 1) * C m + E m

theorem tail_aux (C P E : Nat → Nat) (q : Nat) (hC : ∀ m, C m = P m + E m)
    (hrec : ∀ m, 1 ≤ m → E (m + 2) = (q - 1) * C m + E m) : ∀ m, 1 ≤ m → E m = (q - 1) * ts C m →
      E (m + 2) = (q - 1) * ts C (m + 2) := by
  intro m hm h
  rw [hrec m hm, h]
  cases m with
  | zero => exact absurd hm (Nat.not_succ_le_zero 0)
  | succ m =>
    show (q - 1) * C (m + 1) + (q - 1) * ts C (m + 1) = (q - 1) * (C (m + 1) + ts C (m + 1))
    nring

/-- **The algebraic half of the tail correction.** -/
theorem tail_alg (C P : Nat → Nat) (q : Nat) (h : PeelRec C P q) : ∀ m, 1 ≤ m → P m + (q - 1) * ts C m = C m := by
  obtain ⟨E, hC, h1, h2, hrec⟩ := h
  have hE : ∀ m, 1 ≤ m → E m = (q - 1) * ts C m := by
    intro m hm
    induction m using Nat.strongRecOn with
    | _ m ih =>
      match m, hm with
      | 1, _ => rw [h1]; show 0 = (q - 1) * 0; nring
      | 2, _ => rw [h2]; show 0 = (q - 1) * 0; nring
      | k + 3, _ =>
        exact tail_aux C P E q hC hrec (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
          (ih (k + 1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _)) (Nat.succ_le_succ (Nat.zero_le k)))
  intro m hm
  rw [← hE m hm, ← hC m]

/-- The closed non-backtracking walks of length `m`. -/
def closedC (N : List (List Nat)) (m : Nat) : Nat := nsumF (fun x => walkC N m x x) N.length

/-- **The tail correction from the peeling recursion.** -/
theorem tail_of_peel {N : List (List Nat)} {q : Nat} (h : PeelRec (closedC N) (trB N) q) (m : Nat) (hm : 1 ≤ m) :
    trB N m + (q - 1) * ts (closedC N) m = closedC N m :=
  tail_alg _ _ q h m hm

/-- `closedC` is the list-computed `tr A_m`. -/
theorem closedC_trAL {N : List (List Nat)} {q : Nat} (hG : Good N q) (m : Nat) : closedC N m = trAL N q m := by
  unfold closedC trAL
  rw [trN_eq, (aPair_len N q m).1]
  exact diagSum_eq.nsumF_congr fun t ht => ((aPair_walk hG m).1 t ht t).symm

end NB

end TDLean.PureReal
