/-
  TDLean.PureReal.PNbTailThm308 -- **H469: the general tail correction for N_m, with no axioms at all**
  (move 9 of `docs/rh_status.md`): `N_m = tr A_m − (q−1)·Σ_{1≤k, 2k<m} tr A_{m−2k}` for every simple regular graph.

  * **`NB.tail_thm`**: for `Good N q`, `NoLoop N` and `q ≥ 1`, for every `m ≥ 1`,
    `trB N m + (q − 1)·ts (closedC N) m = closedC N m` — `N_m = tr(Bᵐ)` (closed non-backtracking tailless walks)
    plus `(q−1)` times the tail sum equals the closed non-backtracking walks `tr A_m`.
  * **`NB.tail_thm_trAL`**: the same with `tr A_m = trAL N q m` and the sum written as `NB.tailSum`
    (**`NB.tailSum_ts`**: `tailSum N q m m = ts (trAL N q) m`), i.e. **`NB.tailId_all`**: `TailId N q M` for every
    `M`, and **`NB.tailThm`**: every graph passing `goodChk`, `noLoopChk` with `q ≥ 1` satisfies it.
  * **`NB.tailConj_false`**: the earlier statement `NB.TailConj` (without no-loops / `q ≥ 1`) is false: the one-vertex
    graph with a loop, `[[0]]`, `q = 0`, passes `goodChk` but `N₁ = 0 ≠ 1 = tr A₁`.
  * `NB.tail_thm_trNb`: in `Z`, `ofNat (trB N m) + (q−1)·ofNat(ts …) = trNb N q n m` (the trace of `NB.nbA`).

  Guards: every declaration "does not depend on any axioms".
-/
import TDLean.PureReal.PNbDartLink308

set_option autoImplicit false

namespace TDLean.PureReal

namespace NB

/-- `N_m` is the tailless count for `m ≥ 1`. -/
theorem trB_Pv' {N : List (List Nat)} {q : Nat} (hG : Good N q) : ∀ m, 1 ≤ m → trB N m = Pv' N m
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | k + 1, _ => trB_Pv hG k

/-- **The tail correction**: `N_m + (q−1)·Σ_{1≤k,2k<m} C_{m−2k} = C_m` with `C_m = tr A_m` (closed walks). -/
theorem tail_thm {N : List (List Nat)} {q : Nat} (hG : Good N q) (hL : NoLoop N) (hq : 1 ≤ q) (m : Nat)
    (hm : 1 ≤ m) : trB N m + (q - 1) * ts (closedC N) m = closedC N m := by
  rw [trB_Pv' hG m hm]; exact tail_vertex hG hL hq m hm

/-! ## `ts` and `tailSum` -/

/-- `Σ_{1 ≤ k ≤ K, 2k < m} C_{m−2k}`, accumulated as in `NB.tailSum`. -/
def tsK (C : Nat → Nat) (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => tsK C m k + (match Nat.blt (2 * (k + 1)) m with
    | true => C (m - 2 * (k + 1))
    | false => 0)

theorem tailSum_tsK (N : List (List Nat)) (q m : Nat) : ∀ K, tailSum N q m K = tsK (trAL N q) m K
  | 0 => rfl
  | K + 1 => by
    show tailSum N q m K + _ = tsK (trAL N q) m K + _
    rw [tailSum_tsK N q m K]; rfl

theorem blt_false {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases e : Nat.blt a b with
  | false => rfl
  | true => exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true e) h) (Nat.lt_irrefl a)

theorem tsK_stable (C : Nat → Nat) (m : Nat) : ∀ j K, m ≤ 2 * (K + 1) → tsK C m (K + j) = tsK C m K
  | 0, _, _ => rfl
  | j + 1, K, h => by
    show tsK C m (K + j) + (match Nat.blt (2 * (K + j + 1)) m with | true => _ | false => 0) = _
    rw [blt_false (Nat.le_trans h (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.le_add_right K j)))),
      tsK_stable C m j K h]; rfl

theorem tsK_shift (C : Nat → Nat) (m : Nat) : ∀ K, tsK C (m + 2) (K + 1) =
    (match Nat.blt 0 m with | true => C m | false => 0) + tsK C m K
  | 0 => by
    show 0 + (match Nat.blt 2 (m + 2) with | true => C (m + 2 - 2) | false => 0) = _ + 0
    show 0 + (match Nat.blt 0 m with | true => C (m + 2 - 2) | false => 0) = _ + 0
    rw [show m + 2 - 2 = m from Nat.succ_sub_succ (m + 1) 1 |>.trans (Nat.succ_sub_succ m 0)]
    exact Nat.add_comm _ _
  | K + 1 => by
    show tsK C (m + 2) (K + 1) + (match Nat.blt (2 * (K + 1) + 2) (m + 2) with
      | true => C (m + 2 - (2 * (K + 1) + 2)) | false => 0) =
      _ + (tsK C m K + (match Nat.blt (2 * (K + 1)) m with | true => C (m - 2 * (K + 1)) | false => 0))
    rw [tsK_shift C m K, show m + 2 - (2 * (K + 1) + 2) = m - 2 * (K + 1) from
      (Nat.succ_sub_succ (m + 1) (2 * (K + 1) + 1)).trans (Nat.succ_sub_succ m (2 * (K + 1)))]
    show _ + tsK C m K + (match Nat.blt (2 * (K + 1)) m with | true => C (m - 2 * (K + 1)) | false => 0) = _
    rw [Nat.add_assoc]

theorem tsK_ts (C : Nat → Nat) (m : Nat) : tsK C m m = ts C m := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    match m, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | k + 3, ih =>
      show tsK C (k + 1 + 2) (k + 2 + 1) = C (k + 1) + ts C (k + 1)
      rw [tsK_shift C (k + 1) (k + 2)]
      show C (k + 1) + tsK C (k + 1) (k + 1 + 1) = C (k + 1) + ts C (k + 1)
      rw [tsK_stable C (k + 1) 1 (k + 1) nring_le, ih (k + 1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.le_succ _))]
where
  nring_le : ∀ {k : Nat}, k + 1 ≤ 2 * (k + 1 + 1) := fun {k} =>
    Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_add_left (k + 1 + 1) (k + 1 + 1))
      (Nat.le_of_eq (show (k + 1 + 1) + (k + 1 + 1) = 2 * (k + 1 + 1) by nring)))

/-- **`tailSum N q m m = ts (trAL N q) m`.** -/
theorem tailSum_ts (N : List (List Nat)) (q m : Nat) : tailSum N q m m = ts (trAL N q) m := by
  rw [tailSum_tsK, tsK_ts]

theorem ts_congr {C D : Nat → Nat} (h : ∀ j, C j = D j) : ∀ m, ts C m = ts D m
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | m + 3 => by show C (m + 1) + ts C (m + 1) = D (m + 1) + ts D (m + 1); rw [h, ts_congr h (m + 1)]

/-- **The tail correction with `tr A_m` from the vertex recursion.** -/
theorem tail_thm_trAL {N : List (List Nat)} {q : Nat} (hG : Good N q) (hL : NoLoop N) (hq : 1 ≤ q) (m : Nat)
    (hm : 1 ≤ m) : trB N m + (q - 1) * tailSum N q m m = trAL N q m := by
  rw [tailSum_ts, ← closedC_trAL hG m, ← ts_congr (fun j => closedC_trAL hG j) m]
  exact tail_thm hG hL hq m hm

theorem tailId_all {N : List (List Nat)} {q : Nat} (hG : Good N q) (hL : NoLoop N) (hq : 1 ≤ q) (M : Nat) :
    TailId N q M := fun m hm _ => tail_thm_trAL hG hL hq m hm

/-- **The corrected conjecture, proved**: every graph passing `goodChk` and `noLoopChk`, with `q ≥ 1`. -/
theorem tailThm (N : List (List Nat)) (q : Nat) (hg : goodChk N q = true) (hl : noLoopChk N = true) (hq : 1 ≤ q)
    (M : Nat) : TailId N q M :=
  tailId_all (goodChk_sound hg) (noLoopChk_sound hl) hq M

/-- **`NB.TailConj` as stated (without no-loops and `q ≥ 1`) is false.** -/
theorem tailConj_false : ¬ TailConj := fun h => by
  have h1 := h [[0]] 0 (by decide) 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl)
  exact absurd h1 (by decide)

/-- The tail correction in `Z`, against the trace of the function form `NB.nbA`. -/
theorem tail_thm_trNb {N : List (List Nat)} {q : Nat} (hG : Good N q) (hL : NoLoop N) (hq : 1 ≤ q) (m : Nat)
    (hm : 1 ≤ m) : Z.Eqv (Z.ofNat (trB N m) + Z.ofNat (q - 1) * Z.ofNat (tailSum N q m m)) (trNb N q N.length m) := by
  refine Z.eqv_trans ?_ (trAL_eq hG m)
  rw [← tail_thm_trAL hG hL hq m hm]
  exact Z.eqv_symm (Z.eqv_trans (Z.ofNat_add _ _) (Z.add_respects (Z.eqv_refl _) (Z.ofNat_mul _ _)))

end NB

end TDLean.PureReal
