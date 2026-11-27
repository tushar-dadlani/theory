/-
  TDLean.Constructive.CxLamMom -- **W1403b: the moment sums of a run, block by block** (move 21, step E7c-ii-7).

  The table check `Cx.tabOKL ps tab tol` of W1401 recomputes the 61 × 6 moment sums `Σ (2j+1)ᵏ v_j` over the
  1000 stored centre values inside one kernel evaluation, which needs about 8 GB above the base load. Here the
  sums are read from a stored table instead:
  * `Cx.lmRows ps k n`: the rows `k … k+n−1` of six moment sums; **`Cx.lmRows_append`**: the rows of `l₁ ++ l₂`
    are the sums of the rows (`Cx.momSK_append`), so a run is checked block by block, each block in its own
    declaration;
  * `Cx.pratCoefT`: the coefficient list of `P_b` from a stored table; **`Cx.pratCoef_eqT`**: it equals
    `Cx.pratCoefK ps` when the table is `lmRows ps 0 61`; **`Cx.tabOK_of_rows`**: so `Cx.tabOKT` on the table gives
    `Cx.tabOKL` on the run.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLamPoly

namespace TDLean.Constructive

open Q

namespace Cx

/-- The six moment sums of degree `k`. -/
def lmRow (ps : List PD) (k : Nat) : List Int :=
  [momSK k (fun p => p.2.1.1) ps, momSK k (fun p => p.2.1.2) ps, momSK k (fun p => p.2.2.1.1) ps,
    momSK k (fun p => p.2.2.1.2) ps, momSK k (fun p => p.2.2.2.1) ps, momSK k (fun p => p.2.2.2.2) ps]

/-- The rows of degrees `k … k + n − 1`. -/
def lmRows (ps : List PD) : Nat → Nat → List (List Int)
  | _, 0 => []
  | k, n + 1 => lmRow ps k :: lmRows ps (k + 1) n

def lmAddR : List Int → List Int → List Int
  | a :: s, b :: t => (a + b) :: lmAddR s t
  | _, _ => []

def lmAddRs : List (List Int) → List (List Int) → List (List Int)
  | r :: s, q :: t => lmAddR r q :: lmAddRs s t
  | _, _ => []

def lmEqR : List Int → List Int → Bool
  | [], [] => true
  | a :: s, b :: t => decide (a = b) && lmEqR s t
  | _, _ => false

def lmEqRs : List (List Int) → List (List Int) → Bool
  | [], [] => true
  | r :: s, q :: t => lmEqR r q && lmEqRs s t
  | _, _ => false

theorem eq_of_lmEqR : ∀ {r q : List Int}, lmEqR r q = true → r = q
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
    simp only [lmEqR, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, eq_of_lmEqR h.2]
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h

theorem eq_of_lmEqRs : ∀ {r q : List (List Int)}, lmEqRs r q = true → r = q
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
    simp only [lmEqRs, Bool.and_eq_true] at h
    rw [eq_of_lmEqR h.1, eq_of_lmEqRs h.2]
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h

theorem momSK_append (k : Nat) (f : PD → Int) : ∀ l₁ l₂ : List PD,
    momSK k f (l₁ ++ l₂) = momSK k f l₁ + momSK k f l₂
  | [], l₂ => by simp only [List.nil_append, momSK, Int.zero_add]
  | p :: ps, l₂ => by simp only [List.cons_append, momSK, momSK_append k f ps l₂, Int.add_assoc]

theorem lmRow_append (l₁ l₂ : List PD) (k : Nat) :
    lmRow (l₁ ++ l₂) k = lmAddR (lmRow l₁ k) (lmRow l₂ k) := by
  simp only [lmRow, momSK_append, lmAddR]

/-- **The rows of a concatenation are the sums of the rows.** -/
theorem lmRows_append (l₁ l₂ : List PD) : ∀ (n k : Nat),
    lmRows (l₁ ++ l₂) k n = lmAddRs (lmRows l₁ k n) (lmRows l₂ k n)
  | 0, _ => rfl
  | n + 1, k => by simp only [lmRows, lmRow_append, lmRows_append l₁ l₂ n (k + 1), lmAddRs]

/-- Entry `i` of row `k` of a stored table. -/
def lmGet : List (List Int) → Nat → List Int
  | [], _ => []
  | r :: _, 0 => r
  | _ :: s, k + 1 => lmGet s k

def lmGetI : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: s, i + 1 => lmGetI s i

def lmGR (MT : List (List Int)) (k i : Nat) : Int := lmGetI (lmGet MT k) i

theorem lmRows_get (ps : List PD) : ∀ (n k d : Nat), d < n → lmGet (lmRows ps k n) d = lmRow ps (k + d)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k, 0, _ => by simp only [lmRows, lmGet, Nat.add_zero]
  | n + 1, k, d + 1, h => by
    simp only [lmRows, lmGet]
    rw [lmRows_get ps n (k + 1) d (by omega), show k + 1 + d = k + (d + 1) by omega]

/-- The stored moments of degree `k` as complex rationals. -/
abbrev mqT0 (MT : List (List Int)) (k : Nat) : CQ := (momQK k (lmGR MT k 0), momQK k (lmGR MT k 1))
abbrev mqT1 (MT : List (List Int)) (k : Nat) : CQ := (momQK k (lmGR MT k 2), momQK k (lmGR MT k 3))
abbrev mqT2 (MT : List (List Int)) (k : Nat) : CQ := (momQK k (lmGR MT k 4), momQK k (lmGR MT k 5))

abbrev termPT (k : Nat) (MT : List (List Int)) : List CQ :=
  zerosP k (cx3 (tm (mq 1) k) kW2 kW3 (mqT0 MT k) (mqT1 MT k) (mqT2 MT k))

/-- **The coefficient list of `P_b` from a stored table.** -/
def pratCoefT (MT : List (List Int)) : Nat → List CQ
  | 0 => termPT 0 MT
  | K + 1 => addP (pratCoefT MT K) (termPT (K + 1) MT)

theorem termP_eqT {ps : List PD} {MT : List (List Int)} (h : lmRows ps 0 61 = MT) {k : Nat} (hk : k ≤ 60) :
    termPK k ps = termPT k MT := by
  have e : lmGet MT k = lmRow ps k := by rw [← h, lmRows_get ps 61 0 k (by omega), Nat.zero_add]
  simp only [termPK, termPT, mqK0, mqK1, mqK2, mqT0, mqT1, mqT2, lmGR, e, lmRow, lmGetI]

/-- **The stored table gives the same coefficient list.** -/
theorem pratCoef_eqT {ps : List PD} {MT : List (List Int)} (h : lmRows ps 0 61 = MT) :
    ∀ K, K ≤ 60 → pratCoefK ps K = pratCoefT MT K
  | 0, _ => by simp only [pratCoefK, pratCoefT, termP_eqT h (Nat.zero_le _)]
  | K + 1, hK => by
    simp only [pratCoefK, pratCoefT, pratCoef_eqT h K (by omega), termP_eqT h hK]

/-- The table check against a stored table of moment sums. -/
def tabOKT (MT : List (List Int)) (tab : List CQ) (tol : Q) : Bool :=
  decide (Q.Le (bndP rhoL (addP (pratCoefT MT 60) (negP tab))) tol)

/-- **The table check of a run from its stored moment sums.** -/
theorem tabOK_of_rows {ps : List PD} {MT : List (List Int)} {tab : List CQ} {tol : Q}
    (h : lmRows ps 0 61 = MT) (ht : tabOKT MT tab tol = true) : tabOKL ps tab tol = true := by
  unfold tabOKL
  unfold tabOKT at ht
  rw [pratCoef_eqT h 60 (Nat.le_refl _)]
  exact ht

end Cx

end TDLean.Constructive
