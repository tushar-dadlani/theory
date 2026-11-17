/-
  TDLean.PureReal.PNbDart308 -- **the non-backtracking edge matrix `B` and the tail correction
  `N_m = tr A_m − (q − 1) Σ_{1 ≤ k < m/2} tr A_{m−2k}`, checked by the kernel**, with no axioms at all (H463).

  * `NB.dartS N`: the darts `(i, j)`, `j ∈ N(i)`, in order, each with its successor list (darts `(j, k)`, `k ≠ i`);
    this is `B` (port of the Constructive `Cx.gNB`).
  * `NB.trB N m` = `tr(Bᵐ)` = the number of closed non-backtracking tailless walks of length `m` (computed by list
    matrix products); `NB.trAL N q m` = `tr A_m` computed by the vertex recursion `A_{m+1} = A·A_m − q·A_{m−1}` on list
    matrices (natural numbers: the entries are walk counts, `NB.nbA_walk`).
  * **`NB.TailId N q M`**: for `1 ≤ m ≤ M`, `N_m + (q − 1)·Σ_{1 ≤ k, 2k < m} tr A_{m−2k} = tr A_m`; `NB.tailChk` decides
    it. **Checked**: `k4_tail` (`K₄`, `m ≤ 16`), `pet_tail` (Petersen, `m ≤ 16`), `pal13_tail` (`P₁₃`, `m ≤ 12`).
    The identity for all `m` and all `(q+1)`-regular graphs is the classical tail correction; its general proof is
    not formalised here (stated as `NB.TailConj`).

  Guards: every declaration "does not depend on any axioms".
-/
import TDLean.PureReal.PNbPoly308
import TDLean.PureReal.PRamPaley

set_option autoImplicit false

namespace TDLean.PureReal

namespace NB

open Ram (countN getRow)

/-! ## Darts and `B` -/

/-- Darts out of `j` (indices `off + p`) whose head is not `i`. -/
def succL (off i : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | k :: ks, p => match Nat.beq k i with
    | true => succL off i ks (p + 1)
    | false => (off + p) :: succL off i ks (p + 1)

/-- Index of the first dart out of `j`. -/
def dOff (N : List (List Nat)) : Nat → Nat
  | 0 => 0
  | j + 1 => dOff N j + (getRow N j).length

def dartsFrom (N : List (List Nat)) (i : Nat) : List Nat → List (List Nat)
  | [] => []
  | j :: js => succL (dOff N j) i (getRow N j) 0 :: dartsFrom N i js

def dartsAll (N : List (List Nat)) : Nat → Nat → List (List Nat)
  | _, 0 => []
  | i, n + 1 => dartsFrom N i (getRow N i) ++ dartsAll N (i + 1) n

/-- **The non-backtracking matrix `B`** as successor lists over the darts. -/
def dartS (N : List (List Nat)) : List (List Nat) := dartsAll N 0 N.length

/-! ## List matrices over `Nat` -/

def rowN (X : List (List Nat)) (k : Nat) : List Nat := (X.drop k).headD []

def nadd : List Nat → List Nat → List Nat
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: nadd p q

def nscale (c : Nat) : List Nat → List Nat
  | [] => []
  | a :: p => (c * a) :: nscale c p

def nsub : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a - b) :: nsub p q

def vsumN : List (List Nat) → List Nat
  | [] => []
  | v :: vs => nadd v (vsumN vs)

/-- `S·X` for `S` given by successor (or neighbour) lists. -/
def mulS (S : List (List Nat)) (X : List (List Nat)) : List (List Nat) :=
  S.map fun ks => vsumN (ks.map fun k => rowN X k)

def unitN (c : Nat) : Nat → List Nat
  | 0 => [c]
  | i + 1 => 0 :: unitN c i

def idN (n : Nat) : List (List Nat) := (List.range n).map (unitN 1)

def diagSum (X : List (List Nat)) : Nat → Nat → Nat
  | _, 0 => 0
  | i, n + 1 => ((rowN X i).drop i).headD 0 + diagSum X (i + 1) n

def trN (X : List (List Nat)) : Nat := diagSum X 0 X.length

/-- `Bᵐ`. -/
def bPow (S : List (List Nat)) : Nat → List (List Nat)
  | 0 => idN S.length
  | m + 1 => mulS S (bPow S m)

/-- **`N_m = tr(Bᵐ)`**, the closed non-backtracking tailless walks of length `m`. -/
def trB (N : List (List Nat)) (m : Nat) : Nat := trN (bPow (dartS N) m)

/-- The pair `(A_m, A_{m+1})` by the vertex recursion (on natural numbers). -/
def aPair (N : List (List Nat)) (q : Nat) : Nat → List (List Nat) × List (List Nat)
  | 0 => (idN N.length, mulS N (idN N.length))
  | 1 => (mulS N (idN N.length),
      ((mulS N (mulS N (idN N.length))).zip ((List.range N.length).map (unitN (q + 1)))).map fun r => nsub r.1 r.2)
  | m + 2 =>
    let P := aPair N q (m + 1)
    (P.2, ((mulS N P.2).zip (P.1.map (nscale q))).map fun r => nsub r.1 r.2)

/-- `tr A_m` from the vertex recursion. -/
def trAL (N : List (List Nat)) (q m : Nat) : Nat := trN (aPair N q m).1

/-- `Σ_{1 ≤ k, 2k < m} tr A_{m−2k}`. -/
def tailSum (N : List (List Nat)) (q m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => tailSum N q m k + (match Nat.blt (2 * (k + 1)) m with
    | true => trAL N q (m - 2 * (k + 1))
    | false => 0)

/-- **The tail-correction identity** for `1 ≤ m ≤ M`: `N_m + (q−1)·Σ_{1≤k<m/2} tr A_{m−2k} = tr A_m`. -/
def TailId (N : List (List Nat)) (q M : Nat) : Prop :=
  ∀ m, 1 ≤ m → m ≤ M → trB N m + (q - 1) * tailSum N q m m = trAL N q m

/-- The general statement (classical; not proved here). -/
def TailConj : Prop := ∀ (N : List (List Nat)) (q : Nat), goodChk N q = true → TailId N q 1000000

def tailChkAux (N : List (List Nat)) (q : Nat) : Nat → Bool
  | 0 => true
  | m + 1 => tailChkAux N q m && Nat.beq (trB N (m + 1) + (q - 1) * tailSum N q (m + 1) (m + 1)) (trAL N q (m + 1))

/-- The decidable check of `TailId N q M`. -/
def tailChk (N : List (List Nat)) (q M : Nat) : Bool := tailChkAux N q M

theorem tailChk_sound {N : List (List Nat)} {q : Nat} : ∀ {M : Nat}, tailChk N q M = true → TailId N q M
  | 0, _, m, h1, h2 => absurd (Nat.le_trans h1 h2) (Nat.not_succ_le_zero 0)
  | M + 1, h, m, h1, h2 => by
    have hh := Ram.band h
    cases Nat.lt_or_ge m (M + 1) with
    | inl hlt => exact tailChk_sound (M := M) hh.1 m h1 (Nat.le_of_lt_succ hlt)
    | inr hge =>
      have e : m = M + 1 := Nat.le_antisymm h2 hge
      rw [e]; exact Nat.eq_of_beq_eq_true hh.2

/-! ## Instances -/

def gK4 : List (List Nat) := [[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]]

def gPet : List (List Nat) :=
  [[1, 4, 5], [0, 2, 6], [1, 3, 7], [2, 4, 8], [3, 0, 9], [0, 7, 8], [1, 8, 9], [2, 9, 5], [3, 5, 6], [4, 6, 7]]

theorem k4_good : goodChk gK4 2 = true := by decide +kernel
theorem pet_good : goodChk gPet 2 = true := by decide +kernel
theorem pal13_good : goodChk (Ram.paley 13) 5 = true := by decide +kernel

theorem k4_tail : TailId gK4 2 16 := tailChk_sound (by decide +kernel)
theorem pet_tail : TailId gPet 2 16 := tailChk_sound (by decide +kernel)
theorem pal13_tail : TailId (Ram.paley 13) 5 12 := tailChk_sound (by decide +kernel)

end NB

end TDLean.PureReal
