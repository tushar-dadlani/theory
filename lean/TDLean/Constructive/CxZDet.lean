/-
  TDLean.Constructive.CxZDet -- **exact determinants of integer-polynomial matrices, and the matrices of a graph**
  (Move 9; W846).

  * `ldet M f k cs`: the determinant of the submatrix of `M : Nat → Nat → List Int` (entries integer polynomials,
    coefficient lists) with rows `k, k+1, …` and columns `cs`, by **Laplace (cofactor) expansion along the first row**,
    recursively; zero entries are skipped. `zpDet M n = ldet M n 0 [0, …, n−1]` is `det M`. It is computable, and the
    kernel evaluates it (`decide +kernel`) for sparse matrices of moderate size.
  * Graphs use the format of the PureReal track (`Ram.adjRows`): a list `N` of neighbour lists. For a simple graph:
    `gAdj N i j` (adjacency), `gDarts N` (directed edges `(i, j)`, `j ∈ N[i]`), and the **non-backtracking (Hashimoto)
    edge matrix** `gB N a b = 1` iff dart `a = (i, j)` is followed by dart `b = (j, k)` with `k ≠ i`.
  * The polynomial matrices `xI − A` (`charM`, giving `χ_A`), `I − Au + qu²I` (`ibM`) and `I − uB` (`iBM`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZPoly

namespace TDLean.Constructive

open Q

namespace Cx

/-- One Laplace row: `Σ_{c ∈ cols} ± M k c · D(cols ∖ c)`, signs alternating along the remaining columns. -/
def ldRow (M : Nat → Nat → List Int) (k : Nat) (D : List Nat → List Int) : List Nat → List Nat → Bool → List Int
  | _, [], _ => []
  | pre, c :: post, s =>
    if zpZero (M k c) then ldRow M k D (pre ++ [c]) post (!s)
    else zpAdd (zpMul (if s then M k c else zpNeg (M k c)) (D (pre ++ post))) (ldRow M k D (pre ++ [c]) post (!s))

/-- **Laplace expansion** of the minor with rows `k, …, k+f−1` and columns `cs`. -/
def ldet (M : Nat → Nat → List Int) : Nat → Nat → List Nat → List Int
  | 0, _, _ => [1]
  | f + 1, k, cs => ldRow M k (ldet M f (k + 1)) [] cs true

/-- `det M` for an `n × n` matrix. -/
def zpDet (M : Nat → Nat → List Int) (n : Nat) : List Int := ldet M n 0 (List.range n)

/-- A constant polynomial, `[]` for `0`. -/
def zdC (c : Int) : List Int := if c == 0 then [] else [c]

/-- `a + b·u`, `[]` when both vanish. -/
def zdL (a b : Int) : List Int := if b == 0 then zdC a else [a, b]

/-! ## Graphs (neighbour lists) -/

/-- Adjacency: the number of times `j` occurs in `N[i]`. -/
def gAdj (N : List (List Nat)) (i j : Nat) : Int := ((N.getD i []).count j : Nat)

/-- The darts (directed edges). -/
def gDarts (N : List (List Nat)) : List (Nat × Nat) :=
  (List.range N.length).flatMap fun i => (N.getD i []).map fun j => (i, j)

/-- **The non-backtracking edge matrix**: dart `(i, j)` → dart `(j', k)` iff `j' = j` and `k ≠ i`. -/
def gBm (D : List (Nat × Nat)) (a b : Nat) : Int :=
  let d1 := D.getD a (0, 0)
  let d2 := D.getD b (0, 0)
  if d1.2 == d2.1 && !(d2.2 == d1.1) then 1 else 0

/-- `xI − A`. -/
def charM (N : List (List Nat)) (i j : Nat) : List Int :=
  if i == j then [-gAdj N i i, 1] else zdC (-gAdj N i j)

/-- `I − Au + qu²I`. -/
def ibM (N : List (List Nat)) (q : Int) (i j : Nat) : List Int :=
  if i == j then [1, -gAdj N i i, q] else zdL 0 (-gAdj N i j)

/-- `I − uB` on a given dart list. -/
def iBM (D : List (Nat × Nat)) (a b : Nat) : List Int := zdL (if a == b then 1 else 0) (-gBm D a b)

/-- The characteristic polynomial `χ_A(x) = det(xI − A)`. -/
def charPoly (N : List (List Nat)) : List Int := zpDet (charM N) N.length

/-- `det(I − Au + qu²I)`. -/
def ibDet (N : List (List Nat)) (q : Int) : List Int := zpDet (ibM N q) N.length

/-- `det(I − uB)`, the reciprocal of the Ihara zeta (Hashimoto's determinant form). -/
def iBDet (N : List (List Nat)) : List Int := zpDet (iBM (gDarts N)) (gDarts N).length

/-! ## `K₄` -/

/-- The complete graph `K₄` (3-regular, `q = 2`, `|E| = 6`, `r = |E| − |V| = 2`). -/
def gK4 : List (List Nat) := [[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]]

theorem k4_char : charPoly gK4 = [-3, -8, -6, 0, 1] := by decide +kernel

end Cx

end TDLean.Constructive
