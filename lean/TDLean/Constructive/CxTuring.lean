/-
  TDLean.Constructive.CxTuring -- **Turing's method: the definitions and the discrete lemma** (W595).

  Turing's method decides the zero count `N(g_n)` at a Gram point `g_n` (`θ(g_n) = nπ`, `CxThetaRS`) from the sign changes
  of `Z(t)` alone, without the argument of `ζ` on a horizontal line (the top side of the counting rectangle, `count_formula`,
  whose cost is `t² log t`). Backlund's formula reads `N(g_j) = j + 1 + S(g_j)` with `S(g_j) ∈ ℤ` the **Gram excess**
  (`Cx.gramS`). Turing's theorem (Turing 1953, Lehman 1970, Trudgian 2011) bounds `∫_{g_m}^{g_n} S(t) dt` by
  `TB = 2.30 + 0.128 log(g_n/2π)`; with `S(t) ≥ S(g_j) − (θ(t)/π − j)` on `[g_j, g_{j+1}]` and `∫ (θ(t)/π − j) ≤ ½ Δ_j` this
  gives the **discrete Turing inequality** `Σ_j (2 S(g_{m+j}) − 1) Δ_j ≤ 2 TB` (`Cx.TuringUpper`) and its mirror
  `−2 TB ≤ Σ_j (2 S(g_{m+j}) + 1) Δ_j` (`Cx.TuringLower`). **Turing's lemma** (`Cx.turing_upper`, `Cx.turing_lower`,
  `Cx.turing_exact`): if the `K` Gram intervals after `g_n` contain `K` further zeros (`N(g_{n+j}) ≥ N(g_n) + j`), the
  inequality holds, and `Σ Δ_j > 2 TB`, then `N(g_n) ≤ n + 1`; symmetrically for the `K` intervals before `g_n`; both give
  `N(g_n) = n + 1` exactly. The counts, gaps and the bound are integers (gaps and `2 TB` in a common unit), so the lemma is
  pure integer arithmetic; the analytic input -- Turing's bound on `∫ S`, hence the two inequalities -- is **left as the
  hypothesis** here (it is the next analytic target, Littlewood's lemma on the rectangle), and the counts `N(g_j)` are to
  be read as the winding numbers of `ξ` (`xiCount`), with `N(g_{n+j}) ≥ N(g_n) + j` from `j` disjoint sign brackets
  (`CxZeroBrackets`) through the argument principle.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThetaRS

namespace TDLean.Constructive

namespace Cx

/-- **The Gram excess** `S(g_j) = N(g_j) − (j + 1)` of a count function `N` on Gram indices. -/
def gramS (N : Nat → Int) (j : Nat) : Int := N j - ((j : Int) + 1)

/-- `Σ_{j < K} gap j`. -/
def sumGap (gap : Nat → Nat) : Nat → Nat
  | 0 => 0
  | K + 1 => sumGap gap K + gap K

/-- `Σ_{j < K} (2 S(g_{m+j}) + c) · gap j`. -/
def turSum (N : Nat → Int) (gap : Nat → Nat) (m : Nat) (c : Int) : Nat → Int
  | 0 => 0
  | K + 1 => turSum N gap m c K + (2 * gramS N (m + K) + c) * (gap K : Int)

/-- **Turing's discrete inequality (upper)**: `Σ_{j<K} (2 S(g_{m+j}) − 1) Δ_j ≤ 2 TB`. -/
def TuringUpper (N : Nat → Int) (gap : Nat → Nat) (m K : Nat) (TB2 : Nat) : Prop := turSum N gap m (-1) K ≤ (TB2 : Int)

/-- **Turing's discrete inequality (lower)**: `−2 TB ≤ Σ_{j<K} (2 S(g_{m+j}) + 1) Δ_j`. -/
def TuringLower (N : Nat → Int) (gap : Nat → Nat) (m K : Nat) (TB2 : Nat) : Prop := -(TB2 : Int) ≤ turSum N gap m 1 K

/-- If `S(g_{m+j}) ≥ 1` for `j < K` then `Σ (2S − 1) Δ ≥ Σ Δ`. -/
theorem turSum_ge {N : Nat → Int} {gap : Nat → Nat} {m : Nat} :
    ∀ K, (∀ j, j < K → 1 ≤ gramS N (m + j)) → (sumGap gap K : Int) ≤ turSum N gap m (-1) K
  | 0, _ => by show ((0 : Nat) : Int) ≤ (0 : Int); decide
  | K + 1, h => by
    have ih := turSum_ge (gap := gap) K fun j hj => h j (Nat.lt_succ_of_lt hj)
    have hK := h K (Nat.lt_succ_self K)
    have hg : (gap K : Int) ≤ (2 * gramS N (m + K) + -1) * (gap K : Int) := by
      have h1 : (1 : Int) ≤ 2 * gramS N (m + K) + -1 := by omega
      have h2 : (0 : Int) ≤ (gap K : Int) := Int.natCast_nonneg _
      have := Int.mul_le_mul_of_nonneg_right h1 h2
      omega
    show ((sumGap gap K + gap K : Nat) : Int) ≤ turSum N gap m (-1) K + (2 * gramS N (m + K) + -1) * (gap K : Int)
    omega

/-- If `S(g_{m+j}) ≤ −1` for `j < K` then `Σ (2S + 1) Δ ≤ −Σ Δ`. -/
theorem turSum_le {N : Nat → Int} {gap : Nat → Nat} {m : Nat} :
    ∀ K, (∀ j, j < K → gramS N (m + j) ≤ -1) → turSum N gap m 1 K ≤ -(sumGap gap K : Int)
  | 0, _ => by show (0 : Int) ≤ -((0 : Nat) : Int); decide
  | K + 1, h => by
    have ih := turSum_le (gap := gap) K fun j hj => h j (Nat.lt_succ_of_lt hj)
    have hK := h K (Nat.lt_succ_self K)
    have hg : (2 * gramS N (m + K) + 1) * (gap K : Int) ≤ -(gap K : Int) := by
      have h1 : 2 * gramS N (m + K) + 1 ≤ (-1 : Int) := by omega
      have h2 : (0 : Int) ≤ (gap K : Int) := Int.natCast_nonneg _
      have := Int.mul_le_mul_of_nonneg_right h1 h2
      omega
    show turSum N gap m 1 K + (2 * gramS N (m + K) + 1) * (gap K : Int) ≤ -((sumGap gap K + gap K : Nat) : Int)
    omega

/-- **Turing's lemma, upper half**: `K` further zeros in the `K` Gram intervals after `g_n` (`N(g_{n+j}) ≥ N(g_n) + j`),
  the upper inequality, and `Σ Δ_j > 2 TB` give `N(g_n) ≤ n + 1`. -/
theorem turing_upper {N : Nat → Int} {gap : Nat → Nat} {n K TB2 : Nat}
    (hz : ∀ j, j < K → N n + (j : Int) ≤ N (n + j)) (hT : TuringUpper N gap n K TB2)
    (hgap : TB2 < sumGap gap K) : N n ≤ (n : Int) + 1 := by
  have key : ¬ ((n : Int) + 2 ≤ N n) := fun h => by
    have hS : ∀ j, j < K → 1 ≤ gramS N (n + j) := fun j hj => by
      have := hz j hj
      unfold gramS
      omega
    have := turSum_ge (gap := gap) K hS
    unfold TuringUpper at hT
    omega
  omega

/-- **Turing's lemma, lower half**: `K` zeros in the `K` Gram intervals before `g_n` (`N(g_{n−K+j}) + (K − j) ≤ N(g_n)`),
  the lower inequality on `[g_{n−K}, g_n]`, and `Σ Δ_j > 2 TB` give `N(g_n) ≥ n + 1`. -/
theorem turing_lower {N : Nat → Int} {gap : Nat → Nat} {n K TB2 : Nat} (hK : K ≤ n)
    (hz : ∀ j, j < K → N (n - K + j) + ((K - j : Nat) : Int) ≤ N n) (hT : TuringLower N gap (n - K) K TB2)
    (hgap : TB2 < sumGap gap K) : (n : Int) + 1 ≤ N n := by
  have key : ¬ (N n ≤ (n : Int)) := fun h => by
    have hS : ∀ j, j < K → gramS N (n - K + j) ≤ -1 := fun j hj => by
      have := hz j hj
      unfold gramS
      omega
    have := turSum_le (gap := gap) K hS
    unfold TuringLower at hT
    omega
  omega

/-- **Turing's method**: both halves give the exact count `N(g_n) = n + 1`. -/
theorem turing_exact {N : Nat → Int} {gapU gapL : Nat → Nat} {n K L TB2 TB2' : Nat} (hL : L ≤ n)
    (hzU : ∀ j, j < K → N n + (j : Int) ≤ N (n + j)) (hTU : TuringUpper N gapU n K TB2) (hgU : TB2 < sumGap gapU K)
    (hzL : ∀ j, j < L → N (n - L + j) + ((L - j : Nat) : Int) ≤ N n) (hTL : TuringLower N gapL (n - L) L TB2')
    (hgL : TB2' < sumGap gapL L) : N n = (n : Int) + 1 :=
  Int.le_antisymm (turing_upper hzU hTU hgU) (turing_lower hL hzL hTL hgL)

/-- **Turing's bound** (Trudgian's constants): `2 TB(t) = 2 · (2.30 + 0.128 log(t/2π))` as a real, for the instances. -/
def turingTB2 (t : R) (ht : R.PosBound t) : R :=
  R.ofQ ⟨460, 100, by decide⟩ + R.ofQ ⟨256, 1000, by decide⟩ * (R.log t ht + -(R.lpi + R.ofQ ⟨6931472, 10000000, by decide⟩))

end Cx

end TDLean.Constructive
