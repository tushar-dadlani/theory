/-
  TDLean.Spectral.PoissonLHS

  ORACLE: spectral-theory/PoissonLHS.v

  What the Rocq file proves (over `Q` and the constructive `CReal`, axiom-free there). With
  `Zn n = (n : ℚ)`, `g n = 1/(1 + n²)` and `P N = 1 + 2 · ∑_{n=1}^{N} g n`:
  * helpers `Zn_pos`, `Zn_le`, `qinv_anti`, `Zn_sq_nonneg`, `g_pos_denom`, `g_nonneg`;
  * `g_tele`: `g (n+1) ≤ 1/n - 1/(n+1)` for `n ≥ 1`; `tail_tele`, `tail_bound`:
    `∑_{n=i+1}^{i+d} g n ≤ 1/i - 1/(i+d) ≤ 1/i`;
  * `seq_1_split`, `P_diff`: `|P i - P j| ≤ 2/i` for `1 ≤ i ≤ j`;
  * `P_regular`: modulus `N = 2p + 1` for precision `1/p`;
  * `poisson_lhs := lim P` (via `CRealCv.cvQ_of_regular`) and `poisson_lhs_cv : cvQ P
    poisson_lhs`. 13 results, all ported.

  Transcription. `seq a n` is `List.range' a n`; `qsum` is `PrimonGas.qsum` (`List.sum`).
  Rocq's `P_regular` returns the modulus as data (`sig`); here it is stated with the
  explicit `N = 2p + 1` (`P_regular`), and `P_regular_exists` is the `∃` form consumed by
  `CRealCv.cvQ_of_regular`. `poisson_lhs` is then chosen classically.

  mathlib identification. `poisson_lhs_hasSum : HasSum lat poisson_lhs` with
  `lat n = (1 + n²)⁻¹` on `ℤ`, i.e. `poisson_lhs = ∑' n : ℤ, 1/(1 + n²)`
  (`poisson_lhs_eq_tsum`) — the limit is the bilateral lattice sum (via
  `hasSum_iff_tendsto_nat_of_nonneg` and `HasSum.of_nat_of_neg_add_one`).

  Findings. All 13 statements are correct. The file proves only that the lattice sum
  exists; its value `π coth π` and any Poisson summation are named in comments but not
  stated or proved (neither here). Axioms: the Rocq file is closed under the global context
  and returns the limit constructively; the Lean versions are tier L1 and `poisson_lhs` is
  a classical choice — strictly weaker on axioms (LEDGER §2).
-/
import TDLean.Spectral.PrimonGas
import TDLean.Spectral.CRealCv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace TDLean.Spectral.PoissonLHS

open Filter Topology Finset TDLean.Spectral.PrimonGas TDLean.Spectral.CRealCv

/-! ## Rational helpers -/

/-- ORACLE: spectral-theory/PoissonLHS.v : Zn. -/
def Zn (n : ℕ) : ℚ := n

/-- ORACLE: spectral-theory/PoissonLHS.v : Zn_pos. -/
theorem Zn_pos (n : ℕ) (hn : 1 ≤ n) : 0 < Zn n := by
  unfold Zn; exact_mod_cast hn

/-- ORACLE: spectral-theory/PoissonLHS.v : Zn_le. -/
theorem Zn_le (m n : ℕ) (h : m ≤ n) : Zn m ≤ Zn n := by
  unfold Zn; exact_mod_cast h

/-- ORACLE: spectral-theory/PoissonLHS.v : qinv_anti. (`inv_anti₀`.) -/
theorem qinv_anti (a b : ℚ) (ha : 0 < a) (hab : a ≤ b) : b⁻¹ ≤ a⁻¹ := inv_anti₀ ha hab

/-! ## The summand `g n = 1/(1 + n²)` -/

/-- ORACLE: spectral-theory/PoissonLHS.v : g. -/
def g (n : ℕ) : ℚ := (1 + Zn n * Zn n)⁻¹

/-- ORACLE: spectral-theory/PoissonLHS.v : Zn_sq_nonneg. -/
theorem Zn_sq_nonneg (n : ℕ) : 0 ≤ Zn n * Zn n := mul_self_nonneg _

/-- ORACLE: spectral-theory/PoissonLHS.v : g_pos_denom. -/
theorem g_pos_denom (n : ℕ) : 0 < 1 + Zn n * Zn n := by
  have := Zn_sq_nonneg n; linarith

/-- ORACLE: spectral-theory/PoissonLHS.v : g_nonneg. -/
theorem g_nonneg (n : ℕ) : 0 ≤ g n := (inv_pos.2 (g_pos_denom n)).le

/-- ORACLE: spectral-theory/PoissonLHS.v : g_tele. `1/(1+(n+1)²) ≤ 1/n - 1/(n+1)`. -/
theorem g_tele (n : ℕ) (hn : 1 ≤ n) : g (n + 1) ≤ (Zn n)⁻¹ - (Zn (n + 1))⁻¹ := by
  have h1 : (0 : ℚ) < n := by exact_mod_cast hn
  have hstep : (Zn n)⁻¹ - (Zn (n + 1))⁻¹ = (Zn n * Zn (n + 1))⁻¹ := by
    simp only [Zn]; push_cast; field_simp; ring
  rw [hstep, g]
  apply qinv_anti _ _ (by simp only [Zn]; push_cast; positivity)
  simp only [Zn]; push_cast; nlinarith

theorem qsum_map_nonneg (l : List ℕ) : 0 ≤ qsum (l.map g) := by
  induction l with
  | nil => simp [qsum]
  | cons a l ih => simp only [List.map_cons, qsum]; linarith [g_nonneg a]

/-- ORACLE: spectral-theory/PoissonLHS.v : tail_tele.
`∑_{n=i+1}^{i+d} g n ≤ 1/i - 1/(i+d)`. -/
theorem tail_tele (d i : ℕ) (hi : 1 ≤ i) :
    qsum ((List.range' (i + 1) d).map g) ≤ (Zn i)⁻¹ - (Zn (i + d))⁻¹ := by
  induction d with
  | zero => simp [qsum]
  | succ d ih =>
    rw [List.range'_concat, List.map_append, qsum_app]
    simp only [List.map_cons, List.map_nil, qsum, add_zero, Nat.one_mul]
    have ht := g_tele (i + d) (by omega)
    rw [show i + 1 + d = i + d + 1 by omega]
    rw [show i + (d + 1) = i + d + 1 by omega]
    linarith

/-- ORACLE: spectral-theory/PoissonLHS.v : tail_bound. -/
theorem tail_bound (d i : ℕ) (hi : 1 ≤ i) :
    qsum ((List.range' (i + 1) d).map g) ≤ (Zn i)⁻¹ := by
  have := tail_tele d i hi
  have : 0 < (Zn (i + d))⁻¹ := inv_pos.2 (Zn_pos _ (by omega))
  linarith

/-! ## Partial sums and their modulus -/

/-- ORACLE: spectral-theory/PoissonLHS.v : P. `P N = 1 + 2 ∑_{n=1}^{N} 1/(1+n²)`. -/
def P (N : ℕ) : ℚ := 1 + 2 * qsum ((List.range' 1 N).map g)

/-- ORACLE: spectral-theory/PoissonLHS.v : seq_1_split. -/
theorem seq_1_split (i j : ℕ) (hij : i ≤ j) :
    List.range' 1 j = List.range' 1 i ++ List.range' (i + 1) (j - i) := by
  rw [show i + 1 = 1 + i by omega, List.range'_append_1]
  congr 1; omega

/-- ORACLE: spectral-theory/PoissonLHS.v : P_diff. `|P i - P j| ≤ 2/i` for `1 ≤ i ≤ j`. -/
theorem P_diff (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) : |P i - P j| ≤ 2 * (Zn i)⁻¹ := by
  unfold P
  rw [seq_1_split i j hij, List.map_append, qsum_app]
  have h0 := qsum_map_nonneg (List.range' (i + 1) (j - i))
  have hb := tail_bound (j - i) i hi
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- ORACLE: spectral-theory/PoissonLHS.v : P_regular. Explicit modulus `N = 2p + 1`:
from there on, `|P i - P j| ≤ 1/p`. -/
theorem P_regular (p : ℕ+) (i j : ℕ) (hi : 2 * (p : ℕ) + 1 ≤ i) (hj : 2 * (p : ℕ) + 1 ≤ j) :
    |P i - P j| ≤ 1 / (p : ℚ) := by
  have key : ∀ a b : ℕ, 2 * (p : ℕ) + 1 ≤ a → a ≤ b → |P a - P b| ≤ 1 / (p : ℚ) := by
    intro a b ha hab
    refine (P_diff a b (by omega) hab).trans ?_
    have hp : (0 : ℚ) < p := by exact_mod_cast p.pos
    have ha' : (2 * (p : ℚ)) ≤ a := by exact_mod_cast (by omega : 2 * (p : ℕ) ≤ a)
    simp only [Zn]
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hp]
    linarith
  rcases le_total i j with h | h
  · exact key i j hi h
  · rw [abs_sub_comm]; exact key j i hj h

/-- `P_regular` in the `∃` form of `CRealCv.cvQ_of_regular`. -/
theorem P_regular_exists :
    ∀ p : ℕ+, ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j → |P i - P j| ≤ 1 / (p : ℚ) :=
  fun p => ⟨2 * (p : ℕ) + 1, P_regular p⟩

/-! ## The limit -/

/-- ORACLE: spectral-theory/PoissonLHS.v : poisson_lhs. The limit of `P` (classical
choice; Rocq returns it constructively). -/
noncomputable def poisson_lhs : ℝ := Classical.choose (cvQ_of_regular P P_regular_exists)

/-- ORACLE: spectral-theory/PoissonLHS.v : poisson_lhs_cv. -/
theorem poisson_lhs_cv : cvQ P poisson_lhs :=
  Classical.choose_spec (cvQ_of_regular P P_regular_exists)

theorem g_cast (n : ℕ) : ((g n : ℚ) : ℝ) = (1 + (n : ℝ) ^ 2)⁻¹ := by
  simp only [g, Zn]; push_cast; ring

theorem P_cast (N : ℕ) :
    ((P N : ℚ) : ℝ) = 1 + 2 * ∑ k ∈ range N, (1 + ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  induction N with
  | zero => simp [P, qsum]
  | succ N ih =>
    have e : P (N + 1) = P N + 2 * g (N + 1) := by
      simp only [P, List.range'_concat, List.map_append, qsum_app, List.map_cons,
        List.map_nil, qsum, Nat.one_mul]
      rw [show 1 + N = N + 1 by omega]; ring
    rw [e, Rat.cast_add, Rat.cast_mul, ih, g_cast, Finset.sum_range_succ]
    push_cast; ring

/-- The lattice summand `n ↦ 1/(1 + n²)` on `ℤ`. -/
noncomputable def lat (n : ℤ) : ℝ := (1 + (n : ℝ) ^ 2)⁻¹

/-- **mathlib identification.** `poisson_lhs` is the bilateral lattice sum
`∑_{n ∈ ℤ} 1/(1 + n²)`. -/
theorem poisson_lhs_hasSum : HasSum lat poisson_lhs := by
  have hP := (cvQ_iff_tendsto P poisson_lhs).1 poisson_lhs_cv
  have hS : Tendsto (fun N => ∑ k ∈ range N, (1 + ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) atTop
      (𝓝 ((poisson_lhs - 1) / 2)) := by
    have := (hP.sub_const 1).div_const 2
    refine this.congr fun N => ?_
    rw [P_cast]; ring
  have hA : HasSum (fun k : ℕ => (1 + ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) ((poisson_lhs - 1) / 2) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity) _).2 hS
  have h1 : HasSum (fun n : ℕ => lat n) (1 + (poisson_lhs - 1) / 2) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    have e : 1 + (poisson_lhs - 1) / 2 - ∑ i ∈ range 1, lat i = (poisson_lhs - 1) / 2 := by
      simp [lat]
    rw [e]
    convert hA using 1
  have h2 : HasSum (fun n : ℕ => lat (-(n + 1))) ((poisson_lhs - 1) / 2) := by
    convert hA using 1
    funext n; simp [lat]; ring
  have := h1.of_nat_of_neg_add_one h2
  convert this using 1; ring

/-- `poisson_lhs = ∑' n : ℤ, 1/(1 + n²)`. -/
theorem poisson_lhs_eq_tsum : poisson_lhs = ∑' n : ℤ, (1 + (n : ℝ) ^ 2)⁻¹ :=
  poisson_lhs_hasSum.tsum_eq.symm

end TDLean.Spectral.PoissonLHS
