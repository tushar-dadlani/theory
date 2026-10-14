/-
  TDLean.Spectral.MobiusOverD

  ORACLE: spectral-theory/MobiusOverD.v

  WHAT IS PROVED. `|Σ_{d≤N} μ(d)/d| ≤ 2` for `N ≥ 1` (`mu_over_d_bound`), for the Rocq Möbius
  function `DirichletConv.mu` and the Rocq list sum `Rls (seq 1 N)`, from
  `Σ_{d≤N} μ(d)⌊N/d⌋ = 1` (`SelbergSum.mu_hyperbola`), `|μ| ≤ 1` and `0 ≤ N/d − ⌊N/d⌋ < 1`;
  plus the list-sum helpers `Rls_nil2`, `Rls_le` (monotonicity), `Rls_abs` (triangle
  inequality). All 4 Rocq results are ported.

  MATHLIB / REPOSITORY IDENTIFICATIONS. `Rls (seq 1 N) f = ∑ d ∈ Icc 1 N, f d`
  (`SelbergSum.Rls_seq`); Rocq `mu = ArithmeticFunction.moebius` (`DirichletConv.mu_eq_moebius`).
  The mathlib form of the Rocq theorem is wave 7's `SumLogSq.abs_sum_moebius_div_le`
  (`|∑ d ∈ Icc 1 N, μ d / d| ≤ 2`, every `N`); `mu_over_d_bound` is derived from it
  (`mu_over_d_bound_eq`), so the two are the same statement.

  BEYOND ROCQ. The constant 2 is not sharp: the `d = 1` fractional part vanishes, so the
  same argument gives `|Σ_{d≤N} μ(d)/d| ≤ 1` for every `N` (`abs_sum_moebius_div_le_one`), and
  `1` is attained at `N = 1`. The Rocq proof actually gives `(1 + N)/N`
  (`abs_sum_moebius_div_le_succ_div`).

  FINDINGS. True as stated; not sharp (see above); the hypothesis `N ≥ 1` is unnecessary
  (the empty sum is `0`). Nothing about ζ or its zeros.
  Rocq "axiom-clean"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.SelbergSum
import TDLean.Spectral.SumLogSq
import TDLean.Spectral.MertensVonMangoldt
import TDLean.Spectral.MobiusBound

namespace TDLean.Spectral.MobiusOverD

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open TDLean.Spectral.RealMobius (Rls Rls_cons)
open TDLean.Spectral.DirichletConv (mu mu_eq_moebius)

/-- ORACLE: spectral-theory/MobiusOverD.v : Rls_nil2. -/
theorem Rls_nil2 (f : ℕ → ℝ) : Rls ([] : List ℕ) f = 0 := rfl

/-- ORACLE: spectral-theory/MobiusOverD.v : Rls_le. Monotonicity of the list sum. -/
theorem Rls_le (l : List ℕ) (f g : ℕ → ℝ) (h : ∀ x ∈ l, f x ≤ g x) : Rls l f ≤ Rls l g := by
  induction l with
  | nil => simp [Rls]
  | cons a l ih =>
    rw [Rls_cons, Rls_cons]
    exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- ORACLE: spectral-theory/MobiusOverD.v : Rls_abs. Triangle inequality for the list sum. -/
theorem Rls_abs (l : List ℕ) (f : ℕ → ℝ) : |Rls l f| ≤ Rls l (fun x => |f x|) := by
  induction l with
  | nil => simp [Rls]
  | cons a l ih =>
    rw [Rls_cons, Rls_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

/-- The key identity: `N · Σ_{d≤N} μ(d)/d = 1 + Σ_{d≤N} μ(d)(N/d − ⌊N/d⌋)` (`N ≥ 1`). -/
theorem mul_sum_moebius_div (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * ∑ d ∈ Icc 1 N, (μ d : ℝ) / d
      = 1 + ∑ d ∈ Icc 1 N, (μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) := by
  rw [← SelbergSum.sum_moebius_mul_div N hN, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  ring

/-- `|Σ_{d≤N} μ(d)/d| ≤ (1 + N)/N` for `N ≥ 1` — what the Rocq argument actually gives. -/
theorem abs_sum_moebius_div_le_succ_div (N : ℕ) (hN : 1 ≤ N) :
    |∑ d ∈ Icc 1 N, (μ d : ℝ) / d| ≤ (1 + N) / N := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hE : |∑ d ∈ Icc 1 N, (μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))| ≤ N := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∑ d ∈ Icc 1 N, |(μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))|
        ≤ ∑ _d ∈ Icc 1 N, (1 : ℝ) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨h0, h1⟩ := MertensVonMangoldt.frac_bounds N d (mem_Icc.1 hd).1
      rw [abs_mul, abs_of_nonneg h0]
      have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      nlinarith [abs_nonneg (μ d : ℝ)]
    simpa using this
  rw [le_div_iff₀ hNR, ← abs_of_pos hNR, ← abs_mul, mul_comm, abs_of_pos hNR,
    mul_sum_moebius_div N hN]
  exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)

/-- ORACLE: spectral-theory/MobiusOverD.v : mu_over_d_bound.
    `|Σ_{d≤N} μ(d)/d| ≤ 2` for `N ≥ 1` (Rocq `mu`, Rocq list sum). -/
theorem mu_over_d_bound (N : ℕ) (_hN : 1 ≤ N) :
    |Rls (List.range' 1 N) (fun d => (mu d : ℝ) / d)| ≤ 2 := by
  rw [SelbergSum.Rls_seq]; simp only [mu_eq_moebius]
  exact SumLogSq.abs_sum_moebius_div_le N

/-- `mu_over_d_bound` is wave 7's `SumLogSq.abs_sum_moebius_div_le` read through the bridges:
    the Rocq sum equals the mathlib sum. -/
theorem mu_over_d_bound_eq (N : ℕ) :
    Rls (List.range' 1 N) (fun d => (mu d : ℝ) / d) = ∑ d ∈ Icc 1 N, (μ d : ℝ) / d := by
  rw [SelbergSum.Rls_seq]; simp only [mu_eq_moebius]

/-- Beyond Rocq, sharp: `|Σ_{d≤N} μ(d)/d| ≤ 1` for every `N` (equality at `N = 1`). The
    `d = 1` term of the fractional error vanishes, so the error is at most `N − 1`. -/
theorem abs_sum_moebius_div_le_one (N : ℕ) : |∑ d ∈ Icc 1 N, (μ d : ℝ) / d| ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hE : |∑ d ∈ Icc 1 N, (μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))| ≤ N - 1 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∑ d ∈ Icc 1 N, |(μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))|
        ≤ ∑ d ∈ Icc 1 N, (if d = 1 then 0 else 1 : ℝ) := by
      refine sum_le_sum fun d hd => ?_
      split_ifs with h1
      · subst h1; simp
      obtain ⟨h0, h1⟩ := MertensVonMangoldt.frac_bounds N d (mem_Icc.1 hd).1
      rw [abs_mul, abs_of_nonneg h0]
      have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      nlinarith [abs_nonneg (μ d : ℝ)]
    refine this.trans (le_of_eq ?_)
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one,
      filter_ne' (Icc 1 N) 1, card_erase_of_mem (by simp [mem_Icc]; omega), Nat.card_Icc]
    rw [Nat.cast_sub (by omega)]; simp
  rw [← mul_le_mul_iff_of_pos_left hNR, mul_one, ← abs_of_pos hNR, ← abs_mul,
    abs_of_pos hNR, mul_sum_moebius_div N hN]
  exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)

/-- The bound `1` is attained: at `N = 1` the sum is `μ(1) = 1`. -/
theorem sum_moebius_div_one : ∑ d ∈ Icc 1 1, (μ d : ℝ) / d = 1 := by simp

end TDLean.Spectral.MobiusOverD
