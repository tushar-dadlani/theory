/-
  TDLean.Spectral.PartB

  ORACLE: spectral-theory/PartB.v

  WHAT THE FILE IS. "Part B" of the main term of Selberg's symmetry formula on the
  repository's elementary route (Rocq "Step 2d, v3c assembly"): the estimate
  `P'(N) = 2 log N + O(1)` that `SelbergMainTerm.v` combines with
  `|Σ_{n≤N} Λ₂(n) − N·P'(N) − 2| ≤ 16N` to get `Σ_{n≤N} Λ₂(n) = 2N log N + O(N)`.
  This file proves only the `P'` estimate.

  WHAT IS PROVED. All 9 Rocq results and the 4 definitions. With `Q(t) = log² t − 2 log t`
  (`EulerMaclaurin.Qfun`), the Euler–Maclaurin defect `b(m)` (`bdefect`) set to `0` at `m = 1`
  (`bd1`), `B(y) = Σ_{m≤y} b₁(m)` (`BdW`), `A(y) = Σ_{d≤y} μ(d)/d` (`Afun`),
  `W(y) = Σ_{m≤y} (2 log m − 2)/m` (`Ginv gfun`), and
  `P'(N) = Σ_{d≤N} μ(d)/d · Q(⌊N/d⌋)` (`Pprime`):
  * `psi_id`: `Q(y) − W(y) = 2 − B(y)` for `y ≥ 1` (telescoping; the name has nothing to do
    with `ψ`);
  * `swap_BdW`: `Σ_{d≤N} μ(d)/d · B(⌊N/d⌋) = Σ_{m≤N} b₁(m) A(⌊N/m⌋)` (symmetric hyperbola);
  * `swap_bound`: that sum is `≤ 64` in absolute value (`|A| ≤ 2`, `Σ|b₁| ≤ 32`,
    `bd1_abs_sum`);
  * `Pprime_bound`: `|P'(N) − 2 log N| ≤ 68 + (2·Kup + 2)` for `N ≥ 1`, `Kup = 2 log 2 + 2`
    (with `WsumEval.Wsum_bound`, `MobiusOverD.mu_over_d_bound`).
  Helpers: `abs_bnd`, `Rls_sub`, `Ginv_gfun_rec`, `BdW_rec`.

  MATHLIB IDENTIFICATIONS. Rocq `mu` = `ArithmeticFunction.moebius`, `Rls (seq 1 N)` =
  `∑ d ∈ Icc 1 N`: `Pprime_eq`: `P'(N) = Σ_{d ∈ [1,N]} μ(d)/d · (log² ⌊N/d⌋ − 2 log ⌊N/d⌋)`;
  `BdW_eq`: `B(y) = Σ_{m ∈ [2,y]} b(m)`; `Afun_eq`.

  BEYOND ROCQ. Sharper constants from the sharp bounds already in the repository
  (`MobiusOverD.abs_sum_moebius_div_le_one`: `|A| ≤ 1`; `WsumEval.Wsum_bound_sharp`):
  `swap_bound_sharp` (`≤ 32`) and `Pprime_bound_sharp`
  (`|P'(N) − 2 log N| ≤ 36 + 4 log 2`).

  FINDINGS. All true as stated, none vacuous; the constants are not sharp (above). The header's
  "q(ln floor(N/d))" means `Q(⌊N/d⌋)` with `Q(t) = q(log t)`, `q(u) = u² − 2u`. Nothing about
  ζ or the PNT is proved here. Rocq "Axiom-clean"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.MajorantSum
import TDLean.Spectral.MobiusOverD
import TDLean.Spectral.SymHyperbola
import TDLean.Spectral.WsumEval
import TDLean.Spectral.SelbergSymmetry

namespace TDLean.Spectral.PartB

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open TDLean.Spectral.RealMobius (Rls)
open TDLean.Spectral.DirichletConv (mu mu_eq_moebius)
open TDLean.Spectral.SelbergSum (Rls_seq)
open TDLean.Spectral.EulerMaclaurin (Qfun hfun bdefect)
open TDLean.Spectral.MobiusMertens (Ginv Ginv_eq)
open TDLean.Spectral.WsumEval (gfun)
open TDLean.Spectral.ChebyshevBound (Kup)

/-- ORACLE (definition): spectral-theory/PartB.v : bd1. The defect, `0` at `m = 1`. -/
noncomputable def bd1 (m : ℕ) : ℝ := if m = 1 then 0 else bdefect m

/-- ORACLE (definition): spectral-theory/PartB.v : BdW. `B(y) = Σ_{m≤y} b₁(m)`. -/
noncomputable def BdW (y : ℕ) : ℝ := Rls (List.range' 1 y) bd1

/-- ORACLE (definition): spectral-theory/PartB.v : Afun. `A(y) = Σ_{d≤y} μ(d)/d`. -/
noncomputable def Afun (y : ℕ) : ℝ := Rls (List.range' 1 y) (fun d => (mu d : ℝ) / d)

/-- ORACLE: spectral-theory/PartB.v : abs_bnd. -/
theorem abs_bnd (x c : ℝ) (h : |x| ≤ c) : -c ≤ x ∧ x ≤ c := abs_le.1 h

/-- ORACLE: spectral-theory/PartB.v : Rls_sub. -/
theorem Rls_sub (l : List ℕ) (f g : ℕ → ℝ) :
    Rls l (fun x => f x - g x) = Rls l f - Rls l g := by
  induction l with
  | nil => simp [Rls]
  | cons a l ih =>
    simp only [Rls, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

/-- ORACLE: spectral-theory/PartB.v : Ginv_gfun_rec. -/
theorem Ginv_gfun_rec (y : ℕ) :
    Ginv gfun (y + 1) = Ginv gfun y + gfun (y + 1) / ((y + 1 : ℕ) : ℝ) := by
  rw [Ginv_eq, Ginv_eq, sum_Icc_succ_top (by omega)]

/-- ORACLE: spectral-theory/PartB.v : BdW_rec. -/
theorem BdW_rec (y : ℕ) : BdW (y + 1) = BdW y + bd1 (y + 1) := by
  rw [BdW, BdW, Rls_seq, Rls_seq, sum_Icc_succ_top (by omega)]

theorem BdW_eq (y : ℕ) : BdW y = ∑ m ∈ Icc 2 y, bdefect m := by
  rw [BdW, Rls_seq]
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  have h1 : (1 : ℕ) ∈ Icc 1 y := mem_Icc.2 ⟨le_rfl, hy⟩
  have hset : Icc 1 y \ {1} = Icc 2 y := by
    ext m; simp only [mem_sdiff, mem_Icc, mem_singleton]; omega
  rw [sum_eq_sum_diff_singleton_add h1, hset]
  simp only [bd1, if_true, add_zero]
  exact sum_congr rfl fun m hm => if_neg (by simp at hm; omega)

theorem Afun_eq (y : ℕ) : Afun y = ∑ d ∈ Icc 1 y, (μ d : ℝ) / d := by
  rw [Afun, Rls_seq]; simp only [mu_eq_moebius]

/-- ORACLE: spectral-theory/PartB.v : bd1_abs_sum. `Σ_{m≤N} |b₁(m)| ≤ 32`. -/
theorem bd1_abs_sum (N : ℕ) : Rls (List.range' 1 N) (fun m => |bd1 m|) ≤ 32 := by
  rcases N with _ | n
  · simp [Rls]
  rw [List.range'_succ, RealMobius.Rls_cons]
  simp only [bd1, if_true, abs_zero, zero_add]
  refine le_of_eq_of_le ?_ (MajorantSum.bdefect_sum_bound n)
  refine RealMobius.Rls_ext _ _ _ fun m hm => ?_
  rw [List.mem_range'_1] at hm; rw [if_neg (by omega)]

/-- ORACLE: spectral-theory/PartB.v : swap_BdW. The symmetric hyperbola swap
`Σ_{d≤N} μ(d)/d · B(⌊N/d⌋) = Σ_{m≤N} b₁(m) A(⌊N/m⌋)`. -/
theorem swap_BdW (N : ℕ) :
    Rls (List.range' 1 N) (fun d => (mu d : ℝ) / d * BdW (N / d))
      = Rls (List.range' 1 N) (fun m => bd1 m * Afun (N / m)) := by
  simp only [Rls_seq, BdW, Afun, mul_sum]
  rw [SymHyperbola.hyperbola_swap_sym_finset (fun d m => (mu d : ℝ) / d * bd1 m) N]
  exact sum_congr rfl fun m _ => sum_congr rfl fun d _ => by ring

theorem abs_Afun_le_one (y : ℕ) : |Afun y| ≤ 1 := by
  rw [Afun_eq]; exact MobiusOverD.abs_sum_moebius_div_le_one y

theorem swap_bound_aux (N : ℕ) (c : ℝ) (hA : ∀ y, |Afun y| ≤ c) :
    |Rls (List.range' 1 N) (fun d => (mu d : ℝ) / d * BdW (N / d))| ≤ c * 32 := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hA 0)
  rw [swap_BdW]
  refine (MobiusOverD.Rls_abs _ _).trans ?_
  calc Rls (List.range' 1 N) (fun m => |bd1 m * Afun (N / m)|)
      ≤ Rls (List.range' 1 N) (fun m => c * |bd1 m|) :=
        MobiusOverD.Rls_le _ _ _ fun m _ => by
          rw [abs_mul, mul_comm c]
          exact mul_le_mul_of_nonneg_left (hA _) (abs_nonneg _)
    _ = c * Rls (List.range' 1 N) (fun m => |bd1 m|) := (RealMobius.Rls_scal _ _ _).symm
    _ ≤ c * 32 := mul_le_mul_of_nonneg_left (bd1_abs_sum N) hc

/-- ORACLE: spectral-theory/PartB.v : swap_bound. -/
theorem swap_bound (N : ℕ) :
    |Rls (List.range' 1 N) (fun d => (mu d : ℝ) / d * BdW (N / d))| ≤ 64 := by
  have := swap_bound_aux N 2 fun y => (abs_Afun_le_one y).trans (by norm_num)
  linarith

/-- Beyond Rocq: the swap sum is at most `32` (from `|A| ≤ 1`). -/
theorem swap_bound_sharp (N : ℕ) :
    |Rls (List.range' 1 N) (fun d => (mu d : ℝ) / d * BdW (N / d))| ≤ 32 := by
  have := swap_bound_aux N 1 abs_Afun_le_one
  linarith

/-- ORACLE: spectral-theory/PartB.v : psi_id. `Q(y) − W(y) = 2 − B(y)` for `y ≥ 1`. -/
theorem psi_id (y : ℕ) (hy : 1 ≤ y) : Qfun y - Ginv gfun y = 2 - BdW y := by
  induction y with
  | zero => omega
  | succ y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | hy0
    · have hG : Ginv gfun 1 = -2 := by rw [Ginv_eq]; simp [gfun]
      have hB : BdW 1 = 0 := by simp [BdW, Rls, bd1]
      have hQ : Qfun ((0 + 1 : ℕ) : ℝ) = 0 := by simp [Qfun]
      rw [hQ, hG, hB]; norm_num
    · have ih := ih hy0
      rw [Ginv_gfun_rec, BdW_rec, bd1, if_neg (by omega), bdefect,
        show y + 1 - 1 = y by omega]
      have hgh : gfun (y + 1) / ((y + 1 : ℕ) : ℝ) = hfun ((y + 1 : ℕ) : ℝ) := by
        simp [gfun, hfun]
      rw [hgh]; linarith

/-- ORACLE (definition): spectral-theory/PartB.v : Pprime.
`P'(N) = Σ_{d≤N} μ(d)/d · Q(⌊N/d⌋)`. -/
noncomputable def Pprime (N : ℕ) : ℝ :=
  Rls (List.range' 1 N) (fun d => (mu d : ℝ) / d * Qfun ((N / d : ℕ) : ℝ))

theorem Pprime_eq (N : ℕ) :
    Pprime N = ∑ d ∈ Icc 1 N, (μ d : ℝ) / d *
      (Real.log ((N / d : ℕ) : ℝ) ^ 2 - 2 * Real.log ((N / d : ℕ) : ℝ)) := by
  rw [Pprime, Rls_seq]
  refine sum_congr rfl fun d _ => ?_
  rw [mu_eq_moebius, Qfun, sq]

/-- The exact decomposition `P'(N) − Σ (μ/d) W(⌊N/d⌋) = 2 A(N) − Σ (μ/d) B(⌊N/d⌋)`. -/
theorem Pprime_key (N : ℕ) :
    Pprime N - Rls (List.range' 1 N) (fun d => (mu d : ℝ) / d * Ginv gfun (N / d))
      = 2 * Afun N - Rls (List.range' 1 N) (fun d => (mu d : ℝ) / d * BdW (N / d)) := by
  simp only [Pprime, Afun, Rls_seq, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hd := mem_Icc.1 hd
  have hnd : 1 ≤ N / d := (Nat.one_le_div_iff (by omega)).2 hd.2
  have hp := psi_id (N / d) hnd
  have : Qfun ((N / d : ℕ) : ℝ) = Ginv gfun (N / d) + 2 - BdW (N / d) := by linarith
  rw [this]; ring

/-- ORACLE: spectral-theory/PartB.v : Pprime_bound.
`|P'(N) − 2 log N| ≤ 68 + (2·Kup + 2)` for `N ≥ 1`, i.e. `P'(N) = 2 log N + O(1)`. -/
theorem Pprime_bound (N : ℕ) (hN : 1 ≤ N) :
    |Pprime N - 2 * Real.log N| ≤ 68 + (2 * Kup + 2) := by
  have hk := Pprime_key N
  have hA := abs_bnd _ _ (MobiusOverD.mu_over_d_bound N hN)
  have hS := abs_bnd _ _ (swap_bound N)
  have hW := abs_bnd _ _ (WsumEval.Wsum_bound N hN)
  rw [← Afun] at hA
  rw [abs_le]; constructor <;> linarith [hA.1, hA.2, hS.1, hS.2, hW.1, hW.2]

/-- Beyond Rocq: `|P'(N) − 2 log N| ≤ 36 + 4 log 2` for `N ≥ 1`. -/
theorem Pprime_bound_sharp (N : ℕ) (hN : 1 ≤ N) :
    |Pprime N - 2 * Real.log N| ≤ 36 + 4 * Real.log 2 := by
  have hk := Pprime_key N
  have hA := abs_bnd _ _ (abs_Afun_le_one N)
  have hS := abs_bnd _ _ (swap_bound_sharp N)
  have hW := abs_bnd _ _ (WsumEval.Wsum_bound_sharp N hN)
  rw [abs_le]; constructor <;> linarith [hA.1, hA.2, hS.1, hS.2, hW.1, hW.2]

end TDLean.Spectral.PartB
