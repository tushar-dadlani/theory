/-
  TDLean.Spectral.CInfProd

  ORACLE: spectral-theory/CInfProd.v

  WHAT IS PROVED. All fifteen Rocq results. Partial products `Pprod f N = ∏_{i≤N} f i`, the
  majorant `RPdev b N = ∏_{i≤N} (1 + b i)`, deviations `dev f n = |f n - 1|`; the estimates
  `1 ≤ RPdev ≤ exp (∑ b)`, `|Pprod| ≤ RPdev (dev f)`, `|Pprod - 1| ≤ RPdev (dev f) - 1`; the
  splitting of a product and of a sum at `M`; the Cauchy tail bound
  `|Pprod f n - Pprod f M| ≤ e^T (e^{T - ∑_{i≤M} dev f i} - 1)` for `M ≤ n`, where
  `T = ∑ |f n - 1|`; and the headline `Pprod_cv`: if `∑ |f n - 1|` converges then the partial
  products converge.

  MATHLIB IDENTIFICATIONS. `sum_f_R0 b N = ∑ i ∈ range (N+1), b i`, `Un_cv ↔ Tendsto`,
  `CUn_cv ↔ Tendsto` (CoqReals, CSeries). The Rocq hypothesis `Un_cv (sum_f_R0 (dev f)) T`
  is stated as `HasSum (dev f) T`; since `dev f ≥ 0` the two are equivalent
  (`hasSum_iff_tendsto_nat_of_nonneg`; `HT_iff` below). `Pprod_cv` is proved here from
  mathlib's `multipliable_one_add_of_summable` (complete normed rings), which gives more than
  Rocq: the product is unconditionally convergent, `HasProd f P` (`Pprod_hasProd`), so the
  limit does not depend on the order of the factors.

  FINDINGS. All true as stated and none vacuous. The limit may be `0` (e.g. one factor `0`):
  `Pprod_cv` asserts convergence of partial products only, not a nonzero infinite product,
  which is all that is proved in Rocq too. Axioms: the standard three.
-/
import TDLean.Spectral.CSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

namespace TDLean.Spectral.CInfProd

open Finset Filter Topology

/-- ORACLE: spectral-theory/CInfProd.v : exp_le. -/
theorem exp_le (x y : ℝ) (h : x ≤ y) : Real.exp x ≤ Real.exp y := Real.exp_le_exp.2 h

/-- ORACLE: spectral-theory/CInfProd.v : Cmod_C1_eq1. -/
theorem Cmod_C1_eq1 : ‖(1 : ℂ)‖ = 1 := norm_one

/-- ORACLE: spectral-theory/CInfProd.v : CV_const. -/
theorem CV_const (a : ℝ) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds

/-! ## partial products and the real majorant -/

/-- `Pprod f N = f 0 ⋯ f N`. -/
def Pprod (f : ℕ → ℂ) (N : ℕ) : ℂ := ∏ i ∈ range (N + 1), f i

/-- `RPdev b N = (1 + b 0) ⋯ (1 + b N)`. -/
def RPdev (b : ℕ → ℝ) (N : ℕ) : ℝ := ∏ i ∈ range (N + 1), (1 + b i)

/-- `dev f n = |f n - 1|`. -/
noncomputable def dev (f : ℕ → ℂ) (n : ℕ) : ℝ := ‖f n - 1‖

/-- ORACLE: spectral-theory/CInfProd.v : dev_nonneg. -/
theorem dev_nonneg (f : ℕ → ℂ) (n : ℕ) : 0 ≤ dev f n := norm_nonneg _

/-- ORACLE: spectral-theory/CInfProd.v : Pprod_S. -/
theorem Pprod_S (f : ℕ → ℂ) (n : ℕ) : Pprod f (n + 1) = Pprod f n * f (n + 1) :=
  prod_range_succ _ _

theorem RPdev_S (b : ℕ → ℝ) (n : ℕ) : RPdev b (n + 1) = RPdev b n * (1 + b (n + 1)) :=
  prod_range_succ _ _

/-- ORACLE: spectral-theory/CInfProd.v : RPdev_ge1. -/
theorem RPdev_ge1 (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (N : ℕ) : 1 ≤ RPdev b N := by
  induction N with
  | zero => simp [RPdev]; linarith [hb 0]
  | succ N ih => rw [RPdev_S]; nlinarith [hb (N + 1)]

/-- ORACLE: spectral-theory/CInfProd.v : RPdev_le_exp. -/
theorem RPdev_le_exp (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (N : ℕ) :
    RPdev b N ≤ Real.exp (∑ i ∈ range (N + 1), b i) := by
  induction N with
  | zero => simpa [RPdev, add_comm] using Real.add_one_le_exp (b 0)
  | succ N ih =>
    rw [RPdev_S, sum_range_succ, Real.exp_add]
    have h1 := RPdev_ge1 b hb N
    have h2 : 1 + b (N + 1) ≤ Real.exp (b (N + 1)) := by
      linarith [Real.add_one_le_exp (b (N + 1))]
    exact mul_le_mul ih h2 (by linarith [hb (N + 1)]) (Real.exp_pos _).le

/-- ORACLE: spectral-theory/CInfProd.v : Cmod_shift1. -/
theorem Cmod_shift1 (c : ℂ) : ‖c‖ ≤ 1 + ‖c - 1‖ := by
  calc ‖c‖ = ‖1 + (c - 1)‖ := by ring_nf
    _ ≤ ‖(1 : ℂ)‖ + ‖c - 1‖ := norm_add_le _ _
    _ = 1 + ‖c - 1‖ := by rw [norm_one]

/-- ORACLE: spectral-theory/CInfProd.v : Pprod_mod_le. -/
theorem Pprod_mod_le (f : ℕ → ℂ) (N : ℕ) : ‖Pprod f N‖ ≤ RPdev (dev f) N := by
  induction N with
  | zero => simpa [Pprod, RPdev, dev] using Cmod_shift1 (f 0)
  | succ N ih =>
    rw [Pprod_S, RPdev_S, norm_mul]
    exact mul_le_mul ih (Cmod_shift1 _) (norm_nonneg _)
      ((norm_nonneg _).trans ih)

/-- ORACLE: spectral-theory/CInfProd.v : Pprod_dev_bound. -/
theorem Pprod_dev_bound (f : ℕ → ℂ) (N : ℕ) : ‖Pprod f N - 1‖ ≤ RPdev (dev f) N - 1 := by
  induction N with
  | zero => simp [Pprod, RPdev, dev]
  | succ N ih =>
    have e : Pprod f (N + 1) - 1 = Pprod f N * (f (N + 1) - 1) + (Pprod f N - 1) := by
      rw [Pprod_S]; ring
    rw [e, RPdev_S]
    calc ‖Pprod f N * (f (N + 1) - 1) + (Pprod f N - 1)‖
        ≤ ‖Pprod f N‖ * ‖f (N + 1) - 1‖ + ‖Pprod f N - 1‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ RPdev (dev f) N * dev f (N + 1) + (RPdev (dev f) N - 1) :=
          add_le_add (mul_le_mul_of_nonneg_right (Pprod_mod_le f N) (norm_nonneg _)) ih
      _ = RPdev (dev f) N * (1 + dev f (N + 1)) - 1 := by ring

/-- ORACLE: spectral-theory/CInfProd.v : Pprod_split. -/
theorem Pprod_split (f : ℕ → ℂ) (M k : ℕ) :
    Pprod f (M + k + 1) = Pprod f M * Pprod (fun j => f (M + j + 1)) k := by
  unfold Pprod
  rw [show M + k + 1 + 1 = (M + 1) + (k + 1) by ring, prod_range_add]
  congr 1
  exact prod_congr rfl fun j _ => by ring_nf

/-- ORACLE: spectral-theory/CInfProd.v : sumtail_eq. -/
theorem sumtail_eq (b : ℕ → ℝ) (M J : ℕ) :
    ∑ j ∈ range (J + 1), b (M + j + 1)
      = ∑ i ∈ range (M + J + 1 + 1), b i - ∑ i ∈ range (M + 1), b i := by
  rw [show M + J + 1 + 1 = (M + 1) + (J + 1) by ring,
    Finset.sum_range_add b (M + 1) (J + 1), add_sub_cancel_left]
  exact sum_congr rfl fun j _ => by ring_nf

/-! ## the Cauchy tail bound and convergence -/

/-- The Rocq hypothesis `Un_cv (sum_f_R0 (dev f)) T` is `HasSum (dev f) T`. -/
theorem HT_iff (f : ℕ → ℂ) (T : ℝ) :
    Tendsto (fun N => ∑ i ∈ range (N + 1), dev f i) atTop (𝓝 T) ↔ HasSum (dev f) T := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (dev_nonneg f)]
  exact tendsto_add_atTop_iff_nat (f := fun N => ∑ i ∈ range N, dev f i) 1

/-- ORACLE: spectral-theory/CInfProd.v : sum_dev_le_T. -/
theorem sum_dev_le_T (f : ℕ → ℂ) (T : ℝ) (HT : HasSum (dev f) T) (N : ℕ) :
    ∑ i ∈ range (N + 1), dev f i ≤ T :=
  sum_le_hasSum _ (fun i _ => dev_nonneg f i) HT

/-- ORACLE: spectral-theory/CInfProd.v : tail_bound. -/
theorem tail_bound (f : ℕ → ℂ) (T : ℝ) (HT : HasSum (dev f) T) (M n : ℕ) (hle : M ≤ n) :
    ‖Pprod f n - Pprod f M‖
      ≤ Real.exp T * (Real.exp (T - ∑ i ∈ range (M + 1), dev f i) - 1) := by
  have hpos : 0 ≤ Real.exp (T - ∑ i ∈ range (M + 1), dev f i) - 1 := by
    have := sum_dev_le_T f T HT M
    have : 1 ≤ Real.exp (T - ∑ i ∈ range (M + 1), dev f i) := Real.one_le_exp (by linarith)
    linarith
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · simp only [sub_self, norm_zero]; exact mul_nonneg (Real.exp_pos _).le hpos
  obtain ⟨k, rfl⟩ : ∃ k, n = M + k + 1 := ⟨n - M - 1, by omega⟩
  rw [Pprod_split]
  have e : Pprod f M * Pprod (fun j => f (M + j + 1)) k - Pprod f M
      = Pprod f M * (Pprod (fun j => f (M + j + 1)) k - 1) := by ring
  rw [e, norm_mul]
  apply mul_le_mul _ _ (norm_nonneg _) (Real.exp_pos _).le
  · exact (Pprod_mod_le f M).trans ((RPdev_le_exp _ (dev_nonneg f) M).trans
      (exp_le _ _ (sum_dev_le_T f T HT M)))
  · refine (Pprod_dev_bound _ k).trans (sub_le_sub_right ?_ 1)
    refine (RPdev_le_exp _ (dev_nonneg _) k).trans (exp_le _ _ ?_)
    have hs : ∑ i ∈ range (k + 1), dev (fun j => f (M + j + 1)) i
        = ∑ i ∈ range (M + k + 1 + 1), dev f i - ∑ i ∈ range (M + 1), dev f i :=
      sumtail_eq (dev f) M k
    rw [hs]; linarith [sum_dev_le_T f T HT (M + k + 1)]

/-- Not in Rocq: the infinite product converges unconditionally (`HasProd`). -/
theorem Pprod_hasProd (f : ℕ → ℂ) (T : ℝ) (HT : HasSum (dev f) T) :
    ∃ P : ℂ, HasProd f P := by
  have hm : Multipliable fun i => 1 + (f i - 1) :=
    multipliable_one_add_of_summable (f := fun i => f i - 1) HT.summable
  simp only [add_sub_cancel] at hm
  exact ⟨_, hm.hasProd⟩

/-- ORACLE: spectral-theory/CInfProd.v : Pprod_cv.
If `∑ |f n - 1|` converges, the partial products `f 0 ⋯ f N` converge. -/
theorem Pprod_cv (f : ℕ → ℂ) (T : ℝ) (HT : HasSum (dev f) T) :
    ∃ P : ℂ, Tendsto (Pprod f) atTop (𝓝 P) := by
  obtain ⟨P, hP⟩ := Pprod_hasProd f T HT
  exact ⟨P, (tendsto_add_atTop_iff_nat 1).2 hP.tendsto_prod_nat⟩

end TDLean.Spectral.CInfProd
