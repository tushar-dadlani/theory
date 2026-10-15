/-
  TDLean.Spectral.XiHadamardProd

  ORACLE: spectral-theory/XiHadamardProd.v

  WHAT THE ROCQ FILE PROVES ("phase 1, convergence"). For the genus-one Hadamard factor
  `Efac z ρ = (1 − z/ρ) e^{z/ρ}` and `KR r = r² (1 + 3 (1 + r) eʳ)`:
  * `KR_nonneg`; `Efac_dev_le`: `‖Efac z ρ − 1‖ ≤ KR ‖z‖ / ‖ρ‖²` for `‖ρ‖ ≥ 1`
    (`CWeierFactor.weier_dev_le` at `w = −z/ρ`);
  * `sumlist_app`, `sumlist_takeN`, `sumR0_le` (list sums vs `sum_f_R0`);
  * `enum_invsq_cap`: `∑_{n ≤ N} 1/‖ρₙ‖² ≤ 4 agrow` for a `ZeroEnum ρ` with `‖ρₙ‖ ≥ 1`;
  * `Efac_devsum_cv_gen` / `Efac_devsum_cv`: `∑ₙ ‖Efac z ρₙ − 1‖` converges;
  * `hadamard_prod_cv_gen` / `hadamard_prod_cv`: the partial products
    `∏_{n ≤ N} Efac z ρₙ` converge, for every `z` (POINTWISE).
  The `_gen` forms assume `‖ρₙ‖ ≥ 1` and a uniform cap `Sb` on the partial sums of
  `1/‖ρₙ‖²`; the others assume `ZeroEnum ρ` and `Hlow : ∀ n, 1 ≤ ‖ρₙ‖`. All 10 results and
  the definitions `Efac`, `KR` are ported with their names (`Un_cv (sum_f_R0 b) T` and
  `CUn_cv (Pprod f) P` as `Tendsto`, per DICTIONARY; `Rocq` returns `sig`s, here `∃`).
  The Rocq file does NOT prove the identity `ξ(z) = e^{A + Bz} ∏ Efac z ρₙ`.

  BEYOND ROCQ. For `HadSeq ρ` (`‖ρₙ‖ ≥ 1`, `∑ ‖ρₙ‖⁻² < ∞`), `hadProd ρ z := ∏' n, Efac z ρₙ`:
  * `zeroEnum_hadSeq`: every `ZeroEnum` is a `HadSeq` (`Hlow` from `XiHlow`, summability
    from `XiZeroEnum.ZeroEnum.summable`), so `hadamard_prod_cv_uncond` drops `Hlow`.
  * `hadProd_hasProd` (unconditional `HasProd`, the Rocq limit is `hadProd ρ z`:
    `hadProd_tendsto`), `hadProd_hasProdUniformlyOn` (uniform on closed discs),
    `hadProd_hasProdLocallyUniformlyOn` (locally uniform on `ℂ`), `hadProd_differentiable`
    (entire), `hadProd_eq_zero_iff` (`hadProd ρ z = 0 ↔ ∃ n, ρₙ = z`), `Efac_eq_weierFactor1`
    (`Efac z ρ = E₁(z/ρ)`).
  * **`xi_eq_hadProd_mul`**: for every `ZeroEnum ρ` (e.g. `XiZeroEnum.zeroEnum_exists`),
    `ξ = hadProd ρ · H` with `H` ENTIRE and NOWHERE ZERO. Multiplicities match:
    `zeroEnum_tail_large` (past the prefix that peels the disc `‖z‖ < R`, every term has
    modulus `≥ R`), proved by uniqueness of the order of vanishing.

  WHAT IS MISSING for Hadamard's `ξ(z) = e^{A + Bz} hadProd ρ z`: that the zero-free entire
  `H` is `exp` of a polynomial of degree `≤ 1`. That needs (i) a global holomorphic logarithm
  of `H` and (ii) a growth bound `Re log H = O(‖z‖^{1+ε})`, i.e. a LOWER bound on
  `‖hadProd ρ‖` on suitable circles (minimum-modulus / Cartan-type estimate), combined with
  `XiLnBound`/Borel–Carathéodory. (ii) is not in the repository (the Rocq chain does it in
  later files: `XiHadamardUnif`, `XiProdLower`, `XiHadamardOrderOne`, …).

  FINDINGS. All Rocq results true as stated; `Hlow` is not vacuous and is in fact a theorem
  for every enumeration (`zeroEnum_hadSeq`). The header is accurate (pointwise convergence
  only, no identity). Nothing about where the zeros lie. Axioms:
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ComplexField
import TDLean.Spectral.Cmodulus
import TDLean.Spectral.CDeriv
import TDLean.Spectral.CexpFull
import TDLean.Spectral.CSeries
import TDLean.Spectral.CInfProd
import TDLean.Spectral.CWeierFactor
import TDLean.Spectral.CDyadicSum
import TDLean.Spectral.XiZeroEnum
import TDLean.Spectral.XiHgrow
import TDLean.Spectral.XiHlow
import TDLean.Spectral.XiPeelEntire
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Algebra.Module.Cardinality

namespace TDLean.Spectral.XiHadamardProd

open Finset Filter Topology Metric
open TDLean.Spectral.CInfProd (Pprod dev dev_nonneg HT_iff Pprod_cv)
open TDLean.Spectral.CDyadicSum (sumlist invsq)
open TDLean.Spectral.XiZeroEnum (ZeroEnum takeN)
open TDLean.Spectral.XiHgrow (agrow)
open TDLean.Spectral.RiemannXiEntire (XiC)
open TDLean.Spectral.JensenMultiZero (prodfac)

/-! ## A. The Hadamard factor and its deviation bound -/

/-- ORACLE (definition): spectral-theory/XiHadamardProd.v : Efac. `(1 − z/ρ) e^{z/ρ}`. -/
noncomputable def Efac (z rho : ℂ) : ℂ := (1 - z * rho⁻¹) * Complex.exp (z * rho⁻¹)

/-- The Hadamard factor is the Weierstrass primary factor `E₁` at `z/ρ`. -/
theorem Efac_eq_weierFactor1 (z rho : ℂ) :
    Efac z rho = CWeierFactor.weierFactor1 (z / rho) := rfl

/-- ORACLE (definition): spectral-theory/XiHadamardProd.v : KR. `r² (1 + 3 (1 + r) eʳ)`. -/
noncomputable def KR (r : ℝ) : ℝ := r ^ 2 * (1 + 3 * (1 + r) * Real.exp r)

/-- ORACLE: spectral-theory/XiHadamardProd.v : KR_nonneg. -/
theorem KR_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ KR r := by
  unfold KR; have := Real.exp_pos r; positivity

theorem KR_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : KR r ≤ KR s := by
  unfold KR
  have he := Real.exp_le_exp.2 hrs
  have h0 := Real.exp_pos r
  have h1 : 1 + 3 * (1 + r) * Real.exp r ≤ 1 + 3 * (1 + s) * Real.exp s := by
    have := mul_le_mul (by linarith : 1 + r ≤ 1 + s) he h0.le (by linarith)
    linarith
  exact mul_le_mul (pow_le_pow_left₀ hr hrs 2) h1 (by positivity) (by positivity)

/-- ORACLE: spectral-theory/XiHadamardProd.v : Efac_dev_le.
`‖Efac z ρ − 1‖ ≤ KR ‖z‖ · ‖ρ‖⁻²` for `1 ≤ ‖ρ‖`. -/
theorem Efac_dev_le (z rho : ℂ) (hrho : 1 ≤ ‖rho‖) :
    ‖Efac z rho - 1‖ ≤ KR ‖z‖ * (‖rho‖ ^ 2)⁻¹ := by
  set w := -(z * rho⁻¹) with hw
  have hshape : Efac z rho = (1 + w) * Complex.exp (-w) := by
    simp only [Efac, hw, neg_neg, sub_eq_add_neg]
  have hrpos : 0 < ‖rho‖ := by linarith
  have hmw : ‖w‖ = ‖z‖ / ‖rho‖ := by
    rw [hw, norm_neg, norm_mul, norm_inv, div_eq_mul_inv]
  have hmwZ : ‖w‖ ≤ ‖z‖ := by
    rw [hmw]; exact div_le_self (norm_nonneg _) hrho
  rw [hshape]
  refine (CWeierFactor.weier_dev_le w).trans ?_
  have hfac : (1 + ‖w‖) * Real.exp ‖w‖ ≤ (1 + ‖z‖) * Real.exp ‖z‖ :=
    mul_le_mul (by linarith) (Real.exp_le_exp.2 hmwZ) (Real.exp_pos _).le
      (by linarith [norm_nonneg z])
  have hsq : ‖w‖ ^ 2 = ‖z‖ ^ 2 * (‖rho‖ ^ 2)⁻¹ := by rw [hmw, div_pow, div_eq_mul_inv]
  rw [hsq, KR]
  have : 0 ≤ ‖z‖ ^ 2 * (‖rho‖ ^ 2)⁻¹ := by positivity
  calc ‖z‖ ^ 2 * (‖rho‖ ^ 2)⁻¹ * (1 + 3 * (1 + ‖w‖) * Real.exp ‖w‖)
      ≤ ‖z‖ ^ 2 * (‖rho‖ ^ 2)⁻¹ * (1 + 3 * (1 + ‖z‖) * Real.exp ‖z‖) :=
        mul_le_mul_of_nonneg_left (by linarith) this
    _ = _ := by ring

/-! ## B. List sums vs `sum_f_R0` -/

/-- ORACLE: spectral-theory/XiHadamardProd.v : sumlist_app. -/
theorem sumlist_app (f : ℂ → ℝ) (l1 l2 : List ℂ) :
    sumlist f (l1 ++ l2) = sumlist f l1 + sumlist f l2 :=
  XiZeroEnum.sumlist_append f l1 l2

/-- ORACLE: spectral-theory/XiHadamardProd.v : sumlist_takeN.
`sumlist invsq (takeN ρ (N+1)) = ∑_{n ≤ N} invsq ρₙ` (`sum_f_R0` is `∑ range (N+1)`). -/
theorem sumlist_takeN (rho : ℕ → ℂ) (N : ℕ) :
    sumlist invsq (takeN rho (N + 1)) = ∑ n ∈ range (N + 1), invsq (rho n) :=
  (XiZeroEnum.sum_range_eq_sumlist rho invsq (N + 1)).symm

/-! ## C. Summability of the deviations -/

/-- ORACLE: spectral-theory/XiHadamardProd.v : sumR0_le. -/
theorem sumR0_le (A B : ℕ → ℝ) (N : ℕ) (h : ∀ i, A i ≤ B i) :
    ∑ i ∈ range (N + 1), A i ≤ ∑ i ∈ range (N + 1), B i :=
  sum_le_sum fun i _ => h i

/-- ORACLE: spectral-theory/XiHadamardProd.v : enum_invsq_cap. -/
theorem enum_invsq_cap (rho : ℕ → ℂ) (He : ZeroEnum rho) (Hl : ∀ n, 1 ≤ ‖rho n‖) (N : ℕ) :
    ∑ n ∈ range (N + 1), invsq (rho n) ≤ 4 * agrow := by
  rw [← sumlist_takeN]; exact XiZeroEnum.enum_sum_bound rho He Hl (N + 1)

theorem devsum_hasSum_gen (rho : ℕ → ℂ) (Sb : ℝ) (Hlow : ∀ n, 1 ≤ ‖rho n‖)
    (Hsum : ∀ N, ∑ n ∈ range (N + 1), invsq (rho n) ≤ Sb) (z : ℂ) :
    ∃ T, HasSum (dev fun n => Efac z (rho n)) T := by
  have hSb : 0 ≤ Sb := (Hsum 0).trans' (by rw [sum_range_one]; unfold invsq; positivity)
  have hb : ∀ N, ∑ i ∈ range (N + 1), dev (fun n => Efac z (rho n)) i ≤ KR ‖z‖ * Sb := by
    intro N
    calc ∑ i ∈ range (N + 1), dev (fun n => Efac z (rho n)) i
        ≤ ∑ i ∈ range (N + 1), KR ‖z‖ * invsq (rho i) :=
          sumR0_le _ _ N fun i => Efac_dev_le z (rho i) (Hlow i)
      _ = KR ‖z‖ * ∑ i ∈ range (N + 1), invsq (rho i) := by rw [mul_sum]
      _ ≤ KR ‖z‖ * Sb := mul_le_mul_of_nonneg_left (Hsum N) (KR_nonneg _ (norm_nonneg _))
  have hs : Summable (dev fun n => Efac z (rho n)) := by
    refine summable_of_sum_range_le (c := KR ‖z‖ * Sb) (dev_nonneg _) fun n => ?_
    cases n with
    | zero => rw [Finset.sum_range_zero]; exact mul_nonneg (KR_nonneg _ (norm_nonneg _)) hSb
    | succ N => exact hb N
  exact ⟨_, hs.hasSum⟩

/-- ORACLE: spectral-theory/XiHadamardProd.v : Efac_devsum_cv_gen.
`∑ₙ ‖Efac z ρₙ − 1‖` converges, given `‖ρₙ‖ ≥ 1` and a uniform cap on `∑ 1/‖ρₙ‖²`. -/
theorem Efac_devsum_cv_gen (rho : ℕ → ℂ) (Sb : ℝ) (Hlow : ∀ n, 1 ≤ ‖rho n‖)
    (Hsum : ∀ N, ∑ n ∈ range (N + 1), invsq (rho n) ≤ Sb) (z : ℂ) :
    ∃ T, Tendsto (fun N => ∑ i ∈ range (N + 1), dev (fun n => Efac z (rho n)) i) atTop
      (𝓝 T) := by
  obtain ⟨T, hT⟩ := devsum_hasSum_gen rho Sb Hlow Hsum z
  exact ⟨T, (HT_iff _ T).2 hT⟩

/-- ORACLE: spectral-theory/XiHadamardProd.v : Efac_devsum_cv. -/
theorem Efac_devsum_cv (rho : ℕ → ℂ) (He : ZeroEnum rho) (Hl : ∀ n, 1 ≤ ‖rho n‖) (z : ℂ) :
    ∃ T, Tendsto (fun N => ∑ i ∈ range (N + 1), dev (fun n => Efac z (rho n)) i) atTop
      (𝓝 T) :=
  Efac_devsum_cv_gen rho (4 * agrow) Hl (enum_invsq_cap rho He Hl) z

/-! ## D. The product converges -/

/-- ORACLE: spectral-theory/XiHadamardProd.v : hadamard_prod_cv_gen.
The partial products `∏_{n ≤ N} Efac z ρₙ` converge (pointwise in `z`). -/
theorem hadamard_prod_cv_gen (rho : ℕ → ℂ) (Sb : ℝ) (Hlow : ∀ n, 1 ≤ ‖rho n‖)
    (Hsum : ∀ N, ∑ n ∈ range (N + 1), invsq (rho n) ≤ Sb) (z : ℂ) :
    ∃ P : ℂ, Tendsto (Pprod fun n => Efac z (rho n)) atTop (𝓝 P) := by
  obtain ⟨T, hT⟩ := devsum_hasSum_gen rho Sb Hlow Hsum z
  exact Pprod_cv _ T hT

/-- ORACLE: spectral-theory/XiHadamardProd.v : hadamard_prod_cv.
For an enumeration of the zeros of `ξ` with `‖ρₙ‖ ≥ 1`, the Hadamard partial products
converge at every `z`. -/
theorem hadamard_prod_cv (rho : ℕ → ℂ) (He : ZeroEnum rho) (Hl : ∀ n, 1 ≤ ‖rho n‖) (z : ℂ) :
    ∃ P : ℂ, Tendsto (Pprod fun n => Efac z (rho n)) atTop (𝓝 P) :=
  hadamard_prod_cv_gen rho (4 * agrow) Hl (enum_invsq_cap rho He Hl) z

/-! ## Beyond Rocq: the product as an entire function -/

/-- Admissible sequences: `‖ρₙ‖ ≥ 1` and `∑ ‖ρₙ‖⁻² < ∞`. -/
def HadSeq (rho : ℕ → ℂ) : Prop := (∀ n, 1 ≤ ‖rho n‖) ∧ Summable fun n => (‖rho n‖ ^ 2)⁻¹

/-- **Every enumeration of the zeros of `ξ` is admissible** (`Hlow` is a theorem). -/
theorem zeroEnum_hadSeq {rho : ℕ → ℂ} (h : ZeroEnum rho) : HadSeq rho :=
  ⟨XiHlow.xi_enum_mod_ge1 rho fun n =>
      XiZeroEnum.enum_is_zero rho h (rho n) (n + 1) (XiZeroEnum.mem_takeN.2 ⟨n, by omega, rfl⟩),
    h.summable⟩

theorem HadSeq.shift {rho : ℕ → ℂ} (h : HadSeq rho) (k : ℕ) : HadSeq fun n => rho (n + k) :=
  ⟨fun _ => h.1 _, (summable_nat_add_iff k).2 h.2⟩

/-- `hadamard_prod_cv` without `Hlow`. -/
theorem hadamard_prod_cv_uncond (rho : ℕ → ℂ) (He : ZeroEnum rho) (z : ℂ) :
    ∃ P : ℂ, Tendsto (Pprod fun n => Efac z (rho n)) atTop (𝓝 P) :=
  hadamard_prod_cv rho He (zeroEnum_hadSeq He).1 z

/-- The canonical product `∏' n, (1 − z/ρₙ) e^{z/ρₙ}`. -/
noncomputable def hadProd (rho : ℕ → ℂ) (z : ℂ) : ℂ := ∏' n, Efac z (rho n)

theorem HadSeq.dev_bound {rho : ℕ → ℂ} (h : HadSeq rho) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R)
    (n : ℕ) : ‖Efac z (rho n) - 1‖ ≤ KR R * (‖rho n‖ ^ 2)⁻¹ :=
  (Efac_dev_le z (rho n) (h.1 n)).trans
    (mul_le_mul_of_nonneg_right (KR_mono (norm_nonneg _) hz) (by positivity))

theorem HadSeq.dev_summable {rho : ℕ → ℂ} (h : HadSeq rho) (z : ℂ) :
    Summable fun n => ‖Efac z (rho n) - 1‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (h.dev_bound le_rfl)
    (h.2.mul_left (KR ‖z‖))

/-- **Unconditional convergence**: `HasProd (Efac z ρₙ) (hadProd ρ z)`. -/
theorem hadProd_hasProd {rho : ℕ → ℂ} (h : HadSeq rho) (z : ℂ) :
    HasProd (fun n => Efac z (rho n)) (hadProd rho z) := by
  have hm : Multipliable fun n => 1 + (Efac z (rho n) - 1) :=
    multipliable_one_add_of_summable (h.dev_summable z)
  simp only [add_sub_cancel] at hm
  exact hm.hasProd

/-- The Rocq limit is `hadProd ρ z`. -/
theorem hadProd_tendsto {rho : ℕ → ℂ} (h : HadSeq rho) (z : ℂ) :
    Tendsto (Pprod fun n => Efac z (rho n)) atTop (𝓝 (hadProd rho z)) :=
  (tendsto_add_atTop_iff_nat 1).2 (hadProd_hasProd h z).tendsto_prod_nat

theorem continuous_Efac (rho : ℂ) : Continuous fun z => Efac z rho := by
  unfold Efac; fun_prop

theorem differentiable_Efac (rho : ℂ) : Differentiable ℂ fun z => Efac z rho := by
  unfold Efac; fun_prop

/-- **Uniform convergence on every closed disc.** -/
theorem hadProd_hasProdUniformlyOn {rho : ℕ → ℂ} (h : HadSeq rho) (R : ℝ) :
    HasProdUniformlyOn (fun n z => Efac z (rho n)) (hadProd rho) (closedBall 0 R) := by
  have := Summable.hasProdUniformlyOn_nat_one_add (f := fun n z => Efac z (rho n) - 1)
    (isCompact_closedBall 0 R) (h.2.mul_left (KR R))
    (Eventually.of_forall fun n z hz => h.dev_bound (by simpa using hz) n)
    (fun n => ((continuous_Efac _).sub continuous_const).continuousOn)
  simpa only [add_sub_cancel] using this

/-- **Locally uniform convergence on `ℂ`.** -/
theorem hadProd_hasProdLocallyUniformlyOn {rho : ℕ → ℂ} (h : HadSeq rho) :
    HasProdLocallyUniformlyOn (fun n z => Efac z (rho n)) (hadProd rho) Set.univ := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK => ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  exact (hadProd_hasProdUniformlyOn h R).mono hR

/-- **The canonical product is entire.** -/
theorem hadProd_differentiable {rho : ℕ → ℂ} (h : HadSeq rho) :
    Differentiable ℂ (hadProd rho) := by
  rw [← differentiableOn_univ]
  refine ((hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn).1
    (hadProd_hasProdLocallyUniformlyOn h)).differentiableOn
    (Eventually.of_forall fun s => ?_) isOpen_univ
  exact (Differentiable.fun_finset_prod fun i _ => differentiable_Efac (rho i)).differentiableOn

theorem Efac_eq_zero_iff {z rho : ℂ} (hrho : rho ≠ 0) : Efac z rho = 0 ↔ z = rho := by
  simp only [Efac, mul_eq_zero, Complex.exp_ne_zero, or_false, sub_eq_zero]
  constructor
  · intro h; field_simp at h; exact h.symm
  · rintro rfl; field_simp

/-- **The zeros of the canonical product are exactly the `ρₙ`.** -/
theorem hadProd_eq_zero_iff {rho : ℕ → ℂ} (h : HadSeq rho) (z : ℂ) :
    hadProd rho z = 0 ↔ ∃ n, rho n = z := by
  have hne : ∀ n, rho n ≠ 0 := fun n hc => by have := h.1 n; rw [hc, norm_zero] at this; linarith
  constructor
  · intro h0
    by_contra hc
    push_neg at hc
    have := tprod_one_add_ne_zero_of_summable (f := fun n => Efac z (rho n) - 1)
      (fun n => by
        rw [add_sub_cancel]; exact fun e => hc n ((Efac_eq_zero_iff (hne n)).1 e).symm)
      (h.dev_summable z)
    simp only [add_sub_cancel] at this
    exact this h0
  · rintro ⟨n, rfl⟩
    exact tprod_of_exists_eq_zero ⟨n, (Efac_eq_zero_iff (hne n)).2 rfl⟩

/-- Splitting off the first `k` factors. -/
theorem hadProd_split {rho : ℕ → ℂ} (h : HadSeq rho) (k : ℕ) (z : ℂ) :
    hadProd rho z = (∏ i ∈ range k, Efac z (rho i)) * hadProd (fun n => rho (n + k)) z :=
  by
  -- `ℂ` is not a multiplicative group, so mathlib's `prod_mul_tprod_nat_add` does not apply
  have h1 := (tendsto_add_atTop_iff_nat k).2 (hadProd_hasProd h z).tendsto_prod_nat
  have h2 := ((hadProd_hasProd (h.shift k) z).tendsto_prod_nat).const_mul
    (∏ i ∈ range k, Efac z (rho i))
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  rw [add_comm n k, prod_range_add]
  simp only [add_comm k]

/-! ## Beyond Rocq: `ξ = hadProd ρ · H`, `H` entire and zero-free -/

/-- `Efac z ρ = (z − ρ) · (−ρ⁻¹) · e^{z/ρ}`. -/
theorem Efac_eq_lin (z rho : ℂ) (hrho : rho ≠ 0) :
    Efac z rho = (z - rho) * (-rho⁻¹ * Complex.exp (z * rho⁻¹)) := by
  unfold Efac; field_simp; ring

theorem takeN_succ (rho : ℕ → ℂ) (N : ℕ) : takeN rho (N + 1) = takeN rho N ++ [rho N] := by
  simp [takeN, List.range_succ]

/-- The finite part: `∏_{n<N} Efac z ρₙ = prodfac (takeN ρ N) z · c · e^{z s}`. -/
theorem prod_Efac_eq (rho : ℕ → ℂ) (hne : ∀ n, rho n ≠ 0) (N : ℕ) (z : ℂ) :
    ∏ i ∈ range N, Efac z (rho i) = prodfac (takeN rho N) z *
      ((∏ i ∈ range N, -(rho i)⁻¹) * Complex.exp (z * ∑ i ∈ range N, (rho i)⁻¹)) := by
  induction N with
  | zero => simp [takeN, prodfac]
  | succ N ih =>
    rw [prod_range_succ, ih, takeN_succ, XiZeroEnum.prodfac_append, prod_range_succ,
      sum_range_succ, mul_add, Complex.exp_add, Efac_eq_lin _ _ (hne N)]
    simp only [prodfac, mul_one]
    ring

/-- If `(z − w)^a g₁ = (z − w)^b g₂` with `g₁, g₂` continuous at `w` and `g₁ w ≠ 0`, then
`b ≤ a`. -/
theorem order_le_of_eq (w : ℂ) (a b : ℕ) (g1 g2 : ℂ → ℂ) (h1 : ContinuousAt g1 w)
    (h2 : ContinuousAt g2 w) (n1 : g1 w ≠ 0)
    (H : ∀ z, (z - w) ^ a * g1 z = (z - w) ^ b * g2 z) : b ≤ a := by
  by_contra hab
  push_neg at hab
  have hev : g1 =ᶠ[𝓝[≠] w] fun z => (z - w) ^ (b - a) * g2 z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : (z - w) ^ a ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hz)
    apply mul_left_cancel₀ hz0
    rw [H z, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hab.le]
  have hc : ContinuousAt (fun z => (z - w) ^ (b - a) * g2 z) w :=
    ((continuousAt_id.sub continuousAt_const).pow _).mul h2
  have t1 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := {w}ᶜ))
  have t2 := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {w}ᶜ))).congr' hev.symm
  have := tendsto_nhds_unique t1 t2
  rw [sub_self, zero_pow (by omega), zero_mul] at this
  exact n1 this

/-- **Multiplicities match.** If the prefix `takeN ρ N` peels `ξ` with a cofactor `G`
continuous and zero-free on `‖z‖ < R`, every later term has modulus `≥ R`. -/
theorem zeroEnum_tail_large {rho : ℕ → ℂ} (h : ZeroEnum rho) {R : ℝ} {N : ℕ} {G : ℂ → ℂ}
    (hid : ∀ z, XiC z = prodfac (takeN rho N) z * G z) (hG : Continuous G)
    (hne : ∀ z, ‖z‖ < R → G z ≠ 0) (m : ℕ) (hm : N ≤ m) : R ≤ ‖rho m‖ := by
  by_contra hlt
  push_neg at hlt
  set w := rho m
  obtain ⟨G', hG', hid'⟩ := (XiZeroDensity.XiPeel_iff _).1 (h.2.2.1 (m + 1))
  have hcount : (takeN rho N).count w + 1 ≤ (takeN rho (m + 1)).count w := by
    rw [takeN_succ, List.count_append]
    have hsub : (takeN rho N).Sublist (takeN rho m) :=
      (List.range_sublist.2 hm).map rho
    have := hsub.count_le w
    have h1 : List.count w [rho m] = 1 := by simp [w]
    omega
  have := order_le_of_eq w _ _
    (fun z => prodfac ((takeN rho N).filter fun x => !(x == w)) z * G z)
    (fun z => prodfac ((takeN rho (m + 1)).filter fun x => !(x == w)) z * G' z)
    (((XiPeelComplete.prodfac_differentiable _).continuous.mul hG).continuousAt)
    (((XiPeelComplete.prodfac_differentiable _).continuous.mul hG'.continuous).continuousAt)
    (mul_ne_zero (XiPeelEntire.prodfac_filter_ne _ w) (hne w hlt)) fun z => by
      have e1 := hid z
      have e2 := hid' z
      rw [XiPeelEntire.prodfac_count_split _ w z] at e1 e2
      rw [← mul_assoc, ← mul_assoc, ← e1, ← e2]
  omega

/-- On each disc `‖z‖ < R`: `ξ = hadProd ρ · Q` with `Q` holomorphic and zero-free there. -/
theorem local_factor {rho : ℕ → ℂ} (h : ZeroEnum rho) (R : ℝ) (hR : 0 < R) :
    ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q (ball 0 R) ∧ (∀ z ∈ ball (0 : ℂ) R, Q z ≠ 0) ∧
      ∀ z ∈ ball (0 : ℂ) R, XiC z = hadProd rho z * Q z := by
  have hs := (zeroEnum_hadSeq h)
  obtain ⟨N, G, hid, hGc, hGh, hGne⟩ := h.2.2.2 R hR
  have hGd : Differentiable ℂ G := fun z =>
    (hGh (‖z‖ + 1) z (by linarith)).choose_spec.differentiableAt
  have hne : ∀ n, rho n ≠ 0 := h.1
  set T := hadProd fun n => rho (n + N)
  set c : ℂ → ℂ := fun z =>
    (∏ i ∈ range N, -(rho i)⁻¹) * Complex.exp (z * ∑ i ∈ range N, (rho i)⁻¹)
  have hc0 : ∀ z, c z ≠ 0 := fun z =>
    mul_ne_zero (prod_ne_zero_iff.2 fun i _ => neg_ne_zero.2 (inv_ne_zero (hne i)))
      (Complex.exp_ne_zero _)
  have hT0 : ∀ z ∈ ball (0 : ℂ) R, T z ≠ 0 := by
    intro z hz hT
    obtain ⟨n, hn⟩ := (hadProd_eq_zero_iff (hs.shift N) z).1 hT
    have := zeroEnum_tail_large h hid ((CZeroListFactor.ptcont_iff G).1 hGc) hGne (n + N) (by omega)
    rw [hn] at this
    rw [mem_ball_zero_iff] at hz
    linarith
  have hsplit : ∀ z, hadProd rho z = prodfac (takeN rho N) z * c z * T z := fun z => by
    rw [hadProd_split hs N z, prod_Efac_eq rho hne N z, mul_assoc]
  refine ⟨fun z => G z / (c z * T z), ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine hGd.differentiableOn.div ?_ fun z hz => mul_ne_zero (hc0 z) (hT0 z hz)
    exact ((by fun_prop : Differentiable ℂ c).mul
      (hadProd_differentiable (hs.shift N))).differentiableOn
  · exact div_ne_zero (hGne z (mem_ball_zero_iff.1 hz)) (mul_ne_zero (hc0 z) (hT0 z hz))
  · rw [hid z, hsplit z]
    field_simp [hc0 z, hT0 z hz]

/-- Two cofactors on the same disc agree (the zeros of `hadProd` are countable). -/
theorem cofactor_unique {rho : ℕ → ℂ} (h : HadSeq rho) {R : ℝ} {Q1 Q2 : ℂ → ℂ}
    (h1 : ContinuousOn Q1 (ball 0 R)) (h2 : ContinuousOn Q2 (ball 0 R))
    (e : ∀ z ∈ ball (0 : ℂ) R, hadProd rho z * Q1 z = hadProd rho z * Q2 z) :
    Set.EqOn Q1 Q2 (ball 0 R) := by
  have hcount : (Set.range rho).Countable := Set.countable_range rho
  have hd : Dense (Set.range rho)ᶜ := hcount.dense_compl ℂ
  refine Set.EqOn.of_subset_closure (s := ball 0 R ∩ (Set.range rho)ᶜ) ?_ h1 h2
    Set.inter_subset_left (hd.open_subset_closure_inter isOpen_ball)
  rintro z ⟨hz, hz'⟩
  have h0 : hadProd rho z ≠ 0 := fun h0 => hz' ((hadProd_eq_zero_iff h z).1 h0)
  exact mul_left_cancel₀ h0 (e z hz)

/-- **Weierstrass factorisation of `ξ` along any enumeration of its zeros**:
`ξ = hadProd ρ · H` with `H` entire and nowhere zero. (Hadamard's theorem would add
`H = exp (A + B z)`; that step is not proved here, see the header.) -/
theorem xi_eq_hadProd_mul {rho : ℕ → ℂ} (h : ZeroEnum rho) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z, H z ≠ 0) ∧ ∀ z, XiC z = hadProd rho z * H z := by
  have hs := (zeroEnum_hadSeq h)
  choose Q hQd hQne hQid using fun R : {R : ℝ // 0 < R} => local_factor h R.1 R.2
  let r : ℂ → {R : ℝ // 0 < R} := fun z => ⟨‖z‖ + 1, by positivity⟩
  have hz_in : ∀ z : ℂ, z ∈ ball (0 : ℂ) (r z).1 := fun z => by
    rw [mem_ball_zero_iff]; simp [r]
  -- on the smaller of two discs, the cofactors agree
  have hagree : ∀ (R1 R2 : {R : ℝ // 0 < R}) (z : ℂ), ‖z‖ < R1.1 → ‖z‖ < R2.1 →
      Q R1 z = Q R2 z := by
    intro R1 R2 z h1 h2
    have hsub1 : ball (0 : ℂ) (min R1.1 R2.1) ⊆ ball 0 R1.1 := ball_subset_ball (min_le_left _ _)
    have hsub2 : ball (0 : ℂ) (min R1.1 R2.1) ⊆ ball 0 R2.1 :=
      ball_subset_ball (min_le_right _ _)
    refine cofactor_unique hs ((hQd R1).continuousOn.mono hsub1)
      ((hQd R2).continuousOn.mono hsub2) (fun w hw => ?_) (mem_ball_zero_iff.2 (lt_min h1 h2))
    rw [← hQid R1 w (hsub1 hw), ← hQid R2 w (hsub2 hw)]
  refine ⟨fun z => Q (r z) z, fun z0 => ?_, fun z => hQne _ z (hz_in z),
    fun z => hQid _ z (hz_in z)⟩
  have hev : (fun z => Q (r z) z) =ᶠ[𝓝 z0] Q (r z0) := by
    filter_upwards [isOpen_ball.mem_nhds (hz_in z0)] with z hz
    exact hagree _ _ z (mem_ball_zero_iff.1 (hz_in z)) (mem_ball_zero_iff.1 hz)
  exact (((hQd (r z0)) z0 (hz_in z0)).differentiableAt
    (isOpen_ball.mem_nhds (hz_in z0))).congr_of_eventuallyEq hev

/-- The factorisation for the enumeration of `XiZeroEnum` (sorted by modulus). -/
theorem xi_hadamard_weierstrass :
    ∃ rho : ℕ → ℂ, ZeroEnum rho ∧ Monotone (fun n => ‖rho n‖) ∧
      Differentiable ℂ (hadProd rho) ∧
      ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z, H z ≠ 0) ∧
        ∀ z, XiC z = hadProd rho z * H z := by
  obtain ⟨rho, h, hm⟩ := XiZeroEnum.zeroEnum_exists
  exact ⟨rho, h, hm, hadProd_differentiable (zeroEnum_hadSeq h), xi_eq_hadProd_mul h⟩

end TDLean.Spectral.XiHadamardProd
