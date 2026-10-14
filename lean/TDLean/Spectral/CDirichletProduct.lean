/-
  TDLean.Spectral.CDirichletProduct

  ORACLE: spectral-theory/CDirichletProduct.v

  WHAT IS PROVED. All three Rocq results. `CUn_cv_mul`, `CUn_cv_minus`: limits of complex
  sequences pass through products and differences. `cdirichlet_product`: for `A B : ℕ → ℂ`, if
  `Σ_{d≤N} A_d → SA`, `Σ_{m≤N} B_m → SB` and the absolute partial sums `Σ_{d≤N} |A_d|`,
  `Σ_{m≤N} |B_m|` converge, then the Dirichlet-convolution series converges to the product:
  `Σ_{n≤N} Σ_{d∣n} A_d B_{n/d} → SA · SB` (sums from `1`). Route (as in Rocq): the square
  `P_N = (Σ_{≤N} A)(Σ_{≤N} B)` differs from the hyperbolic sum `H_N` by the corner, bounded by
  `CDirichletExhaustion.Csq_hyp_bound`, which tends to `0` by `CDirichletTail.corner_cv0`;
  `P_N → SA · SB`; and `H_N` is the convolution partial sum (`CHyperbolaSwap.Chyperbola_swap`).

  MATHLIB IDENTIFICATIONS. Rocq's `CUn_cv u l` / `Un_cv u l` are `Tendsto u atTop (𝓝 l)`
  (`CSeries.CUn_cv_iff`, `CoqReals.Un_cv_iff`, exact) and are stated so here; `CUn_cv_mul`,
  `CUn_cv_minus` are `Tendsto.mul`, `Tendsto.sub`. `Cls (seq 1 N) f = Σ_{n ∈ Icc 1 N} f n` and
  `Cls (divisors n) f = Σ_{d ∈ n.divisors} f d`; `cdirichlet_product_finset` is the theorem in
  that form, and for `A B : ArithmeticFunction ℂ` the inner sum is `(A * B) n`
  (`cdirichlet_product_arith`). From `Summable ‖A‖`, `Summable ‖B‖` this is wave 14's
  `CDirichletTail.tendsto_sum_dirichlet_mul`; the Rocq hypotheses only concern the partial
  sums from `1` (`A 0`, `B 0` play no role); convergence of the nonnegative partial sums
  `Σ |A_d|` amounts to summability of `|A_d|` over `d ≥ 1` (remark, not formalised).

  FINDINGS. True as stated, none vacuous. The hypotheses `Σ A_d → SA`, `Σ B_m → SB` are
  implied by the absolute ones (absolute convergence; remark, not formalised), so they only
  name the limits. Axioms: the
  standard three.
-/
import TDLean.Spectral.CDirichletTail
import TDLean.Spectral.CSeries

namespace TDLean.Spectral.CDirichletProduct

open Finset Filter Topology
open TDLean.Spectral.CListSum (Cls)
open TDLean.Spectral.RealMobius (Rls)
open TDLean.Spectral.VonMangoldtGlobal (divisors divisors_nodup divisors_toFinset)
open TDLean.Spectral.CDirichletExhaustion (Chyp Csq_hyp_bound Cls_range'_eq)

/-- ORACLE: spectral-theory/CDirichletProduct.v : CUn_cv_mul. -/
theorem CUn_cv_mul (u v : ℕ → ℂ) (a c : ℂ) (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 c)) : Tendsto (fun n => u n * v n) atTop (𝓝 (a * c)) :=
  hu.mul hv

/-- ORACLE: spectral-theory/CDirichletProduct.v : CUn_cv_minus. -/
theorem CUn_cv_minus (u v : ℕ → ℂ) (a c : ℂ) (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 c)) : Tendsto (fun n => u n - v n) atTop (𝓝 (a - c)) :=
  hu.sub hv

/-- `CUn_cv_mul` with Rocq's `CUn_cv` (`CSeries.CUn_cv_iff`). -/
theorem CUn_cv_mul' (u v : ℕ → ℂ) (a c : ℂ) (hu : CSeries.CUn_cv u a) (hv : CSeries.CUn_cv v c) :
    CSeries.CUn_cv (fun n => u n * v n) (a * c) := by
  rw [CSeries.CUn_cv_iff] at *; exact hu.mul hv

/-- ORACLE: spectral-theory/CDirichletProduct.v : cdirichlet_product.
`Σ_{n≤N} Σ_{d∣n} A_d B_{n/d} → SA · SB` under absolute convergence. -/
theorem cdirichlet_product (A B : ℕ → ℂ) (SA SB : ℂ) (TA TB : ℝ)
    (hA : Tendsto (fun N => Cls (List.range' 1 N) A) atTop (𝓝 SA))
    (hB : Tendsto (fun N => Cls (List.range' 1 N) B) atTop (𝓝 SB))
    (hTA : Tendsto (fun N => Rls (List.range' 1 N) (fun d => ‖A d‖)) atTop (𝓝 TA))
    (hTB : Tendsto (fun N => Rls (List.range' 1 N) (fun m => ‖B m‖)) atTop (𝓝 TB)) :
    Tendsto (fun N => Cls (List.range' 1 N)
      (fun n => Cls (divisors n) (fun d => A d * B (n / d)))) atTop (𝓝 (SA * SB)) := by
  have hC := CDirichletTail.corner_cv0 (fun d => ‖A d‖) (fun m => ‖B m‖) TA TB
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hTA hTB
  have hD : Tendsto (fun N => Cls (List.range' 1 N) A * Cls (List.range' 1 N) B - Chyp N A B)
      atTop (𝓝 0) :=
    squeeze_zero_norm (fun N => Csq_hyp_bound N A B) hC
  have hH : Tendsto (fun N => Chyp N A B) atTop (𝓝 (SA * SB)) := by
    simpa using (hA.mul hB).sub hD
  refine hH.congr fun N => ?_
  rw [Chyp, CHyperbolaSwap.Chyperbola_swap (fun d m => A d * B m) N]

/-- `cdirichlet_product` over `Finset.Icc` and `Nat.divisors`. -/
theorem cdirichlet_product_finset (A B : ℕ → ℂ) (SA SB : ℂ) (TA TB : ℝ)
    (hA : Tendsto (fun N => ∑ n ∈ Icc 1 N, A n) atTop (𝓝 SA))
    (hB : Tendsto (fun N => ∑ n ∈ Icc 1 N, B n) atTop (𝓝 SB))
    (hTA : Tendsto (fun N => ∑ n ∈ Icc 1 N, ‖A n‖) atTop (𝓝 TA))
    (hTB : Tendsto (fun N => ∑ n ∈ Icc 1 N, ‖B n‖) atTop (𝓝 TB)) :
    Tendsto (fun N => ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, A d * B (n / d)) atTop
      (𝓝 (SA * SB)) := by
  have Rls_Icc : ∀ (u : ℕ → ℝ) N, Rls (List.range' 1 N) u = ∑ n ∈ Icc 1 N, u n := by
    intro u N
    rw [RealMobius.Rls_eq_finset_sum _ _ List.nodup_range']
    congr 1; ext x; simp only [List.mem_toFinset, List.mem_range'_1, mem_Icc]; omega
  have h := cdirichlet_product A B SA SB TA TB (by simpa only [Cls_range'_eq] using hA)
    (by simpa only [Cls_range'_eq] using hB) (by simpa only [Rls_Icc] using hTA)
    (by simpa only [Rls_Icc] using hTB)
  refine h.congr fun N => ?_
  rw [Cls_range'_eq]
  refine sum_congr rfl fun n _ => ?_
  rw [CListSum.Cls_eq_finset_sum _ (divisors_nodup n), divisors_toFinset]

/-- For arithmetic functions the inner sum is the Dirichlet convolution:
`Σ_{n≤N} (A * B) n → SA · SB`. -/
theorem cdirichlet_product_arith (A B : ArithmeticFunction ℂ) (SA SB : ℂ) (TA TB : ℝ)
    (hA : Tendsto (fun N => ∑ n ∈ Icc 1 N, A n) atTop (𝓝 SA))
    (hB : Tendsto (fun N => ∑ n ∈ Icc 1 N, B n) atTop (𝓝 SB))
    (hTA : Tendsto (fun N => ∑ n ∈ Icc 1 N, ‖A n‖) atTop (𝓝 TA))
    (hTB : Tendsto (fun N => ∑ n ∈ Icc 1 N, ‖B n‖) atTop (𝓝 TB)) :
    Tendsto (fun N => ∑ n ∈ Icc 1 N, (A * B) n) atTop (𝓝 (SA * SB)) := by
  refine (cdirichlet_product_finset A B SA SB TA TB hA hB hTA hTB).congr fun N => ?_
  refine sum_congr rfl fun n _ => ?_
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d m => A d * B m)]

end TDLean.Spectral.CDirichletProduct
