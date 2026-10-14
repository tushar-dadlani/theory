/-
  TDLean.Spectral.CDirichletExhaustion

  ORACLE: spectral-theory/CDirichletExhaustion.v

  WHAT IS PROVED. All five Rocq results and both definitions. For `A B : ℕ → ℂ`, the square
  partial product `P_N = (Σ_{d≤N} A_d)(Σ_{m≤N} B_m)` is the nested double sum
  (`Csq_eq_nested`); the hyperbolic partial sum `Chyp N A B = Σ_{d≤N} Σ_{m≤N/d} A_d B_m` plus the
  corner `Ccorner N A B = Σ_{d≤N} Σ_{N/d<m≤N} A_d B_m` is `P_N` (`Csq_split`, via the list split
  `seq_split_div`); hence `‖P_N − H_N‖ ≤ Σ_{d≤N} |A_d| Σ_{N/d<m≤N} |B_m|` (`Csq_hyp_bound`).
  `Cls_add` is additivity of the list sum. All sums run from `1` (Rocq `seq 1 N` is
  `List.range' 1 N`).

  MATHLIB IDENTIFICATIONS. `Cls (range' 1 N) f = Σ_{n ∈ Icc 1 N} f n`. The hyperbolic sum is the
  summatory function of the Dirichlet convolution: `Chyp N A B = Σ_{n ∈ Icc 1 N} Σ_{d ∣ n} A_d
  B_{n/d}` (`Chyp_eq_divisors`), and for `f g : ArithmeticFunction ℂ`,
  `Chyp N f g = Σ_{n ∈ Icc 1 N} (f * g) n` (`Chyp_eq_dirichlet`, via wave 2's
  `CHyperIter.Chyper_iter_dirichlet`). So `Csq_hyp_bound` bounds
  `(Σ_{≤N} f)(Σ_{≤N} g) − Σ_{≤N} (f * g)` (`sq_sub_dirichlet_bound`). The limit `→ 0` is
  `CDirichletTail.corner_cv0`; the assembled statement is
  `CDirichletTail.tendsto_sum_dirichlet_mul`.

  FINDINGS. All true as stated, none vacuous. Axioms: the standard three.
-/
import TDLean.Spectral.CHyperbolaSwap

namespace TDLean.Spectral.CDirichletExhaustion

open Finset
open TDLean.Spectral.CListSum (Cls Cls_eq Cls_app Cls_scal Cls_ext Cmod_Cls_le
  Cls_eq_finset_sum)
open TDLean.Spectral.RealMobius (Rls Rls_ext Rls_scal)

/-- ORACLE: spectral-theory/CDirichletExhaustion.v : Cls_add. -/
theorem Cls_add {A : Type*} (f g : A → ℂ) (l : List A) :
    Cls l (fun x => f x + g x) = Cls l f + Cls l g := by
  simp only [Cls_eq, List.sum_map_add]

/-- ORACLE: spectral-theory/CDirichletExhaustion.v : Chyp.
The hyperbolic partial sum `Σ_{d≤N} Σ_{m≤N/d} A_d B_m`. -/
noncomputable def Chyp (N : ℕ) (A B : ℕ → ℂ) : ℂ :=
  Cls (List.range' 1 N) (fun d => Cls (List.range' 1 (N / d)) (fun m => A d * B m))

/-- ORACLE: spectral-theory/CDirichletExhaustion.v : Ccorner.
The corner `Σ_{d≤N} Σ_{N/d<m≤N} A_d B_m`. -/
noncomputable def Ccorner (N : ℕ) (A B : ℕ → ℂ) : ℂ :=
  Cls (List.range' 1 N)
    (fun d => Cls (List.range' (N / d + 1) (N - N / d)) (fun m => A d * B m))

/-- `seq 1 N = seq 1 K ++ seq (K+1) (N−K)` for `K ≤ N`. -/
theorem range'_split {N K : ℕ} (hK : K ≤ N) :
    List.range' 1 N = List.range' 1 K ++ List.range' (K + 1) (N - K) := by
  rw [show K + 1 = 1 + K by omega, List.range'_append_1]; congr 1; omega

/-- ORACLE: spectral-theory/CDirichletExhaustion.v : seq_split_div. -/
theorem seq_split_div (N d : ℕ) (g : ℕ → ℂ) :
    Cls (List.range' 1 N) g
      = Cls (List.range' 1 (N / d)) g + Cls (List.range' (N / d + 1) (N - N / d)) g := by
  rw [range'_split (Nat.div_le_self N d), Cls_app]

/-- ORACLE: spectral-theory/CDirichletExhaustion.v : Csq_eq_nested. -/
theorem Csq_eq_nested (N : ℕ) (A B : ℕ → ℂ) :
    Cls (List.range' 1 N) A * Cls (List.range' 1 N) B
      = Cls (List.range' 1 N) (fun d => Cls (List.range' 1 N) (fun m => A d * B m)) := by
  rw [mul_comm, Cls_scal]
  refine Cls_ext _ _ _ fun d _ => ?_
  rw [mul_comm, Cls_scal]

/-- ORACLE: spectral-theory/CDirichletExhaustion.v : Csq_split.
Square = hyperbola + corner. -/
theorem Csq_split (N : ℕ) (A B : ℕ → ℂ) :
    Cls (List.range' 1 N) A * Cls (List.range' 1 N) B = Chyp N A B + Ccorner N A B := by
  rw [Csq_eq_nested, Chyp, Ccorner, ← Cls_add]
  exact Cls_ext _ _ _ fun d _ => seq_split_div N d _

/-- ORACLE: spectral-theory/CDirichletExhaustion.v : Csq_hyp_bound.
`‖P_N − H_N‖ ≤ Σ_{d≤N} |A_d| Σ_{N/d<m≤N} |B_m|`. -/
theorem Csq_hyp_bound (N : ℕ) (A B : ℕ → ℂ) :
    ‖Cls (List.range' 1 N) A * Cls (List.range' 1 N) B - Chyp N A B‖
      ≤ Rls (List.range' 1 N)
          (fun d => ‖A d‖ * Rls (List.range' (N / d + 1) (N - N / d)) (fun m => ‖B m‖)) := by
  rw [Csq_split, add_sub_cancel_left, Ccorner]
  refine (Cmod_Cls_le _ _).trans ?_
  refine List.sum_le_sum fun d _ => ?_
  refine (Cmod_Cls_le _ _).trans (le_of_eq ?_)
  show _ = ‖A d‖ * Rls _ _
  rw [Rls_scal]
  exact Rls_ext _ _ _ fun m _ => norm_mul _ _

/-! ## Identifications -/

/-- `Cls` over `seq 1 N` is the `Finset.Icc 1 N` sum. -/
theorem Cls_range'_eq (f : ℕ → ℂ) (N : ℕ) :
    Cls (List.range' 1 N) f = ∑ n ∈ Icc 1 N, f n := by
  rw [Cls_eq_finset_sum _ List.nodup_range']
  congr 1; ext x; simp only [List.mem_toFinset, List.mem_range'_1, mem_Icc]; omega

/-- The hyperbolic sum is the partial sum of the divisor (convolution) sums. -/
theorem Chyp_eq_divisors (N : ℕ) (A B : ℕ → ℂ) :
    Chyp N A B = ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, A d * B (n / d) := by
  rw [CHyperbolaSwap.Chyperbola_swap_finset (fun d m => A d * B m) N, Chyp, Cls_range'_eq]
  exact sum_congr rfl fun d _ => Cls_range'_eq _ _

/-- For arithmetic functions the hyperbolic sum is the summatory function of `f * g`. -/
theorem Chyp_eq_dirichlet (N : ℕ) (f g : ArithmeticFunction ℂ) :
    Chyp N f g = ∑ n ∈ Icc 1 N, (f * g) n := by
  rw [CHyperIter.Chyper_iter_dirichlet, Chyp, Cls_range'_eq]
  refine sum_congr rfl fun d _ => ?_
  rw [Cls_range'_eq, mul_sum]

/-- `Csq_hyp_bound` for arithmetic functions:
`‖(Σ_{≤N} f)(Σ_{≤N} g) − Σ_{≤N} (f * g)‖ ≤ Σ_{d≤N} |f d| Σ_{N/d<m≤N} |g m|`. -/
theorem sq_sub_dirichlet_bound (N : ℕ) (f g : ArithmeticFunction ℂ) :
    ‖(∑ n ∈ Icc 1 N, f n) * (∑ n ∈ Icc 1 N, g n) - ∑ n ∈ Icc 1 N, (f * g) n‖
      ≤ Rls (List.range' 1 N)
          (fun d => ‖f d‖ * Rls (List.range' (N / d + 1) (N - N / d)) (fun m => ‖g m‖)) := by
  have h := Csq_hyp_bound N f g
  rwa [Chyp_eq_dirichlet, Cls_range'_eq, Cls_range'_eq] at h

end TDLean.Spectral.CDirichletExhaustion
