/-
  TDLean.Constructive.CxSymReal -- **eigenvalues of a real symmetric matrix are real** (Move 9, stage 3; W842).

  A real symmetric `(n+1) × (n+1)` matrix `A` (`A i j ≈ A j i`) and a complex eigenvector `v = a + ib` with eigenvalue
  `z = s + it`, written in real coordinates: `A a = s a − t b`, `A b = s b + t a`. If `‖v‖² ≥ ε > 0` then `t = 0`
  (**`Cx.sr_eig_real`**). This is the `v̄ᵀAv` argument: `Σᵢ (aᵢ (Ab)ᵢ − bᵢ (Aa)ᵢ)` equals `t‖v‖²` by the eigen-equations
  and `0` by symmetry (swap of a double sum).

  Constructively the eigenvector is a hypothesis: a zero of `det(zI − A)` does not by itself produce a vector apart
  from `0` (rank is not decidable over the reals), so the determinant form is not derived here.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxIharaSig

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- Matrix–vector product, row `i`: `Σ_{j ≤ n} A i j · w j`. -/
abbrev srMV (A : Nat → Nat → R) (w : Nat → R) (n i : Nat) : R := R.sumR (fun j => A i j * w j) n

theorem sr_swap (G : Nat → Nat → R) (M : Nat) : ∀ N,
    R.Eqv (R.sumR (fun i => R.sumR (fun j => G i j) M) N) (R.sumR (fun j => R.sumR (fun i => G i j) N) M)
  | 0 => R.eqv_refl _
  | N + 1 => R.eqv_trans (R.add_respects (sr_swap G M N) (R.eqv_refl _)) (R.eqv_symm (R.sumR_add _ _ M))

/-- `Σᵢ (aᵢ (Ab)ᵢ − bᵢ (Aa)ᵢ) = 0` for symmetric `A`. -/
theorem sr_antisym {A : Nat → Nat → R} {n : Nat} (hA : ∀ i j, R.Eqv (A i j) (A j i)) (a b : Nat → R) :
    R.Eqv (R.sumR (fun i => a i * srMV A b n i + -(b i * srMV A a n i)) n) (R.ofQ 0) := by
  have h1 : R.Eqv (R.sumR (fun i => a i * srMV A b n i + -(b i * srMV A a n i)) n)
      (R.sumR (fun i => R.sumR (fun j => A i j * (a i * b j)) n) n +
        -R.sumR (fun i => R.sumR (fun j => A i j * (b i * a j)) n) n) := by
    refine R.eqv_trans (R.sumR_add _ _ n) (R.add_respects ?_ (R.eqv_trans (R.sumR_neg _ n) (R.neg_respects ?_)))
    · refine R.sumR_congr fun i _ => R.eqv_trans (R.eqv_symm (R.sumR_smul _ _ n)) (R.sumR_congr fun j _ => ?_)
      exact RE.eqv [a i, A i j, b j] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
        (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun v => by qrc
    · refine R.sumR_congr fun i _ => R.eqv_trans (R.eqv_symm (R.sumR_smul _ _ n)) (R.sumR_congr fun j _ => ?_)
      exact RE.eqv [b i, A i j, a j] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
        (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun v => by qrc
  have h2 : R.Eqv (R.sumR (fun i => R.sumR (fun j => A i j * (b i * a j)) n) n)
      (R.sumR (fun i => R.sumR (fun j => A i j * (a i * b j)) n) n) := by
    refine R.eqv_trans (sr_swap _ n n) (R.sumR_congr fun j _ => R.sumR_congr fun i _ => ?_)
    refine R.eqv_trans (R.mul_respects (hA i j) (R.eqv_refl _)) ?_
    exact RE.eqv [A j i, b i, a j] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.var 0) (.mul (.var 2) (.var 1))) fun v => by qrc
  refine R.eqv_trans h1 (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects h2)) ?_)
  exact RE.eqv [R.sumR (fun i => R.sumR (fun j => A i j * (a i * b j)) n) n] (e1 := .add (.var 0) (.neg (.var 0)))
    (e2 := .const 0) fun v => by qrc

/-- **Eigenvalues of a real symmetric matrix are real.** `A a = s a − t b`, `A b = s b + t a`, `‖a + ib‖² ≥ ε` ⇒ `t = 0`. -/
theorem sr_eig_real {A : Nat → Nat → R} {n m : Nat} (hA : ∀ i j, R.Eqv (A i j) (A j i)) {a b : Nat → R} {s t : R}
    (ha : ∀ i, i ≤ n → R.Eqv (srMV A a n i) (s * a i + -(t * b i)))
    (hb : ∀ i, i ≤ n → R.Eqv (srMV A b n i) (s * b i + t * a i))
    (hv : R.Le (R.ofQ (invSucc m)) (R.sumR (fun i => a i * a i + b i * b i) n)) : R.Eqv t (R.ofQ 0) := by
  have h1 : R.Eqv (R.sumR (fun i => a i * srMV A b n i + -(b i * srMV A a n i)) n)
      (R.sumR (fun i => a i * a i + b i * b i) n * t) := by
    refine R.eqv_trans (R.sumR_congr fun i hi => ?_) (R.eqv_trans (R.sumR_smul t _ n) (R.mul_comm _ _))
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (hb i hi))
      (R.neg_respects (R.mul_respects (R.eqv_refl _) (ha i hi)))) ?_
    exact RE.eqv [a i, b i, s, t] (e1 := .add (.mul (.var 0) (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0))))
      (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1)))))))
      (e2 := .mul (.var 3) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) fun v => by qrc
  exact ih_zero_of_mul_apart (R.le_trans hv (R.le_abs_self' _)) (R.eqv_trans (R.eqv_symm h1) (sr_antisym hA a b))

end Cx

end TDLean.Constructive
