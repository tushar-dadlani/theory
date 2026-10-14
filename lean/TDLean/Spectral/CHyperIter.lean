/-
  TDLean.Spectral.CHyperIter

  ORACLE: spectral-theory/CHyperIter.v

  WHAT IS PROVED. All seven Rocq results. `hyper_iter_gen`: for any `G : ℕ → ℕ → ℝ`,
  `∑_{n≤X} ∑_{d≤X, d∣n} G d (n/d) = ∑_{d≤X} ∑_{e≤X/d} G d e` (all sums from `1`);
  `CS F X = ∑_{n=1}^{X} F n` over `ℂ` (recursive, as in Rocq; `CS_eq_sum` identifies it with
  `∑ n ∈ Finset.Icc 1 X, F n`) with `Re`/`Im`/extensionality/scalar lemmas; and the complex
  identities `Chyper_iter_gen` and `Chyper_iter`
  (`∑_{n≤X} ∑_{d∣n} a_d b_{n/d} = ∑_{d≤X} a_d ∑_{e≤X/d} b_e`), obtained, as in Rocq, from two
  instances of the real one.

  MATHLIB IDENTIFICATIONS. `RS` is `HyperbolaSplit.RS` (`= ∑ n ∈ Icc 1 X`). The inner sum of
  `Chyper_iter` is the Dirichlet convolution: `Chyper_iter_dirichlet` states, for
  `f g : ArithmeticFunction ℂ`, `∑_{n ∈ [1,X]} (f * g) n = ∑_{d ∈ [1,X]} f d ∑_{e ∈ [1,X/d]} g e`
  (`ArithmeticFunction.mul_apply`, `Nat.sum_divisorsAntidiagonal`).

  FINDINGS. All true as stated, none vacuous. As the Rocq header itself says, the file is
  redundant with `CHyperbolaSwap.Chyperbola_swap`; `hyper_iter_gen` is a genuine
  generalisation of `HyperbolaSplit.hyper_iter` (which is its instance `G d e = a_d b_e`).
  Axioms: the standard three.
-/
import TDLean.Spectral.HyperbolaSplit
import Mathlib.Analysis.Complex.Basic

namespace TDLean.Spectral.CHyperIter

open Finset HyperbolaSplit

/-! ## Part A -- the real identity for a general summand -/

/-- ORACLE: spectral-theory/CHyperIter.v : hyper_iter_gen. -/
theorem hyper_iter_gen (G : ℕ → ℕ → ℝ) (X : ℕ) :
    RS (fun n => RS (fun d => if n % d = 0 then G d (n / d) else 0) X) X
      = RS (fun d => RS (fun e => G d e) (X / d)) X := by
  rw [RS_swap]
  refine RS_ext _ _ X fun d hd => ?_
  rw [RS_indic_div (fun n => G d (n / d)) d X hd.1]
  refine RS_ext _ _ _ fun e _ => ?_
  simp only [Nat.mul_div_cancel_left e (show 0 < d by omega)]

/-! ## Part B -- `CS`, the 1-indexed complex partial sum -/

/-- `CS F X = ∑_{n=1}^{X} F n`. -/
def CS (F : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | X + 1 => CS F X + F (X + 1)

theorem CS_eq_sum (F : ℕ → ℂ) (X : ℕ) : CS F X = ∑ n ∈ Icc 1 X, F n := by
  induction X with
  | zero => simp [CS]
  | succ X ih => rw [CS, ih, Finset.sum_Icc_succ_top (by omega)]

/-- ORACLE: spectral-theory/CHyperIter.v : CS_Re. -/
theorem CS_Re (F : ℕ → ℂ) (X : ℕ) : (CS F X).re = RS (fun n => (F n).re) X := by
  rw [CS_eq_sum, RS_eq_sum, Complex.re_sum]

/-- ORACLE: spectral-theory/CHyperIter.v : CS_Im. -/
theorem CS_Im (F : ℕ → ℂ) (X : ℕ) : (CS F X).im = RS (fun n => (F n).im) X := by
  rw [CS_eq_sum, RS_eq_sum, Complex.im_sum]

/-- ORACLE: spectral-theory/CHyperIter.v : CS_ext. -/
theorem CS_ext (F G : ℕ → ℂ) (X : ℕ) (h : ∀ n, 1 ≤ n ∧ n ≤ X → F n = G n) :
    CS F X = CS G X := by
  rw [CS_eq_sum, CS_eq_sum]
  exact sum_congr rfl fun n hn => h n (mem_Icc.1 hn)

/-- ORACLE: spectral-theory/CHyperIter.v : CS_scal. -/
theorem CS_scal (c : ℂ) (F : ℕ → ℂ) (X : ℕ) : CS (fun n => c * F n) X = c * CS F X := by
  simp [CS_eq_sum, mul_sum]

/-! ## Part C -- the complex identity -/

/-- ORACLE: spectral-theory/CHyperIter.v : Chyper_iter_gen. -/
theorem Chyper_iter_gen (G : ℕ → ℕ → ℂ) (X : ℕ) :
    CS (fun n => CS (fun d => if n % d = 0 then G d (n / d) else 0) X) X
      = CS (fun d => CS (fun e => G d e) (X / d)) X := by
  apply Complex.ext
  · rw [CS_Re, CS_Re]
    calc _ = RS (fun n => RS (fun d => if n % d = 0 then (G d (n / d)).re else 0) X) X :=
          RS_ext _ _ X fun n _ => by
            rw [CS_Re]; exact RS_ext _ _ X fun d _ => by split_ifs <;> simp
      _ = RS (fun d => RS (fun e => (G d e).re) (X / d)) X :=
          hyper_iter_gen (fun d e => (G d e).re) X
      _ = _ := RS_ext _ _ X fun d _ => (CS_Re _ _).symm
  · rw [CS_Im, CS_Im]
    calc _ = RS (fun n => RS (fun d => if n % d = 0 then (G d (n / d)).im else 0) X) X :=
          RS_ext _ _ X fun n _ => by
            rw [CS_Im]; exact RS_ext _ _ X fun d _ => by split_ifs <;> simp
      _ = RS (fun d => RS (fun e => (G d e).im) (X / d)) X :=
          hyper_iter_gen (fun d e => (G d e).im) X
      _ = _ := RS_ext _ _ X fun d _ => (CS_Im _ _).symm

/-- ORACLE: spectral-theory/CHyperIter.v : Chyper_iter.
`∑_{n≤X} ∑_{d≤X, d∣n} a_d b_{n/d} = ∑_{d≤X} a_d ∑_{e≤X/d} b_e` over `ℂ`. -/
theorem Chyper_iter (a b : ℕ → ℂ) (X : ℕ) :
    CS (fun n => CS (fun d => if n % d = 0 then a d * b (n / d) else 0) X) X
      = CS (fun d => a d * CS b (X / d)) X := by
  rw [Chyper_iter_gen (fun d e => a d * b e) X]
  exact CS_ext _ _ X fun d _ => CS_scal _ _ _

open ArithmeticFunction in
/-- `Chyper_iter` for the Dirichlet convolution of complex arithmetic functions. -/
theorem Chyper_iter_dirichlet (f g : ArithmeticFunction ℂ) (X : ℕ) :
    ∑ n ∈ Icc 1 X, (f * g) n = ∑ d ∈ Icc 1 X, f d * ∑ e ∈ Icc 1 (X / d), g e := by
  have h := Chyper_iter f g X
  simp only [CS_eq_sum] at h
  rw [← h]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_Icc] at hn
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => f x * g y), ← sum_filter]
  congr 1; ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨h1, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (by omega), (Nat.le_of_dvd (by omega) h1).trans hn.2⟩,
      Nat.mod_eq_zero_of_dvd h1⟩
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨Nat.dvd_of_mod_eq_zero h3, by omega⟩

end TDLean.Spectral.CHyperIter
