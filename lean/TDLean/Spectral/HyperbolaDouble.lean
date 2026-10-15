/-
  TDLean.Spectral.HyperbolaDouble

  ORACLE: spectral-theory/HyperbolaDouble.v

  WHAT IS PROVED. For any `p g A` (no character hypotheses), with `f = fchi p g A = χ ∗ 1`
  and `Bt n = f(n)/√n` (`HyperbolaLower.Bt`), the partial sum of `Bt` is the iterated
  hyperbola sum (`Bt_double`):
  `Σ_{n≤X} Bt n = Σ_{d≤X} ach d · Σ_{e≤X/d} bh e`, `ach d = χ(d)/√d`, `bh e = 1/√e`.
  Ingredients: `IZR_sumf_seq` (the cast crosses a list sum over `[1, n]`), `sqrt_div_mul`
  (`√d √(n/d) = √n` for `d ∣ n`), `fchi_RS` (`f(n)` as an indicator sum), `sqrtn_pos`,
  `Bt_inner` (`Bt n` as the inner indicator sum of `HyperbolaSplit.hyper_iter`). All 6 Rocq
  results and the definitions `ach`, `bh` are ported.

  TRANSCRIPTION. `IZR` is the cast `ℤ → ℝ`, `INR` the cast `ℕ → ℝ`; `seq 1 n` is
  `List.range' 1 n`; `sumf` is `HopfGroupTensor.sumf`; `(n mod d =? 0)` is the decidable
  `n % d = 0`; `RS` is `HyperbolaSplit.RS` (`= Σ_{n ∈ [1, X]}`, `RS_eq_sum`); the section
  variables `p g A` are explicit arguments.

  MATHLIB IDENTIFICATIONS. `ach`, `bh` vanish at `0`, so they are `ArithmeticFunction ℝ`s
  (`achAF`, `bhAF`), and `Bt_eq_mul : Bt n = (achAF * bhAF) n` for every `n` (Dirichlet
  convolution); `Bt_double` is then `HyperbolaSplit.hyper_iter_dirichlet` for `achAF * bhAF`.
  `IZR_sumf_seq_eq_sum`: `sumf (range' 1 n) G = Σ_{d ∈ [1, n]} G d`.

  FINDINGS. All true as stated and not vacuous. Superfluous hypotheses: `fchi_RS` holds for
  `n = 0` too (`fchi_RS'`), and `sqrt_div_mul` needs no `1 ≤ d` (`n % 0 = 0` forces `n = 0`;
  `sqrt_div_mul'`). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.HyperbolaLower
import TDLean.Spectral.HopfGroupTensor
import TDLean.Spectral.Totient
import TDLean.Spectral.DirichletConv

namespace TDLean.Spectral.HyperbolaDouble

open Finset
open TDLean.Spectral.HopfGroupTensor (sumf sumf_app)
open TDLean.Spectral.HyperbolaSplit (RS RS_eq_sum RS_ext hyper_iter inner_eq_divisors)
open TDLean.Spectral.HyperbolaLower (Bt)
open TDLean.Spectral.CRealChar (chz fchi fchi_eq_sum_divisors)

/-! ## Part A — the cast across a list sum over `[1, n]` -/

/-- ORACLE: spectral-theory/HyperbolaDouble.v : IZR_sumf_seq.
`IZR (sumf (seq 1 n) G) = Σ_{d=1}^{n} IZR (G d)`. -/
theorem IZR_sumf_seq (G : ℕ → ℤ) (n : ℕ) :
    ((sumf (List.range' 1 n) G : ℤ) : ℝ) = RS (fun d => ((G d : ℤ) : ℝ)) n := by
  induction n with
  | zero => simp [sumf, RS]
  | succ n ih =>
    rw [List.range'_concat, sumf_app, Int.cast_add, ih, RS]
    simp [sumf, add_comm]

/-- `sumf (range' 1 n) G = Σ_{d ∈ [1, n]} G d`. -/
theorem IZR_sumf_seq_eq_sum (G : ℕ → ℤ) (n : ℕ) :
    sumf (List.range' 1 n) G = ∑ d ∈ Icc 1 n, G d := by
  have h := IZR_sumf_seq G n
  rw [RS_eq_sum, ← Int.cast_sum] at h
  exact_mod_cast h

/-! ## Part B — `√` splits exactly on divisors -/

/-- `√d · √(n/d) = √n` whenever `n % d = 0` (no `1 ≤ d` needed). -/
theorem sqrt_div_mul' (n d : ℕ) (hm : n % d = 0) :
    Real.sqrt d * Real.sqrt ((n / d : ℕ) : ℝ) = Real.sqrt n := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul,
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)]

/-- ORACLE: spectral-theory/HyperbolaDouble.v : sqrt_div_mul.
`√d · √(n/d) = √n` for `d ≥ 1`, `d ∣ n`. -/
theorem sqrt_div_mul (n d : ℕ) (_hd : 1 ≤ d) (hm : n % d = 0) :
    Real.sqrt d * Real.sqrt ((n / d : ℕ) : ℝ) = Real.sqrt n :=
  sqrt_div_mul' n d hm

/-! ## Part C — the identity -/

/-- ORACLE (definition): spectral-theory/HyperbolaDouble.v : ach. `χ(d)/√d`. -/
noncomputable def ach (p g A d : ℕ) : ℝ := ((chz p g A d : ℤ) : ℝ) / Real.sqrt d

/-- ORACLE (definition): spectral-theory/HyperbolaDouble.v : bh. `1/√e`. -/
noncomputable def bh (e : ℕ) : ℝ := (Real.sqrt e)⁻¹

/-- `fchi_RS` for every `n`, including `0`. -/
theorem fchi_RS' (p g A n : ℕ) :
    ((fchi p g A n : ℤ) : ℝ)
      = RS (fun d => if n % d = 0 then ((chz p g A d : ℤ) : ℝ) else 0) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [fchi_eq_sum_divisors, RS]
  · have h := inner_eq_divisors (fun d => ((chz p g A d : ℤ) : ℝ)) (fun _ => 1) n n hn le_rfl
    simp only [mul_one] at h
    rw [h, fchi_eq_sum_divisors, Int.cast_sum]

/-- ORACLE: spectral-theory/HyperbolaDouble.v : fchi_RS.
`f(n) = Σ_{d=1}^{n} [d ∣ n] χ(d)` for `n ≥ 1`. -/
theorem fchi_RS (p g A n : ℕ) (_hn : 1 ≤ n) :
    ((fchi p g A n : ℤ) : ℝ)
      = RS (fun d => if n % d = 0 then ((chz p g A d : ℤ) : ℝ) else 0) n :=
  fchi_RS' p g A n

/-- ORACLE: spectral-theory/HyperbolaDouble.v : sqrtn_pos. -/
theorem sqrtn_pos (n : ℕ) (hn : 1 ≤ n) : 0 < Real.sqrt n :=
  Real.sqrt_pos.2 (by exact_mod_cast hn)

/-- `Bt n = Σ_{d ∣ n} ach d · bh (n/d)` (all `n`; both sides vanish at `0`). -/
theorem Bt_eq_sum_divisors (p g A n : ℕ) :
    Bt p g A n = ∑ d ∈ n.divisors, ach p g A d * bh (n / d) := by
  rw [Bt, fchi_eq_sum_divisors, Int.cast_sum, sum_div]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hdn, hn0⟩ := Nat.mem_divisors.1 hd
  have hs := sqrt_div_mul' n d (Nat.mod_eq_zero_of_dvd hdn)
  unfold ach bh
  rw [← hs, div_mul_eq_div_div, div_eq_mul_inv _ (Real.sqrt _)]

/-- ORACLE: spectral-theory/HyperbolaDouble.v : Bt_inner.
For `1 ≤ n ≤ X`, `Bt n = Σ_{d=1}^{X} [d ∣ n] ach d · bh (n/d)`. -/
theorem Bt_inner (p g A n X : ℕ) (hn : 1 ≤ n ∧ n ≤ X) :
    Bt p g A n = RS (fun d => if n % d = 0 then ach p g A d * bh (n / d) else 0) X := by
  rw [inner_eq_divisors _ _ n X hn.1 hn.2, Bt_eq_sum_divisors]

/-- ORACLE: spectral-theory/HyperbolaDouble.v : Bt_double.
**`Σ_{n≤X} f(n)/√n = Σ_{d≤X} (χ(d)/√d) Σ_{e≤X/d} 1/√e`.** -/
theorem Bt_double (p g A X : ℕ) :
    RS (Bt p g A) X = RS (fun d => ach p g A d * RS bh (X / d)) X := by
  rw [← hyper_iter (ach p g A) bh X]
  exact RS_ext _ _ X fun n hn => Bt_inner p g A n X hn

/-! ## Mathlib: Dirichlet convolution -/

/-- `ach` as an arithmetic function. -/
noncomputable def achAF (p g A : ℕ) : ArithmeticFunction ℝ := ⟨ach p g A, by simp [ach]⟩

/-- `bh` as an arithmetic function (`n ↦ n^{−1/2}`). -/
noncomputable def bhAF : ArithmeticFunction ℝ := ⟨bh, by simp [bh]⟩

/-- **`Bt = ach ∗ bh`** (Dirichlet convolution in `ArithmeticFunction ℝ`), for every `n`. -/
theorem Bt_eq_mul (p g A n : ℕ) : Bt p g A n = (achAF p g A * bhAF) n := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => achAF p g A x * bhAF y),
    Bt_eq_sum_divisors]
  rfl

/-- `Bt_double` as `hyper_iter_dirichlet` over mathlib's sums. -/
theorem Bt_double_sum (p g A X : ℕ) :
    ∑ n ∈ Icc 1 X, Bt p g A n = ∑ d ∈ Icc 1 X, ach p g A d * ∑ e ∈ Icc 1 (X / d), bh e := by
  simp_rw [Bt_eq_mul]
  exact HyperbolaSplit.hyper_iter_dirichlet (achAF p g A) bhAF X

end TDLean.Spectral.HyperbolaDouble
