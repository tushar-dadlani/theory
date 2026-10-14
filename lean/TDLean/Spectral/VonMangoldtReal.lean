/-
  TDLean.Spectral.VonMangoldtReal

  ORACLE: spectral-theory/VonMangoldtReal.v

  WHAT IS PROVED. `Σ_{d ∣ n} Λ(d) = log n` for `n ≥ 1` (`vonmangoldt_R`), with
  `Λ(d) := log (vexp d)` (`Lam`, `vexp` from `DirichletVonMangoldt`) and the sum written as
  `RS` with a divisibility indicator, by taking logarithms of the multiplicative identity
  `∏_{d ∣ n} vexp d = n` (`DirichletVonMangoldtGen.vonmangoldt`). Helpers: the list sum `Rsl`
  (`Rsl_app`, `Rsl_filter`, `Rsl_seq_RS`), `1 ≤ vexp n ≤ n` (`vexp_ge1`, `vexp_le`),
  `prodf_ge1`, `ln_prodf` (log of a product of positive naturals), `ln_mono`, and
  `0 ≤ Λ ≤ log` (`Lam_nonneg`, `Lam_le_ln`). All 11 Rocq results and the 2 definitions are
  ported.

  MATHLIB IDENTIFICATIONS.
  * `Lam = ArithmeticFunction.vonMangoldt` for every `n` (`Lam_eq_vonMangoldt`, from
    `DirichletVonMangoldt.vexp_eq_exp_vonMangoldt`); hence also `Lam` equals wave 1's
    `VonMangoldtGlobal.Lam` (`Lam_eq_global`) — the two Rocq avatars of Λ coincide.
  * `vonmangoldt_R` is mathlib's `ArithmeticFunction.vonMangoldt_sum`
    (`vonmangoldt_R_mathlib`); `Rsl f l = (l.map f).sum` (`Rsl_eq`),
    `RS F n = ∑ k ∈ Icc 1 n, F k` (`HyperbolaSplit.RS_eq_sum`).
  * `Lam_le_ln` is `ArithmeticFunction.vonMangoldt_le_log`, `Lam_nonneg` is
    `ArithmeticFunction.vonMangoldt_nonneg`; `ln_mono` is `Real.log_le_log`.

  FINDINGS. True as stated, and — as the Rocq header itself says — redundant: the same
  identity for `VonMangoldtGlobal.Lam` is `VonMangoldtGlobal.vonmangoldt_identity`, and both
  are mathlib's `vonMangoldt_sum`. The header's motivation (`−L'/L = Σ Λ(n)χ(n)n^{−s}`) is not
  touched: no `L`-function appears. Nothing about primes beyond the identity. Rocq's `ln` is
  `Real.log` here since every argument is a positive natural. Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DirichletVonMangoldtGen
import TDLean.Spectral.HyperbolaSplit
import TDLean.Spectral.VonMangoldtGlobal

namespace TDLean.Spectral.VonMangoldtReal

open Finset ArithmeticFunction
open TDLean.Spectral.DirichletVonMangoldt (vexp prodf vmprod vexp_eq_exp_vonMangoldt)
open TDLean.Spectral.HyperbolaSplit (RS RS_eq_sum)

/-! ## Part A — real sums over lists -/

/-- ORACLE (definition): spectral-theory/VonMangoldtReal.v : Rsl. `Σ_{k ∈ l} f k`. -/
def Rsl (f : ℕ → ℝ) (l : List ℕ) : ℝ := l.foldr (fun k acc => f k + acc) 0

/-- `Rsl f l = (l.map f).sum`. -/
theorem Rsl_eq (f : ℕ → ℝ) (l : List ℕ) : Rsl f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [Rsl] at ih ⊢; rw [ih]

/-- ORACLE: spectral-theory/VonMangoldtReal.v : Rsl_app. -/
theorem Rsl_app (f : ℕ → ℝ) (l1 l2 : List ℕ) : Rsl f (l1 ++ l2) = Rsl f l1 + Rsl f l2 := by
  simp [Rsl_eq]

/-- ORACLE: spectral-theory/VonMangoldtReal.v : Rsl_filter. -/
theorem Rsl_filter (f : ℕ → ℝ) (q : ℕ → Bool) (l : List ℕ) :
    Rsl (fun k => if q k then f k else 0) l = Rsl f (l.filter q) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : q a
    · simp [Rsl, h] at ih ⊢; rw [ih]
    · simp [Rsl, h] at ih ⊢; rw [ih]

/-- ORACLE: spectral-theory/VonMangoldtReal.v : Rsl_seq_RS. -/
theorem Rsl_seq_RS (f : ℕ → ℝ) (n : ℕ) : Rsl f (List.range' 1 n) = RS f n := by
  rw [Rsl_eq, RS_eq_sum, ← List.sum_toFinset _ List.nodup_range']
  congr 1; ext x; simp only [List.mem_toFinset, List.mem_range'_1, mem_Icc]; omega

/-! ## Part B — `vexp`, products and logarithms -/

/-- ORACLE: spectral-theory/VonMangoldtReal.v : vexp_ge1. -/
theorem vexp_ge1 (n : ℕ) : 1 ≤ vexp n := by
  have h : (1 : ℝ) ≤ vexp n := by
    rw [vexp_eq_exp_vonMangoldt]; exact Real.one_le_exp vonMangoldt_nonneg
  exact_mod_cast h

/-- ORACLE: spectral-theory/VonMangoldtReal.v : vexp_le. -/
theorem vexp_le (n : ℕ) (hn : 1 ≤ n) : vexp n ≤ n := by
  have h : (vexp n : ℝ) ≤ n := by
    rw [vexp_eq_exp_vonMangoldt, ← Real.exp_log (by exact_mod_cast hn : (0 : ℝ) < n)]
    exact Real.exp_le_exp.2 vonMangoldt_le_log
  exact_mod_cast h

/-- ORACLE: spectral-theory/VonMangoldtReal.v : prodf_ge1. -/
theorem prodf_ge1 (F : ℕ → ℕ) (l : List ℕ) (h : ∀ d ∈ l, 1 ≤ F d) : 1 ≤ prodf l F := by
  unfold prodf
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := h a (by simp); omega)
      (by have := ih fun d hd => h d (by simp [hd]); omega))

/-- ORACLE: spectral-theory/VonMangoldtReal.v : ln_prodf. -/
theorem ln_prodf (F : ℕ → ℕ) (l : List ℕ) (h : ∀ d ∈ l, 1 ≤ F d) :
    Real.log (prodf l F) = Rsl (fun d => Real.log (F d)) l := by
  induction l with
  | nil => simp [prodf, Rsl]
  | cons a l ih =>
    have ha : (0 : ℝ) < F a := by exact_mod_cast h a (by simp)
    have hl : (0 : ℝ) < prodf l F := by
      exact_mod_cast prodf_ge1 F l fun d hd => h d (by simp [hd])
    have hcons : (prodf (a :: l) F : ℝ) = F a * prodf l F := by
      simp [prodf]
    rw [hcons, Real.log_mul ha.ne' hl.ne', ih fun d hd => h d (by simp [hd])]
    rfl

/-! ## Part C — the identity -/

/-- ORACLE: spectral-theory/VonMangoldtReal.v : ln_mono. -/
theorem ln_mono (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : Real.log x ≤ Real.log y :=
  Real.log_le_log hx hxy

/-- ORACLE (definition): spectral-theory/VonMangoldtReal.v : Lam. `Λ(n) = log (vexp n)`. -/
noncomputable def Lam (n : ℕ) : ℝ := Real.log (vexp n)

/-- **Identification.** `Lam = ArithmeticFunction.vonMangoldt`, every `n`. -/
theorem Lam_eq_vonMangoldt (n : ℕ) : Lam n = Λ n := by
  rw [Lam, vexp_eq_exp_vonMangoldt, Real.log_exp]

/-- The two Rocq avatars of Λ agree: this file's `Lam` is wave 1's `VonMangoldtGlobal.Lam`. -/
theorem Lam_eq_global (n : ℕ) : Lam n = VonMangoldtGlobal.Lam n := by
  rw [Lam_eq_vonMangoldt, VonMangoldtGlobal.Lam_eq_vonMangoldt]

/-- ORACLE: spectral-theory/VonMangoldtReal.v : Lam_nonneg. -/
theorem Lam_nonneg (n : ℕ) : 0 ≤ Lam n := by
  rw [Lam_eq_vonMangoldt]; exact vonMangoldt_nonneg

/-- ORACLE: spectral-theory/VonMangoldtReal.v : Lam_le_ln. -/
theorem Lam_le_ln (n : ℕ) (_hn : 1 ≤ n) : Lam n ≤ Real.log n := by
  rw [Lam_eq_vonMangoldt]; exact vonMangoldt_le_log

/-- ORACLE: spectral-theory/VonMangoldtReal.v : vonmangoldt_R.
    `Σ_{d ≤ n, d ∣ n} Λ(d) = log n` for `n ≥ 1` (Rocq's `RS`-with-indicator form), by taking
    logarithms of `∏_{d ∣ n} vexp d = n`. -/
theorem vonmangoldt_R (n : ℕ) (hn : 1 ≤ n) :
    RS (fun d => if n % d = 0 then Lam d else 0) n = Real.log n := by
  rw [← Rsl_seq_RS]
  have h1 : Rsl (fun d => if n % d = 0 then Lam d else 0) (List.range' 1 n)
      = Rsl (fun d => if (fun d => n % d == 0) d then Lam d else 0) (List.range' 1 n) := by
    simp only [beq_iff_eq]
  rw [h1, Rsl_filter]
  have hv : prodf (Totient.divisors n) vexp = n := DirichletVonMangoldtGen.vonmangoldt n hn
  have hl := ln_prodf vexp (Totient.divisors n) fun d _ => vexp_ge1 d
  rw [hv] at hl
  rw [hl]; rfl

/-- `vonmangoldt_R` is mathlib's `ArithmeticFunction.vonMangoldt_sum`. -/
theorem vonmangoldt_R_mathlib (n : ℕ) :
    ∑ d ∈ n.divisors, Lam d = Real.log n := by
  simp only [Lam_eq_vonMangoldt]; exact vonMangoldt_sum

/-- The Rocq indicator sum is the mathlib divisor sum (`n ≥ 1`). -/
theorem RS_indicator_eq_divisors (n : ℕ) (F : ℕ → ℝ) :
    RS (fun d => if n % d = 0 then F d else 0) n = ∑ d ∈ n.divisors, F d := by
  rw [RS_eq_sum, ← sum_filter]
  congr 1; ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨Nat.dvd_of_mod_eq_zero h3, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (Nat.pos_of_ne_zero h2), Nat.le_of_dvd
      (Nat.pos_of_ne_zero h2) h1⟩, Nat.mod_eq_zero_of_dvd h1⟩

end TDLean.Spectral.VonMangoldtReal
