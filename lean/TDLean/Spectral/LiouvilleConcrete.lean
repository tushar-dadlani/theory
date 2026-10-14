/-
  TDLean.Spectral.LiouvilleConcrete

  ORACLE: spectral-theory/LiouvilleConcrete.v

  WHAT IS PROVED. All 17 Rocq results and the 6 definitions. The Rocq file builds Liouville's
  `λ` by smallest-prime-factor recursion (`lam_f`, `lam`: `λ(n) = 1` for `n ≤ 1`,
  `λ(n) = −λ(n / spf n)` otherwise), and proves: the recurrence is fuel-independent
  (`lam_f_small`, `lam_f_stable`, `lam_unfold`), `λ(1) = 1`, `λ(2m) = −λ(m)` (`lam_2m`, via
  `spf(2m) = 2`), `λ(2) = −1`, `λ(n) = ±1` (`lam_sign`), `λ(pn) = −λ(n)` for primes
  (`lam_prime_step`), complete multiplicativity on `ℕ_{≥1}` (`lam_mult`), hence `λ` satisfies
  wave 14's `LiouvilleSign` hypotheses (`tosym_lam_hom`, `val_tosym_lam`), and the dyadic split
  `L(x) = L_odd(x) − L(⌊x/2⌋)` of `L(x) = Σ_{n≤x} λ(n)` (`L_even_lam`, `L_split_lam`).

  MATHLIB IDENTIFICATION (the point of the port). `lam_eq_liouville : lam n = (−1)^{Ω(n)}`
  for EVERY `n : ℕ` (including `0`: both are `1`), with `Ω` = mathlib's `cardFactors`, i.e.
  `lam = LiouvilleSign.liouville` (`lam_eq_liouville'`) and `lam n = liouvilleAF n` for
  `n ≠ 0`. The Rocq-route results are proved here from this identification (via mathlib's
  `cardFactors_mul`, `cardFactors_apply_prime`); the recurrence lemmas are proved directly.
  Consequently `Llam = L liouville`, `Llam_odd = Lodd liouville` (definitional), and
  `liouville_pnt_lam ↔ Tendsto (L(x)/x) atTop (𝓝 0)` (`liouville_pnt_lam_iff`).

  NOT PROVED (in Rocq or here). `liouville_pnt_lam : Prop := L(x)/x → 0` is ONLY A
  DEFINITION. The Rocq header calls it "PNT" and says so ("proven nowhere"). Neither the
  cancellation `Σ_{n≤x} λ(n) = o(x)` nor its classical equivalence with the prime number
  theorem is proved in the repository. What the file proves is the algebraic structure of
  `λ` above, nothing about its mean.

  FINDINGS. All true as stated. The hypotheses `1 ≤ m`, `1 ≤ n` of `lam_mult` are needed
  (`lam (0 · 2) = 1 ≠ −1 = lam 0 · lam 2`). `nprime_ge2`, `prime_div_eq` are restatements of
  `Nat.Prime.two_le` and `Nat.Prime.eq_one_or_self_of_dvd`. Rocq: closed (classical Reals
  for `L`); Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.LiouvilleSign
import TDLean.Spectral.VonMangoldtGlobal

namespace TDLean.Spectral.LiouvilleConcrete

open ArithmeticFunction
open scoped ArithmeticFunction.Omega
open TDLean.Spectral.INFMonoid (Sym op val)
open TDLean.Spectral.RealMobius (Rls)
open TDLean.Spectral.VonMangoldtGlobal (spf spf_ge2 spf_divides spf_least spf_eq_minFac nprime
  nprime_iff_prime)
open TDLean.Spectral.LiouvilleSign (liouville liouville_mul liouville_sign liouville_one
  liouville_two tosym L Lodd liouville_pnt liouvilleAF liouvilleAF_apply)

/-! ## `λ` by smallest-prime-factor recursion -/

/-- ORACLE (definition): spectral-theory/LiouvilleConcrete.v : lam_f. -/
def lam_f : ℕ → ℕ → ℤ
  | 0, _ => 1
  | f + 1, n => if n ≤ 1 then 1 else -lam_f f (n / spf n)

/-- ORACLE (definition): spectral-theory/LiouvilleConcrete.v : lam. -/
def lam (n : ℕ) : ℤ := lam_f n n

/-- ORACLE: spectral-theory/LiouvilleConcrete.v : lam_f_small. -/
theorem lam_f_small (f n : ℕ) (hn : n ≤ 1) : lam_f f n = 1 := by
  cases f with
  | zero => rfl
  | succ f => simp [lam_f, hn]

theorem div_spf_lt (n : ℕ) (hn : 2 ≤ n) : n / spf n < n :=
  Nat.div_lt_self (by omega) (by have := spf_ge2 n hn; omega)

/-- ORACLE: spectral-theory/LiouvilleConcrete.v : lam_f_stable. -/
theorem lam_f_stable (n f1 f2 : ℕ) (h1 : n ≤ f1) (h2 : n ≤ f2) : lam_f f1 n = lam_f f2 n := by
  induction n using Nat.strong_induction_on generalizing f1 f2 with
  | _ n IH =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · rw [lam_f_small f1 n (by omega), lam_f_small f2 n (by omega)]
    obtain ⟨f1, rfl⟩ : ∃ k, f1 = k + 1 := ⟨f1 - 1, by omega⟩
    obtain ⟨f2, rfl⟩ : ∃ k, f2 = k + 1 := ⟨f2 - 1, by omega⟩
    have hlt := div_spf_lt n hn
    simp only [lam_f, show ¬ n ≤ 1 by omega, if_false]
    rw [IH _ hlt f1 f2 (by omega) (by omega)]

/-- ORACLE: spectral-theory/LiouvilleConcrete.v : lam_unfold. `λ(n) = −λ(n / spf n)`. -/
theorem lam_unfold (n : ℕ) (hn : 2 ≤ n) : lam n = -lam (n / spf n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hlt := div_spf_lt (k + 1) hn
  rw [lam, lam_f, if_neg (by omega), lam, lam_f_stable _ _ _ (by omega) le_rfl]

/-- ORACLE: spectral-theory/LiouvilleConcrete.v : lam_1. -/
theorem lam_1 : lam 1 = 1 := rfl

/-! ## The identification `λ = (−1)^Ω` -/

/-- **`lam n = (−1)^{Ω(n)}` for every `n`** (mathlib `cardFactors`). -/
theorem lam_eq_liouville (n : ℕ) : lam n = liouville n := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · rw [lam, lam_f_small n n (by omega)]
      interval_cases n
      · simp [liouville]
      · exact liouville_one.symm
    rw [lam_unfold n hn, IH _ (div_spf_lt n hn), spf_eq_minFac n hn]
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hq : 1 ≤ n / n.minFac := Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
    conv_rhs => rw [← Nat.mul_div_cancel' (Nat.minFac_dvd n)]
    rw [liouville_mul _ _ hp.pos hq]
    simp [liouville, cardFactors_apply_prime hp]

theorem lam_eq_liouville' : lam = liouville := funext lam_eq_liouville

/-- `lam` is mathlib-style `λ` as an arithmetic function (`n ≠ 0`). -/
theorem lam_eq_liouvilleAF (n : ℕ) (hn : n ≠ 0) : lam n = liouvilleAF n := by
  rw [liouvilleAF_apply hn, lam_eq_liouville]

/-! ## Structure of `λ` -/

/-- ORACLE: spectral-theory/LiouvilleConcrete.v : spf_2m. -/
theorem spf_2m (m : ℕ) (hm : 1 ≤ m) : spf (2 * m) = 2 := by
  rw [spf_eq_minFac _ (by omega)]
  exact (Nat.minFac_eq_two_iff _).2 (dvd_mul_right 2 m)

/-- ORACLE: spectral-theory/LiouvilleConcrete.v : lam_2m. `λ(2m) = −λ(m)`. -/
theorem lam_2m (m : ℕ) (hm : 1 ≤ m) : lam (2 * m) = -lam m := by
  rw [lam_unfold _ (by omega), spf_2m m hm, Nat.mul_div_cancel_left m (by norm_num)]

/-- ORACLE: spectral-theory/LiouvilleConcrete.v : lam_2. -/
theorem lam_2 : lam 2 = -1 := by rw [lam_eq_liouville, liouville_two]

/-- ORACLE: spectral-theory/LiouvilleConcrete.v : lam_sign. -/
theorem lam_sign (n : ℕ) (hn : 1 ≤ n) : lam n = 1 ∨ lam n = -1 := by
  rw [lam_eq_liouville]; exact liouville_sign n hn

/-- ORACLE: spectral-theory/LiouvilleConcrete.v : nprime_ge2. -/
theorem nprime_ge2 (p : ℕ) (hp : nprime p) : 2 ≤ p := hp.1

/-- ORACLE: spectral-theory/LiouvilleConcrete.v : prime_div_eq. -/
theorem prime_div_eq (p q : ℕ) (hp : nprime p) (hd : q ∣ p) (hq : 2 ≤ q) : q = p := by
  rcases hp.2 q hd with h | h
  · omega
  · exact h

/-- ORACLE: spectral-theory/LiouvilleConcrete.v : lam_prime_step. `λ(pn) = −λ(n)`. -/
theorem lam_prime_step (p : ℕ) (hp : nprime p) (n : ℕ) (hn : 1 ≤ n) :
    lam (p * n) = -lam n := by
  have hp' := (nprime_iff_prime p).1 hp
  simp only [lam_eq_liouville]
  rw [liouville_mul _ _ hp'.pos hn]
  simp [liouville, cardFactors_apply_prime hp']

/-- ORACLE: spectral-theory/LiouvilleConcrete.v : lam_mult.
Complete multiplicativity on `ℕ_{≥1}`. -/
theorem lam_mult (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : lam (m * n) = lam m * lam n := by
  simp only [lam_eq_liouville]; exact liouville_mul m n hm hn

/-! ## `λ` instantiates `LiouvilleSign` -/

/-- ORACLE (definition): spectral-theory/LiouvilleConcrete.v : tosym_lam. -/
def tosym_lam : ℕ → Sym := tosym lam

/-- ORACLE: spectral-theory/LiouvilleConcrete.v : tosym_lam_hom. -/
theorem tosym_lam_hom (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    tosym_lam (m * n) = op (tosym_lam m) (tosym_lam n) :=
  LiouvilleSign.tosym_hom lam lam_mult lam_sign m n hm hn

/-- ORACLE: spectral-theory/LiouvilleConcrete.v : val_tosym_lam. -/
theorem val_tosym_lam (n : ℕ) (hn : 1 ≤ n) : val (tosym_lam n) = lam n :=
  LiouvilleSign.val_tosym lam lam_sign n hn

/-! ## The dyadic identity for the summatory function -/

/-- ORACLE (definition): spectral-theory/LiouvilleConcrete.v : Llam. `Σ_{n≤x} λ(n)`. -/
noncomputable def Llam (x : ℕ) : ℝ := Rls (List.range' 1 x) (fun n => (lam n : ℝ))

/-- ORACLE (definition): spectral-theory/LiouvilleConcrete.v : Llam_odd. -/
noncomputable def Llam_odd (x : ℕ) : ℝ :=
  Rls (List.range' 1 x) (fun n => if !decide (Even n) then (lam n : ℝ) else 0)

theorem Llam_eq_L (x : ℕ) : Llam x = L liouville x := by rw [Llam, L, lam_eq_liouville']

theorem Llam_odd_eq_Lodd (x : ℕ) : Llam_odd x = Lodd liouville x := by
  rw [Llam_odd, Lodd, lam_eq_liouville']

theorem Llam_eq_sum (x : ℕ) : Llam x = ∑ n ∈ Finset.Icc 1 x, ((-1 : ℤ) ^ Ω n : ℝ) := by
  rw [Llam, SelbergSum.Rls_seq]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [lam_eq_liouville, liouville]; push_cast; rfl

/-- ORACLE: spectral-theory/LiouvilleConcrete.v : L_even_lam. -/
theorem L_even_lam (x : ℕ) :
    Rls (List.range' 1 x) (fun n => if decide (Even n) then (lam n : ℝ) else 0)
      = -Llam (x / 2) :=
  LiouvilleSign.L_even lam lam_mult lam_2 x

/-- ORACLE: spectral-theory/LiouvilleConcrete.v : L_split_lam.
`L(x) = L_odd(x) − L(⌊x/2⌋)` for the actual Liouville function. -/
theorem L_split_lam (x : ℕ) : Llam x = Llam_odd x - Llam (x / 2) :=
  LiouvilleSign.L_split lam lam_mult lam_2 x

/-- ORACLE (definition): spectral-theory/LiouvilleConcrete.v : liouville_pnt_lam.
The Prop "the mean of `λ` tends to `0`". ONLY DEFINED — not proved in Rocq or here. -/
def liouville_pnt_lam : Prop := CoqReals.Un_cv (fun x => Llam x / x) 0

theorem liouville_pnt_lam_iff_liouville_pnt : liouville_pnt_lam ↔ liouville_pnt liouville := by
  rw [liouville_pnt_lam, liouville_pnt, lam_eq_liouville'.symm]; rfl

theorem liouville_pnt_lam_iff :
    liouville_pnt_lam ↔ Filter.Tendsto (fun x : ℕ => Llam x / x) Filter.atTop (nhds 0) :=
  CoqReals.Un_cv_iff _ _

end TDLean.Spectral.LiouvilleConcrete
