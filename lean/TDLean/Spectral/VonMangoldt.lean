/-
  TDLean.Spectral.VonMangoldt

  ORACLE: spectral-theory/VonMangoldt.v

  WHAT IS PROVED. Functions of the exponent `k` (standing for `f(p^k)`, one prime at a time),
  with a formal parameter `L` (standing for `log p`): `muf k = mu_pp k` (`1, −1, 0, 0, …`),
  `logf k = k L`, `lamf k = if k = 0 then 0 else L`, the Cauchy product
  `dconv f g n = ∑_{j ≤ n} f j · g (n − j)` and `sumf h m = ∑_{j ≤ m} h j`. All six Rocq
  results: `mu_weighted` (`∑_{k<K} μ_k h k = h 0 − h 1` for `K ≥ 2`), `dconv_mu`
  (`muf ⋆ g` is the backward difference `g n − g (n−1)`, `n ≥ 1`), `vm_mobius_inversion`
  (`muf ⋆ logf = lamf`), `sumf_rec`, `vm_summatory` (`∑_{j≤m} lamf j = logf m`) and the
  conjunction `von_mangoldt`.

  TRANSCRIPTION. Rocq works over `Q` with `L : Q`. Here every definition and result is stated
  over an arbitrary commutative ring `R` (`L : R`); `R = ℚ` is the Rocq statement, and
  `mu_weighted_qsum`, `dconv_eq_qsum`, `sumf_eq_qsum` restate them with Rocq's list sum
  `PrimonGas.qsum` over `seq 0 K`. The generality is what makes the identification below
  possible: `log p` is irrational, so the Rocq `Q`-statements can never be instantiated at it.

  MATHLIB IDENTIFICATIONS (at `R = ℝ`, `L = Real.log p`, `p` prime).
  * `muf_eq_moebius : muf k = μ (p^k)`, `logf_eq_log : logf (log p) k = log (p^k)`,
    `lamf_eq_vonMangoldt : lamf (log p) k = Λ (p^k)`
    (`ArithmeticFunction.vonMangoldt_apply_pow`, `vonMangoldt_apply_prime`), and
    `lamf_eq_Lam` with the repository's `VonMangoldtGlobal.Lam` (`Lam_eq_vonMangoldt`).
  * `dconv_eq_mul_apply : (F * G) (p^n) = dconv (F ∘ p^·) (G ∘ p^·) n` for arithmetic
    functions `F G` over any commutative semiring: the per-prime Dirichlet convolution is the
    Dirichlet convolution at prime powers (`Nat.divisors_prime_pow`).
  * Hence `vm_mobius_inversion` at `L = log p` is mathlib's
    `ArithmeticFunction.moebius_mul_log_eq_vonMangoldt` at `p^m` (`vm_mobius_inversion_eq`),
    and `vm_summatory` is `ArithmeticFunction.vonMangoldt_sum` at `p^m` (`vm_summatory_eq`);
    the repository's global version is `VonMangoldtGlobal.vonmangoldt_identity`.
  * `dconv_eq_coeff_mul`: `dconv f g n` is the `n`-th coefficient of
    `PowerSeries.mk f * PowerSeries.mk g`; `muf` is the series `1 − X`
    (`mk_muf : PowerSeries.mk muf = 1 − X`), so `dconv_mu` says multiplication by `1 − X` is
    the backward difference.

  FINDINGS. All six true as stated; none vacuous. Over `Q` the parameter `L` cannot be
  `log p`; the statements are polynomial identities in `L`, which is why they transfer to
  `ℝ` verbatim. Lean: `[propext, Classical.choice, Quot.sound]` or fewer.
-/
import TDLean.Spectral.MobiusReciprocal
import TDLean.Spectral.VonMangoldtGlobal
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.RingTheory.PowerSeries.Basic

namespace TDLean.Spectral.VonMangoldt

open Finset ArithmeticFunction TDLean.Spectral.PrimonGas TDLean.Spectral.MobiusReciprocal
open scoped ArithmeticFunction.Moebius

section VM

variable {R : Type*} [CommRing R]

/-- ORACLE: spectral-theory/VonMangoldt.v : mu_weighted. (Over any commutative ring.) -/
theorem mu_weighted (h : ℕ → R) (K : ℕ) (hK : 2 ≤ K) :
    ∑ k ∈ range K, (mu_pp k : R) * h k = h 0 - h 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 2 := ⟨K - 2, by omega⟩
  induction n with
  | zero => simp [sum_range_succ, mu_pp]; ring
  | succ n ih =>
    rw [show n + 1 + 2 = n + 2 + 1 by omega, sum_range_succ, ih (by omega)]
    simp [mu_pp]

/-- The `ℚ`-list form of a `range` sum, as Rocq writes it. -/
theorem qsum_map_range (f : ℕ → ℚ) (K : ℕ) :
    qsum ((List.range K).map f) = ∑ k ∈ range K, f k := by
  rw [qsum_eq_sum]
  induction K with
  | zero => simp
  | succ K ih => simp [List.range_succ, sum_range_succ, ih]

/-- `mu_weighted` verbatim over `ℚ` (Rocq's `qsum`). -/
theorem mu_weighted_qsum (h : ℕ → ℚ) (K : ℕ) (hK : 2 ≤ K) :
    qsum ((List.range K).map fun k => (mu_pp k : ℚ) * h k) = h 0 - h 1 := by
  rw [qsum_map_range]; exact mu_weighted h K hK

variable (L : R)

/-- ORACLE: spectral-theory/VonMangoldt.v : muf. -/
def muf (j : ℕ) : R := (mu_pp j : R)

/-- ORACLE: spectral-theory/VonMangoldt.v : logf. -/
def logf (j : ℕ) : R := (j : R) * L

/-- ORACLE: spectral-theory/VonMangoldt.v : lamf. -/
def lamf (j : ℕ) : R := if j = 0 then 0 else L

/-- ORACLE: spectral-theory/VonMangoldt.v : dconv. The Cauchy product on exponents. -/
def dconv (f g : ℕ → R) (n : ℕ) : R := ∑ j ∈ range (n + 1), f j * g (n - j)

/-- ORACLE: spectral-theory/VonMangoldt.v : sumf. -/
def sumf (h : ℕ → R) (m : ℕ) : R := ∑ j ∈ range (m + 1), h j

/-- `dconv` over `ℚ` is Rocq's `qsum (map … (seq 0 (S n)))`. -/
theorem dconv_eq_qsum (f g : ℕ → ℚ) (n : ℕ) :
    dconv f g n = qsum ((List.range (n + 1)).map fun j => f j * g (n - j)) :=
  (qsum_map_range _ _).symm

/-- `sumf` over `ℚ` is Rocq's `qsum (map h (seq 0 (S m)))`. -/
theorem sumf_eq_qsum (h : ℕ → ℚ) (m : ℕ) : sumf h m = qsum ((List.range (m + 1)).map h) :=
  (qsum_map_range _ _).symm

/-- ORACLE: spectral-theory/VonMangoldt.v : dconv_mu. `muf ⋆ ·` is the backward difference. -/
theorem dconv_mu (g : ℕ → R) (n : ℕ) (hn : 1 ≤ n) : dconv muf g n = g n - g (n - 1) := by
  unfold dconv muf
  rw [mu_weighted (fun j => g (n - j)) (n + 1) (by omega), Nat.sub_zero]

/-- ORACLE: spectral-theory/VonMangoldt.v : vm_mobius_inversion. `Λ = μ ⋆ log`. -/
theorem vm_mobius_inversion (m : ℕ) : dconv muf (logf L) m = lamf L m := by
  rcases m with _ | m
  · simp [dconv, muf, logf, lamf, mu_pp]
  · rw [dconv_mu _ _ (by omega)]
    simp only [logf, lamf, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false]
    push_cast; ring

/-- ORACLE: spectral-theory/VonMangoldt.v : sumf_rec. -/
theorem sumf_rec (h : ℕ → R) (m : ℕ) : sumf h (m + 1) = sumf h m + h (m + 1) := by
  simp [sumf, sum_range_succ]

/-- ORACLE: spectral-theory/VonMangoldt.v : vm_summatory. `∑_{d ∣ p^m} Λ d = log p^m`. -/
theorem vm_summatory (m : ℕ) : sumf (lamf L) m = logf L m := by
  induction m with
  | zero => simp [sumf, lamf, logf]
  | succ m ih =>
    rw [sumf_rec, ih]; simp only [logf, lamf, Nat.succ_ne_zero, if_false]; push_cast; ring

/-- ORACLE: spectral-theory/VonMangoldt.v : von_mangoldt. -/
theorem von_mangoldt :
    (∀ g : ℕ → R, ∀ n, 1 ≤ n → dconv muf g n = g n - g (n - 1)) ∧
    (∀ m, dconv muf (logf L) m = lamf L m) ∧
    (∀ m, sumf (lamf L) m = logf L m) :=
  ⟨dconv_mu, vm_mobius_inversion L, vm_summatory L⟩

end VM

/-! ## Identification with mathlib's `μ`, `log`, `Λ` and Dirichlet convolution -/

section Mathlib

variable {p : ℕ} (hp : p.Prime)
include hp

theorem muf_eq_moebius (k : ℕ) : (muf k : ℝ) = (μ (p ^ k) : ℝ) := by
  rw [muf, mu_pp_eq_moebius hp]

omit hp in
theorem logf_eq_log (k : ℕ) : logf (Real.log p) k = Real.log ((p ^ k : ℕ) : ℝ) := by
  rw [logf, Nat.cast_pow, Real.log_pow]

theorem lamf_eq_vonMangoldt (k : ℕ) : lamf (Real.log p) k = Λ (p ^ k) := by
  rcases k with _ | k
  · simp [lamf]
  · rw [lamf, if_neg (Nat.succ_ne_zero k), vonMangoldt_apply_pow (Nat.succ_ne_zero k),
      vonMangoldt_apply_prime hp]

/-- The same with the repository's from-scratch `VonMangoldtGlobal.Lam`. -/
theorem lamf_eq_Lam (k : ℕ) : lamf (Real.log p) k = VonMangoldtGlobal.Lam (p ^ k) := by
  rw [VonMangoldtGlobal.Lam_eq_vonMangoldt, lamf_eq_vonMangoldt hp]

omit hp in
/-- The Dirichlet convolution at `p^n` is the Cauchy product on exponents. -/
theorem dconv_eq_mul_apply {S : Type*} [CommRing S] (hp : p.Prime) (F G : ArithmeticFunction S)
    (n : ℕ) : (F * G) (p ^ n) = dconv (fun j => F (p ^ j)) (fun j => G (p ^ j)) n := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => F a * G b),
    Nat.divisors_prime_pow hp, sum_map, dconv]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div (by omega) hp.pos]

/-- `vm_mobius_inversion` at `L = log p` is `μ * log = Λ` at `p^m`. -/
theorem vm_mobius_inversion_eq (m : ℕ) :
    ((μ : ArithmeticFunction ℝ) * log) (p ^ m) = Λ (p ^ m) := by
  rw [dconv_eq_mul_apply hp, ← lamf_eq_vonMangoldt hp, ← vm_mobius_inversion]
  unfold dconv
  refine sum_congr rfl fun j _ => ?_
  simp only [intCoe_apply, log_apply]
  rw [← muf_eq_moebius hp, ← logf_eq_log]

/-- `vm_summatory` at `L = log p` is `∑_{d ∣ p^m} Λ d = log (p^m)`. -/
theorem vm_summatory_eq (m : ℕ) :
    ∑ d ∈ (p ^ m).divisors, Λ d = Real.log ((p ^ m : ℕ) : ℝ) := by
  rw [Nat.divisors_prime_pow hp, sum_map, ← logf_eq_log, ← vm_summatory]
  exact sum_congr rfl fun j _ => (lamf_eq_vonMangoldt hp j).symm

end Mathlib

/-! ## Power series: `dconv` is the Cauchy product, `muf` is `1 − X` -/

theorem dconv_eq_coeff_mul {R : Type*} [CommRing R] (f g : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk f * PowerSeries.mk g) = dconv f g n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, dconv]
  simp

theorem mk_muf {R : Type*} [CommRing R] : PowerSeries.mk (muf (R := R)) = 1 - PowerSeries.X := by
  ext n
  rcases n with _ | _ | n <;> simp [muf, mu_pp, PowerSeries.coeff_X, PowerSeries.coeff_one]

end TDLean.Spectral.VonMangoldt
