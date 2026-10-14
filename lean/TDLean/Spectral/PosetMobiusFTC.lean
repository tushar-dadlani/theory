/-
  TDLean.Spectral.PosetMobiusFTC

  ORACLE: spectral-theory/PosetMobiusFTC.v

  WHAT IS PROVED. On the chain `0 ≤ 1 ≤ 2 ≤ …` (the exponents of the divisors of `p^m`), over
  `ℚ`: the zeta transform `zeta_t f n = Σ_{j ≤ n} f j` and the Möbius transform
  `mobius_t g n = g n − g (n−1)` (`g 0` at `0`) are mutually inverse (`ftc_1 : M[Z f] = f`,
  `ftc_2 : Z[M g] = g`), and `mobius_t g n = dconv muf g n` for `n ≥ 1`
  (`mobius_t_is_mu_conv`); `poset_mobius_ftc` bundles the three. All 5 Rocq results
  (`zeta_t_rec`, `ftc_1`, `ftc_2`, `mobius_t_is_mu_conv`, `poset_mobius_ftc`) are ported.

  MATHLIB IDENTIFICATIONS.
  * `zeta_t f n = ∑ j ∈ Finset.Iic n, f j` (`zeta_t_eq_sum_Iic`): the incidence-algebra zeta
    transform on the locally finite order `ℕ`.
  * The Möbius function of the incidence algebra of `ℕ` is `muf` of the gap:
    `IncidenceAlgebra.mu R i n = muf (n − i)` for `i ≤ n` (`incidence_mu_eq_muf`), over any
    commutative ring `R`.
  * `mobius_t g n = ∑ y ∈ Iic n, IncidenceAlgebra.mu ℚ y n * g y`
    (`mobius_t_eq_incidence_mu`), obtained from `ftc_2` by mathlib's
    `IncidenceAlgebra.moebius_inversion_bot`: the Rocq FTC is exactly poset Möbius inversion
    on the chain.
  * At a prime `p`: `mobius_t (G ∘ p^·) n = (μ * G) (p^n)` for every arithmetic function `G`
    over `ℚ` and every `n` (`mobius_t_eq_moebius_mul`), the Dirichlet convolution with
    `ArithmeticFunction.moebius` at prime powers (through `VonMangoldt.dconv_eq_mul_apply`).

  FINDINGS. All true as stated; nothing vacuous. Rocq's `==` on `Q` is `=` on `ℚ`. The
  hypothesis `1 ≤ n` of `mobius_t_is_mu_conv` is unnecessary: at `n = 0` both sides are
  `g 0` (`mobius_t_is_mu_conv'`). Axiom-free in Rocq; Lean results report a subset of
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PrimonGas
import TDLean.Spectral.VonMangoldt
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Order.Interval.Finset.Nat

namespace TDLean.Spectral.PosetMobiusFTC

open Finset TDLean.Spectral.PrimonGas TDLean.Spectral.VonMangoldt
open TDLean.Spectral.MobiusReciprocal (mu_pp mu_pp_eq_moebius)
open scoped ArithmeticFunction.Moebius

/-- ORACLE: spectral-theory/PosetMobiusFTC.v : zeta_t. The divisor sum on the chain. -/
def zeta_t (f : ℕ → ℚ) (n : ℕ) : ℚ := qsum ((List.range (n + 1)).map f)

/-- ORACLE: spectral-theory/PosetMobiusFTC.v : mobius_t. The backward difference. -/
def mobius_t (g : ℕ → ℚ) : ℕ → ℚ
  | 0 => g 0
  | m + 1 => g (m + 1) - g m

/-- `zeta_t` is the sum over `Iic n` in the locally finite order `ℕ`. -/
theorem zeta_t_eq_sum_Iic (f : ℕ → ℚ) (n : ℕ) : zeta_t f n = ∑ j ∈ Iic n, f j := by
  rw [zeta_t, qsum_map_range, Nat.range_succ_eq_Iic]

/-- ORACLE: spectral-theory/PosetMobiusFTC.v : zeta_t_rec. -/
theorem zeta_t_rec (f : ℕ → ℚ) (n : ℕ) : zeta_t f (n + 1) = zeta_t f n + f (n + 1) := by
  rw [zeta_t_eq_sum_Iic, zeta_t_eq_sum_Iic, ← Nat.range_succ_eq_Iic, ← Nat.range_succ_eq_Iic,
    sum_range_succ]

/-- ORACLE: spectral-theory/PosetMobiusFTC.v : ftc_1. `M[Z f] = f`. -/
theorem ftc_1 (f : ℕ → ℚ) (n : ℕ) : mobius_t (zeta_t f) n = f n := by
  rcases n with _ | m
  · simp [mobius_t, zeta_t, qsum]
  · rw [mobius_t, zeta_t_rec]; ring

/-- ORACLE: spectral-theory/PosetMobiusFTC.v : ftc_2. `Z[M g] = g` (telescoping). -/
theorem ftc_2 (g : ℕ → ℚ) (n : ℕ) : zeta_t (mobius_t g) n = g n := by
  induction n with
  | zero => simp [mobius_t, zeta_t, qsum]
  | succ m ih => rw [zeta_t_rec, ih, mobius_t]; ring

/-- ORACLE: spectral-theory/PosetMobiusFTC.v : mobius_t_is_mu_conv. -/
theorem mobius_t_is_mu_conv (g : ℕ → ℚ) (n : ℕ) (hn : 1 ≤ n) :
    mobius_t g n = dconv muf g n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [dconv_mu g (m + 1) hn, mobius_t, Nat.add_sub_cancel]

/-- `mobius_t_is_mu_conv` without the hypothesis `1 ≤ n`. -/
theorem mobius_t_is_mu_conv' (g : ℕ → ℚ) (n : ℕ) : mobius_t g n = dconv muf g n := by
  rcases n with _ | m
  · simp [mobius_t, dconv, muf, mu_pp]
  · exact mobius_t_is_mu_conv g _ (by omega)

/-- ORACLE: spectral-theory/PosetMobiusFTC.v : poset_mobius_ftc. -/
theorem poset_mobius_ftc :
    (∀ f n, mobius_t (zeta_t f) n = f n)
    ∧ (∀ g n, zeta_t (mobius_t g) n = g n)
    ∧ (∀ g n, 1 ≤ n → mobius_t g n = dconv muf g n) :=
  ⟨ftc_1, ftc_2, mobius_t_is_mu_conv⟩

/-! ### The incidence algebra of the chain `ℕ` -/

section Incidence

variable {R : Type*} [CommRing R]

theorem sum_Ico_muf (i n : ℕ) (h : i < n) :
    ∑ x ∈ Ico i n, (muf (x - i) : R) = if n = i + 1 then 1 else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = i + 1 + k := ⟨n - (i + 1), by omega⟩
  induction k with
  | zero => simp [muf, mu_pp]
  | succ k ih =>
    rw [← add_assoc, sum_Ico_succ_top (by omega), ih (by omega)]
    rcases k with _ | k
    · simp [muf, mu_pp]
    · rw [if_neg (by omega), if_neg (by omega),
        show i + 1 + (k + 1) - i = k + 2 by omega]
      simp [muf, mu_pp]

/-- The Möbius function of the incidence algebra of `ℕ` is `muf` of the gap. -/
theorem incidence_mu_eq_muf (i n : ℕ) (h : i ≤ n) :
    IncidenceAlgebra.mu R i n = muf (n - i) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases h.eq_or_lt with rfl | hlt
    · simp [muf, mu_pp]
    · rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hlt.ne]
      rw [sum_congr rfl fun x hx => ih x (mem_Ico.1 hx).2 (mem_Ico.1 hx).1, sum_Ico_muf i n hlt]
      rcases Nat.lt_or_ge (i + 1) n with h2 | h2
      · rw [if_neg (by omega)]
        obtain ⟨k, hk⟩ : ∃ k, n - i = k + 2 := ⟨n - i - 2, by omega⟩
        rw [hk]; simp [muf, mu_pp]
      · rw [if_pos (by omega), show n - i = 1 by omega]; simp [muf, mu_pp]

/-- The Rocq FTC is mathlib's poset Möbius inversion on `ℕ`:
`mobius_t g n = ∑_{y ≤ n} μ(y, n) g y`. -/
theorem mobius_t_eq_incidence_mu (g : ℕ → ℚ) (n : ℕ) :
    mobius_t g n = ∑ y ∈ Iic n, IncidenceAlgebra.mu ℚ y n * g y :=
  IncidenceAlgebra.moebius_inversion_bot (mobius_t g) g
    (fun x => by rw [← zeta_t_eq_sum_Iic, ftc_2]) n

end Incidence

/-- At a prime `p`, `mobius_t` is Dirichlet convolution with `μ` at prime powers. -/
theorem mobius_t_eq_moebius_mul {p : ℕ} (hp : p.Prime) (G : ArithmeticFunction ℚ) (n : ℕ) :
    mobius_t (fun j => G (p ^ j)) n = ((μ : ArithmeticFunction ℚ) * G) (p ^ n) := by
  rw [mobius_t_is_mu_conv', dconv_eq_mul_apply hp]
  unfold dconv
  refine sum_congr rfl fun j _ => ?_
  simp [muf, mu_pp_eq_moebius hp]

end TDLean.Spectral.PosetMobiusFTC
