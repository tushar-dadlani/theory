/-
  TDLean.Spectral.EventMonoidZeta

  ORACLE: spectral-theory/EventMonoidZeta.v

  WHAT IS PROVED. All eight Rocq results and the definition `norm s n = Rpower n (−s)`:
  `Rpower 1 z = 1` (`Rpower_1_l`), `norm s 1 = 1` (`norm_1`), `norm s (nm) = norm s n · norm s m`
  for `n, m ≥ 1` (`norm_mul`), `norm s (p^k) = (norm s p)^k` (`norm_prime_pow`), the geometric
  series `Σ_k norm s (p^k) → (1 − norm s p)⁻¹` for `p ≥ 2`, `s > 0`
  (`prime_submonoid_geometric`), `log n = Σ_{d ∣ n} Λ(d)` (`provenance_additive`) and the
  conjunction of these (`event_monoid_zeta_compression`). The "event monoid / compression"
  vocabulary of the Rocq header is interpretation; the content is exactly the above.

  TRANSCRIPTION. Rocq's `Rpower` is `CoqReals.Rpower` (`= x ^ y` for `x > 0`,
  `CoqReals.Rpower_eq_rpow`; `= 1` at `x = 0`); `ln (INR n)` with `n ≥ 1` is `Real.log n`;
  `dsum Lam n` is `VonMangoldtGlobal.dsum`; `sum_f_R0 f K` is `Σ_{k < K+1}`; `Un_cv` is
  `Tendsto … atTop (𝓝 ·)`.

  MATHLIB IDENTIFICATIONS (beyond Rocq). `norm_eq_zHom`: on `n ≥ 1`, `norm s` is the completely
  multiplicative `EulerProductZetaCont.zHom s : ℕ →*₀ ℝ`; `normHom s : ℕ+ →* ℝ` is `norm s`
  bundled as a monoid hom (the header's "homomorphism", honestly on `ℕ+`); `norm_mul_zeta`:
  `Λ ∗ 1 = log` as `ArithmeticFunction`s; `euler_product_norm`: the product over the prime atoms,
  which the Rocq header asserts but does not prove,
  `∏_{p < N+2} (1 − norm s p)⁻¹ → Re ζ(s)` (`TDLean.Zeta.zetaSeries`) for `s > 1`.

  FINDINGS. All true as stated, none vacuous. `norm_prime_pow` needs no hypothesis on `p`
  (`norm_prime_pow_all`: at `p = 0` both sides are `1`, Rocq's `Rpower 0 = 1`). `norm_mul` does
  need `n, m ≥ 1` (at `n = 0` it says `1 = norm s m`). The hypothesis `0 < s` of the bundle is used
  only by the geometric part. The header's "product over prime atoms is zeta(s)" is not a Rocq
  theorem; it is supplied here (`euler_product_norm`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.VonMangoldtGlobal
import TDLean.Spectral.EulerProductZetaS

namespace TDLean.Spectral.EventMonoidZeta

open Finset Filter Topology
open TDLean.Spectral.CoqReals (Rpower Rpower_eq_rpow)
open TDLean.Spectral.VonMangoldtGlobal (Lam dsum)

/-- ORACLE: spectral-theory/EventMonoidZeta.v : norm. `n ↦ n^{−s}` (Rocq `Rpower`). -/
noncomputable def norm (s : ℝ) (n : ℕ) : ℝ := Rpower (n : ℝ) (-s)

/-- ORACLE: spectral-theory/EventMonoidZeta.v : Rpower_1_l. -/
theorem Rpower_1_l (z : ℝ) : Rpower 1 z = 1 := by
  rw [Rpower_eq_rpow one_pos, Real.one_rpow]

/-- ORACLE: spectral-theory/EventMonoidZeta.v : norm_1. -/
theorem norm_1 (s : ℝ) : norm s 1 = 1 := by
  rw [norm, Nat.cast_one, Rpower_1_l]

/-- On `n ≥ 1`, `norm s n = (n : ℝ) ^ (−s)` (mathlib `rpow`). -/
theorem norm_eq_rpow (s : ℝ) (n : ℕ) (hn : 1 ≤ n) : norm s n = (n : ℝ) ^ (-s) :=
  Rpower_eq_rpow (by exact_mod_cast hn) _

/-- At `0` Rocq's `Rpower` gives `1`. -/
theorem norm_zero (s : ℝ) : norm s 0 = 1 := by
  simp [norm, Rpower, CoqReals.ln]

/-- ORACLE: spectral-theory/EventMonoidZeta.v : norm_mul. -/
theorem norm_mul (s : ℝ) (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    norm s (n * m) = norm s n * norm s m := by
  rw [norm_eq_rpow s _ (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))),
    norm_eq_rpow s n hn, norm_eq_rpow s m hm, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

/-- `norm s p ^ k = norm s (p ^ k)` for every `p` (including `p = 0`). -/
theorem norm_prime_pow_all (s : ℝ) (p k : ℕ) : norm s (p ^ k) = norm s p ^ k := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rcases k with _ | k
    · simp [norm_1]
    · simp [norm_zero]
  · induction k with
    | zero => simp [norm_1]
    | succ k ih => rw [pow_succ, norm_mul s _ _ (Nat.pow_pos hp) hp, ih, pow_succ]

/-- ORACLE: spectral-theory/EventMonoidZeta.v : norm_prime_pow.
(The hypothesis `1 ≤ p` is not needed: `norm_prime_pow_all`.) -/
theorem norm_prime_pow (s : ℝ) (p k : ℕ) (_hp : 1 ≤ p) : norm s (p ^ k) = norm s p ^ k :=
  norm_prime_pow_all s p k

/-- ORACLE: spectral-theory/EventMonoidZeta.v : norm_eq_Rpower. -/
theorem norm_eq_Rpower (s : ℝ) (p : ℕ) : norm s p = Rpower (p : ℝ) (-s) := rfl

/-- ORACLE: spectral-theory/EventMonoidZeta.v : prime_submonoid_geometric.
`Σ_{k ≤ K} norm s (p^k) → (1 − norm s p)⁻¹` for `p ≥ 2`, `s > 0`. -/
theorem prime_submonoid_geometric (p : ℕ) (s : ℝ) (hp : 2 ≤ p) (hs : 0 < s) :
    Tendsto (fun K => CoqReals.sum_f_R0 (fun k => norm s (p ^ k)) K) atTop
      (𝓝 (1 - norm s p)⁻¹) := by
  have h := EulerProductZetaS.euler_factor_s s p hs (by exact_mod_cast hp)
  rw [← norm_eq_rpow s p (by omega)] at h
  refine h.congr fun K => ?_
  rw [CoqReals.sum_f_R0_eq]
  refine sum_congr rfl fun k _ => ?_
  rw [norm_prime_pow_all, norm_eq_rpow s p (by omega)]

/-- ORACLE: spectral-theory/EventMonoidZeta.v : provenance_additive.
`log n = Σ_{d ∣ n} Λ(d)` for `n ≥ 1`. -/
theorem provenance_additive (n : ℕ) (hn : 1 ≤ n) : Real.log n = dsum Lam n :=
  (VonMangoldtGlobal.vonmangoldt_identity n hn).symm

/-- ORACLE: spectral-theory/EventMonoidZeta.v : event_monoid_zeta_compression.
The conjunction of `norm_1`, `norm_mul`, `norm_prime_pow`, `prime_submonoid_geometric`,
`provenance_additive`. -/
theorem event_monoid_zeta_compression (s : ℝ) (hs : 0 < s) :
    norm s 1 = 1
    ∧ (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → norm s (n * m) = norm s n * norm s m)
    ∧ (∀ p k : ℕ, 1 ≤ p → norm s (p ^ k) = norm s p ^ k)
    ∧ (∀ p : ℕ, 2 ≤ p → Tendsto (fun K => CoqReals.sum_f_R0 (fun k => norm s (p ^ k)) K)
        atTop (𝓝 (1 - norm s p)⁻¹))
    ∧ (∀ n : ℕ, 1 ≤ n → Real.log n = dsum Lam n) :=
  ⟨norm_1 s, norm_mul s, norm_prime_pow s, fun p hp => prime_submonoid_geometric p s hp hs,
    provenance_additive⟩

/-! ## Beyond Rocq: mathlib identifications -/

/-- On `n ≥ 1`, `norm s` is the completely multiplicative `zHom s : ℕ →*₀ ℝ`. -/
theorem norm_eq_zHom (s : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    norm s n = EulerProductZetaCont.zHom s n := by
  change _ = Ell2Zeta.z s n
  rw [Ell2Zeta.z, if_neg (by omega), norm_eq_rpow s n hn]

/-- `norm s` as a monoid hom on `ℕ+` (the header's "compression is a homomorphism"). -/
noncomputable def normHom (s : ℝ) : ℕ+ →* ℝ where
  toFun n := norm s n
  map_one' := norm_1 s
  map_mul' a b := by rw [PNat.mul_coe]; exact norm_mul s a b a.pos b.pos

/-- The mark identity as arithmetic functions: `Λ ∗ 1 = log` (mathlib `vonMangoldt_mul_zeta`). -/
theorem norm_mul_zeta :
    (ArithmeticFunction.vonMangoldt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))
      = ArithmeticFunction.log :=
  ArithmeticFunction.vonMangoldt_mul_zeta

/-- The product of the prime atoms' factors is `ζ`: for `s > 1`,
`∏_{p < N+2 prime} (1 − norm s p)⁻¹ → Re ζ(s)` (`TDLean.Zeta.zetaSeries`). -/
theorem euler_product_norm {s : ℝ} (hs : 1 < s) :
    Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow (N + 2), (1 - norm s p)⁻¹) atTop
      (𝓝 (TDLean.Zeta.zetaSeries s).re) :=
  (EulerProductZetaS.convergent_euler_product_zetaSeries hs).congr fun N =>
    prod_congr rfl fun p hp => by
      rw [norm_eq_rpow s p (Nat.prime_of_mem_primesBelow hp).one_lt.le]

end TDLean.Spectral.EventMonoidZeta
