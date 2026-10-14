/-
  TDLean.Spectral.R2Multiplicative

  ORACLE: spectral-theory/R2Multiplicative.v

  WHAT THE ROCQ FILE PROVES. `r2_mult`: for coprime `m, n ≥ 1`,
      `r₂(m) · r₂(n) = 4 · r₂(m n)`,
  where `r₂ = R2Count.r2` counts the pairs `(a, b) ∈ ℤ²` with `a² + b² = n`. Proof: by
  `r2_Lnorm`, `r₂(n)` is the length of `Lnorm n`, the Gaussian integers of norm `n` in the box
  `gbox ⌊√n⌋`; the product map `(x, y) ↦ x y` from `Lnorm m × Lnorm n` lands in `Lnorm (m n)`
  and each fibre has exactly 4 elements (`fiber_length_4`: surjectivity is
  `GaussianCoprime.gaussian_split`, and `split_unique` says two splits differ by a unit
  `(x₀u, y₀ū)`), so the generic key-partition count `count_by_key` gives
  `|domain| = 4 |image|`. Helpers: `filter_subsumed`, `unit_mul_conj` (`u ū = 1` for a unit),
  `ZImul_nz`, `Lnorm_NoDup`, `in_Lnorm`. All 10 Rocq results and the definitions `Lnorm`,
  `fiberlist` are ported, over the Rocq lists (`Lnorm` is the Rocq list, `List.filter` of
  `GaussianFactorization.gbox`).

  MATHLIB IDENTIFICATIONS. Through `GaussianIntegers.toGaussianInt : ZI ≃ GaussianInt`:
  `split_unique` is proved in `GaussianInt` (`split_unique_gaussianInt`, from
  `IsCoprime.dvd_of_dvd_mul_right`: coprime norms make `x`, `y₀` coprime) and transferred;
  `unit_mul_conj` is `u * star u = norm u = 1`. `r2_mult` holds in the `normSet` form
  (`ncard_normSet_mul`, `normSet n = {z : GaussianInt | z.norm = n}`) and for
  `Nat.card {(a, b) : ℤ × ℤ // a² + b² = n}` (`card_sq_add_sq_mul`).
  The arithmetic-function form: `chi4AF` (mathlib's `ZMod.χ₄` as an `ArithmeticFunction ℤ`)
  is multiplicative, hence so is `r2Quarter = chi4AF * ζ` (`r2Quarter_isMultiplicative`,
  `IsMultiplicative.mul`), and `r₂(n) = 4 · r2Quarter n` for `n ≥ 1` (`r2_eq_four_mul_r2Quarter`,
  from wave 10's `JacobiRHS.jacobi_two_squares`). This gives a second proof of `r2_mult`
  (`r2_mult_via_jacobi`), independent of the fibre count.

  FINDINGS. True as stated; nothing vacuous. Some hypotheses are only convenient:
  `split_unique` uses neither `1 ≤ n` nor `N y = n` (only `m ≠ 0`, so that `x₀ ≠ 0`), and
  `r2_mult` also holds when `m = 0` (then `n = 1` and both sides are 4, since `r₂(0) = 1`;
  `r2_mult_zero_left`), so it holds for all coprime `m, n`.
  Axioms: `[propext, Classical.choice, Quot.sound]` (Rocq: axiom-free).
-/
import TDLean.Spectral.R2PrimePowerSplit
import TDLean.Spectral.GaussianCoprime
import TDLean.Spectral.JacobiRHS
import Mathlib.NumberTheory.ArithmeticFunction.Zeta

namespace TDLean.Spectral.R2Multiplicative

open TDLean.Spectral.GaussianIntegers TDLean.Spectral.GaussianDivision
  TDLean.Spectral.GaussianGCD TDLean.Spectral.GaussianIrreducible
  TDLean.Spectral.GaussianFactorization TDLean.Spectral.GaussianNormCount
  TDLean.Spectral.R2Count TDLean.Spectral.R2PrimePower
open TDLean.Spectral.GaussianCoprime (ZInorm_ZImul ZImul_conj_norm gaussian_split)

/-! ## §1 generic "count by key" over lists -/

/-- ORACLE: spectral-theory/R2Multiplicative.v : filter_subsumed. -/
theorem filter_subsumed {A : Type*} (g h : A → Bool) (l : List A)
    (hgh : ∀ e, g e = true → h e = true) : (l.filter h).filter g = l.filter g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : h a = true
    · rw [List.filter_cons_of_pos ha]
      by_cases ga : g a = true
      · rw [List.filter_cons_of_pos ga, List.filter_cons_of_pos ga, ih]
      · rw [List.filter_cons_of_neg ga, List.filter_cons_of_neg ga, ih]
    · have ga : ¬ g a = true := fun ga => ha (hgh a ga)
      rw [List.filter_cons_of_neg ha, List.filter_cons_of_neg ga, ih]

theorem ZIeqb_eq_decide (a b : ZI) : ZIeqb a b = decide (a = b) := by
  rcases h : ZIeqb a b with _ | _
  · symm; rw [decide_eq_false_iff_not]; intro e; rw [(ZIeqb_eq a b).2 e] at h; cases h
  · symm; rw [decide_eq_true_iff]; exact (ZIeqb_eq a b).1 h

/-- ORACLE: spectral-theory/R2Multiplicative.v : count_by_key.
If every element of `L` has its key in the duplicate-free `K` and every key has exactly `c`
elements of `L`, then `|L| = c |K|`. -/
theorem count_by_key {A : Type*} (key : A → ZI) (c : ℕ) (K : List ZI) (L : List A)
    (hK : K.Nodup) (hin : ∀ e ∈ L, key e ∈ K)
    (hcnt : ∀ k ∈ K, (L.filter fun e => ZIeqb (key e) k).length = c) :
    L.length = c * K.length := by
  induction K generalizing L with
  | nil =>
    cases L with
    | nil => rfl
    | cons e L => exact absurd (hin e List.mem_cons_self) List.not_mem_nil
  | cons k K ih =>
    rw [List.nodup_cons] at hK
    set L' := L.filter fun e => !ZIeqb (key e) k
    have hsplit := L.length_eq_length_filter_add (fun e => ZIeqb (key e) k)
    have hin' : ∀ e ∈ L', key e ∈ K := by
      intro e he
      rw [List.mem_filter] at he
      rcases List.mem_cons.1 (hin e he.1) with h | h
      · rw [h, ZIeqb_eq_decide] at he; simp at he
      · exact h
    have hcnt' : ∀ k' ∈ K, (L'.filter fun e => ZIeqb (key e) k').length = c := by
      intro k' hk'
      have hkk : k ≠ k' := fun e => hK.1 (e ▸ hk')
      rw [filter_subsumed]
      · exact hcnt k' (List.mem_cons_of_mem _ hk')
      · intro e hg
        rw [ZIeqb_eq_decide] at hg ⊢
        simp only [decide_eq_true_eq] at hg
        simp [hg, Ne.symm hkk]
    rw [hsplit, hcnt k List.mem_cons_self, ih L' hK.2 hin' hcnt', List.length_cons]
    ring

/-! ## §2 units; the norm-count list `Lnorm` -/

/-- ORACLE: spectral-theory/R2Multiplicative.v : unit_mul_conj. -/
theorem unit_mul_conj (u : ZI) (hu : ZIunit u) : ZImul u (ZIconj u) = ZI1 := by
  rw [ZImul_conj_norm, (ZIunit_norm u).1 hu]; rfl

/-- ORACLE: spectral-theory/R2Multiplicative.v : ZImul_nz. -/
theorem ZImul_nz (x y : ZI) (hx : x ≠ ZI0) (hy : y ≠ ZI0) : ZImul x y ≠ ZI0 :=
  fun h => hy (ZI_no_zero_div x y h hx)

/-- ORACLE (definition): spectral-theory/R2Multiplicative.v : Lnorm.
The Gaussian integers of norm `n` in the box `gbox ⌊√n⌋`. -/
def Lnorm (n : ℤ) : List ZI :=
  (gbox (Int.sqrt n).toNat).filter fun z => decide (ZInorm (-1) z = n)

/-- ORACLE: spectral-theory/R2Multiplicative.v : Lnorm_NoDup. -/
theorem Lnorm_NoDup (n : ℤ) : (Lnorm n).Nodup := (gbox_NoDup _).filter _

/-- ORACLE: spectral-theory/R2Multiplicative.v : in_Lnorm. -/
theorem in_Lnorm (n : ℤ) (z : ZI) : z ∈ Lnorm n ↔ ZInorm (-1) z = n := by
  rw [Lnorm, List.mem_filter, decide_eq_true_iff]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hb := in_gbox_of_norm_le z z le_rfl
  rwa [h] at hb

/-- ORACLE: spectral-theory/R2Multiplicative.v : r2_Lnorm. -/
theorem r2_Lnorm (n : ℤ) : r2 n = (Lnorm n).length := r2_as_gnorm n

/-- The Rocq list `Lnorm n` enumerates mathlib's `normSet n` (as a set). -/
theorem toGaussianInt_Lnorm (n : ℤ) :
    {z : GaussianInt | toGaussianInt.symm z ∈ Lnorm n} = normSet n := by
  ext z
  simp [in_Lnorm, mem_normSet, ← toGaussianInt_norm]

/-! ## §3 the split is unique up to a unit -/

/-- `split_unique` in `ℤ[i]`: two factorisations `x y = x₀ y₀` with `N x = N x₀ = m`,
`N y = N y₀ = n` and `m ⊥ n`, `m ≠ 0`, differ by a unit: `x = x₀ u`, `y = y₀ ū`. -/
theorem split_unique_gaussianInt (m n : ℕ) (hco : Nat.Coprime m n) (hm : m ≠ 0)
    (x y x0 y0 : GaussianInt) (hx : x.norm = m) (hy0 : y0.norm = n) (hx0 : x0.norm = m)
    (hk : x * y = x0 * y0) :
    ∃ u : GaussianInt, IsUnit u ∧ x = x0 * u ∧ y = y0 * star u := by
  have hx0ne : x0 ≠ 0 := by
    intro h; rw [h, Zsqrtd.norm_zero] at hx0; exact hm (by exact_mod_cast hx0.symm)
  -- `x` and `y₀` are coprime: their norms are
  have hcop : IsCoprime x y0 := by
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hco
    refine ⟨(a : GaussianInt) * star x, (b : GaussianInt) * star y0, ?_⟩
    have e1 : x * star x = ((m : ℤ) : GaussianInt) := by
      rw [← Zsqrtd.norm_eq_mul_conj, hx]
    have e2 : y0 * star y0 = ((n : ℤ) : GaussianInt) := by
      rw [← Zsqrtd.norm_eq_mul_conj, hy0]
    have : ((a * m + b * n : ℤ) : GaussianInt) = 1 := by rw [hab]; simp
    push_cast at this
    linear_combination (a : GaussianInt) * e1 + (b : GaussianInt) * e2 + this
  have hxx0 : x ∣ x0 := hcop.dvd_of_dvd_mul_right ⟨y, by rw [hk]⟩
  obtain ⟨c, hc⟩ := hxx0
  have hNc : c.norm = 1 := by
    have h := congrArg Zsqrtd.norm hc
    rw [Zsqrtd.norm_mul, hx0, hx] at h
    have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm
    exact (mul_eq_left₀ hm0).1 h.symm
  have hcc : c * star c = 1 := by
    rw [← Zsqrtd.norm_eq_mul_conj, hNc]; rfl
  have hcu : IsUnit c := (Zsqrtd.norm_eq_one_iff' (by norm_num) c).1 hNc
  refine ⟨star c, ?_, ?_, ?_⟩
  · exact (Zsqrtd.norm_eq_one_iff' (by norm_num) _).1 (by rw [Zsqrtd.norm_conj, hNc])
  · rw [hc]; linear_combination (-x) * hcc
  · rw [star_star]
    have h1 : x0 * (star c * y) = x0 * y0 := by
      rw [← hk, hc]; linear_combination (x * y) * hcc
    have h2 := mul_left_cancel₀ hx0ne h1
    linear_combination c * h2 - y * hcc

/-- ORACLE: spectral-theory/R2Multiplicative.v : split_unique. -/
theorem split_unique (m n : ℕ) (x y x0 y0 : ZI) (hco : Nat.gcd m n = 1) (hm : 1 ≤ m)
    (_hn : 1 ≤ n) (HNx : ZInorm (-1) x = m) (_HNy : ZInorm (-1) y = n)
    (HNx0 : ZInorm (-1) x0 = m) (HNy0 : ZInorm (-1) y0 = n) (hk : ZImul x y = ZImul x0 y0) :
    ∃ u, ZIunit u ∧ x = ZImul x0 u ∧ y = ZImul y0 (ZIconj u) := by
  obtain ⟨u, hu, hxu, hyu⟩ := split_unique_gaussianInt m n hco (by omega)
    (toGaussianInt x) (toGaussianInt y) (toGaussianInt x0) (toGaussianInt y0)
    (by rw [toGaussianInt_norm, HNx]) (by rw [toGaussianInt_norm, HNy0])
    (by rw [toGaussianInt_norm, HNx0])
    (by rw [← toGaussianInt_mul, ← toGaussianInt_mul, hk])
  refine ⟨toGaussianInt.symm u, ?_, ?_, ?_⟩
  · rw [ZIunit_iff_isUnit, Equiv.apply_symm_apply]; exact hu
  · apply toGaussianInt.injective
    rw [toGaussianInt_mul, Equiv.apply_symm_apply, hxu]
  · apply toGaussianInt.injective
    rw [toGaussianInt_mul, R2PrimePowerSplit.tg_conj, Equiv.apply_symm_apply, hyu]

/-! ## §4 every fibre has exactly 4 elements -/

/-- ORACLE (definition): spectral-theory/R2Multiplicative.v : fiberlist.
The unit orbit `{(x₀u, y₀ū) : u ∈ {1, −1, i, −i}}` of a split. -/
def fiberlist (x0 y0 : ZI) : List (ZI × ZI) :=
  unit4.map fun u => (ZImul x0 u, ZImul y0 (ZIconj u))

theorem ZImul_assoc' (a b c : ZI) : ZImul (ZImul a b) c = ZImul a (ZImul b c) :=
  toGaussianInt.injective (by simp only [toGaussianInt_mul]; ring)

/-- ORACLE: spectral-theory/R2Multiplicative.v : fiber_length_4. -/
theorem fiber_length_4 (m n : ℕ) (k : ZI) (hco : Nat.gcd m n = 1) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (HNk : ZInorm (-1) k = (m : ℤ) * n) :
    ((Lnorm m ×ˢ Lnorm n).filter fun e => ZIeqb (ZImul e.1 e.2) k).length = 4 := by
  obtain ⟨x0, y0, HNx0, HNy0, hk⟩ := gaussian_split m n k hco hm hn HNk
  have hx0 : x0 ≠ ZI0 := by intro e; rw [e, GaussianCoprime.norm_ZI0] at HNx0; omega
  have hND : (fiberlist x0 y0).Nodup :=
    NoDup_map_inj _ _ (fun u v _ _ h => ZImul_cancel_l x0 u v hx0 (congrArg Prod.fst h))
      unit4_NoDup
  have hperm : ((Lnorm m ×ˢ Lnorm n).filter fun e => ZIeqb (ZImul e.1 e.2) k).Perm
      (fiberlist x0 y0) := by
    rw [List.perm_ext_iff_of_nodup
      (((NoDup_list_prod _ _ (Lnorm_NoDup _) (Lnorm_NoDup _))).filter _) hND]
    rintro ⟨x, y⟩
    rw [List.mem_filter, List.mem_product, in_Lnorm, in_Lnorm, ZIeqb_eq, fiberlist,
      List.mem_map]
    constructor
    · rintro ⟨⟨hxm, hyn⟩, hxy⟩
      obtain ⟨u, hu, hxu, hyu⟩ :=
        split_unique m n x y x0 y0 hco hm hn hxm hyn HNx0 HNy0 (by rw [hxy, hk])
      exact ⟨u, unit_in_unit4 u hu, by rw [hxu, hyu]⟩
    · rintro ⟨u, hu, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hU := (ZIunit_norm u).1 (unit4_units u hu)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [ZInorm_ZImul, hU, HNx0, mul_one]
      · rw [ZInorm_ZImul, ZInorm_conj, hU, HNy0, mul_one]
      · rw [hk]
        apply toGaussianInt.injective
        have := congrArg toGaussianInt (unit_mul_conj u (unit4_units u hu))
        rw [toGaussianInt_mul, show toGaussianInt ZI1 = 1 from toZsqrtd_one _] at this
        simp only [toGaussianInt_mul]
        linear_combination (toGaussianInt x0 * toGaussianInt y0) * this
  rw [hperm.length_eq, fiberlist, List.length_map]; rfl

/-! ## §5 MASTER: `r₂` is multiplicative up to the factor 4 -/

/-- ORACLE: spectral-theory/R2Multiplicative.v : r2_mult.
`gcd(m, n) = 1`, `m, n ≥ 1` ⇒ `r₂(m) r₂(n) = 4 r₂(m n)`. -/
theorem r2_mult (m n : ℕ) (hco : Nat.gcd m n = 1) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    r2 (m : ℤ) * r2 (n : ℤ) = 4 * r2 ((m : ℤ) * n) := by
  rw [r2_Lnorm, r2_Lnorm, r2_Lnorm, ← List.length_product]
  apply count_by_key (fun e : ZI × ZI => ZImul e.1 e.2) 4 _ _ (Lnorm_NoDup _)
  · rintro ⟨x, y⟩ h
    rw [List.mem_product, in_Lnorm, in_Lnorm] at h
    rw [in_Lnorm, ZInorm_ZImul, h.1, h.2]
  · intro k hk
    exact fiber_length_4 m n k hco hm hn ((in_Lnorm _ _).1 hk)

/-- `r2_mult` also holds for `m = 0` (then `n = 1`): Rocq's `1 ≤ m` is only convenient. -/
theorem r2_mult_zero_left (n : ℕ) (hco : Nat.gcd 0 n = 1) :
    r2 (0 : ℤ) * r2 (n : ℤ) = 4 * r2 ((0 : ℤ) * n) := by
  rw [Nat.gcd_zero_left] at hco
  subst hco
  rw [r2_zero, zero_mul, r2_zero]
  decide +kernel

/-- `r2_mult` for mathlib's norm sets of `ℤ[i]`. -/
theorem ncard_normSet_mul (m n : ℕ) (hco : Nat.Coprime m n) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (normSet m).ncard * (normSet n).ncard = 4 * (normSet ((m : ℤ) * n)).ncard := by
  rw [← r2_eq_ncard_normSet, ← r2_eq_ncard_normSet, ← r2_eq_ncard_normSet]
  exact r2_mult m n hco hm hn

/-- `r2_mult` for the lattice-point count `#{(a, b) ∈ ℤ² : a² + b² = n}`. -/
theorem card_sq_add_sq_mul (m n : ℕ) (hco : Nat.Coprime m n) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nat.card {ab : ℤ × ℤ // ab.1 * ab.1 + ab.2 * ab.2 = m} *
        Nat.card {ab : ℤ × ℤ // ab.1 * ab.1 + ab.2 * ab.2 = n} =
      4 * Nat.card {ab : ℤ × ℤ // ab.1 * ab.1 + ab.2 * ab.2 = (m : ℤ) * n} := by
  rw [← r2_eq_card, ← r2_eq_card, ← r2_eq_card]
  exact r2_mult m n hco hm hn

/-! ## §6 the arithmetic-function form: `r₂ / 4 = χ₄ * ζ` is multiplicative -/

open ArithmeticFunction

/-- mathlib's `χ₄` as an arithmetic function `ℕ → ℤ` (`0` at `0`). -/
def chi4AF : ArithmeticFunction ℤ :=
  ⟨fun d => (ZMod.χ₄ (d : ZMod 4) : ℤ), by simp⟩

theorem chi4AF_apply (d : ℕ) : chi4AF d = (ZMod.χ₄ (d : ZMod 4) : ℤ) := rfl

theorem chi4AF_isMultiplicative : chi4AF.IsMultiplicative := by
  refine ⟨by simp [chi4AF_apply], fun {m n} _ => ?_⟩
  simp only [chi4AF_apply, Nat.cast_mul, map_mul]

/-- `r₂/4` as an arithmetic function: `n ↦ ∑_{d ∣ n} χ₄(d)`. -/
def r2Quarter : ArithmeticFunction ℤ := chi4AF * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)

theorem r2Quarter_apply (n : ℕ) : r2Quarter n = ∑ d ∈ n.divisors, (ZMod.χ₄ (d : ZMod 4) : ℤ) := by
  rw [r2Quarter, coe_mul_zeta_apply]; rfl

/-- **`r₂/4` is multiplicative** (`IsMultiplicative` of `χ₄ * ζ`). -/
theorem r2Quarter_isMultiplicative : r2Quarter.IsMultiplicative :=
  chi4AF_isMultiplicative.mul isMultiplicative_zeta.natCast

/-- `r₂(n) = 4 · r2Quarter n` for `n ≥ 1` (Jacobi's formula, wave 10). -/
theorem r2_eq_four_mul_r2Quarter (n : ℕ) (hn : 0 < n) : (r2 n : ℤ) = 4 * r2Quarter n := by
  rw [r2Quarter_apply, ← JacobiRHS.jacobi_two_squares n hn, r2_eq_card]

/-- A second proof of `r2_mult`, from Jacobi's formula and `IsMultiplicative`. -/
theorem r2_mult_via_jacobi (m n : ℕ) (hco : Nat.Coprime m n) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    r2 (m : ℤ) * r2 (n : ℤ) = 4 * r2 ((m : ℤ) * n) := by
  have h := r2Quarter_isMultiplicative.map_mul_of_coprime hco
  have e1 := r2_eq_four_mul_r2Quarter m hm
  have e2 := r2_eq_four_mul_r2Quarter n hn
  have e3 := r2_eq_four_mul_r2Quarter (m * n) (Nat.mul_pos hm hn)
  push_cast at e3
  have : ((r2 (m : ℤ) * r2 (n : ℤ) : ℕ) : ℤ) = ((4 * r2 ((m : ℤ) * n) : ℕ) : ℤ) := by
    push_cast; rw [e1, e2, e3, h]; ring
  exact_mod_cast this

end TDLean.Spectral.R2Multiplicative
