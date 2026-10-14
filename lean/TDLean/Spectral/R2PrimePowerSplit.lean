/-
  TDLean.Spectral.R2PrimePowerSplit

  ORACLE: spectral-theory/R2PrimePowerSplit.v

  WHAT IS PROVED ("Milestone B"). For a prime `p ≡ 1 (mod 4)`, `r₂(p^k) = 4(k+1)`
  (`r2_1pow`), over the Rocq Gaussian integers `ZI`. With `p = q₀ q̄₀`, `q₀ = a + bi`
  irreducible of norm `p` (`GaussianPrimes.prime1_splits`): `q₀` and `q̄₀` are not associates
  (`q0_not_assoc_q1`); every `z` of norm `p^k` is `u·q₀^i·q̄₀^{k−i}` with `u` a unit,
  `i ≤ k` (`decomp_p1`); the `4(k+1)` elements `u·base k i` (`base`, `splitlist`) are distinct
  (`base_distinct`, `splitlist_NoDup`) and are exactly the norm-`p^k` elements
  (`splitlist_char`, `base_norm`), so `r₂(p^k) = 4(k+1)` (`count_eq_list`, `r2_1pow_sec`).
  Helpers: `prime_not_sq`, `ZInorm_ZImul`, `ZImul_nonzero`, `length_list_prod`, and the
  section facts `HP2`, `HN1`, `Hq0_0`, `Hq1_0`, `Hirr1`, `base_nonzero`. All 19 Rocq results
  (and the definitions `base`, `splitlist`) are ported.

  TRANSCRIPTION. Rocq `prime (Z.of_nat p)` is `Nat.Prime p` (as in `R2PrimePower`); `prime q`
  on `Z` is `Prime q`; `mkZI a b` is `⟨a, b⟩ : ZI`; `n ^ Z.of_nat k` is `n ^ k`;
  `seq 0 (S k)` is `List.range' 0 (k + 1)`; `list_prod` is `×ˢ`.

  MATHLIB IDENTIFICATIONS (through `GaussianIntegers.toGaussianInt : ZI ≃ GaussianInt`).
  * `decomp_p1` is proved in `ℤ[i]` (`decomp_p1_gaussianInt`) and transferred; there it
    reads: for `π` prime of norm `p`, `N z = p^k ↔ ∃ i ≤ k, Associated (π^i·π̄^{k−i}) z`
    (`norm_eq_p1_pow_iff_associated`).
  * `q0_not_assoc_q1` is `¬ Associated π (star π)` (`not_associated_star`).
  * `r2_1pow` is wave 10's `GaussianPrimePowerCount.r2_prime_pow_one_mod_four` (proved there
    by the `cnt (p^k m)` recursion and inclusion–exclusion; `cnt_p1_pow_mul`), which with
    `R2PrimePower.r2_2pow`, `r2_3pow` feeds `JacobiRHS.jacobi_two_squares`
    (`r₂(n) = 4 Σ_{d∣n} χ₄(d)`); `r2_1pow_eq_wave10` records the agreement, and
    `r2_1pow_ncard` restates it as `#{z : ℤ[i] | N z = p^k} = 4(k+1)`
    (`GaussianNormCount.r2_eq_ncard_normSet`).

  FINDINGS. All true as stated; nothing vacuous. The section hypothesis `Hfact`
  (`p = q₀ q̄₀`) is never needed (it follows from `N q₀ = p` by `ZImulg_conj`); the
  irreducibility `Hirr0` is likewise implied by `N q₀ = p` prime
  (`GaussianPrimes.norm_prime_irreducible`); `decomp_p1` uses only `Hirr0` and `N q₀ = p`.
  `p ≡ 1 (mod 4)` is used only to make `p` odd in `q0_not_assoc_q1` (for `p = 2`,
  `1 + i ~ 1 − i`). Rocq "axiom-free"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.R2PrimePower
import TDLean.Spectral.GaussianNormCount

namespace TDLean.Spectral.R2PrimePowerSplit

open TDLean.Spectral.GaussianIntegers TDLean.Spectral.GaussianDivision
  TDLean.Spectral.GaussianGCD TDLean.Spectral.GaussianIrreducible
  TDLean.Spectral.GaussianFactorization TDLean.Spectral.GaussianNormCount
  TDLean.Spectral.GaussianPrimes TDLean.Spectral.GaussianPrimePowerCount
  TDLean.Spectral.R2Count
open TDLean.Spectral.R2PrimePower (unit4 unit4_units unit_in_unit4 unit4_NoDup gbox_NoDup
  isUnit_of_norm_one irr_dvd_irr_assoc)

/-- ORACLE: spectral-theory/R2PrimePowerSplit.v : prime_not_sq. A prime is never a square. -/
theorem prime_not_sq (q : ℤ) (hq : Prime q) (c : ℤ) : q ≠ c * c := by
  intro e
  have hqc : q ∣ c := hq.dvd_or_dvd (e ▸ dvd_rfl) |>.elim id id
  obtain ⟨d, rfl⟩ := hqc
  have hq0 : q ≠ 0 := hq.ne_zero
  have : q * (q * (d * d)) = q * 1 := by linear_combination (-1 : ℤ) * e
  have h1 : q * (d * d) = 1 := mul_left_cancel₀ hq0 this
  exact hq.not_unit ⟨⟨q, d * d, h1, by rw [mul_comm]; exact h1⟩, rfl⟩

/-! ## Generic helpers -/

/-- ORACLE: spectral-theory/R2PrimePowerSplit.v : ZInorm_ZImul. -/
theorem ZInorm_ZImul (x y : ZI) : ZInorm (-1) (ZImul x y) = ZInorm (-1) x * ZInorm (-1) y :=
  ZInorm_mul (-1) x y

/-- ORACLE: spectral-theory/R2PrimePowerSplit.v : ZImul_nonzero. -/
theorem ZImul_nonzero (x y : ZI) (hx : x ≠ ZI0) (hy : y ≠ ZI0) : ZImul x y ≠ ZI0 :=
  fun h => hy (ZI_no_zero_div x y h hx)

/-- ORACLE: spectral-theory/R2PrimePowerSplit.v : length_list_prod. -/
theorem length_list_prod {X Y : Type*} (l1 : List X) (l2 : List Y) :
    (l1 ×ˢ l2).length = l1.length * l2.length := List.length_product _ _

/-- ORACLE: spectral-theory/R2PrimePowerSplit.v : count_eq_list.
If the norm-`n` elements are exactly the (duplicate-free) list `L`, then `r₂ n = |L|`. -/
theorem count_eq_list (n : ℤ) (L : List ZI) (hnd : L.Nodup)
    (hchar : ∀ x, ZInorm (-1) x = n ↔ x ∈ L) : r2 n = L.length := by
  rw [r2_as_gnorm]
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup ((gbox_NoDup _).filter _) hnd).2
    fun x => ?_)
  rw [List.mem_filter, decide_eq_true_iff, ← hchar]
  constructor
  · exact fun h => h.2
  · intro hx
    refine ⟨?_, hx⟩
    have hb := in_gbox_of_norm_le x x le_rfl
    rwa [hx] at hb

/-! ## The decomposition in `ℤ[i]` -/

/-- For `π` prime of norm `p`: every `z` with `N z = p^k` is `u·π^i·π̄^{k−i}`, `u` a unit. -/
theorem decomp_p1_gaussianInt (p : ℕ) (π : GaussianInt) (hπ : Prime π) (hN : π.norm = p) :
    ∀ k (z : GaussianInt), z.norm = (p : ℤ) ^ k →
      ∃ u i, IsUnit u ∧ i ≤ k ∧ z = u * (π ^ i * star π ^ (k - i)) := by
  have hp0 : (p : ℤ) ≠ 0 := by
    intro h; rw [h] at hN; exact hπ.ne_zero (Zsqrtd.norm_eq_zero_iff (by norm_num) π |>.1 hN)
  intro k
  induction k with
  | zero =>
    intro z hz
    exact ⟨z, 0, isUnit_of_norm_one z (by simpa using hz), le_rfl, by simp⟩
  | succ k ih =>
    intro z hz
    have hzz : z * star z = (π * star π) ^ (k + 1) := by
      rw [← Zsqrtd.norm_eq_mul_conj, ← Zsqrtd.norm_eq_mul_conj, hz, hN]; push_cast; rfl
    have hdvd : π ∣ z * star z := by
      rw [hzz]; exact dvd_pow (dvd_mul_right π _) (Nat.succ_ne_zero k)
    rcases hπ.dvd_or_dvd hdvd with ⟨w, rfl⟩ | ⟨c, hc⟩
    · rw [Zsqrtd.norm_mul, hN, pow_succ, mul_comm] at hz
      obtain ⟨u, i, hu, hi, rfl⟩ := ih w (mul_right_cancel₀ hp0 hz)
      refine ⟨u, i + 1, hu, by omega, ?_⟩
      rw [show k + 1 - (i + 1) = k - i by omega]; ring
    · have hz' : z = star π * star c := by
        rw [← star_star z, hc, star_mul']
      rw [hz', Zsqrtd.norm_mul, Zsqrtd.norm_conj, hN, pow_succ, mul_comm] at hz
      obtain ⟨u, i, hu, hi, hw⟩ := ih (star c) (mul_right_cancel₀ hp0 hz)
      refine ⟨u, i, hu, by omega, ?_⟩
      rw [hz', hw, show k + 1 - i = (k - i) + 1 by omega]; ring

/-- `π` and `π̄` are not associated when `N π = p` is an odd prime. -/
theorem not_associated_star_of_odd (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1)
    (π : GaussianInt) (hN : π.norm = p) : ¬ Associated π (star π) := by
  rintro ⟨u, hu⟩
  have hpZ := Nat.prime_iff_prime_int.mp hp
  have hNre : π.re * π.re + π.im * π.im = p := by
    rw [← hN, Zsqrtd.norm_def]; ring
  have hodd' : (p : ℤ) % 2 = 1 := by exact_mod_cast hodd
  have h1 : (u : GaussianInt).re * (u : GaussianInt).re + (u : GaussianInt).im *
      (u : GaussianInt).im = 1 := by
    have h := (Zsqrtd.norm_eq_one_iff' (by norm_num) (u : GaussianInt)).2 u.isUnit
    simp only [Zsqrtd.norm_def] at h
    linarith
  have hre := congrArg Zsqrtd.re hu
  have him := congrArg Zsqrtd.im hu
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star] at hre him
  set x := (u : GaussianInt).re
  set y := (u : GaussianInt).im
  set a := π.re
  set b := π.im
  have hxy : (x = 1 ∧ y = 0) ∨ (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1) := by
    have hx : x * x ≤ 1 := by nlinarith
    have hy : y * y ≤ 1 := by nlinarith
    have hx' : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hy' : -1 ≤ y ∧ y ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    rcases (show x = -1 ∨ x = 0 ∨ x = 1 by omega) with hx | hx | hx <;>
      rcases (show y = -1 ∨ y = 0 ∨ y = 1 by omega) with hy | hy | hy <;>
      simp_all
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy] at hre him
  · have hb : b = 0 := by linarith
    exact prime_not_sq _ hpZ a (by rw [← hNre, hb]; ring)
  · have ha : a = 0 := by linarith
    exact prime_not_sq _ hpZ b (by rw [← hNre, ha]; ring)
  · have : a = -b := by linarith
    have h2 : (p : ℤ) = 2 * (b * b) := by rw [← hNre, this]; ring
    have : (p : ℤ) % 2 = 0 := by rw [h2]; exact Int.mul_emod_right 2 _
    omega
  · have : a = b := by linarith
    have h2 : (p : ℤ) = 2 * (b * b) := by rw [← hNre, this]; ring
    have : (p : ℤ) % 2 = 0 := by rw [h2]; exact Int.mul_emod_right 2 _
    omega

/-- **`N z = p^k ↔ z ~ π^i π̄^{k−i}` for some `i ≤ k`**, for `π` prime of norm `p`. -/
theorem norm_eq_p1_pow_iff_associated (p : ℕ) (π : GaussianInt) (hπ : Prime π)
    (hN : π.norm = p) (k : ℕ) (z : GaussianInt) :
    z.norm = (p : ℤ) ^ k ↔ ∃ i ≤ k, Associated (π ^ i * star π ^ (k - i)) z := by
  constructor
  · intro h
    obtain ⟨u, i, hu, hi, rfl⟩ := decomp_p1_gaussianInt p π hπ hN k z h
    exact ⟨i, hi, hu.unit, by rw [mul_comm]; rfl⟩
  · rintro ⟨i, hi, u, rfl⟩
    rw [Zsqrtd.norm_mul, (Zsqrtd.norm_eq_one_iff' (by norm_num) _).2 u.isUnit, mul_one,
      Zsqrtd.norm_mul, R2PrimePower.gnorm_pow, R2PrimePower.gnorm_pow, Zsqrtd.norm_conj, hN,
      ← pow_add, Nat.add_sub_cancel' hi]

/-! ## The Rocq section `SplitCount` -/

section SplitCount

variable (p : ℕ) (a b : ℤ)

/-- ORACLE: spectral-theory/R2PrimePowerSplit.v : HP2. -/
theorem HP2 (hp : p.Prime) : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le

/-- ORACLE: spectral-theory/R2PrimePowerSplit.v : HN1. -/
theorem HN1 (HN0 : ZInorm (-1) ⟨a, b⟩ = p) : ZInorm (-1) (ZIconj ⟨a, b⟩) = p := by
  rw [ZInorm_conj, HN0]

/-- ORACLE: spectral-theory/R2PrimePowerSplit.v : Hq0_0. -/
theorem Hq0_0 (hp : p.Prime) (HN0 : ZInorm (-1) ⟨a, b⟩ = p) : (⟨a, b⟩ : ZI) ≠ ZI0 := by
  intro h; rw [h, GaussianPrimes.norm_ZI0] at HN0; have := HP2 p hp; omega

/-- ORACLE: spectral-theory/R2PrimePowerSplit.v : Hq1_0. -/
theorem Hq1_0 (hp : p.Prime) (HN0 : ZInorm (-1) ⟨a, b⟩ = p) : ZIconj ⟨a, b⟩ ≠ ZI0 := by
  intro h; have := HN1 p a b HN0; rw [h, GaussianPrimes.norm_ZI0] at this; have := HP2 p hp; omega

/-- ORACLE: spectral-theory/R2PrimePowerSplit.v : Hirr1. -/
theorem Hirr1 (hp : p.Prime) (HN0 : ZInorm (-1) ⟨a, b⟩ = p) : ZIirreducible (ZIconj ⟨a, b⟩) :=
  norm_prime_irreducible _ (by rw [HN1 p a b HN0]; exact (EuclidPrimes.zprime_natCast_iff p).2 hp)

theorem tg_conj (z : ZI) : toGaussianInt (ZIconj z) = star (toGaussianInt z) :=
  toZsqrtd_conj _ z

/-- ORACLE: spectral-theory/R2PrimePowerSplit.v : q0_not_assoc_q1.
`q₀ = a + bi` and `q̄₀` are not associates (`p ≡ 1 (mod 4)` makes `p` odd). -/
theorem q0_not_assoc_q1 (hp : p.Prime) (hmod : p % 4 = 1) (HN0 : ZInorm (-1) ⟨a, b⟩ = p) :
    ¬ ZIassoc ⟨a, b⟩ (ZIconj ⟨a, b⟩) := by
  rw [ZIassoc_iff_associated, tg_conj]
  exact not_associated_star_of_odd p hp (by omega) _ (by rw [toGaussianInt_norm, HN0])

/-- ORACLE: spectral-theory/R2PrimePowerSplit.v : decomp_p1.
`N z = p^k ⇒ z = u·q₀^i·q̄₀^{k−i}` with `u` a unit, `i ≤ k`. -/
theorem decomp_p1 (_hp : p.Prime) (_hmod : p % 4 = 1) (Hirr0 : ZIirreducible ⟨a, b⟩)
    (HN0 : ZInorm (-1) ⟨a, b⟩ = p)
    (_Hfact : ZtoZI p = ZImul ⟨a, b⟩ (ZIconj ⟨a, b⟩)) (z : ZI) (k : ℕ)
    (hn : ZInorm (-1) z = (p : ℤ) ^ k) :
    ∃ u i, ZIunit u ∧ i ≤ k ∧
      z = ZImul u (ZImul (ZIpow ⟨a, b⟩ i) (ZIpow (ZIconj ⟨a, b⟩) (k - i))) := by
  obtain ⟨u, i, hu, hi, hz⟩ := decomp_p1_gaussianInt p _ ((ZIirreducible_iff_prime _).1 Hirr0)
    (by rw [toGaussianInt_norm, HN0]) k (toGaussianInt z) (by rw [toGaussianInt_norm, hn])
  refine ⟨toGaussianInt.symm u, i, ?_, hi, toGaussianInt.injective ?_⟩
  · rw [ZIunit_iff_isUnit, Equiv.apply_symm_apply]; exact hu
  · rw [toGaussianInt_mul, toGaussianInt_mul, toGaussianInt_ZIpow, toGaussianInt_ZIpow,
      Equiv.apply_symm_apply, tg_conj, hz]

/-- ORACLE (definition): spectral-theory/R2PrimePowerSplit.v : base. `q₀^i · q̄₀^{k−i}`. -/
def base (k i : ℕ) : ZI := ZImul (ZIpow ⟨a, b⟩ i) (ZIpow (ZIconj ⟨a, b⟩) (k - i))

theorem tg_base (k i : ℕ) :
    toGaussianInt (base a b k i) =
      toGaussianInt ⟨a, b⟩ ^ i * star (toGaussianInt ⟨a, b⟩) ^ (k - i) := by
  rw [base, toGaussianInt_mul, toGaussianInt_ZIpow, toGaussianInt_ZIpow, tg_conj]

/-- ORACLE: spectral-theory/R2PrimePowerSplit.v : base_nonzero. -/
theorem base_nonzero (hp : p.Prime) (HN0 : ZInorm (-1) ⟨a, b⟩ = p) (k i : ℕ) :
    base a b k i ≠ ZI0 :=
  ZImul_nonzero _ _ (ZIpow_nonzero _ _ (Hq0_0 p a b hp HN0))
    (ZIpow_nonzero _ _ (Hq1_0 p a b hp HN0))

/-- ORACLE: spectral-theory/R2PrimePowerSplit.v : base_norm. -/
theorem base_norm (HN0 : ZInorm (-1) ⟨a, b⟩ = p) (k i : ℕ) (hik : i ≤ k) :
    ZInorm (-1) (base a b k i) = (p : ℤ) ^ k := by
  rw [base, ZInorm_ZImul, ZIpow_norm, ZIpow_norm, HN0, HN1 p a b HN0, ← pow_add,
    Nat.add_sub_cancel' hik]

/-- ORACLE: spectral-theory/R2PrimePowerSplit.v : base_distinct.
Distinct exponents give unequal products even after unit twists. -/
theorem base_distinct (hp : p.Prime) (hmod : p % 4 = 1) (Hirr0 : ZIirreducible ⟨a, b⟩)
    (HN0 : ZInorm (-1) ⟨a, b⟩ = p) (k i i' : ℕ) (v w : ZI) (hlt : i < i') (hik : i' ≤ k)
    (hv : ZIunit v) (_hw : ZIunit w) : ZImul v (base a b k i) ≠ ZImul w (base a b k i') := by
  intro heq
  have hπ := (ZIirreducible_iff_prime _).1 Hirr0
  have hσ := (ZIirreducible_iff_prime _).1 (Hirr1 p a b hp HN0)
  rw [tg_conj] at hσ
  set π := toGaussianInt ⟨a, b⟩
  have h := congrArg toGaussianInt heq
  rw [toGaussianInt_mul, toGaussianInt_mul, tg_base, tg_base] at h
  obtain ⟨d, rfl⟩ : ∃ d, i' = i + (d + 1) := ⟨i' - i - 1, by omega⟩
  rw [show k - i = (k - (i + (d + 1))) + (d + 1) by omega, pow_add, pow_add] at h
  have hA : π ^ i * star π ^ (k - (i + (d + 1))) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hπ.ne_zero) (pow_ne_zero _ hσ.ne_zero)
  have hc : toGaussianInt v * star π ^ (d + 1) = toGaussianInt w * π ^ (d + 1) := by
    refine mul_left_cancel₀ hA ?_
    linear_combination h
  have hdvd : π ∣ toGaussianInt v * star π ^ (d + 1) := by
    rw [hc]; exact (dvd_pow_self π (Nat.succ_ne_zero d)).mul_left _
  rcases hπ.dvd_or_dvd hdvd with h1 | h1
  · exact hπ.not_unit (isUnit_of_dvd_unit h1 ((ZIunit_iff_isUnit v).1 hv))
  · have hassoc := hπ.irreducible.associated_of_dvd hσ.irreducible (hπ.dvd_of_dvd_pow h1)
    apply q0_not_assoc_q1 p a b hp hmod HN0
    rw [ZIassoc_iff_associated, tg_conj]; exact hassoc

/-- ORACLE (definition): spectral-theory/R2PrimePowerSplit.v : splitlist.
The `4(k+1)` elements `u · base k i`. -/
def splitlist (k : ℕ) : List ZI :=
  (List.range' 0 (k + 1) ×ˢ unit4).map fun iu => ZImul iu.2 (base a b k iu.1)

/-- ORACLE: spectral-theory/R2PrimePowerSplit.v : splitlist_NoDup. -/
theorem splitlist_NoDup (hp : p.Prime) (hmod : p % 4 = 1) (Hirr0 : ZIirreducible ⟨a, b⟩)
    (HN0 : ZInorm (-1) ⟨a, b⟩ = p) (k : ℕ) : (splitlist a b k).Nodup := by
  refine Totient.NoDup_map_inj _ _ ?_ (NoDup_list_prod _ _ List.nodup_range' unit4_NoDup)
  rintro ⟨i, u⟩ ⟨i', u'⟩ hin hin' hf
  rw [List.mem_product, List.mem_range'_1] at hin hin'
  have hu := unit4_units u hin.2
  have hu' := unit4_units u' hin'.2
  simp only at hf
  rcases Nat.lt_trichotomy i i' with hlt | rfl | hlt
  · exact absurd hf (base_distinct p a b hp hmod Hirr0 HN0 k i i' u u' hlt (by omega) hu hu')
  · have : u = u' := by
      apply ZImul_cancel_l (base a b k i) u u' (base_nonzero p a b hp HN0 k i)
      apply toGaussianInt.injective
      have := congrArg toGaussianInt hf
      rw [toGaussianInt_mul, toGaussianInt_mul] at this ⊢
      linear_combination this
    rw [this]
  · exact absurd hf.symm (base_distinct p a b hp hmod Hirr0 HN0 k i' i u' u hlt (by omega) hu' hu)

/-- ORACLE: spectral-theory/R2PrimePowerSplit.v : splitlist_char. -/
theorem splitlist_char (hp : p.Prime) (hmod : p % 4 = 1) (Hirr0 : ZIirreducible ⟨a, b⟩)
    (HN0 : ZInorm (-1) ⟨a, b⟩ = p) (Hfact : ZtoZI p = ZImul ⟨a, b⟩ (ZIconj ⟨a, b⟩))
    (k : ℕ) (x : ZI) : x ∈ splitlist a b k ↔ ZInorm (-1) x = (p : ℤ) ^ k := by
  rw [splitlist, List.mem_map]
  constructor
  · rintro ⟨⟨i, u⟩, hin, rfl⟩
    rw [List.mem_product, List.mem_range'_1] at hin
    rw [ZInorm_ZImul, (ZIunit_norm u).1 (unit4_units u hin.2), base_norm p a b HN0 k i
      (by omega), one_mul]
  · intro hn
    obtain ⟨u, i, hu, hik, hx⟩ := decomp_p1 p a b hp hmod Hirr0 HN0 Hfact x k hn
    exact ⟨(i, u), List.mem_product.2 ⟨List.mem_range'_1.2 ⟨by omega, by omega⟩,
      unit_in_unit4 u hu⟩, hx.symm⟩

/-- ORACLE: spectral-theory/R2PrimePowerSplit.v : r2_1pow_sec. -/
theorem r2_1pow_sec (hp : p.Prime) (hmod : p % 4 = 1) (Hirr0 : ZIirreducible ⟨a, b⟩)
    (HN0 : ZInorm (-1) ⟨a, b⟩ = p) (Hfact : ZtoZI p = ZImul ⟨a, b⟩ (ZIconj ⟨a, b⟩))
    (k : ℕ) : r2 ((p : ℤ) ^ k) = 4 * (k + 1) := by
  rw [count_eq_list _ (splitlist a b k) (splitlist_NoDup p a b hp hmod Hirr0 HN0 k)
    (fun x => (splitlist_char p a b hp hmod Hirr0 HN0 Hfact k x).symm)]
  simp [splitlist, unit4, List.length_product]
  ring

end SplitCount

/-! ## Master -/

/-- ORACLE: spectral-theory/R2PrimePowerSplit.v : r2_1pow.
**`r₂(p^k) = 4(k+1)` for a prime `p ≡ 1 (mod 4)`.** -/
theorem r2_1pow (p k : ℕ) (hp : p.Prime) (hmod : p % 4 = 1) :
    r2 ((p : ℤ) ^ k) = 4 * (k + 1) := by
  obtain ⟨a, b, hirr, hN, hfact⟩ := prime1_splits p hp hmod
  exact r2_1pow_sec p a b hp hmod hirr hN hfact k

/-- The Rocq route agrees with wave 10's `r2_prime_pow_one_mod_four`. -/
theorem r2_1pow_eq_wave10 (p k : ℕ) (hp : p.Prime) (hmod : p % 4 = 1) :
    r2 ((p : ℤ) ^ k) = r2 ((p ^ k : ℕ) : ℤ) := by
  rw [r2_1pow p k hp hmod, r2_prime_pow_one_mod_four p hp hmod k]

/-- `#{z : ℤ[i] | N z = p^k} = 4(k+1)` for a prime `p ≡ 1 (mod 4)`. -/
theorem r2_1pow_ncard (p k : ℕ) (hp : p.Prime) (hmod : p % 4 = 1) :
    (normSet ((p : ℤ) ^ k)).ncard = 4 * (k + 1) := by
  rw [← r2_eq_ncard_normSet, r2_1pow p k hp hmod]

/-- `π` and `π̄` are not associated, for `π` prime of norm a prime `p ≡ 1 (mod 4)`. -/
theorem not_associated_star (p : ℕ) (hp : p.Prime) (hmod : p % 4 = 1) (π : GaussianInt)
    (hN : π.norm = p) : ¬ Associated π (star π) :=
  not_associated_star_of_odd p hp (by omega) π hN

end TDLean.Spectral.R2PrimePowerSplit
