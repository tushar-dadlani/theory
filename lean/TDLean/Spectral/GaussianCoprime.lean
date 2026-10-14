/-
  TDLean.Spectral.GaussianCoprime

  ORACLE: spectral-theory/GaussianCoprime.v

  WHAT THE ROCQ FILE PROVES. The coprime split in `ℤ[i]` (`gaussian_split`): if
  `N(z) = m·n` with `gcd(m, n) = 1` and `m, n ≥ 1`, then `z = x·y` with `N(x) = m`,
  `N(y) = n`. Proof: `x = gcd(z, m)`; `N(x) ∣ gcd(m², mn) = m`, and conjugating the Bézout
  identity `x = u z + v m` shows `m ∣ x x̄ = N(x)`. Helpers: `norm_ZI0`; the `ℕ`/`ℤ`
  divisibility and gcd bridges `natdiv_Z`, `Zdiv_nat`, `Zgcd_of_nat`, `nat_gcd_Z`; the
  norm/conjugate facts `ZInorm_ZImul`, `dvd_norm` (`a ∣ b ⇒ N a ∣ N b`), `ZIconj_ZtoZI`,
  `ZtoZI_dvd` (`m ∣ k` in `ℤ[i]` ⇒ in `ℤ`), `ZImul_conj_norm` (`x x̄ = N x`). All 11
  results ported.

  MATHLIB IDENTIFICATIONS. `ZI ≃ GaussianInt` (`GaussianIntegers.toGaussianInt`, with
  `ZImul ↦ *`, `ZInorm (-1) ↦ Zsqrtd.norm`, `ZIconj ↦ star`, `ZIdvd ↦ ∣`). The split is
  proved in `GaussianInt` (`GaussianInt_split`, for `Nat.Coprime m n`, using
  `EuclideanDomain.gcd`/`gcd_eq_gcd_ab`, `Zsqrtd.norm_eq_mul_conj`,
  `Zsqrtd.intCast_dvd_intCast`) and transported. `natdiv_Z`/`Zdiv_nat` are
  `Int.natCast_dvd_natCast`; `Zgcd_of_nat` is `Int.gcd_natCast_natCast`; `dvd_norm` is
  `map_dvd Zsqrtd.normMonoidHom`; `ZtoZI_dvd` is `Zsqrtd.intCast_dvd_intCast`.

  FINDINGS. True as stated. The hypotheses `1 ≤ m`, `1 ≤ n` of `gaussian_split` are not
  needed (`gaussian_split_all`): if `m = 0` then `n = 1` and `z = z·1` works. The statement
  is an existence of a split; nothing about counting `r₂` is proved here.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussianIntegers
import TDLean.Spectral.GaussianDivision
import TDLean.Spectral.GaussianGCD
import TDLean.Spectral.GaussianIrreducible

namespace TDLean.Spectral.GaussianCoprime

open TDLean.Spectral.GaussianIntegers TDLean.Spectral.GaussianDivision
  TDLean.Spectral.GaussianGCD

/-- ORACLE: spectral-theory/GaussianCoprime.v : norm_ZI0. -/
theorem norm_ZI0 : ZInorm (-1) ZI0 = 0 := by simp [ZInorm, ZI0]

/-! ## §1 `ℕ`/`ℤ` bridges -/

/-- ORACLE: spectral-theory/GaussianCoprime.v : natdiv_Z. -/
theorem natdiv_Z (a b : ℕ) (h : a ∣ b) : (a : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.2 h

/-- ORACLE: spectral-theory/GaussianCoprime.v : Zdiv_nat. -/
theorem Zdiv_nat (a b : ℕ) (h : (a : ℤ) ∣ (b : ℤ)) : a ∣ b := Int.natCast_dvd_natCast.1 h

/-- ORACLE: spectral-theory/GaussianCoprime.v : Zgcd_of_nat.
    (Rocq's `Z.gcd` is `ℤ`-valued; Lean's `Int.gcd` is `ℕ`-valued.) -/
theorem Zgcd_of_nat (m n : ℕ) : ((Nat.gcd m n : ℕ) : ℤ) = (Int.gcd m n : ℤ) := by
  rw [Int.gcd_natCast_natCast]

/-- ORACLE: spectral-theory/GaussianCoprime.v : nat_gcd_Z. -/
theorem nat_gcd_Z (m n : ℕ) (h : Nat.gcd m n = 1) : Int.gcd m n = 1 := by
  rw [Int.gcd_natCast_natCast, h]

/-! ## §2 norm / conjugate helpers -/

/-- ORACLE: spectral-theory/GaussianCoprime.v : ZInorm_ZImul. -/
theorem ZInorm_ZImul (x y : ZI) : ZInorm (-1) (ZImul x y) = ZInorm (-1) x * ZInorm (-1) y :=
  ZInorm_mul (-1) x y

/-- ORACLE: spectral-theory/GaussianCoprime.v : dvd_norm. -/
theorem dvd_norm (a b : ZI) (h : ZIdvd a b) : ZInorm (-1) a ∣ ZInorm (-1) b := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨ZInorm (-1) c, ZInorm_ZImul a c⟩

/-- ORACLE: spectral-theory/GaussianCoprime.v : ZIconj_ZtoZI. -/
theorem ZIconj_ZtoZI (a : ℤ) : ZIconj (ZtoZI a) = ZtoZI a := by ext <;> simp [ZIconj, ZtoZI]

/-- ORACLE: spectral-theory/GaussianCoprime.v : ZtoZI_dvd. -/
theorem ZtoZI_dvd (m k : ℤ) (h : ZIdvd (ZtoZI m) (ZtoZI k)) : m ∣ k := by
  rw [ZIdvd_iff_dvd, toGaussianInt, toZsqrtd_ZtoZI, toZsqrtd_ZtoZI] at h
  exact (Zsqrtd.intCast_dvd_intCast m k).1 h

/-- ORACLE: spectral-theory/GaussianCoprime.v : ZImul_conj_norm. -/
theorem ZImul_conj_norm (x : ZI) : ZImul x (ZIconj x) = ZtoZI (ZInorm (-1) x) :=
  ZImulg_conj (-1) x

/-! ## §3 The coprime split, in mathlib's `GaussianInt` -/

/-- The coprime split in `ℤ[i]`: `N z = m n`, `m ⊥ n` ⇒ `z = x y`, `N x = m`, `N y = n`. -/
theorem GaussianInt_split (m n : ℕ) (hco : Nat.Coprime m n) (z : GaussianInt)
    (hz : z.norm = (m : ℤ) * n) :
    ∃ x y : GaussianInt, x.norm = m ∧ y.norm = n ∧ z = x * y := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hn : n = 1 := by simpa using hco
    subst hn
    exact ⟨z, 1, by simpa using hz, by simp, by simp⟩
  set M : GaussianInt := ((m : ℤ) : GaussianInt) with hMdef
  set x := EuclideanDomain.gcd z M with hx
  have hxz : x ∣ z := EuclideanDomain.gcd_dvd_left z M
  have hxM : x ∣ M := EuclideanDomain.gcd_dvd_right z M
  have hbez : x = z * EuclideanDomain.gcdA z M + M * EuclideanDomain.gcdB z M :=
    EuclideanDomain.gcd_eq_gcd_ab z M
  -- N x ∣ m
  have hN1 : x.norm ∣ (m : ℤ) * m := by
    have := map_dvd Zsqrtd.normMonoidHom hxM
    simpa [M, Zsqrtd.norm_intCast] using this
  have hN2 : x.norm ∣ (m : ℤ) * n := by
    rw [← hz]
    exact map_dvd Zsqrtd.normMonoidHom hxz
  have hNm : x.norm ∣ (m : ℤ) := by
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hco
    have : (m : ℤ) = u * (m * m) + v * (m * n) := by linear_combination (m : ℤ) * huv.symm
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right hN1 _) (dvd_mul_of_dvd_right hN2 _)
  -- m ∣ N x
  have hmN : (m : ℤ) ∣ x.norm := by
    rw [← Zsqrtd.intCast_dvd_intCast (d := -1), Zsqrtd.norm_eq_mul_conj]
    have hzz : z * star z = M * (n : ℤ) := by
      rw [← Zsqrtd.norm_eq_mul_conj, hz]; push_cast; rfl
    have hsM : star M = M := by simp [M]
    set a := EuclideanDomain.gcdA z M
    set b := EuclideanDomain.gcdB z M
    refine ⟨a * star a * (n : ℤ) + b * star a * star z + a * star b * z + b * star b * M, ?_⟩
    rw [hbez, star_add, star_mul, star_mul, hsM]
    linear_combination (a * star a) * hzz
  have hNx : x.norm = m := Int.dvd_antisymm (GaussianInt.norm_nonneg x) (by positivity) hNm hmN
  obtain ⟨y, hy⟩ := hxz
  refine ⟨x, y, hNx, ?_, hy⟩
  have h := congrArg Zsqrtd.norm hy
  rw [Zsqrtd.norm_mul, hz, hNx] at h
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  exact (mul_left_cancel₀ hm0 h).symm

private theorem gi_symm_mul (a b : GaussianInt) :
    toGaussianInt.symm (a * b) = ZImul (toGaussianInt.symm a) (toGaussianInt.symm b) :=
  toGaussianInt.injective (by simp [toGaussianInt_mul])

/-- `gaussian_split` without the hypotheses `1 ≤ m`, `1 ≤ n`. -/
theorem gaussian_split_all (m n : ℕ) (z : ZI) (hco : Nat.gcd m n = 1)
    (hnz : ZInorm (-1) z = (m : ℤ) * n) :
    ∃ x y, ZInorm (-1) x = m ∧ ZInorm (-1) y = n ∧ z = ZImul x y := by
  obtain ⟨x, y, hx, hy, hxy⟩ :=
    GaussianInt_split m n hco (toGaussianInt z) (by rw [toGaussianInt_norm, hnz])
  refine ⟨toGaussianInt.symm x, toGaussianInt.symm y, ?_, ?_, ?_⟩
  · rw [← toGaussianInt_norm, Equiv.apply_symm_apply, hx]
  · rw [← toGaussianInt_norm, Equiv.apply_symm_apply, hy]
  · rw [← gi_symm_mul, ← hxy, Equiv.symm_apply_apply]

/-- ORACLE: spectral-theory/GaussianCoprime.v : gaussian_split.
    `N(z) = m n`, `gcd(m, n) = 1` ⇒ `z = x y` with `N(x) = m`, `N(y) = n`. -/
theorem gaussian_split (m n : ℕ) (z : ZI) (hco : Nat.gcd m n = 1) (_hm : 1 ≤ m) (_hn : 1 ≤ n)
    (hnz : ZInorm (-1) z = (m : ℤ) * n) :
    ∃ x y, ZInorm (-1) x = m ∧ ZInorm (-1) y = n ∧ z = ZImul x y :=
  gaussian_split_all m n z hco hnz

end TDLean.Spectral.GaussianCoprime
