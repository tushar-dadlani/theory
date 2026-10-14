/-
  TDLean.Spectral.R2PrimePower

  ORACLE: spectral-theory/R2PrimePower.v

  WHAT THE ROCQ FILE PROVES ("Milestone A" of the prime-power values of `r₂`), over the Rocq
  Gaussian integers `ZI` (`GaussianIntegers.ZI`, product `ZImul`, norm `ZInorm (-1)`):
  * §1–2 helpers: units are closed under products and powers, `i` and `−i` are units
    (`ZIunit_1`, `ZIunit_mul`, `ZIunit_i`, `ZIunit_negi`, `ZIunit_pow`), `(ab)^m = a^m b^m`
    (`ZIpow_mul_distr`), a unit factor can be cancelled from a divisibility
    (`dvd_unit_mul_r`), an irreducible dividing an irreducible is associated to it
    (`irr_dvd_irr_assoc`), associates divide the same elements (`assoc_dvd_r`);
  * §3 `ZtoZI (n^k) = (ZtoZI n)^k` (`ZtoZI_pow`) and `N z = n^k ⇒ z z̄ = n^k` (`z_conj_pow`);
  * §4–5 the decompositions: `p ≡ 3 (mod 4)` prime, `N z = p^k` ⇒ `k = 2j` and
    `z = u·p^j` with `u` a unit (`decomp_p3`); `N z = 2^k` ⇒ `z = u·(1+i)^k` (`decomp_p2`),
    using `2 = −i(1+i)²` (`two_eq_sq`);
  * §6–7 counting: the four associates `assoc4 a = a·{1, −1, i, −i}` (`unit4`, `unit4_units`,
    `unit_in_unit4`, `unit4_NoDup`, `assoc4_length`, `assoc4_NoDup`, `in_assoc4`), the search
    box has no duplicates (`zrange_NoDup`, `gbox_NoDup`, `filter_all_false`); if the norm-`n`
    elements are exactly the associates of some `a ≠ 0` then `r₂ n = 4`
    (`count_via_assoc4`); if there are none, `r₂ n = 0` (`count_empty`);
  * §8 `r₂(2^k) = 4` (`r2_2pow`), `r₂(p^k) = 4·[k even]` for `p ≡ 3 (mod 4)` (`r2_3pow`),
    bundled as `r2_prime_power_2_3`.
  All 28 Rocq results and the definitions `unit4`, `assoc4` are ported.

  TRANSCRIPTION. Rocq `prime (Z.of_nat p)` is `Nat.Prime p` (`Nat.prime_iff_prime_int`), as in
  waves 4–10 (`GaussianPrimes.prime3_inert`, `JacobiRHS.divisors_prime_pow`). Rocq's
  `r2 : Z → nat` is `R2Count.r2`; `n ^ Z.of_nat k` is `n ^ k`; the Boolean `Nat.even k` is
  `k % 2 = 0`.

  MATHLIB IDENTIFICATIONS (through `GaussianIntegers.toGaussianInt : ZI ≃ GaussianInt`, a
  multiplicative norm-preserving bijection; `ZIunit ↔ IsUnit`, `ZIassoc ↔ Associated`,
  `ZIdvd ↔ ∣`, `ZIirreducible ↔ Irreducible`):
  * `ZIunit_mul`, `ZIunit_pow` are `IsUnit.mul`, `IsUnit.pow`; `ZIpow_mul_distr` is `mul_pow`;
    `dvd_unit_mul_r` is `IsUnit.dvd_mul_left`; `assoc_dvd_r` is `Associated.dvd_iff_dvd_left`.
  * The decompositions are proved in `ℤ[i] = GaussianInt` (`decomp_p2_gaussianInt`,
    `decomp_p3_gaussianInt`) and transferred; there they say: `N z = 2^k` iff `z` is
    associated to `(1+i)^k` (`norm_eq_two_pow_iff_associated`), and for `p ≡ 3 (mod 4)`,
    `N z = p^(2j)` iff `z` is associated to `p^j` (`norm_eq_p3_pow_iff_associated`).
  * `r2_2pow`, `r2_3pow` are wave 10's `GaussianPrimePowerCount.r2_two_pow` and
    `r2_prime_pow_three_mod_four` (proved there by the `cnt (p^k m)` recursions); here they are
    also re-derived along the Rocq route (`r2_2pow_via_assoc4`, `r2_3pow_via_assoc4`). The
    split case `p ≡ 1` (the Rocq "Milestone B", not in this file) is wave 10's
    `r2_prime_pow_one_mod_four`; all three are bundled in `r2_prime_power_all`, the input of
    `JacobiRHS.jacobi_two_squares`.

  FINDINGS. All 28 statements are true as stated; nothing vacuous. `decomp_p3`'s hypothesis
  `p ≡ 3 (mod 4)` is essential (for `p = 5`, `N(2+i) = 5`). Rocq "axiom-free"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussianPrimePowerCount
import TDLean.Spectral.JacobiRHS

namespace TDLean.Spectral.R2PrimePower

open TDLean.Spectral.GaussianIntegers TDLean.Spectral.GaussianDivision
  TDLean.Spectral.GaussianGCD TDLean.Spectral.GaussianIrreducible
  TDLean.Spectral.GaussianFactorization TDLean.Spectral.GaussianNormCount
  TDLean.Spectral.GaussianPrimes TDLean.Spectral.GaussianPrimePowerCount
  TDLean.Spectral.R2Count

/-! ## Transfer to `GaussianInt` -/

theorem tg_one : toGaussianInt ZI1 = 1 := toZsqrtd_one _

theorem tg_ZtoZI (n : ℤ) : toGaussianInt (ZtoZI n) = (n : GaussianInt) := toZsqrtd_ZtoZI _ n

theorem tg_natCast (p : ℕ) : toGaussianInt (ZtoZI p) = (p : GaussianInt) := by
  rw [tg_ZtoZI, Int.cast_natCast]

theorem tg_mk11 : toGaussianInt ⟨1, 1⟩ = piTwo := rfl

theorem tg_eq_zero (a : ZI) : toGaussianInt a = 0 ↔ a = ZI0 := toGaussianInt_eq_zero a

/-! ## §1 unit and power helpers -/

/-- ORACLE: spectral-theory/R2PrimePower.v : ZIunit_1. -/
theorem ZIunit_1 : ZIunit ZI1 := ZI1_unit

/-- ORACLE: spectral-theory/R2PrimePower.v : ZIunit_mul. (mathlib: `IsUnit.mul`.) -/
theorem ZIunit_mul (u v : ZI) (hu : ZIunit u) (hv : ZIunit v) : ZIunit (ZImul u v) := by
  rw [ZIunit_iff_isUnit] at *
  rw [toGaussianInt_mul]; exact hu.mul hv

/-- ORACLE: spectral-theory/R2PrimePower.v : ZIunit_i. -/
theorem ZIunit_i : ZIunit ZIi := ⟨ZIopp ZIi, by decide⟩

/-- ORACLE: spectral-theory/R2PrimePower.v : ZIunit_pow. (mathlib: `IsUnit.pow`.) -/
theorem ZIunit_pow (u : ZI) (m : ℕ) (hu : ZIunit u) : ZIunit (ZIpow u m) := by
  rw [ZIunit_iff_isUnit] at *
  rw [toGaussianInt_ZIpow]; exact hu.pow m

/-- ORACLE: spectral-theory/R2PrimePower.v : ZIpow_mul_distr. (mathlib: `mul_pow`.) -/
theorem ZIpow_mul_distr (a b : ZI) (m : ℕ) :
    ZIpow (ZImul a b) m = ZImul (ZIpow a m) (ZIpow b m) := by
  apply toGaussianInt.injective
  simp only [toGaussianInt_mul, toGaussianInt_ZIpow, mul_pow]

/-- ORACLE: spectral-theory/R2PrimePower.v : dvd_unit_mul_r.
(mathlib: `IsUnit.dvd_mul_left`.) -/
theorem dvd_unit_mul_r (pi u w : ZI) (hu : ZIunit u) (hd : ZIdvd pi (ZImul u w)) :
    ZIdvd pi w := by
  rw [ZIdvd_iff_dvd, toGaussianInt_mul] at hd
  rw [ZIunit_iff_isUnit] at hu
  rw [ZIdvd_iff_dvd]
  exact hu.dvd_mul_left.1 hd

/-! ## §2 associate helpers -/

/-- ORACLE: spectral-theory/R2PrimePower.v : irr_dvd_irr_assoc.
An irreducible dividing an irreducible is associated to it. -/
theorem irr_dvd_irr_assoc (pi q : ZI) (hpi : ZIirreducible pi) (hq : ZIirreducible q)
    (hd : ZIdvd pi q) : ZIassoc pi q := by
  obtain ⟨c, hc⟩ := hd
  rcases hq.2.2 pi c hc with h | h
  · exact absurd h hpi.1
  · exact ⟨c, h, hc⟩

/-- ORACLE: spectral-theory/R2PrimePower.v : assoc_dvd_r.
(mathlib: `Associated.dvd_iff_dvd_left`.) -/
theorem assoc_dvd_r (a b z : ZI) (hab : ZIassoc a b) (hd : ZIdvd a z) : ZIdvd b z := by
  rw [ZIassoc_iff_associated] at hab
  rw [ZIdvd_iff_dvd] at *
  exact hab.dvd_iff_dvd_left.1 hd

/-! ## §3 `z z̄ = n^k` -/

/-- ORACLE: spectral-theory/R2PrimePower.v : ZtoZI_pow. -/
theorem ZtoZI_pow (n : ℤ) (k : ℕ) : ZtoZI (n ^ k) = ZIpow (ZtoZI n) k := by
  induction k with
  | zero => ext <;> simp [ZtoZI, ZIpow, ZI1]
  | succ k ih => rw [pow_succ, mul_comm, ZtoZI_mul, ih, ZIpow_S]

/-- ORACLE: spectral-theory/R2PrimePower.v : z_conj_pow. -/
theorem z_conj_pow (z : ZI) (n : ℤ) (k : ℕ) (hn : ZInorm (-1) z = n ^ k) :
    ZImul z (ZIconj z) = ZIpow (ZtoZI n) k := by
  rw [ZImul, ZImulg_conj, hn, ZtoZI_pow]

/-! ## §4 the decomposition for `p ≡ 3 (mod 4)`, in `ℤ[i]` and in `ZI` -/

theorem gnorm_pow (z : GaussianInt) (n : ℕ) : (z ^ n).norm = z.norm ^ n :=
  map_pow (Zsqrtd.normMonoidHom (d := -1)) z n

theorem isUnit_of_norm_one (z : GaussianInt) (h : z.norm = 1) : IsUnit z :=
  (Zsqrtd.norm_eq_one_iff' (by norm_num) z).1 h

/-- `p ≡ 3 (mod 4)` prime, `N z = p^k` ⇒ `k = 2j`, `z = u·p^j` with `u` a unit (in `ℤ[i]`). -/
theorem decomp_p3_gaussianInt (p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) :
    ∀ k (z : GaussianInt), z.norm = (p : ℤ) ^ k →
      ∃ u j, IsUnit u ∧ k = 2 * j ∧ z = u * (p : GaussianInt) ^ j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    intro z hz
    rcases k with _ | k
    · exact ⟨z, 0, isUnit_of_norm_one z (by simpa using hz), rfl, by simp⟩
    · have hmem : z ∈ normSet ((p * p ^ k : ℕ) : ℤ) := by
        rw [mem_normSet, hz]; push_cast; ring
      obtain ⟨w, rfl⟩ := dvd_of_mem_p3 p hp h3 _ z hmem
      have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
      have hw0 : 0 ≤ w.norm := Zsqrtd.norm_nonneg (by norm_num) w
      rw [Zsqrtd.norm_mul, natCast_norm] at hz
      rcases k with _ | k
      · exfalso
        have : (p : ℤ) * w.norm = 1 := by
          have h' : (p : ℤ) * ((p : ℤ) * w.norm) = (p : ℤ) * 1 := by rw [← mul_assoc, hz]; ring
          exact mul_left_cancel₀ (by omega) h'
        rcases (show w.norm = 0 ∨ 1 ≤ w.norm by omega) with h | h <;> nlinarith
      · have hpk : (p : ℤ) * p * w.norm = (p : ℤ) * p * (p : ℤ) ^ k := by rw [hz]; ring
        have hwn : w.norm = (p : ℤ) ^ k := mul_left_cancel₀ (by positivity) hpk
        obtain ⟨u, j, hu, hk, rfl⟩ := IH k (by omega) w hwn
        exact ⟨u, j + 1, hu, by omega, by ring⟩

/-- ORACLE: spectral-theory/R2PrimePower.v : decomp_p3.
`p ≡ 3 (mod 4)` prime, `N z = p^k` ⇒ `k = 2j` and `z = u·p^j` with `u` a unit. -/
theorem decomp_p3 (p : ℕ) (hp : p.Prime) (hmod : p % 4 = 3) (z : ZI) (k : ℕ)
    (hn : ZInorm (-1) z = (p : ℤ) ^ k) :
    ∃ u j, ZIunit u ∧ k = 2 * j ∧ z = ZImul u (ZIpow (ZtoZI p) j) := by
  obtain ⟨u, j, hu, hk, hz⟩ :=
    decomp_p3_gaussianInt p hp hmod k (toGaussianInt z) (by rw [toGaussianInt_norm, hn])
  refine ⟨toGaussianInt.symm u, j, ?_, hk, toGaussianInt.injective ?_⟩
  · rw [ZIunit_iff_isUnit, Equiv.apply_symm_apply]; exact hu
  · rw [toGaussianInt_mul, toGaussianInt_ZIpow, Equiv.apply_symm_apply, tg_natCast, hz]

/-! ## §5 the decomposition for `p = 2`, base prime `1 + i` -/

/-- ORACLE: spectral-theory/R2PrimePower.v : ZIunit_negi. -/
theorem ZIunit_negi : ZIunit (ZIopp ZIi) := ⟨ZIi, by decide⟩

/-- ORACLE: spectral-theory/R2PrimePower.v : two_eq_sq. `2 = −i·(1+i)²`. -/
theorem two_eq_sq : ZtoZI 2 = ZImul (ZIopp ZIi) (ZImul ⟨1, 1⟩ ⟨1, 1⟩) := by decide

/-- `N z = 2^k` ⇒ `z = u·(1+i)^k` with `u` a unit (in `ℤ[i]`). -/
theorem decomp_p2_gaussianInt (k : ℕ) :
    ∀ z : GaussianInt, z.norm = 2 ^ k → ∃ u, IsUnit u ∧ z = u * piTwo ^ k := by
  induction k with
  | zero => intro z hz; exact ⟨z, isUnit_of_norm_one z (by simpa using hz), by simp⟩
  | succ k ih =>
    intro z hz
    have hmem : z ∈ normSet (piTwo.norm * 2 ^ k) := by
      rw [mem_normSet, hz, piTwo_norm]; ring
    have hdvd : piTwo ∣ z := by
      rcases dvd_or_star_dvd piTwo z piTwo_prime (dvd_norm_of_mem _ _ _ hmem) with h | h
      · exact h
      · exact (Dvd.intro ⟨0, -1⟩ (by ext <;> simp [piTwo])).trans h
    obtain ⟨w, rfl⟩ := hdvd
    rw [Zsqrtd.norm_mul, piTwo_norm, pow_succ] at hz
    have hwn : w.norm = 2 ^ k := by linarith
    obtain ⟨u, hu, rfl⟩ := ih w hwn
    exact ⟨u, hu, by ring⟩

/-- ORACLE: spectral-theory/R2PrimePower.v : decomp_p2.
`N z = 2^k` ⇒ `z = u·(1+i)^k` with `u` a unit. -/
theorem decomp_p2 (z : ZI) (k : ℕ) (hn : ZInorm (-1) z = 2 ^ k) :
    ∃ u, ZIunit u ∧ z = ZImul u (ZIpow ⟨1, 1⟩ k) := by
  obtain ⟨u, hu, hz⟩ :=
    decomp_p2_gaussianInt k (toGaussianInt z) (by rw [toGaussianInt_norm, hn])
  refine ⟨toGaussianInt.symm u, ?_, toGaussianInt.injective ?_⟩
  · rw [ZIunit_iff_isUnit, Equiv.apply_symm_apply]; exact hu
  · rw [toGaussianInt_mul, toGaussianInt_ZIpow, Equiv.apply_symm_apply, tg_mk11, hz]

/-- The decomposition as an `Associated` characterisation: `N z = 2^k ↔ z ~ (1+i)^k`. -/
theorem norm_eq_two_pow_iff_associated (z : GaussianInt) (k : ℕ) :
    z.norm = 2 ^ k ↔ Associated (piTwo ^ k) z := by
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := decomp_p2_gaussianInt k z h
    exact ⟨hu.unit, by rw [mul_comm]; rfl⟩
  · rintro ⟨u, rfl⟩
    rw [Zsqrtd.norm_mul, (Zsqrtd.norm_eq_one_iff' (by norm_num) _).2 u.isUnit, mul_one,
      gnorm_pow, piTwo_norm]

/-- `p ≡ 3 (mod 4)`: `N z = p^(2j) ↔ z ~ p^j`; and no element has norm `p^(odd)`. -/
theorem norm_eq_p3_pow_iff_associated (p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3)
    (z : GaussianInt) (j : ℕ) :
    z.norm = (p : ℤ) ^ (2 * j) ↔ Associated ((p : GaussianInt) ^ j) z := by
  constructor
  · intro h
    obtain ⟨u, j', hu, hj, rfl⟩ := decomp_p3_gaussianInt p hp h3 _ z h
    obtain rfl : j' = j := by omega
    exact ⟨hu.unit, by rw [mul_comm]; rfl⟩
  · rintro ⟨u, rfl⟩
    rw [Zsqrtd.norm_mul, (Zsqrtd.norm_eq_one_iff' (by norm_num) _).2 u.isUnit, mul_one,
      gnorm_pow, natCast_norm, pow_mul, sq]

/-! ## §6 counting infrastructure: the four associates -/

/-- ORACLE (definition): spectral-theory/R2PrimePower.v : unit4. -/
def unit4 : List ZI := [ZI1, ZIopp ZI1, ZIi, ZIopp ZIi]

/-- ORACLE (definition): spectral-theory/R2PrimePower.v : assoc4. -/
def assoc4 (a : ZI) : List ZI := unit4.map (ZImul a)

/-- ORACLE: spectral-theory/R2PrimePower.v : unit4_units. -/
theorem unit4_units (u : ZI) (h : u ∈ unit4) : ZIunit u := by
  simp only [unit4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ZIunit_1
  · exact ⟨ZIopp ZI1, by decide⟩
  · exact ZIunit_i
  · exact ZIunit_negi

/-- ORACLE: spectral-theory/R2PrimePower.v : unit_in_unit4. -/
theorem unit_in_unit4 (u : ZI) (hu : ZIunit u) : u ∈ unit4 := by
  rcases ZIunit_cases u hu with rfl | rfl | rfl | rfl <;> simp [unit4]

/-- ORACLE: spectral-theory/R2PrimePower.v : unit4_NoDup. -/
theorem unit4_NoDup : unit4.Nodup := by decide

/-- ORACLE: spectral-theory/R2PrimePower.v : assoc4_length. -/
theorem assoc4_length (a : ZI) : (assoc4 a).length = 4 := by simp [assoc4, unit4]

/-- ORACLE: spectral-theory/R2PrimePower.v : assoc4_NoDup. -/
theorem assoc4_NoDup (a : ZI) (ha : a ≠ ZI0) : (assoc4 a).Nodup :=
  NoDup_map_inj _ _ (fun x y _ _ h => ZImul_cancel_l a x y ha h) unit4_NoDup

/-- ORACLE: spectral-theory/R2PrimePower.v : in_assoc4. -/
theorem in_assoc4 (a x : ZI) : x ∈ assoc4 a ↔ ∃ u, ZIunit u ∧ x = ZImul a u := by
  rw [assoc4, List.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, unit4_units u hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, unit_in_unit4 u hu, rfl⟩

/-- ORACLE: spectral-theory/R2PrimePower.v : zrange_NoDup. -/
theorem zrange_NoDup (B : ℕ) : (zrange B).Nodup :=
  NoDup_map_inj _ _ (fun x y _ _ h => by simpa using h) List.nodup_range

/-- ORACLE: spectral-theory/R2PrimePower.v : gbox_NoDup. -/
theorem gbox_NoDup (B : ℕ) : (gbox B).Nodup := by
  refine NoDup_map_inj _ _ (fun x y _ _ h => ?_)
    (NoDup_list_prod _ _ (zrange_NoDup B) (zrange_NoDup B))
  simp only [ZI.mk.injEq] at h
  exact Prod.ext h.1 h.2

/-- ORACLE: spectral-theory/R2PrimePower.v : filter_all_false. -/
theorem filter_all_false (g : ZI → Bool) (l : List ZI) (h : ∀ x ∈ l, g x = false) :
    l.filter g = [] :=
  List.filter_eq_nil_iff.2 fun x hx => by simp [h x hx]

/-! ## §7 the two counts -/

/-- ORACLE: spectral-theory/R2PrimePower.v : count_via_assoc4.
If the norm-`n` elements are exactly the associates of some `a ≠ 0`, then `r₂ n = 4`. -/
theorem count_via_assoc4 (n : ℤ) (a : ZI) (ha : a ≠ ZI0)
    (hchar : ∀ x, ZInorm (-1) x = n ↔ ∃ u, ZIunit u ∧ x = ZImul a u) : r2 n = 4 := by
  rw [r2_as_gnorm, ← assoc4_length a]
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup ((gbox_NoDup _).filter _)
    (assoc4_NoDup a ha)).2 fun x => ?_)
  rw [List.mem_filter, decide_eq_true_iff, in_assoc4, ← hchar]
  constructor
  · exact fun h => h.2
  · intro hx
    refine ⟨?_, hx⟩
    have hb := in_gbox_of_norm_le x x le_rfl
    rwa [hx] at hb

/-- ORACLE: spectral-theory/R2PrimePower.v : count_empty.
If no element has norm `n`, then `r₂ n = 0`. -/
theorem count_empty (n : ℤ) (hno : ∀ x, ZInorm (-1) x ≠ n) : r2 n = 0 := by
  rw [r2_as_gnorm, filter_all_false]
  · rfl
  · intro x _; simpa using hno x

/-- `r₂(2^k) = 4` along the Rocq route (`decomp_p2` and `count_via_assoc4`). -/
theorem r2_2pow_via_assoc4 (k : ℕ) : r2 ((2 : ℤ) ^ k) = 4 := by
  refine count_via_assoc4 _ (ZIpow ⟨1, 1⟩ k) (ZIpow_nonzero _ _ (by decide)) fun x => ?_
  constructor
  · intro hx
    obtain ⟨u, hu, rfl⟩ := decomp_p2 x k hx
    refine ⟨u, hu, toGaussianInt.injective ?_⟩
    rw [toGaussianInt_mul, toGaussianInt_mul, mul_comm]
  · rintro ⟨u, hu, rfl⟩
    rw [ZImul, ZInorm_mul, ZIpow_norm, (ZIunit_norm u).1 hu, mul_one]; rfl

/-- ORACLE: spectral-theory/R2PrimePower.v : r2_2pow. `r₂(2^k) = 4`
(wave 10's `GaussianPrimePowerCount.r2_two_pow`). -/
theorem r2_2pow (k : ℕ) : r2 ((2 : ℤ) ^ k) = 4 := by
  have := r2_two_pow k
  push_cast at this
  exact this

/-- `r₂(p^k) = 4·[k even]` along the Rocq route (`decomp_p3`, `count_via_assoc4`,
`count_empty`). -/
theorem r2_3pow_via_assoc4 (p k : ℕ) (hp : p.Prime) (hmod : p % 4 = 3) :
    r2 ((p : ℤ) ^ k) = if k % 2 = 0 then 4 else 0 := by
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  by_cases hk : k % 2 = 0
  · rw [if_pos hk]
    obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
    have hb0 : ZtoZI p ≠ ZI0 := by
      intro h; have := congrArg ZI.zRe h; simp [ZtoZI, ZI0] at this; omega
    refine count_via_assoc4 _ (ZIpow (ZtoZI p) j) (ZIpow_nonzero _ _ hb0) fun x => ?_
    constructor
    · intro hx
      obtain ⟨u, j', hu, hj, rfl⟩ := decomp_p3 p hp hmod x _ hx
      obtain rfl : j' = j := by omega
      refine ⟨u, hu, toGaussianInt.injective ?_⟩
      rw [toGaussianInt_mul, toGaussianInt_mul, mul_comm]
    · rintro ⟨u, hu, rfl⟩
      rw [ZImul, ZInorm_mul, ZIpow_norm, (ZIunit_norm u).1 hu, mul_one, ZInorm_ZtoZI, pow_mul,
        sq]
  · rw [if_neg hk]
    refine count_empty _ fun x hx => ?_
    obtain ⟨u, j, -, rfl, -⟩ := decomp_p3 p hp hmod x k hx
    omega

/-- ORACLE: spectral-theory/R2PrimePower.v : r2_3pow. `r₂(p^k) = 4·[k even]` for a prime
`p ≡ 3 (mod 4)` (wave 10's `GaussianPrimePowerCount.r2_prime_pow_three_mod_four`). -/
theorem r2_3pow (p k : ℕ) (hp : p.Prime) (hmod : p % 4 = 3) :
    r2 ((p : ℤ) ^ k) = if k % 2 = 0 then 4 else 0 := by
  have := r2_prime_pow_three_mod_four p hp hmod k
  push_cast at this
  rw [this]
  simp only [Nat.even_iff]

/-! ## §8 master -/

/-- ORACLE: spectral-theory/R2PrimePower.v : r2_prime_power_2_3.
`r₂(2^k) = 4` and `r₂(p^k) = 4·[k even]` for primes `p ≡ 3 (mod 4)`. -/
theorem r2_prime_power_2_3 :
    (∀ k : ℕ, r2 ((2 : ℤ) ^ k) = 4) ∧
      (∀ p k : ℕ, p.Prime → p % 4 = 3 → r2 ((p : ℤ) ^ k) = if k % 2 = 0 then 4 else 0) :=
  ⟨r2_2pow, fun p k hp hm => r2_3pow p k hp hm⟩

/-- Beyond Rocq: all three prime-power values, with the split case `p ≡ 1 (mod 4)` (the Rocq
"Milestone B") from wave 10's `GaussianPrimePowerCount.r2_prime_pow_one_mod_four`. -/
theorem r2_prime_power_all :
    (∀ k : ℕ, r2 ((2 : ℤ) ^ k) = 4) ∧
      (∀ p k : ℕ, p.Prime → p % 4 = 1 → r2 ((p : ℤ) ^ k) = 4 * (k + 1)) ∧
      (∀ p k : ℕ, p.Prime → p % 4 = 3 → r2 ((p : ℤ) ^ k) = if k % 2 = 0 then 4 else 0) := by
  refine ⟨r2_2pow, fun p k hp hm => ?_, fun p k hp hm => r2_3pow p k hp hm⟩
  have := r2_prime_pow_one_mod_four p hp hm k
  push_cast at this
  exact this

end TDLean.Spectral.R2PrimePower
