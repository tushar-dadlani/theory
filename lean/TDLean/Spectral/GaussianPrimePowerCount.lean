/-
  TDLean.Spectral.GaussianPrimePowerCount

  ORACLE: spectral-theory/GaussianPrimePowerCount.v

  WHAT THE ROCQ FILE PROVES. Only "part 1: the shared machinery"; the prime-power counts the
  header announces (`r₂(2^k) = 4`, `r₂(p^k) = 4(k+1)` for `p ≡ 1`, `r₂(p^k) = 4·[k even]` for
  `p ≡ 3 (mod 4)`) are NOT proved there. Proved: `norm_ZI0`; Gaussian powers `ZIpow` with
  `ZIpow_S`, `ZIpow_add`, `ZIpow_norm` (`N(a^m) = N(a)^m`), `ZIpow_nonzero`; every nonzero
  non-unit has an irreducible factor (`irr_factor_exists`, from wave 4's `factor_exists`); an
  irreducible divides no unit (`irr_not_dvd_unit`); `π ∣ a^m ⇒ π ∣ a` for irreducible `π`
  (`prime_pow_dvd`, Euclid's lemma) and its instance at a rational prime
  (`irr_dvd_ratprime_pow`). All 9 results and the definition `ZIpow` are ported.

  MATHLIB IDENTIFICATIONS. `toGaussianInt (ZIpow a m) = (toGaussianInt a) ^ m`
  (`toGaussianInt_ZIpow`), so `ZIpow_norm` is `map_pow` for `Zsqrtd.normMonoidHom`,
  `prime_pow_dvd` is `Prime.dvd_of_dvd_pow`, `irr_not_dvd_unit` is "a prime does not divide a
  unit", `irr_factor_exists` is `WfDvdMonoid.exists_irreducible_factor`.

  ADDED HERE: THE PRIME-POWER COUNTS (proved, not just announced). With
  `cnt n = #{z ∈ ℤ[i] : N z = n}` (`= R2Count.r2 n`, `r2_eq_cnt`), for `m` prime to `p`:
  * `cnt_two_pow_mul`: `cnt (2^k m) = cnt m` (`(1+i)` divides every `z` of even norm);
  * `cnt_p3_pow_mul`: `p ≡ 3`: `cnt (p^k m) = [k even] · cnt m` (`p` stays prime);
  * `cnt_p1_pow_mul`: `p ≡ 1`: `cnt (p^k m) = (k+1) · cnt m` (`p = π π̄`, inclusion–exclusion
    over `π ∣ z`, `π̄ ∣ z`, and `π, π̄` are not associated);
  and at `m = 1` (`cnt 1 = 4`): `r2_two_pow`, `r2_prime_pow_one_mod_four`,
  `r2_prime_pow_three_mod_four`. These are the inputs of `JacobiRHS.jacobi_two_squares`.

  FINDINGS. All Rocq statements true as stated; nothing vacuous. The Rocq header's three
  prime-power formulas are proved here, not in Rocq. Axioms
  `[propext, Classical.choice, Quot.sound]` (Rocq: axiom-free).
-/
import TDLean.Spectral.GaussianNormCount
import TDLean.Spectral.GaussianPrimes
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

namespace TDLean.Spectral.GaussianPrimePowerCount

open TDLean.Spectral.GaussianIntegers TDLean.Spectral.GaussianDivision
  TDLean.Spectral.GaussianGCD TDLean.Spectral.GaussianIrreducible
  TDLean.Spectral.GaussianFactorization TDLean.Spectral.GaussianNormCount
  TDLean.Spectral.GaussianPrimes

/-- ORACLE: spectral-theory/GaussianPrimePowerCount.v : norm_ZI0. -/
theorem norm_ZI0 : ZInorm (-1) ZI0 = 0 := by simp [ZInorm, ZI0]

/-! ## §1 Gaussian powers -/

/-- ORACLE (definition): spectral-theory/GaussianPrimePowerCount.v : ZIpow. -/
def ZIpow (a : ZI) : ℕ → ZI
  | 0 => ZI1
  | m + 1 => ZImul a (ZIpow a m)

/-- ORACLE: spectral-theory/GaussianPrimePowerCount.v : ZIpow_S. -/
theorem ZIpow_S (a : ZI) (m : ℕ) : ZIpow a (m + 1) = ZImul a (ZIpow a m) := rfl

/-- `ZIpow` is the power in `GaussianInt`. -/
theorem toGaussianInt_ZIpow (a : ZI) (m : ℕ) :
    toGaussianInt (ZIpow a m) = toGaussianInt a ^ m := by
  induction m with
  | zero => exact toZsqrtd_one _
  | succ m ih => rw [ZIpow_S, toGaussianInt_mul, ih, pow_succ, mul_comm]

/-- ORACLE: spectral-theory/GaussianPrimePowerCount.v : ZIpow_add. -/
theorem ZIpow_add (a : ZI) (m n : ℕ) : ZIpow a (m + n) = ZImul (ZIpow a m) (ZIpow a n) := by
  apply toGaussianInt.injective
  rw [toGaussianInt_mul, toGaussianInt_ZIpow, toGaussianInt_ZIpow, toGaussianInt_ZIpow, pow_add]

/-- ORACLE: spectral-theory/GaussianPrimePowerCount.v : ZIpow_norm. `N(a^m) = N(a)^m`. -/
theorem ZIpow_norm (a : ZI) (m : ℕ) : ZInorm (-1) (ZIpow a m) = ZInorm (-1) a ^ m := by
  rw [← toGaussianInt_norm, ← toGaussianInt_norm, toGaussianInt_ZIpow]
  exact map_pow Zsqrtd.normMonoidHom _ m

theorem toGaussianInt_eq_zero (a : ZI) : toGaussianInt a = 0 ↔ a = ZI0 := by
  rw [← toZsqrtd_zero (-1)]; exact toGaussianInt.injective.eq_iff

/-- ORACLE: spectral-theory/GaussianPrimePowerCount.v : ZIpow_nonzero. -/
theorem ZIpow_nonzero (a : ZI) (m : ℕ) (ha : a ≠ ZI0) : ZIpow a m ≠ ZI0 := by
  intro h
  refine pow_ne_zero m ((toGaussianInt_eq_zero a).not.2 ha) ?_
  rw [← toGaussianInt_ZIpow, h]; exact toZsqrtd_zero _

/-! ## §2 Extraction of an irreducible factor -/

/-- ORACLE: spectral-theory/GaussianPrimePowerCount.v : irr_factor_exists. -/
theorem irr_factor_exists (z : ZI) (hz : z ≠ ZI0) (hu : ¬ ZIunit z) :
    ∃ pi, ZIirreducible pi ∧ ZIdvd pi z := by
  obtain ⟨l, hall, hprod⟩ := factor_exists z hz hu
  rcases l with _ | ⟨pi, t⟩
  · exact absurd ⟨ZI1, by rw [hprod]; ext <;> simp [ZIprod, ZImul, ZImulg, ZI1]⟩ hu
  · exact ⟨pi, hall pi List.mem_cons_self, ⟨ZIprod t, hprod⟩⟩

/-- `irr_factor_exists` in mathlib: `WfDvdMonoid.exists_irreducible_factor`. -/
theorem irr_factor_exists_gaussianInt (z : GaussianInt) (hz : z ≠ 0) (hu : ¬ IsUnit z) :
    ∃ π, Irreducible π ∧ π ∣ z :=
  WfDvdMonoid.exists_irreducible_factor hu hz

/-! ## §3 Prime-power divisibility -/

/-- ORACLE: spectral-theory/GaussianPrimePowerCount.v : irr_not_dvd_unit. -/
theorem irr_not_dvd_unit (pi u : ZI) (hpi : ZIirreducible pi) (hu : ZIunit u) :
    ¬ ZIdvd pi u := by
  rw [ZIdvd_iff_dvd]
  rw [ZIunit_iff_isUnit] at hu
  exact fun h => ((ZIirreducible_iff_prime pi).1 hpi).not_unit (isUnit_of_dvd_unit h hu)

/-- ORACLE: spectral-theory/GaussianPrimePowerCount.v : prime_pow_dvd.
`π ∣ a^m ⇒ π ∣ a` for an irreducible `π` (in mathlib: `Prime.dvd_of_dvd_pow`). -/
theorem prime_pow_dvd (pi a : ZI) (m : ℕ) (hpi : ZIirreducible pi)
    (hd : ZIdvd pi (ZIpow a m)) : ZIdvd pi a := by
  rw [ZIdvd_iff_dvd, toGaussianInt_ZIpow] at hd
  rw [ZIdvd_iff_dvd]
  exact ((ZIirreducible_iff_prime pi).1 hpi).dvd_of_dvd_pow hd

/-- ORACLE: spectral-theory/GaussianPrimePowerCount.v : irr_dvd_ratprime_pow. -/
theorem irr_dvd_ratprime_pow (pi : ZI) (p k : ℕ) (hpi : ZIirreducible pi)
    (hd : ZIdvd pi (ZIpow (ZtoZI p) k)) : ZIdvd pi (ZtoZI p) :=
  prime_pow_dvd pi _ k hpi hd

/-! ## §4 Counting elements of a given norm (added: the prime-power counts) -/

/-- The number of Gaussian integers of norm `n`. -/
noncomputable def cnt (n : ℕ) : ℕ := (normSet n).ncard

theorem r2_eq_cnt (n : ℕ) : R2Count.r2 n = cnt n := r2_eq_ncard_normSet n

theorem cnt_one : cnt 1 = 4 := by
  rw [← r2_eq_cnt]; decide +kernel

/-- Multiples of `c` of norm `N c · n` are `c` times the elements of norm `n`. -/
theorem image_mul_normSet (c : GaussianInt) (hc : c ≠ 0) (n : ℤ) :
    (c * ·) '' normSet n = {z | z ∈ normSet (c.norm * n) ∧ c ∣ z} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨by rw [mem_normSet, Zsqrtd.norm_mul, mem_normSet.1 hw], dvd_mul_right c w⟩
  · rintro ⟨hz, w, rfl⟩
    refine ⟨w, ?_, rfl⟩
    rw [mem_normSet, Zsqrtd.norm_mul] at hz
    exact mul_left_cancel₀ (GaussianInt.norm_eq_zero.not.2 hc) hz

theorem ncard_dvd_normSet (c : GaussianInt) (hc : c ≠ 0) (n : ℤ) :
    {z | z ∈ normSet (c.norm * n) ∧ c ∣ z}.ncard = (normSet n).ncard := by
  rw [← image_mul_normSet c hc, Set.ncard_image_of_injective _ (mul_right_injective₀ hc)]

/-- A prime dividing `N z` divides `z` or `z̄`; i.e. `π ∣ z` or `π̄ ∣ z`. -/
theorem dvd_or_star_dvd (π z : GaussianInt) (hπ : Prime π) (h : π ∣ (z.norm : GaussianInt)) :
    π ∣ z ∨ star π ∣ z := by
  rw [Zsqrtd.norm_eq_mul_conj] at h
  rcases hπ.dvd_or_dvd h with h | h
  · exact Or.inl h
  · right
    have := map_dvd (starRingEnd GaussianInt) h
    rwa [starRingEnd_apply, starRingEnd_apply, star_star] at this

theorem natCast_norm (p : ℕ) : ((p : GaussianInt)).norm = (p : ℤ) * p := Zsqrtd.norm_natCast p

theorem natCast_ne_zero {p : ℕ} (hp : p ≠ 0) : (p : GaussianInt) ≠ 0 := by
  intro h
  have := congrArg Zsqrtd.norm h
  rw [natCast_norm, Zsqrtd.norm_zero] at this
  exact hp (by exact_mod_cast mul_self_eq_zero.1 this)

/-- If `p ∣ z` and `N z = p n` then `p ∣ n` (`p` rational). -/
theorem dvd_of_natCast_dvd (p n : ℕ) (hp : p ≠ 0) (z : GaussianInt)
    (hz : z ∈ normSet ((p * n : ℕ) : ℤ)) (h : (p : GaussianInt) ∣ z) : p ∣ n := by
  obtain ⟨w, rfl⟩ := h
  rw [mem_normSet, Zsqrtd.norm_mul, natCast_norm] at hz
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  have : (p : ℤ) * w.norm = n := by
    push_cast at hz
    exact mul_left_cancel₀ hp' (by rw [← hz]; ring)
  exact Int.natCast_dvd_natCast.1 ⟨w.norm, this.symm⟩

/-- `π ∣ N z` when `N z = N π · n`. -/
theorem dvd_norm_of_mem (π z : GaussianInt) (n : ℤ) (hz : z ∈ normSet (π.norm * n)) :
    π ∣ (z.norm : GaussianInt) := by
  rw [mem_normSet.1 hz, Int.cast_mul, Zsqrtd.norm_eq_mul_conj, mul_assoc]
  exact dvd_mul_right _ _

/-! ### `p = 2` -/

/-- `1 + i`. -/
def piTwo : GaussianInt := ⟨1, 1⟩

theorem piTwo_norm : piTwo.norm = 2 := by simp [piTwo, Zsqrtd.norm_def]

theorem piTwo_prime : Prime piTwo := prime_of_norm_eq piTwo 2 Nat.prime_two piTwo_norm

theorem cnt_two_mul (n : ℕ) : cnt (2 * n) = cnt n := by
  have hne : piTwo ≠ 0 := piTwo_prime.ne_zero
  have hset : normSet ((2 * n : ℕ) : ℤ) = {z | z ∈ normSet (piTwo.norm * n) ∧ piTwo ∣ z} := by
    ext z
    have hcast : ((2 * n : ℕ) : ℤ) = piTwo.norm * n := by rw [piTwo_norm]; push_cast; ring
    rw [hcast]
    refine ⟨fun hz => ⟨hz, ?_⟩, fun h => h.1⟩
    rcases dvd_or_star_dvd piTwo z piTwo_prime (dvd_norm_of_mem _ _ _ hz) with h | h
    · exact h
    · exact (Dvd.intro ⟨0, -1⟩ (by ext <;> simp [piTwo])).trans h
  rw [cnt, cnt, hset, ncard_dvd_normSet _ hne]

/-- **`cnt (2^k m) = cnt m`.** -/
theorem cnt_two_pow_mul (k m : ℕ) : cnt (2 ^ k * m) = cnt m := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc, cnt_two_mul, ih]

/-! ### `p ≡ 3 (mod 4)` -/

theorem dvd_of_mem_p3 (p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) (n : ℕ) (z : GaussianInt)
    (hz : z ∈ normSet ((p * n : ℕ) : ℤ)) : (p : GaussianInt) ∣ z := by
  have hpr : Prime (p : GaussianInt) := (prime_natCast_iff p hp).2 h3
  have hd : (p : GaussianInt) ∣ (z.norm : GaussianInt) := by
    rw [mem_normSet.1 hz]; push_cast; exact dvd_mul_right _ _
  rcases dvd_or_star_dvd _ z hpr hd with h | h
  · exact h
  · simpa using h

theorem cnt_p3_not_dvd (p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) (m : ℕ) (hm : ¬ p ∣ m) :
    cnt (p * m) = 0 := by
  rw [cnt, Set.ncard_eq_zero (normSet_finite _)]
  refine Set.eq_empty_iff_forall_notMem.2 fun z hz => hm ?_
  exact dvd_of_natCast_dvd p m hp.ne_zero z hz (dvd_of_mem_p3 p hp h3 m z hz)

theorem cnt_p3_sq (p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) (m : ℕ) :
    cnt (p * (p * m)) = cnt m := by
  have hne := natCast_ne_zero hp.ne_zero
  have hset : normSet ((p * (p * m) : ℕ) : ℤ) =
      {z | z ∈ normSet ((p : GaussianInt).norm * m) ∧ (p : GaussianInt) ∣ z} := by
    ext z
    have hcast : ((p * (p * m) : ℕ) : ℤ) = (p : GaussianInt).norm * m := by
      rw [natCast_norm]; push_cast; ring
    refine ⟨fun hz => ⟨hcast ▸ hz, dvd_of_mem_p3 p hp h3 _ z hz⟩, fun h => hcast ▸ h.1⟩
  rw [cnt, cnt, hset, ncard_dvd_normSet _ hne]

/-- **`p ≡ 3 (mod 4)`, `p ∤ m`: `cnt (p^k m) = [k even] · cnt m`.** -/
theorem cnt_p3_pow_mul (p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) (m : ℕ) (hm : ¬ p ∣ m)
    (k : ℕ) : cnt (p ^ k * m) = if Even k then cnt m else 0 := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [cnt_p3_not_dvd p hp h3 m hm]
  | more k ih _ =>
    rw [show p ^ (k + 2) * m = p * (p * (p ^ k * m)) by ring, cnt_p3_sq p hp h3, ih]
    simp [Nat.even_add]

/-! ### `p ≡ 1 (mod 4)` -/

/-- For `p ≡ 1 (mod 4)`, `π` of norm `p`: `π` and `π̄` both dividing `z` forces `p ∣ z`
(`π`, `π̄` are not associated). -/
theorem natCast_dvd_of_both (p : ℕ) (hp : p.Prime) (h1 : p % 4 = 1) (π z : GaussianInt)
    (hπ : π.norm = p) (ha : π ∣ z) (hb : star π ∣ z) : (p : GaussianInt) ∣ z := by
  have hpe : (p : GaussianInt) = π * star π := by
    rw [← Zsqrtd.norm_eq_mul_conj, hπ]; rfl
  have hπp : Prime π := prime_of_norm_eq π p hp hπ
  have hsp : Prime (star π) := prime_of_norm_eq _ p hp (by rw [Zsqrtd.norm_conj, hπ])
  obtain ⟨w, rfl⟩ := ha
  rcases hsp.dvd_or_dvd hb with h | h
  · exfalso
    obtain ⟨u, hu⟩ := h
    have hnu : u.norm = 1 := by
      have := congrArg Zsqrtd.norm hu
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hπ] at this
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      exact (mul_right_eq_self₀.1 this.symm).resolve_right hp0
    have hre := congrArg Zsqrtd.re hu
    have him := congrArg Zsqrtd.im hu
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star] at hre him
    rw [Zsqrtd.norm_def] at hπ hnu
    set a := π.re
    set b := π.im
    set c := u.re
    set d := u.im
    have hc : -1 ≤ c ∧ c ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg d]
    have hd : -1 ≤ d ∧ d ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg c]
    have hsq : ∀ x : ℤ, (p : ℤ) ≠ x * x := by
      intro x hx
      have : p = x.natAbs * x.natAbs := by
        have := Int.natAbs_mul_self' x
        omega
      rw [this] at hp
      rcases Nat.prime_mul_iff.1 hp with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        exact Nat.not_prime_one (h' ▸ h)
    have h2sq : ∀ x : ℤ, (p : ℤ) ≠ 2 * (x * x) := by
      intro x hx
      generalize x * x = t at hx
      omega
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨hd1, hd2⟩ := hd
    clear_value a b c d
    interval_cases c <;> interval_cases d <;> simp at hnu
    · obtain rfl : a = 0 := by linarith
      exact hsq b (by linarith)
    · obtain rfl : a = -b := by linarith
      exact h2sq b (by linarith)
    · obtain rfl : a = b := by linarith
      exact h2sq a (by linarith)
    · obtain rfl : b = 0 := by linarith
      exact hsq a (by linarith)
  · rw [hpe]; exact mul_dvd_mul_left π h

theorem cnt_p1_rec (p : ℕ) (hp : p.Prime) (h1 : p % 4 = 1) (π : GaussianInt)
    (hπ : π.norm = p) (n : ℕ) :
    cnt (p * n) + {z | z ∈ normSet ((p * n : ℕ) : ℤ) ∧ (p : GaussianInt) ∣ z}.ncard =
      2 * cnt n := by
  have hπp : Prime π := prime_of_norm_eq π p hp hπ
  have hsn : (star π).norm = p := by rw [Zsqrtd.norm_conj, hπ]
  have hsp : Prime (star π) := prime_of_norm_eq _ p hp hsn
  set A := {z | z ∈ normSet (π.norm * n) ∧ π ∣ z}
  set B := {z | z ∈ normSet ((star π).norm * n) ∧ star π ∣ z}
  have hcast : ((p * n : ℕ) : ℤ) = π.norm * n := by rw [hπ]; push_cast; ring
  have hcast' : ((p * n : ℕ) : ℤ) = (star π).norm * n := by rw [hsn]; push_cast; ring
  have hU : A ∪ B = normSet ((p * n : ℕ) : ℤ) := by
    ext z
    refine ⟨fun h => h.elim (fun h => hcast ▸ h.1) (fun h => hcast' ▸ h.1), fun hz => ?_⟩
    rcases dvd_or_star_dvd π z hπp (dvd_norm_of_mem π z n (hcast ▸ hz)) with h | h
    · exact Or.inl ⟨hcast ▸ hz, h⟩
    · exact Or.inr ⟨hcast' ▸ hz, h⟩
  have hI : A ∩ B = {z | z ∈ normSet ((p * n : ℕ) : ℤ) ∧ (p : GaussianInt) ∣ z} := by
    ext z
    have hpe : (p : GaussianInt) = π * star π := by
      rw [← Zsqrtd.norm_eq_mul_conj, hπ]; rfl
    refine ⟨fun ⟨ha, hb⟩ => ⟨hcast ▸ ha.1, natCast_dvd_of_both p hp h1 π z hπ ha.2 hb.2⟩,
      fun ⟨hz, hd⟩ => ⟨⟨hcast ▸ hz, ?_⟩, ⟨hcast' ▸ hz, ?_⟩⟩⟩
    · rw [hpe] at hd; exact (dvd_mul_right _ _).trans hd
    · rw [hpe] at hd; exact (dvd_mul_left _ _).trans hd
  have hfin : ∀ (c : GaussianInt) (m : ℤ), {z | z ∈ normSet m ∧ c ∣ z}.Finite :=
    fun c m => (normSet_finite m).subset fun z hz => hz.1
  have := Set.ncard_union_add_ncard_inter A B (hfin _ _) (hfin _ _)
  rw [hU, hI, ncard_dvd_normSet _ hπp.ne_zero, ncard_dvd_normSet _ hsp.ne_zero] at this
  rw [cnt, cnt, this]; ring

/-- **`p ≡ 1 (mod 4)`, `p ∤ m`: `cnt (p^k m) = (k+1) · cnt m`.** -/
theorem cnt_p1_pow_mul (p : ℕ) (hp : p.Prime) (h1 : p % 4 = 1) (m : ℕ) (hm : ¬ p ∣ m)
    (k : ℕ) : cnt (p ^ k * m) = (k + 1) * cnt m := by
  obtain ⟨π, hπ⟩ := (exists_norm_eq_iff p hp).2 (by omega)
  have hne := natCast_ne_zero hp.ne_zero
  -- the intersection term: empty if `p ∤ n`, `cnt (n / p)` if `p ∣ n`
  have hI0 : ∀ n, ¬ p ∣ n →
      {z | z ∈ normSet ((p * n : ℕ) : ℤ) ∧ (p : GaussianInt) ∣ z}.ncard = 0 := by
    intro n hn
    rw [Set.ncard_eq_zero ((normSet_finite _).subset fun z hz => hz.1)]
    exact Set.eq_empty_iff_forall_notMem.2 fun z hz =>
      hn (dvd_of_natCast_dvd p n hp.ne_zero z hz.1 hz.2)
  have hIp : ∀ n, {z | z ∈ normSet ((p * (p * n) : ℕ) : ℤ) ∧ (p : GaussianInt) ∣ z}.ncard =
      cnt n := by
    intro n
    have hcast : ((p * (p * n) : ℕ) : ℤ) = (p : GaussianInt).norm * n := by
      rw [natCast_norm]; push_cast; ring
    rw [hcast, ncard_dvd_normSet _ hne]; rfl
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have := cnt_p1_rec p hp h1 π hπ m
    rw [hI0 m hm] at this
    simpa [two_mul, add_mul] using this
  | more k ih0 ih1 =>
    have := cnt_p1_rec p hp h1 π hπ (p ^ (k + 1) * m)
    rw [show p ^ (k + 1) * m = p * (p ^ k * m) by ring, hIp, ih0] at this
    rw [show p * (p * (p ^ k * m)) = p ^ (k + 2) * m by ring,
      show p * (p ^ k * m) = p ^ (k + 1) * m by ring, ih1] at this
    linarith

/-! ### The prime-power values of `r₂` -/

/-- `r₂(2^k) = 4`. -/
theorem r2_two_pow (k : ℕ) : R2Count.r2 ((2 ^ k : ℕ) : ℤ) = 4 := by
  rw [r2_eq_cnt, ← mul_one (2 ^ k), cnt_two_pow_mul, cnt_one]

/-- `r₂(p^k) = 4(k+1)` for a prime `p ≡ 1 (mod 4)`. -/
theorem r2_prime_pow_one_mod_four (p : ℕ) (hp : p.Prime) (h1 : p % 4 = 1) (k : ℕ) :
    R2Count.r2 ((p ^ k : ℕ) : ℤ) = 4 * (k + 1) := by
  rw [r2_eq_cnt, ← mul_one (p ^ k), cnt_p1_pow_mul p hp h1 1 (Nat.Prime.not_dvd_one hp),
    cnt_one, mul_comm]

/-- `r₂(p^k) = 4·[k even]` for a prime `p ≡ 3 (mod 4)`. -/
theorem r2_prime_pow_three_mod_four (p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) (k : ℕ) :
    R2Count.r2 ((p ^ k : ℕ) : ℤ) = if Even k then 4 else 0 := by
  rw [r2_eq_cnt, ← mul_one (p ^ k), cnt_p3_pow_mul p hp h3 1 (Nat.Prime.not_dvd_one hp),
    cnt_one]

end TDLean.Spectral.GaussianPrimePowerCount
