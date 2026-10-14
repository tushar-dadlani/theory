/-
  TDLean.Spectral.GaussianFactorization

  ORACLE: spectral-theory/GaussianFactorization.v

  WHAT THE ROCQ FILE PROVES. Existence of factorisation into irreducibles in `ℤ[i]`
  (`factor_exists`): every nonzero non-unit `z` is `ZIprod l` for a list `l` of irreducibles.
  Route: the nearest-integer quotient is exact on multiples (`znear_exact`, `zRe_mul_ZtoZI`,
  `zIm_mul_ZtoZI`, `ZIdiv_exact`), so divisibility by `a ≠ 0` is decided by the Boolean test
  `ZIdvdb` (`ZIeqb_eq`, `ZIdvdb_spec`, `ZIdvd_dec`); every `a` with `N a ≤ N z` lies in the
  finite box `gbox ⌊√(N z)⌋` (`zrange_spec`, `gbox_spec`, `abs_le_sqrt`,
  `in_gbox_of_norm_le`); the filtered list `pdiv_list z` of proper divisors
  (`1 < N a < N z`) is correct (`pdiv_list_correct`) and, if empty, certifies irreducibility
  (`pdiv_nil_irreducible`); strong induction on `N z` assembles the factorisation
  (`ZIprod_app`, `factor_exists`). Also `norm_ZI0`. All 16 results ported (and the 7
  definitions).

  MATHLIB IDENTIFICATIONS. Under `toGaussianInt : ZI ≃ GaussianInt`, `ZIprod l` is
  `(l.map toGaussianInt).prod` (`toGaussianInt_ZIprod`), `ZIirreducible` is `Irreducible`
  (= `Prime`, `GaussianIrreducible`), so `factor_exists` is: every nonzero non-unit of
  `GaussianInt` is a product of primes (`factor_exists_gaussianInt`). Uniqueness, which the
  Rocq trailer attributes to "Euclid's lemma + existence" but does not prove, is mathlib's
  `UniqueFactorizationMonoid GaussianInt` (Euclidean ⇒ PID ⇒ UFD); stated here as
  `factor_unique`: two irreducible factorisations of the same element agree up to order and
  units (`Multiset.Rel Associated`, `UniqueFactorizationMonoid.factors_unique`).
  `ZIdvd_dec` is a `Decidable` instance-shaped definition; `Int.sqrt` is Rocq's `Z.sqrt`.

  FINDINGS. All true as stated. `ZIdiv_exact` gives that the Rocq quotient is exact on
  multiples, matching mathlib's `/` on `GaussianInt` (`GaussianDivision.toGaussianInt_ZIdiv`).
  The box search is the Rocq proof's device for constructive decidability; in Lean the
  existence also follows from `WfDvdMonoid` (not needed here).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussianIntegers
import TDLean.Spectral.GaussianDivision
import TDLean.Spectral.GaussianGCD
import TDLean.Spectral.GaussianIrreducible
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.ProdSigma

namespace TDLean.Spectral.GaussianFactorization

open TDLean.Spectral.GaussianIntegers TDLean.Spectral.GaussianDivision
  TDLean.Spectral.GaussianGCD TDLean.Spectral.GaussianIrreducible

/-! ## §1 exact division ⇒ decidable divisibility -/

/-- ORACLE: spectral-theory/GaussianFactorization.v : znear_exact. -/
theorem znear_exact (c d : ℤ) (hd : 0 < d) : znear (c * d) d = c := by
  unfold znear
  rw [show 2 * (c * d) + d = d + 2 * d * c by ring, Int.add_mul_ediv_left _ _ (by omega),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

/-- ORACLE: spectral-theory/GaussianFactorization.v : zRe_mul_ZtoZI. -/
theorem zRe_mul_ZtoZI (c : ZI) (d : ℤ) : (ZImul c (ZtoZI d)).zRe = c.zRe * d := by
  simp [ZImul, ZImulg, ZtoZI]

/-- ORACLE: spectral-theory/GaussianFactorization.v : zIm_mul_ZtoZI. -/
theorem zIm_mul_ZtoZI (c : ZI) (d : ℤ) : (ZImul c (ZtoZI d)).zIm = c.zIm * d := by
  simp [ZImul, ZImulg, ZtoZI]

/-- ORACLE: spectral-theory/GaussianFactorization.v : ZIdiv_exact. -/
theorem ZIdiv_exact (z a c : ZI) (ha : a ≠ ZI0) (hz : z = ZImul a c) : ZIdiv z a = c := by
  have hd := norm_pos a ha
  have hp : ZImul z (ZIconj a) = ZImul c (ZtoZI (ZInorm (-1) a)) := by
    subst hz; ext <;> simp [ZImul, ZImulg, ZIconj, ZtoZI, ZInorm] <;> ring
  unfold ZIdiv
  rw [hp, zRe_mul_ZtoZI, zIm_mul_ZtoZI, znear_exact _ _ hd, znear_exact _ _ hd]

/-- ORACLE (definition): spectral-theory/GaussianFactorization.v : ZIeqb. -/
def ZIeqb (a b : ZI) : Bool := (a.zRe == b.zRe) && (a.zIm == b.zIm)

/-- ORACLE: spectral-theory/GaussianFactorization.v : ZIeqb_eq. -/
theorem ZIeqb_eq (a b : ZI) : ZIeqb a b = true ↔ a = b := by
  unfold ZIeqb
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  exact ⟨fun ⟨h1, h2⟩ => ZIeq a b h1 h2, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- ORACLE (definition): spectral-theory/GaussianFactorization.v : ZIdvdb. -/
def ZIdvdb (a z : ZI) : Bool := ZIeqb z (ZImul a (ZIdiv z a))

/-- ORACLE: spectral-theory/GaussianFactorization.v : ZIdvdb_spec. -/
theorem ZIdvdb_spec (a z : ZI) (ha : a ≠ ZI0) : ZIdvdb a z = true ↔ ZIdvd a z := by
  unfold ZIdvdb
  rw [ZIeqb_eq]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨c, hc⟩ => by rw [ZIdiv_exact z a c ha hc]; exact hc⟩

/-- ORACLE: spectral-theory/GaussianFactorization.v : ZIdvd_dec.
    (Rocq `{ZIdvd a z} + {~ ZIdvd a z}`; Lean `Decidable`, by the Boolean test.) -/
def ZIdvd_dec (a z : ZI) (ha : a ≠ ZI0) : Decidable (ZIdvd a z) :=
  decidable_of_iff _ (ZIdvdb_spec a z ha)

/-! ## §2 a bounded box of Gaussian integers -/

/-- ORACLE (definition): spectral-theory/GaussianFactorization.v : zrange. `[-B, B]`. -/
def zrange (B : ℕ) : List ℤ := (List.range (2 * B + 1)).map fun k : ℕ => (k : ℤ) - B

/-- ORACLE (definition): spectral-theory/GaussianFactorization.v : gbox. `[-B, B]²`. -/
def gbox (B : ℕ) : List ZI := (zrange B ×ˢ zrange B).map fun xy => ⟨xy.1, xy.2⟩

/-- ORACLE: spectral-theory/GaussianFactorization.v : zrange_spec. -/
theorem zrange_spec (B : ℕ) (z : ℤ) : z ∈ zrange B ↔ -(B : ℤ) ≤ z ∧ z ≤ B := by
  unfold zrange
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨(z + B).toNat, List.mem_range.2 (by omega), by omega⟩

/-- ORACLE: spectral-theory/GaussianFactorization.v : gbox_spec. -/
theorem gbox_spec (B : ℕ) (a : ZI) : a ∈ gbox B ↔ a.zRe ∈ zrange B ∧ a.zIm ∈ zrange B := by
  unfold gbox
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    exact List.mem_product.1 hxy
  · rintro h
    exact ⟨(a.zRe, a.zIm), List.mem_product.2 h, rfl⟩

/-- ORACLE: spectral-theory/GaussianFactorization.v : abs_le_sqrt. -/
theorem abs_le_sqrt (t n : ℤ) (ht : t * t ≤ n) (_hn : 0 ≤ n) :
    -Int.sqrt n ≤ t ∧ t ≤ Int.sqrt n := by
  have h : t.natAbs ≤ Nat.sqrt n.toNat := by
    rw [Nat.le_sqrt]
    have : ((t.natAbs * t.natAbs : ℕ) : ℤ) ≤ ((n.toNat : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg _hn, Int.natAbs_mul_self]; exact ht
    exact_mod_cast this
  have h' : (t.natAbs : ℤ) ≤ Int.sqrt n := by unfold Int.sqrt; exact_mod_cast h
  constructor <;> omega

/-- ORACLE: spectral-theory/GaussianFactorization.v : in_gbox_of_norm_le. -/
theorem in_gbox_of_norm_le (a z : ZI) (hle : ZInorm (-1) a ≤ ZInorm (-1) z) :
    a ∈ gbox (Int.sqrt (ZInorm (-1) z)).toNat := by
  have hn0 := ZInorm_nonneg z
  rw [gbox_spec, zrange_spec, zrange_spec, Int.toNat_of_nonneg (Int.sqrt_nonneg _)]
  rw [ZInorm_neg1 a] at hle
  constructor
  · exact abs_le_sqrt _ _ (by nlinarith [mul_self_nonneg a.zIm]) hn0
  · exact abs_le_sqrt _ _ (by nlinarith [mul_self_nonneg a.zRe]) hn0

/-! ## §3 proper-divisor search -/

/-- ORACLE (definition): spectral-theory/GaussianFactorization.v : pdivb. -/
def pdivb (z a : ZI) : Bool :=
  decide (1 < ZInorm (-1) a) && decide (ZInorm (-1) a < ZInorm (-1) z) && ZIdvdb a z

/-- ORACLE (definition): spectral-theory/GaussianFactorization.v : pdiv_list. -/
def pdiv_list (z : ZI) : List ZI := (gbox (Int.sqrt (ZInorm (-1) z)).toNat).filter (pdivb z)

/-- ORACLE: spectral-theory/GaussianFactorization.v : norm_ZI0. -/
theorem norm_ZI0 : ZInorm (-1) ZI0 = 0 := by simp [ZInorm, ZI0]

private theorem ne_ZI0_of_norm {a : ZI} (h : 1 < ZInorm (-1) a) : a ≠ ZI0 := by
  rintro rfl; rw [norm_ZI0] at h; omega

/-- ORACLE: spectral-theory/GaussianFactorization.v : pdiv_list_correct. -/
theorem pdiv_list_correct (z a : ZI) (hin : a ∈ pdiv_list z) :
    ZIdvd a z ∧ 1 < ZInorm (-1) a ∧ ZInorm (-1) a < ZInorm (-1) z := by
  unfold pdiv_list at hin
  rw [List.mem_filter] at hin
  obtain ⟨_, hb⟩ := hin
  simp only [pdivb, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨h1, h2⟩, hd⟩ := hb
  exact ⟨(ZIdvdb_spec a z (ne_ZI0_of_norm h1)).1 hd, h1, h2⟩

/-- ORACLE: spectral-theory/GaussianFactorization.v : pdiv_nil_irreducible. -/
theorem pdiv_nil_irreducible (z : ZI) (hz : z ≠ ZI0) (hu : ¬ ZIunit z)
    (hnil : pdiv_list z = []) : ZIirreducible z := by
  refine ⟨hu, hz, fun a b hab => ?_⟩
  by_cases hua : ZInorm (-1) a = 1
  · exact Or.inl ((ZIunit_norm a).2 hua)
  by_cases hub : ZInorm (-1) b = 1
  · exact Or.inr ((ZIunit_norm b).2 hub)
  exfalso
  have ha : a ≠ ZI0 := by
    rintro rfl; apply hz; rw [hab]; ext <;> simp [ZImul, ZImulg, ZI0]
  have hb : b ≠ ZI0 := by
    rintro rfl; apply hz; rw [hab]; ext <;> simp [ZImul, ZImulg, ZI0]
  have hpa := norm_pos a ha
  have hpb := norm_pos b hb
  have hnorm : ZInorm (-1) a * ZInorm (-1) b = ZInorm (-1) z := by
    rw [hab]; exact (ZInorm_mul (-1) a b).symm
  have hb2 : 2 ≤ ZInorm (-1) b := by omega
  have ha1 : 1 ≤ ZInorm (-1) a := hpa
  have hmem : a ∈ pdiv_list z := by
    unfold pdiv_list
    rw [List.mem_filter]
    refine ⟨in_gbox_of_norm_le a z (by nlinarith), ?_⟩
    simp only [pdivb, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, by nlinarith⟩, (ZIdvdb_spec a z ha).2 ⟨b, hab⟩⟩
  rw [hnil] at hmem
  exact List.not_mem_nil hmem

/-! ## §4 existence of factorisation into irreducibles -/

/-- ORACLE (definition): spectral-theory/GaussianFactorization.v : ZIprod. -/
def ZIprod : List ZI → ZI
  | [] => ZI1
  | x :: t => ZImul x (ZIprod t)

/-- `ZIprod` is the list product in `GaussianInt`. -/
theorem toGaussianInt_ZIprod (l : List ZI) :
    toGaussianInt (ZIprod l) = (l.map toGaussianInt).prod := by
  induction l with
  | nil => exact toZsqrtd_one _
  | cons x t ih => rw [ZIprod, toGaussianInt_mul, ih, List.map_cons, List.prod_cons]

/-- ORACLE: spectral-theory/GaussianFactorization.v : ZIprod_app. -/
theorem ZIprod_app (l1 l2 : List ZI) : ZIprod (l1 ++ l2) = ZImul (ZIprod l1) (ZIprod l2) := by
  apply toGaussianInt.injective
  rw [toGaussianInt_mul, toGaussianInt_ZIprod, toGaussianInt_ZIprod, toGaussianInt_ZIprod,
    List.map_append, List.prod_append]

/-- ORACLE: spectral-theory/GaussianFactorization.v : factor_exists.
    Every nonzero non-unit of `ℤ[i]` is a product of irreducibles (the Rocq route: strong
    induction on the norm, proper divisors found by the box search). -/
theorem factor_exists (z : ZI) (hz : z ≠ ZI0) (hu : ¬ ZIunit z) :
    ∃ l : List ZI, (∀ p ∈ l, ZIirreducible p) ∧ z = ZIprod l := by
  induction hN : (ZInorm (-1) z).toNat using Nat.strong_induction_on generalizing z with
  | _ N IH =>
  rcases hE : pdiv_list z with _ | ⟨d, rest⟩
  · refine ⟨[z], ?_, ?_⟩
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact pdiv_nil_irreducible p hz hu hE
    · apply toGaussianInt.injective
      rw [toGaussianInt_ZIprod]; simp
  · have hdin : d ∈ pdiv_list z := by rw [hE]; exact List.mem_cons_self
    obtain ⟨⟨c, hc⟩, hd1, hd2⟩ := pdiv_list_correct z d hdin
    have hd0 := ne_ZI0_of_norm hd1
    have hdu : ¬ ZIunit d := by rw [ZIunit_norm]; omega
    have hc0 : c ≠ ZI0 := by
      rintro rfl; apply hz; rw [hc]; ext <;> simp [ZImul, ZImulg, ZI0]
    have hpc := norm_pos c hc0
    have hnorm : ZInorm (-1) d * ZInorm (-1) c = ZInorm (-1) z := by
      rw [hc]; exact (ZInorm_mul (-1) d c).symm
    have hcu : ¬ ZIunit c := by
      rw [ZIunit_norm]; intro h1; rw [h1, mul_one] at hnorm; omega
    have hdlt : (ZInorm (-1) d).toNat < N := by
      rw [← hN]; exact (Int.toNat_lt_toNat (by omega)).2 hd2
    have hd2' : 2 ≤ ZInorm (-1) d := by omega
    have hclt : (ZInorm (-1) c).toNat < N := by
      rw [← hN]; exact (Int.toNat_lt_toNat (by omega)).2 (by nlinarith)
    obtain ⟨ld, hld, hldp⟩ := IH _ hdlt d hd0 hdu rfl
    obtain ⟨lc, hlc, hlcp⟩ := IH _ hclt c hc0 hcu rfl
    refine ⟨ld ++ lc, fun p hp => ?_, ?_⟩
    · rcases List.mem_append.1 hp with h | h
      · exact hld p h
      · exact hlc p h
    · rw [ZIprod_app, ← hldp, ← hlcp]; exact hc

/-! ## mathlib: existence and uniqueness in `GaussianInt` -/

/-- `factor_exists` in `GaussianInt`: a product of primes. -/
theorem factor_exists_gaussianInt (z : GaussianInt) (hz : z ≠ 0) (hu : ¬ IsUnit z) :
    ∃ l : List GaussianInt, (∀ p ∈ l, Prime p) ∧ z = l.prod := by
  have hz' : toGaussianInt.symm z ≠ ZI0 := by
    intro h; apply hz
    rw [← Equiv.apply_symm_apply toGaussianInt z, h]; exact toZsqrtd_zero _
  have hu' : ¬ ZIunit (toGaussianInt.symm z) := by
    rw [ZIunit_iff_isUnit, Equiv.apply_symm_apply]; exact hu
  obtain ⟨l, hl, hprod⟩ := factor_exists _ hz' hu'
  refine ⟨l.map toGaussianInt, fun p hp => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (ZIirreducible_iff_prime q).1 (hl q hq)
  · rw [← toGaussianInt_ZIprod, ← hprod, Equiv.apply_symm_apply]

/-- Uniqueness (mathlib's `UniqueFactorizationMonoid GaussianInt`): two lists of Rocq
    irreducibles with the same product agree up to order and units. -/
theorem factor_unique (l1 l2 : List ZI) (h1 : ∀ p ∈ l1, ZIirreducible p)
    (h2 : ∀ p ∈ l2, ZIirreducible p) (h : ZIprod l1 = ZIprod l2) :
    Multiset.Rel Associated (l1.map toGaussianInt : Multiset GaussianInt)
      (l2.map toGaussianInt : Multiset GaussianInt) := by
  refine UniqueFactorizationMonoid.factors_unique ?_ ?_ ?_
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hx)
    exact (ZIirreducible_iff_irreducible q).1 (h1 q hq)
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hx)
    exact (ZIirreducible_iff_irreducible q).1 (h2 q hq)
  · rw [Multiset.prod_coe, Multiset.prod_coe, ← toGaussianInt_ZIprod, ← toGaussianInt_ZIprod,
      h]
    exact Associated.refl _

end TDLean.Spectral.GaussianFactorization
