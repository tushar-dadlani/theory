/-
  TDLean.Spectral.CEisensteinSplit

  ORACLE: spectral-theory/CEisensteinSplit.v

  What the Rocq file proves. For a prime `p` with `3 ∣ p − 1` and `7 ≤ p`:
  * `order3_elt`: some `t ∈ [2, p − 1]` has `t³ ≡ 1 (mod p)` (a primitive root to the power
    `(p − 1)/3`);
  * `p_dvd_quad`: then `p ∣ t² + t + 1`;
  * `dvd_mul_coprime` (in `ℤ[ω]`): `u c + v x = 1` and `c ∣ x y` give `c ∣ y`;
  * `eisenstein_split_witness`: some `π ∈ ℤ[ω]` has `N(π) = p` and `π ∣ t − ω` (`π` is the
    gcd of `p` and `t − ω`); `eisenstein_split`: `∃ π, N(π) = p`;
    `eisenstein_split_conj`: `π · π̄ = p`.

  Transcription. Rocq `prime (Z.of_nat p)` is `p.Prime`; `Nat.divide 3 (p − 1)` is
  `3 ∣ p − 1`; `edvd`, `econj`, `esub`, `eom` are the repository's (`CEisensteinUnits`,
  `CEisensteinDiv`).

  mathlib identifications (`ℤ[ω] = QuadraticAlgebra ℤ (-1) (-1)`, Euclidean by
  `CEisensteinDiv.instEuclideanDomain`).
  * The witness is built in mathlib's language (`split_witness_QA`): `π = gcd(p, t − ω)`
    (`EuclideanDomain.gcd`), the dichotomy through `IsCoprime.dvd_of_dvd_mul_left` (which is
    `dvd_mul_coprime`, `dvd_mul_coprime_iff_isCoprime`) and `QuadraticAlgebra.norm`;
    `π π̄ = p` is mathlib's `algebraMap_norm_eq_mul_star`.
  * The order-3 element is a primitive cube root of unity in `ZMod p` (`isPrimitiveRoot_three`).
  * Beyond Rocq: `−3` is a quadratic residue mod such `p`: `legendreSym p (-3) = 1`
    (`legendreSym_neg_three`, from `(2t + 1)² = 4(t² + t + 1) − 3`).
  * Beyond Rocq, the full classification of rational primes in `ℤ[ω]` (with
    `CEisensteinInert`): for every prime `p`, `p` is a norm iff `p % 3 ≠ 2`
    (`exists_norm_eq_iff`), and `p` stays prime in `ℤ[ω]` iff `p % 3 = 2`
    (`prime_natCast_iff`); `3 = −ω²(1 − ω)²` ramifies (`CEisensteinInert.three_eq`).

  Findings. All true as stated. The hypothesis `7 ≤ p` is redundant: a prime with
  `3 ∣ p − 1` is `≥ 7` (`seven_le`). Axioms: Rocq closed; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEisensteinInert
import TDLean.Spectral.PrimitiveRoot
import Mathlib.NumberTheory.LegendreSymbol.Basic

namespace TDLean.Spectral.CEisensteinSplit

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinUnits
  TDLean.Spectral.CEisensteinDiv TDLean.Spectral.CEisensteinGcd
  TDLean.Spectral.CEisensteinInert TDLean.Spectral.ZmodOrder TDLean.Spectral.PrimitiveRoot

/-- The hypothesis `7 ≤ p` is implied by the others. -/
theorem seven_le (p : ℕ) (hp : p.Prime) (hd : 3 ∣ p - 1) : 7 ≤ p := by
  have h2 := hp.two_le
  obtain ⟨k, hk⟩ := hd
  rcases (by omega : p = 4 ∨ 7 ≤ p) with h | h
  · subst h; exact absurd hp (by decide)
  · exact h

/-! ## A. an element of order 3 mod p -/

/-- ORACLE: spectral-theory/CEisensteinSplit.v : order3_elt. -/
theorem order3_elt (p : ℕ) (hp : p.Prime) (hd : 3 ∣ p - 1) (_hp7 : 7 ≤ p) :
    ∃ t : ℕ, (2 ≤ t ∧ t ≤ p - 1) ∧ t ^ 3 % p = 1 := by
  have hp7 := seven_le p hp hd
  obtain ⟨g, hg, hord⟩ := units_cyclic p hp
  obtain ⟨k, hk⟩ := hd
  have hk2 : 2 ≤ k := by omega
  refine ⟨pw p g k, ?_, ?_⟩
  · have hu := pw_unit p g k hp hg
    have hne : pw p g k ≠ 1 := fun hc => by
      have := ord_least p g k hp hg (by omega) hc
      omega
    omega
  · change pw p (pw p g k) 3 = 1
    rw [← pw_mul_exp, Nat.mul_comm, ← hk, ← hord]
    exact ord_period p g hp hg

/-! ## B. hence p divides t² + t + 1 -/

/-- ORACLE: spectral-theory/CEisensteinSplit.v : p_dvd_quad. -/
theorem p_dvd_quad (p t : ℕ) (hp : p.Prime) (ht : 2 ≤ t ∧ t ≤ p - 1) (hcube : t ^ 3 % p = 1) :
    (p : ℤ) ∣ (t : ℤ) ^ 2 + t + 1 := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hq := Nat.div_add_mod (t ^ 3) p
  rw [hcube] at hq
  have h3 : (p : ℤ) ∣ ((t : ℤ) - 1) * ((t : ℤ) ^ 2 + t + 1) :=
    ⟨((t ^ 3 / p : ℕ) : ℤ), by
      have : ((t ^ 3 : ℕ) : ℤ) = p * ((t ^ 3 / p : ℕ) : ℤ) + 1 := by exact_mod_cast hq.symm
      rw [Nat.cast_pow] at this
      linear_combination this⟩
  rcases hpz.dvd_or_dvd h3 with h | h
  · exfalso
    have := Int.le_of_dvd (by omega) h
    omega
  · exact h

/-! ## C. the coprime-divisor step -/

/-- ORACLE: spectral-theory/CEisensteinSplit.v : dvd_mul_coprime. -/
theorem dvd_mul_coprime (c x y u v : Eis) (hone : eadd (emul u c) (emul v x) = eone)
    (h : edvd c (emul x y)) : edvd c y := by
  rw [edvd_iff_dvd] at *
  rw [toQA_emul] at h
  have hc : IsCoprime (toQA c) (toQA x) :=
    ⟨toQA u, toQA v, by rw [← toQA_emul, ← toQA_emul, ← toQA_eadd, hone]; rfl⟩
  exact hc.dvd_of_dvd_mul_left h

/-- `dvd_mul_coprime` is mathlib's `IsCoprime.dvd_of_dvd_mul_left`: its hypothesis is
`IsCoprime`. -/
theorem dvd_mul_coprime_iff_isCoprime (c x : Eis) :
    (∃ u v, eadd (emul u c) (emul v x) = eone) ↔ IsCoprime (toQA c) (toQA x) := by
  constructor
  · rintro ⟨u, v, h⟩
    exact ⟨toQA u, toQA v, by rw [← toQA_emul, ← toQA_emul, ← toQA_eadd, h]; rfl⟩
  · rintro ⟨u, v, h⟩
    refine ⟨toQA.symm u, toQA.symm v, toQA.injective ?_⟩
    rw [toQA_eadd, toQA_emul, toQA_emul]; simpa using h

/-! ## D. the splitting, in mathlib's language -/

theorem natCast_dvd_of_im (p : ℕ) (hp : 2 ≤ p) (x : EisQA) (hx : x.im = 1 ∨ x.im = -1) :
    ¬ (p : EisQA) ∣ x := by
  rintro ⟨q, hq⟩
  have him : x.im = p * q.im := by
    simpa [QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_natCast] using
      congrArg QuadraticAlgebra.im hq
  rcases hx with h | h
  · have := Int.eq_one_or_neg_one_of_mul_eq_one' (h ▸ him).symm; omega
  · have h' : (p : ℤ) * (-q.im) = 1 := by linarith
    have := Int.eq_one_or_neg_one_of_mul_eq_one' h'; omega

theorem norm_natCast (p : ℕ) : QuadraticAlgebra.norm (p : EisQA) = (p : ℤ) * p := by
  simp [QuadraticAlgebra.norm, QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]

theorem isUnit_iff_norm_eq_one (x : EisQA) : IsUnit x ↔ QuadraticAlgebra.norm x = 1 := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, Int.isUnit_iff]
  have := norm_nonneg' x; omega

/-- The splitting witness over mathlib's `ℤ[ω]`: `π = gcd(p, t − ω)` has norm `p` and
divides `t − ω`, whenever `p` is prime and `p ∣ t² + t + 1`. -/
theorem split_witness_QA (p : ℕ) (t : ℤ) (hp : p.Prime) (hdvd : (p : ℤ) ∣ t ^ 2 + t + 1) :
    QuadraticAlgebra.norm
        (EuclideanDomain.gcd (p : EisQA) ((t : EisQA) - QuadraticAlgebra.omega)) = p ∧
      EuclideanDomain.gcd (p : EisQA) ((t : EisQA) - QuadraticAlgebra.omega) ∣
        ((t : EisQA) - QuadraticAlgebra.omega) := by
  have hp2 := hp.two_le
  set P : EisQA := ((p : ℕ) : EisQA) with hP
  set A : EisQA := (t : EisQA) - QuadraticAlgebra.omega with hA
  set B : EisQA := (t : EisQA) + 1 + QuadraticAlgebra.omega with hB
  have hAB : A * B = ((t ^ 2 + t + 1 : ℤ) : EisQA) := by
    rw [hA, hB]; push_cast
    ext <;> simp [pow_two, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    ring
  have hPAB : P ∣ A * B := by
    obtain ⟨c, hc⟩ := hdvd
    rw [hAB, hc]; exact ⟨c, by push_cast; rfl⟩
  have hnA : ¬ P ∣ A := natCast_dvd_of_im p hp2 A (Or.inr (by simp [A]))
  have hnB : ¬ P ∣ B := natCast_dvd_of_im p hp2 B
    (Or.inl (by simp [B, QuadraticAlgebra.im_one]))
  set g := EuclideanDomain.gcd P A
  obtain ⟨h, hh⟩ := EuclideanDomain.gcd_dvd_left P A
  have hgA : g ∣ A := EuclideanDomain.gcd_dvd_right P A
  refine ⟨?_, hgA⟩
  have hn : QuadraticAlgebra.norm g * QuadraticAlgebra.norm h = (p : ℤ) * p := by
    rw [← map_mul, ← hh, norm_natCast]
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  rcases norm_cases _ _ _ hpz (by omega) (norm_nonneg' g) (norm_nonneg' h) hn with
    H | H | H | H
  · exfalso; apply hnB
    have hcop : IsCoprime P A := by
      have hgu := (isUnit_iff_norm_eq_one g).2 H
      obtain ⟨w, hw⟩ := hgu.exists_right_inv
      refine ⟨EuclideanDomain.gcdA P A * w, EuclideanDomain.gcdB P A * w, ?_⟩
      have := EuclideanDomain.gcd_eq_gcd_ab P A
      rw [← hw, show g = EuclideanDomain.gcd P A from rfl, this]; ring
    exact hcop.dvd_of_dvd_mul_left hPAB
  · exfalso; apply hnA
    obtain ⟨w, hw⟩ := ((isUnit_iff_norm_eq_one h).2 H).exists_right_inv
    exact (Dvd.intro w (by rw [hh, mul_assoc, hw, mul_one])).trans hgA
  · exact H
  · have := hn; rw [H] at this
    exact mul_right_cancel₀ (by exact_mod_cast hp.ne_zero) this

/-- ORACLE: spectral-theory/CEisensteinSplit.v : eisenstein_split_witness. -/
theorem eisenstein_split_witness (p : ℕ) (hp : p.Prime) (hd : 3 ∣ p - 1) (hp7 : 7 ≤ p) :
    ∃ (π : Eis) (t : ℤ), CEisenstein.enorm π = p ∧ edvd π (esub ⟨t, 0⟩ eom) := by
  obtain ⟨t, ht, hcube⟩ := order3_elt p hp hd hp7
  obtain ⟨hn, hdv⟩ := split_witness_QA p t hp (p_dvd_quad p t hp ht hcube)
  refine ⟨toQA.symm
    (EuclideanDomain.gcd (p : EisQA) (((t : ℤ) : EisQA) - QuadraticAlgebra.omega)), t,
    by rw [enorm_eq_norm, RingEquiv.apply_symm_apply, hn], ?_⟩
  rw [edvd_iff_dvd, RingEquiv.apply_symm_apply, toQA_esub]
  convert hdv using 1

/-- ORACLE: spectral-theory/CEisensteinSplit.v : eisenstein_split. -/
theorem eisenstein_split (p : ℕ) (hp : p.Prime) (hd : 3 ∣ p - 1) (hp7 : 7 ≤ p) :
    ∃ π : Eis, CEisenstein.enorm π = p := by
  obtain ⟨π, -, hn, -⟩ := eisenstein_split_witness p hp hd hp7
  exact ⟨π, hn⟩

/-- ORACLE: spectral-theory/CEisensteinSplit.v : eisenstein_split_conj. `p = π · π̄`. -/
theorem eisenstein_split_conj (p : ℕ) (hp : p.Prime) (hd : 3 ∣ p - 1) (hp7 : 7 ≤ p) :
    ∃ π : Eis, emul π (econj π) = ⟨p, 0⟩ := by
  obtain ⟨π, hπ⟩ := eisenstein_split p hp hd hp7
  exact ⟨π, by rw [emul_econj, hπ]⟩

/-! ## mathlib: cube roots of unity, `−3` a square, the classification -/

/-- The order-3 element of `order3_elt` is a primitive cube root of unity in `ZMod p`. -/
theorem isPrimitiveRoot_three (p t : ℕ) (hp : p.Prime) (ht : 2 ≤ t ∧ t ≤ p - 1)
    (hcube : t ^ 3 % p = 1) : IsPrimitiveRoot (t : ZMod p) 3 := by
  haveI := Fact.mk hp
  have h1 : (t : ZMod p) ^ 3 = 1 := by
    have : ((t ^ 3 % p : ℕ) : ZMod p) = 1 := by rw [hcube]; simp
    simpa [ZMod.natCast_mod] using this
  have hne : (t : ZMod p) ≠ 1 := by
    intro h
    have := (ZMod.natCast_eq_natCast_iff' t 1 p).1 (by simpa using h)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hp.one_lt] at this; omega
  exact IsPrimitiveRoot.mk_of_lt _ (by norm_num) h1 fun l hl0 hl3 => by
    interval_cases l
    · simpa using hne
    · intro h2
      have hfac : ((t : ZMod p) - 1) * ((t : ZMod p) + 1) = 0 := by
        linear_combination h2
      rcases mul_eq_zero.1 hfac with h | h
      · exact hne (sub_eq_zero.1 h)
      · have : (t : ZMod p) = -1 := eq_neg_of_add_eq_zero_left h
        have h3 : ((-1 : ZMod p)) ^ 3 = 1 := this ▸ h1
        have : (2 : ZMod p) = 0 := by linear_combination -h3
        have h2p : p ∣ 2 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa)
        have := Nat.le_of_dvd (by norm_num) h2p
        omega

/-- Beyond Rocq: for a prime `p ≡ 1 (mod 3)`, `−3` is a quadratic residue mod `p`. -/
theorem legendreSym_neg_three (p : ℕ) [hpf : Fact p.Prime] (hd : 3 ∣ p - 1) :
    legendreSym p (-3) = 1 := by
  have hp := hpf.out
  have hp7 := seven_le p hp hd
  obtain ⟨t, ht, hcube⟩ := order3_elt p hp hd hp7
  obtain ⟨c, hc⟩ := p_dvd_quad p t hp ht hcube
  have h3 : ((-3 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have : (p : ℤ) ∣ -3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h
    have := Int.le_of_dvd (by norm_num) (dvd_neg.1 this)
    omega
  rw [legendreSym.eq_one_iff p h3]
  refine ⟨(2 * t + 1 : ZMod p), ?_⟩
  have hc' : (((t : ℤ) ^ 2 + t + 1 : ℤ) : ZMod p) = 0 := by
    rw [hc]; push_cast; simp
  push_cast at hc' ⊢
  linear_combination (-4 : ZMod p) * hc'

/-- Beyond Rocq: a rational prime is a norm from `ℤ[ω]` iff `p % 3 ≠ 2`. -/
theorem exists_norm_eq_iff (p : ℕ) (hp : p.Prime) :
    (∃ π : EisQA, QuadraticAlgebra.norm π = p) ↔ p % 3 ≠ 2 := by
  constructor
  · rintro ⟨π, hπ⟩ h
    exact no_norm_2mod3 p (by omega) (toQA.symm π) (by rw [enorm_eq_norm]; simpa using hπ)
  · intro h
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1) with h0 | h1
    · have : p = 3 := by
        have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3).symm
      subst this
      exact ⟨1 - QuadraticAlgebra.omega, by
        simp [QuadraticAlgebra.norm, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]⟩
    · obtain ⟨π, hπ⟩ := eisenstein_split p hp (by omega) (seven_le p hp (by omega))
      exact ⟨toQA π, by rw [← enorm_eq_norm, hπ]⟩

/-- Beyond Rocq: a rational prime `p` stays prime in `ℤ[ω]` iff `p ≡ 2 (mod 3)`. -/
theorem prime_natCast_iff (p : ℕ) (hp : p.Prime) : Prime (p : EisQA) ↔ p % 3 = 2 := by
  refine ⟨fun hpr => ?_, prime_of_mod_three_eq_two p hp⟩
  by_contra h
  obtain ⟨π, hπ⟩ := (exists_norm_eq_iff p hp).2 h
  have hirr := hpr.irreducible
  have hfac : (p : EisQA) = π * star π := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hπ]; simp
  have hp1 : (p : ℤ) ≠ 1 := by have := hp.two_le; omega
  rcases hirr.isUnit_or_isUnit hfac with hu | hu
  · exact hp1 (hπ ▸ (isUnit_iff_norm_eq_one π).1 hu)
  · have := (isUnit_iff_norm_eq_one _).1 hu
    rw [QuadraticAlgebra.norm_star, hπ] at this
    exact hp1 this

end TDLean.Spectral.CEisensteinSplit
