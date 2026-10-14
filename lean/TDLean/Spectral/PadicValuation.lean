/-
  TDLean.Spectral.PadicValuation

  ORACLE: spectral-theory/PadicValuation.v

  WHAT IS PROVED. All 6 Rocq results. The fuel-bounded valuation `vpf fuel p m` (divide by
  `p` while it divides), `vp p m = vpf m.toNat p m`, and `peel ps m`, the exponent tuple of
  `m` over the list `ps`: the unfolding equations `vpf_S_div`, `vpf_S_0`; correctness
  `vpf_correct`, `vp_correct` (`m = p^(vp p m)·m'`, `p ∤ m'`, `m' > 0` for `p ≥ 2`, `m > 0`);
  `peel_length`; and `peel_code`: `code ps (peel ps m) = m` for a duplicate-free list of
  primes `ps` and a positive `ps`-smooth `m`.

  MATHLIB IDENTIFICATIONS. `vp p m = multiplicity p m` in `ℤ` (`vp_eq_multiplicity`,
  `p ≥ 2`, `m > 0`, `p` need not be prime); for natural `p ≥ 2`, `vp p m = padicValInt p m`
  (`vp_eq_padicValInt`), and for natural `m` this is `padicValNat` (`vp_natCast`). For natural
  primes, `peel` returns `Nat.factorization`: `peel (ps.map (↑)) m = ps.map
  m.natAbs.factorization` (`peel_eq_factorization`), i.e. `peel` computes the inverse of
  `PrimeFactorizationExists.smoothEquiv`.

  DEFINITIONS. Rocq's `Z.div`/`Z.modulo` round toward `−∞`; Lean's `/`, `%` on `ℤ` are
  Euclidean. They agree for a positive divisor, the only case any result uses (`p ≥ 2`).

  FINDINGS. All true as stated, not vacuous. `peel_code` needs `NoDup ps` only through the
  smoothness bookkeeping, exactly as in Rocq.
  Axioms: Rocq closed over `Z`; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PrimeFactorizationExists
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace TDLean.Spectral.PadicValuation

open TDLean.Spectral.PrimeFactorizationN TDLean.Spectral.PrimeFactorizationExists

/-- ORACLE: spectral-theory/PadicValuation.v : vpf. Fuel-bounded valuation. -/
def vpf : ℕ → ℤ → ℤ → ℕ
  | 0, _, _ => 0
  | f + 1, p, m => if m % p = 0 then vpf f p (m / p) + 1 else 0

/-- ORACLE: spectral-theory/PadicValuation.v : vp. -/
def vp (p m : ℤ) : ℕ := vpf m.toNat p m

/-- ORACLE: spectral-theory/PadicValuation.v : vpf_S_div. -/
theorem vpf_S_div (f : ℕ) (p m : ℤ) (H : m % p = 0) : vpf (f + 1) p m = vpf f p (m / p) + 1 := by
  simp [vpf, H]

/-- ORACLE: spectral-theory/PadicValuation.v : vpf_S_0. -/
theorem vpf_S_0 (f : ℕ) (p m : ℤ) (H : m % p ≠ 0) : vpf (f + 1) p m = 0 := by
  simp [vpf, H]

/-- ORACLE: spectral-theory/PadicValuation.v : vpf_correct. -/
theorem vpf_correct (fuel : ℕ) (p m : ℤ) (hp : 2 ≤ p) (hm : 0 < m) (hfuel : m.toNat ≤ fuel) :
    ∃ m', m = p ^ vpf fuel p m * m' ∧ ¬ p ∣ m' ∧ 0 < m' := by
  induction fuel generalizing m with
  | zero => omega
  | succ f IH =>
    by_cases E : m % p = 0
    · rw [vpf_S_div f p m E]
      have hm1 : m = p * (m / p) := (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero E)).symm
      have hpos : 0 < m / p := by
        rcases lt_trichotomy (m / p) 0 with h | h | h
        · nlinarith
        · rw [h] at hm1; omega
        · exact h
      have hf1 : (m / p).toNat ≤ f := by
        have : m / p < m := by nlinarith
        omega
      obtain ⟨m', hval, hnd, hpos'⟩ := IH (m / p) hpos hf1
      refine ⟨m', ?_, hnd, hpos'⟩
      generalize vpf f p (m / p) = k at hval ⊢
      nth_rewrite 1 [hm1]; rw [hval]; ring
    · rw [vpf_S_0 f p m E]
      exact ⟨m, by ring, fun h => E (Int.emod_eq_zero_of_dvd h), hm⟩

/-- ORACLE: spectral-theory/PadicValuation.v : vp_correct. -/
theorem vp_correct (p m : ℤ) (hp : 2 ≤ p) (hm : 0 < m) :
    ∃ m', m = p ^ vp p m * m' ∧ ¬ p ∣ m' ∧ 0 < m' :=
  vpf_correct _ p m hp hm le_rfl

/-- ORACLE: spectral-theory/PadicValuation.v : peel. The exponent tuple over `ps`. -/
def peel : List ℤ → ℤ → List ℕ
  | [], _ => []
  | p :: ps, m => vp p m :: peel ps (m / p ^ vp p m)

/-- ORACLE: spectral-theory/PadicValuation.v : peel_length. -/
theorem peel_length (ps : List ℤ) (m : ℤ) : (peel ps m).length = ps.length := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih => simp [peel, ih]

/-- ORACLE: spectral-theory/PadicValuation.v : peel_code.
    `code ps (peel ps m) = m` for distinct primes `ps` and positive `ps`-smooth `m`. -/
theorem peel_code (ps : List ℤ) (m : ℤ) (hpr : ∀ p ∈ ps, ZPrime p) (hnd : ps.Nodup)
    (hm : 0 < m) (hsm : ∀ q, ZPrime q → q ∣ m → q ∈ ps) : code ps (peel ps m) = m := by
  induction ps generalizing m with
  | nil =>
    by_contra hne
    simp only [peel, code_nil_left] at hne
    obtain ⟨q, hq, hqm⟩ := has_prime_divisor m (by omega)
    simpa using hsm q hq hqm
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    have hp := hpr p (by simp)
    obtain ⟨m1, hval, hndp, hpos1⟩ := vp_correct p m (by have := hp.one_lt; omega) hm
    have hpv : p ^ vp p m ≠ 0 := pow_ne_zero _ (by have := hp.one_lt; omega)
    have hdiv : m / p ^ vp p m = m1 := by
      nth_rewrite 1 [hval]; exact Int.mul_ediv_cancel_left _ hpv
    have hsm1 : ∀ q, ZPrime q → q ∣ m1 → q ∈ ps := by
      intro q hq hqm1
      have hqm : q ∣ m := hval ▸ dvd_mul_of_dvd_right hqm1 _
      rcases List.mem_cons.mp (hsm q hq hqm) with rfl | hin
      · exact absurd hqm1 hndp
      · exact hin
    simp only [peel, code_cons]
    rw [hdiv, ih m1 (fun q hq => hpr q (by simp [hq])) hnd.2 hpos1 hsm1]
    exact hval.symm

/-! ## Identification with mathlib's valuations -/

/-- `vp p m` is mathlib's `multiplicity p m` in `ℤ` (any `p ≥ 2`, not only primes). -/
theorem vp_eq_multiplicity (p m : ℤ) (hp : 2 ≤ p) (hm : 0 < m) :
    vp p m = multiplicity p m := by
  obtain ⟨m', hval, hnd, _⟩ := vp_correct p m hp hm
  generalize vp p m = k at hval ⊢
  symm
  apply multiplicity_eq_of_emultiplicity_eq_some
  rw [emultiplicity_eq_coe]
  refine ⟨⟨m', hval⟩, fun ⟨c, hc⟩ => hnd ⟨c, ?_⟩⟩
  have hpv : p ^ k ≠ 0 := pow_ne_zero _ (by omega)
  apply mul_left_cancel₀ hpv
  rw [← hval, hc]; ring

/-- `vp p m = padicValInt p m` for natural `p ≥ 2` and `m > 0`. -/
theorem vp_eq_padicValInt (p : ℕ) (m : ℤ) (hp : 2 ≤ p) (hm : 0 < m) :
    vp p m = padicValInt p m := by
  rw [padicValInt.of_ne_one_ne_zero (by omega) hm.ne', vp_eq_multiplicity _ _ (by omega) hm]

/-- On naturals: `vp p n = padicValNat p n`. -/
theorem vp_natCast (p n : ℕ) (hp : 2 ≤ p) (hn : 0 < n) : vp p n = padicValNat p n := by
  rw [vp_eq_padicValInt p n hp (by exact_mod_cast hn)]; rfl

/-- For natural primes, `peel` computes `Nat.factorization`. -/
theorem peel_eq_factorization (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (m : ℤ) (hm : 0 < m) (hsm : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ m → p ∈ ps) :
    peel (ps.map (↑)) m = ps.map m.natAbs.factorization := by
  have hpr : ∀ p ∈ ps.map ((↑) : ℕ → ℤ), ZPrime p := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact ⟨Nat.prime_iff_prime_int.mp (hps p hp), by exact_mod_cast (hps p hp).pos⟩
  have hnd' : (ps.map ((↑) : ℕ → ℤ)).Nodup := hnd.map Nat.cast_injective
  have hsmZ : ∀ q, ZPrime q → q ∣ m → q ∈ ps.map ((↑) : ℕ → ℤ) := by
    intro q hq hqm
    have hq0 : (q.natAbs : ℤ) = q := Int.natAbs_of_nonneg hq.2.le
    refine List.mem_map.mpr ⟨q.natAbs, hsm _ ?_ (by rw [hq0]; exact hqm), hq0⟩
    exact Int.prime_iff_natAbs_prime.mp hq.1
  have hm' : m.natAbs ≠ 0 := by omega
  have hsmN : ∀ p, p.Prime → p ∣ m.natAbs → p ∈ ps :=
    fun p hp hd => hsm p hp (Int.natCast_dvd.mpr hd)
  have h2 := code_surj_factorization ps hnd m.natAbs hm' hsmN
  rw [Int.natAbs_of_nonneg hm.le] at h2
  refine code_inj _ _ _ hpr hnd' (by rw [peel_length]) (by simp) ?_
  rw [peel_code _ m hpr hnd' hm hsmZ, h2]

end TDLean.Spectral.PadicValuation
