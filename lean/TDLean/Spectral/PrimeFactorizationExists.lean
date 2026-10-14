/-
  TDLean.Spectral.PrimeFactorizationExists

  ORACLE: spectral-theory/PrimeFactorizationExists.v

  WHAT IS PROVED. Over `ℤ`, with wave 3's `code ps ks = ∏ᵢ psᵢ ^ ksᵢ`
  (`PrimeFactorizationN.code`): the `p`-adic valuation is total, `m = p^v · m'` with `p ∤ m'`,
  for `p ≥ 2`, `m > 0` (`padic_val`); every `m > 1` has a prime divisor
  (`has_prime_divisor`); for distinct primes `ps`, every `m > 0` whose prime divisors lie in
  `ps` is `code ps ks` for an exponent tuple of length `|ps|` (`code_surj`); with
  `PrimeFactorizationN.code_inj`, `code ps` is a bijection from length-`|ps|` tuples onto the
  positive `ps`-smooth numbers (`code_bijection_smooth`). All 4 Rocq results are ported.

  TRANSCRIPTION. Rocq's `prime q` (Znumtheory, on `ℤ`) ↦ `PrimeFactorizationN.ZPrime q`
  (`Prime q ∧ 0 < q`); `Forall prime ps` ↦ `∀ p ∈ ps, ZPrime p`; `(q | m)` ↦ `q ∣ m`.

  MATHLIB IDENTIFICATIONS.
  * Over `ℕ` the tuple in `code_surj` is `ps.map m.factorization`: wave 3's
    `PrimeFactorizationN.eq_codeN_factorization` (from `Nat.factorization_prod_pow_eq_self`),
    cast to `ℤ` by `code_natCast` (`code_surj_factorization`).
  * The bijection is a bundled `Equiv` over `ℕ`, inverse `Nat.factorization`
    (`smoothEquiv : {ks // ks.length = |ps|} ≃ {n // n ≠ 0 ∧ ps-smooth}`), from
    `PrimeFactorizationN.factorization_codeN`.
  * `has_prime_divisor` is `Nat.exists_prime_and_dvd` (with `Nat.prime_iff_prime_int`);
    `padic_val` is the decomposition `m = p^{v_p(m)} m'` behind `multiplicity`.

  FINDINGS. All true as stated; nothing vacuous. This is the existence half that wave 3 had
  already proved over `ℕ` (`eq_codeN_factorization`); here it is also proved on Rocq's `ℤ`
  statement, by the Rocq route (peel off `p₀`, recurse).
  Rocq "Closed under the global context" (constructive); Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PrimeFactorizationN

namespace TDLean.Spectral.PrimeFactorizationExists

open TDLean.Spectral.PrimeFactorizationN

/-- ORACLE: spectral-theory/PrimeFactorizationExists.v : padic_val.
`m = p^v · m'` with `p ∤ m'`, `m' > 0`, for `p ≥ 2`, `m > 0`. -/
theorem padic_val (p : ℤ) (hp2 : 2 ≤ p) (m : ℤ) (hm : 0 < m) :
    ∃ (v : ℕ) (m' : ℤ), m = p ^ v * m' ∧ ¬ p ∣ m' ∧ 0 < m' := by
  induction h : m.toNat using Nat.strong_induction_on generalizing m with
  | _ n IH =>
    by_cases hd : p ∣ m
    · obtain ⟨c, rfl⟩ := hd
      have hc0 : 0 < c := by
        by_contra hc; push_neg at hc; nlinarith
      have hcm : c.toNat < n := by
        rw [← h]; apply (Int.toNat_lt_toNat (by nlinarith)).mpr; nlinarith
      obtain ⟨v, m', hval, hnd, hpos⟩ := IH _ hcm c hc0 rfl
      exact ⟨v + 1, m', by rw [hval, pow_succ]; ring, hnd, hpos⟩
    · exact ⟨0, m, by ring, hd, hm⟩

/-- ORACLE: spectral-theory/PrimeFactorizationExists.v : has_prime_divisor.
(`Nat.exists_prime_and_dvd`.) -/
theorem has_prime_divisor (m : ℤ) (hm : 1 < m) : ∃ q, ZPrime q ∧ q ∣ m := by
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (n := m.natAbs) (by omega)
  refine ⟨q, ⟨Nat.prime_iff_prime_int.mp hq, by exact_mod_cast hq.pos⟩, ?_⟩
  exact Int.natCast_dvd.mpr hqd

/-- ORACLE: spectral-theory/PrimeFactorizationExists.v : code_surj.
Every positive `ps`-smooth `m` is `code ps ks` for a tuple of length `|ps|`. -/
theorem code_surj (ps : List ℤ) (hpr : ∀ p ∈ ps, ZPrime p) (hnd : ps.Nodup) (m : ℤ)
    (hm : 0 < m) (hsm : ∀ q, ZPrime q → q ∣ m → q ∈ ps) :
    ∃ ks : List ℕ, ps.length = ks.length ∧ code ps ks = m := by
  induction ps generalizing m with
  | nil =>
    have hm1 : m = 1 := by
      by_contra hne
      obtain ⟨q, hq, hqm⟩ := has_prime_divisor m (by omega)
      simpa using hsm q hq hqm
    exact ⟨[], rfl, by simp [hm1]⟩
  | cons p ps' ih =>
    rw [List.nodup_cons] at hnd
    have hpp := hpr p (by simp)
    have hpr' : ∀ q ∈ ps', ZPrime q := fun q hq => hpr q (by simp [hq])
    obtain ⟨a, m1, heq, hndvd, hm1⟩ := padic_val p (by have := hpp.one_lt; omega) m hm
    have hm1sm : ∀ q, ZPrime q → q ∣ m1 → q ∈ ps' := by
      intro q hq hqm1
      have hqm : q ∣ m := heq ▸ dvd_mul_of_dvd_right hqm1 _
      rcases List.mem_cons.mp (hsm q hq hqm) with rfl | hin
      · exact absurd hqm1 hndvd
      · exact hin
    obtain ⟨ks', hlen, hcode⟩ := ih hpr' hnd.2 m1 hm1 hm1sm
    exact ⟨a :: ks', by simp [hlen], by rw [code_cons, hcode, heq]⟩

/-- ORACLE: spectral-theory/PrimeFactorizationExists.v : code_bijection_smooth.
`code ps` is surjective onto the positive `ps`-smooth numbers and injective. -/
theorem code_bijection_smooth (ps : List ℤ) (hpr : ∀ p ∈ ps, ZPrime p) (hnd : ps.Nodup) :
    (∀ m, 0 < m → (∀ q, ZPrime q → q ∣ m → q ∈ ps) →
        ∃ ks : List ℕ, ps.length = ks.length ∧ code ps ks = m) ∧
    (∀ as_ bs : List ℕ, ps.length = as_.length → ps.length = bs.length →
        code ps as_ = code ps bs → as_ = bs) :=
  ⟨fun m hm hsm => code_surj ps hpr hnd m hm hsm,
   fun as_ bs hla hlb heq => code_inj ps as_ bs hpr hnd hla hlb heq⟩

/-! ## Over `ℕ`: the tuple is `Nat.factorization`, and the bijection is an `Equiv` -/

/-- The tuple of `code_surj` is `ps.map m.factorization` (natural primes `ps`). -/
theorem code_surj_factorization (ps : List ℕ) (hnd : ps.Nodup) (n : ℕ) (hn : n ≠ 0)
    (hsm : ∀ p, p.Prime → p ∣ n → p ∈ ps) :
    code (ps.map (↑)) (ps.map n.factorization) = (n : ℤ) := by
  rw [code_natCast, ← eq_codeN_factorization n ps hn hnd hsm]

/-- `codeN ps ks` is `ps`-smooth. -/
theorem codeN_smooth (ps ks : List ℕ) (hps : ∀ p ∈ ps, p.Prime) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ codeN ps ks) : q ∈ ps := by
  induction ps generalizing ks with
  | nil => exact absurd (by simpa using hd) hq.ne_one
  | cons p ps ih =>
    cases ks with
    | nil => exact absurd (by simpa [codeN] using hd) hq.ne_one
    | cons k ks =>
      rw [codeN_cons] at hd
      rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hq (hps p (by simp))).mp (hq.dvd_of_dvd_pow h)
        simp [this]
      · exact List.mem_cons_of_mem _ (ih ks (fun r hr => hps r (by simp [hr])) h)

/-- `codeN ps` as a bundled bijection from length-`|ps|` exponent tuples onto the nonzero
`ps`-smooth naturals, with inverse `n ↦ ps.map n.factorization`. -/
def smoothEquiv (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) :
    {ks : List ℕ // ks.length = ps.length} ≃
      {n : ℕ // n ≠ 0 ∧ ∀ p, p.Prime → p ∣ n → p ∈ ps} where
  toFun ks := ⟨codeN ps ks.1, codeN_ne_zero ps ks.1 hps,
    fun q hq hd => codeN_smooth ps ks.1 hps q hq hd⟩
  invFun n := ⟨ps.map n.1.factorization, by simp⟩
  left_inv ks := Subtype.ext (factorization_codeN ps ks.1 hps hnd ks.2.symm)
  right_inv n := Subtype.ext (eq_codeN_factorization n.1 ps n.2.1 hnd n.2.2).symm

end TDLean.Spectral.PrimeFactorizationExists
