/-
  TDLean.Spectral.LocalGlobalCompat

  ORACLE: spectral-theory/LocalGlobalCompat.v

  WHAT IS PROVED. For a list of primes `ps` with exponents `ks` and `n = code ps ks = Π pᵢ^kᵢ`:
  * `code_pos`: `n > 0`;
  * `fabs_is_recip` (global): `fabs ps ks = 1/n`, where `fabs ps ks = Π pᵢ^{−kᵢ}`;
  * `local_global_compat` (one prime peeled off, `n = p^k · m`, `p ∉ ps'`): the conjunction of
    `n = p^k m`; `p^k`, `m` coprime; the CRT reconstruction for the moduli `p^k`, `m`
    (`ProfiniteCRT.crt_iso`); `fabs (p :: ps') (k :: ks') = p^{−k} · fabs ps' ks'`; and
    `p^k · p^{−k} = 1`.
  All 3 Rocq results ported.

  MATHLIB IDENTIFICATIONS (natural primes, `codeN`, `PrimeFactorizationN.code_natCast`).
  * `fabs_is_recip` is the product formula `Π_{p ∈ ps} |n|_p = 1/n` with mathlib's
    `padicNorm` (`fabs_eq_prod_padicNorm_eq_inv`, via `ProductFormulaQ.fabs_eq_prod_padicNorm`).
  * The per-prime statement, in mathlib's terms (`local_global_mathlib`): with `m` the cofactor,
    the CRT ring isomorphism `ZMod n ≃+* ZMod (p^k) × ZMod m` (`crtLocal`, mathlib's
    `ZMod.chineseRemainder`), the local absolute value `padicNorm p n = (p^k)⁻¹`
    (`padicNorm_codeN_cons`), so `#ZMod (p^k) = |n|_p⁻¹` (`card_local_eq_inv_padicNorm`), and
    `padicValNat p n = k`.

  FINDINGS. All true as stated, none vacuous. `fabs_is_recip` needs neither the length
  hypothesis nor primality (nonzero bases suffice: `ProductFormulaQ.fabs_eq_inv_code`).
  The last conjunct of `local_global_compat`
  (`p^k · p^{−k} = 1`) holds for any nonzero rational and carries no local-global content; the
  "ring side = valuation side" claim is the identity `#ZMod (p^{v_p n}) = |n|_p⁻¹` proved here
  (`card_local_eq_inv_padicNorm`), which the Rocq conjunction only juxtaposes. Nothing about
  adeles beyond this exponent bookkeeping is proved (neither in Rocq nor here). Rocq: closed;
  Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.FreeDivMeet
import TDLean.Spectral.ProductFormulaQ
import TDLean.Spectral.ProfiniteCRT

namespace TDLean.Spectral.LocalGlobalCompat

open TDLean.Spectral.PrimeFactorizationN TDLean.Spectral.ProductFormulaQ

/-- ORACLE: spectral-theory/LocalGlobalCompat.v : code_pos. -/
theorem code_pos (ps : List ℤ) (ks : List ℕ) (hpr : ∀ p ∈ ps, ZPrime p) : 0 < code ps ks := by
  induction ps generalizing ks with
  | nil => simp
  | cons p ps ih =>
    cases ks with
    | nil => simp
    | cons k ks =>
      rw [code_cons]
      exact mul_pos (pow_pos (hpr p List.mem_cons_self).2 k)
        (ih ks fun q hq => hpr q (List.mem_cons_of_mem p hq))

/-- ORACLE: spectral-theory/LocalGlobalCompat.v : fabs_is_recip.
    `Π_p |n|_p = 1/n` for `n = code ps ks`. -/
theorem fabs_is_recip (ps : List ℤ) (ks : List ℕ) (hpr : ∀ p ∈ ps, ZPrime p)
    (_hlen : ps.length = ks.length) : fabs ps ks = (code ps ks : ℚ)⁻¹ :=
  fabs_eq_inv_code ps ks fun p hp => (hpr p hp).1.ne_zero

/-- ORACLE: spectral-theory/LocalGlobalCompat.v : local_global_compat. -/
theorem local_global_compat (p : ℤ) (ps' : List ℤ) (k : ℕ) (ks' : List ℕ) (hp : ZPrime p)
    (hps' : ∀ q ∈ ps', ZPrime q) (hnin : p ∉ ps') (hlen : ps'.length = ks'.length) :
    code (p :: ps') (k :: ks') = p ^ k * code ps' ks'
    ∧ IsCoprime (p ^ k) (code ps' ks')
    ∧ (∃ rec : ℤ → ℤ → ℤ,
        (∀ x y, rec x y % p ^ k = x % p ^ k)
        ∧ (∀ x y, rec x y % code ps' ks' = y % code ps' ks')
        ∧ (∀ x, rec (x % p ^ k) (x % code ps' ks') % (p ^ k * code ps' ks')
            = x % (p ^ k * code ps' ks')))
    ∧ fabs (p :: ps') (k :: ks') = ((p ^ k : ℤ) : ℚ)⁻¹ * fabs ps' ks'
    ∧ ((p ^ k : ℤ) : ℚ) * ((p ^ k : ℤ) : ℚ)⁻¹ = 1 := by
  have hcop : IsCoprime (p ^ k) (code ps' ks') :=
    FreeDivMeet.rp_l _ _ k (coprime_code p ps' ks' hp hps' hnin hlen)
  have hppos : 0 < p ^ k := pow_pos hp.2 k
  have hmpos := code_pos ps' ks' hps'
  have hanz : ((p ^ k : ℤ) : ℚ) ≠ 0 := injZ_nonzero _ hppos.ne'
  refine ⟨rfl, hcop, ProfiniteCRT.crt_iso _ _ hppos hmpos hcop, ?_, mul_inv_cancel₀ hanz⟩
  simp [fabs, PrimonGas.qpow_eq_pow]

/-! ## mathlib: CRT ring isomorphism and the `p`-adic absolute value -/

/-- `p` is coprime to the code of a list of other primes. -/
theorem coprime_codeN (p : ℕ) (hp : p.Prime) (qs ks : List ℕ) (hqs : ∀ q ∈ qs, q.Prime)
    (hnin : p ∉ qs) : Nat.Coprime p (codeN qs ks) := by
  induction qs generalizing ks with
  | nil => simp
  | cons q qs ih =>
    cases ks with
    | nil => simp [codeN]
    | cons k ks =>
      rw [codeN_cons]
      have hpq : p ≠ q := fun h => hnin (h ▸ List.mem_cons_self)
      exact Nat.Coprime.mul_right
        (Nat.Coprime.pow_right k ((Nat.coprime_primes hp (hqs q List.mem_cons_self)).mpr hpq))
        (ih ks (fun r hr => hqs r (List.mem_cons_of_mem q hr))
          fun h => hnin (List.mem_cons_of_mem q h))

/-- The ring side: `ZMod n ≃+* ZMod (p^k) × ZMod m` for `n = p^k · m` (mathlib's CRT). -/
noncomputable def crtLocal (p : ℕ) (hp : p.Prime) (qs : List ℕ) (k : ℕ) (ks : List ℕ)
    (hqs : ∀ q ∈ qs, q.Prime) (hnin : p ∉ qs) :
    ZMod (codeN (p :: qs) (k :: ks)) ≃+* ZMod (p ^ k) × ZMod (codeN qs ks) :=
  ZMod.chineseRemainder (Nat.Coprime.pow_left k (coprime_codeN p hp qs ks hqs hnin))

theorem padicNorm_p_pow (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    padicNorm p ((p : ℚ) ^ k) = ((p : ℚ) ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p hp.out.one_lt, mul_inv]

/-- The valuation side: `|n|_p = p^{−k}` for `n = p^k · m`, `p ∤ m`. -/
theorem padicNorm_codeN_cons (p : ℕ) [hp : Fact p.Prime] (qs : List ℕ) (k : ℕ) (ks : List ℕ)
    (hqs : ∀ q ∈ qs, q.Prime) (hnin : p ∉ qs) :
    padicNorm p (codeN (p :: qs) (k :: ks) : ℚ) = ((p ^ k : ℕ) : ℚ)⁻¹ := by
  have hndvd : ¬ p ∣ codeN qs ks :=
    (Nat.Prime.coprime_iff_not_dvd hp.out).mp (coprime_codeN p hp.out qs ks hqs hnin)
  rw [codeN_cons, Nat.cast_mul, padicNorm.mul, (padicNorm.nat_eq_one_iff _).mpr hndvd, mul_one,
    Nat.cast_pow, padicNorm_p_pow p k]

/-- Ring side = valuation side: `#ZMod (p^k) = |n|_p⁻¹`. -/
theorem card_local_eq_inv_padicNorm (p : ℕ) [hp : Fact p.Prime] (qs : List ℕ) (k : ℕ)
    (ks : List ℕ) (hqs : ∀ q ∈ qs, q.Prime) (hnin : p ∉ qs) :
    (Nat.card (ZMod (p ^ k)) : ℚ) = (padicNorm p (codeN (p :: qs) (k :: ks) : ℚ))⁻¹ := by
  rw [padicNorm_codeN_cons p qs k ks hqs hnin, inv_inv, Nat.card_zmod]

/-- The per-prime compatibility in mathlib's terms. -/
theorem local_global_mathlib (p : ℕ) [hp : Fact p.Prime] (qs : List ℕ) (k : ℕ) (ks : List ℕ)
    (hqs : ∀ q ∈ qs, q.Prime) (hnin : p ∉ qs) :
    Nonempty (ZMod (codeN (p :: qs) (k :: ks)) ≃+* ZMod (p ^ k) × ZMod (codeN qs ks))
    ∧ padicNorm p (codeN (p :: qs) (k :: ks) : ℚ) = ((p ^ k : ℕ) : ℚ)⁻¹
    ∧ padicValNat p (codeN (p :: qs) (k :: ks)) = k := by
  refine ⟨⟨crtLocal p hp.out qs k ks hqs hnin⟩, padicNorm_codeN_cons p qs k ks hqs hnin, ?_⟩
  have hndvd : ¬ p ∣ codeN qs ks :=
    (Nat.Prime.coprime_iff_not_dvd hp.out).mp (coprime_codeN p hp.out qs ks hqs hnin)
  have hm0 : codeN qs ks ≠ 0 := fun h => hndvd (h ▸ dvd_zero p)
  rw [codeN_cons, padicValNat.mul (pow_ne_zero k hp.out.ne_zero) hm0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hndvd, add_zero]

/-- The global product formula with mathlib's `padicNorm`: `Π_{p ∈ qs} |n|_p = 1/n`. -/
theorem fabs_eq_prod_padicNorm_eq_inv (qs ks : List ℕ) (hqs : ∀ q ∈ qs, q.Prime)
    (hlen : qs.length = ks.length) :
    ∏ p ∈ qs.toFinset, padicNorm p (codeN qs ks : ℚ) = ((codeN qs ks : ℕ) : ℚ)⁻¹ := by
  rw [← fabs_eq_prod_padicNorm qs ks hqs,
    fabs_is_recip _ ks (fun q hq => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      exact ⟨Nat.prime_iff_prime_int.mp (hqs r hr), by exact_mod_cast (hqs r hr).pos⟩)
      (by simpa using hlen), code_natCast]
  push_cast; rfl

end TDLean.Spectral.LocalGlobalCompat
