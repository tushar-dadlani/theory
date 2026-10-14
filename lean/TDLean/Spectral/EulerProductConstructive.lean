/-
  TDLean.Spectral.EulerProductConstructive

  ORACLE: spectral-theory/EulerProductConstructive.v

  WHAT IS PROVED. The Euler product for `ζ(2)` with rational partial products converging (in
  the `cvQ` sense) to the constructive `zeta2c`:
  * `euler_product_constructive`: `∏_{p ≤ N+1 prime} (1 − p^{−2})⁻¹ → zeta2c`
    (`ZfactorQ (primes_upto (N+1))`);
  * `euler_product_trunc`: the same for the truncated factors `Σ_{k<N+1} p^{−2k}`
    (`ZpartialQ (primes_upto (N+1)) (N+1)`).
  Route (as in Rocq): `ZpartialQ ps K` is a sum of `1/m²` over the coded numbers
  `codenats ps K` (`ZpartialQ_as_codes`, via `EulerReindex.euler_reindex`), which are distinct
  (`codenats_nodup`) and positive, so `≤ zeta2c` (`Ptrunc_le_zeta2c`); every `m ≤ N+1` is a
  coded number (`smooth_incl`), so `zpartQ N ≤ ZpartialQ` (`zpartQ_le_Zpartial`); squeeze.
  The full factor: `ZpartialQ ps K = ZfactorQ ps · ∏(1 − p^{−2K})` (`Zpartial_factored`,
  `psum_efac`), `ZpartialQ ps K → ZfactorQ ps` as `K → ∞` (`Zpartial_cv_Zfactor`), hence
  `ZfactorQ ps ≤ zeta2c` for distinct primes (`ZfactorQ_le_zeta2c`). The Rocq rate
  bookkeeping (`one_minus_prod_le_sum`, `quarter_pow_le`, `ZfactorQ_bound`,
  `modulus_bound`, …) is ported as stated. All 34 Rocq results are ported.

  TRANSCRIPTION. `Q` ↦ `ℚ` (`==` ↦ `=`), `1 # p` ↦ `1 / (p : ℕ+)`, `inject_Q` ↦ the cast
  `ℚ → ℝ`, `CReal` ↦ `ℝ`, `cvQ` is `CRealCv.cvQ` (`= Tendsto` of the casts,
  `CRealCv.cvQ_iff_tendsto`); Rocq `prime` on `Z` is `PrimeFactorizationN.ZPrime`, `Forall P l`
  is `∀ x ∈ l, P x`, `seq 1 (S N)` is `List.range' 1 (N + 1)`; `inject_Z (Z.of_nat (S K))` is
  `((K + 1 : ℕ) : ℚ)`. `qpow`, `qsum`, `qprod`, `psum`, `gstates` are `PrimonGas`'s, `fug`
  `EulerReindex`'s, `primes_upto`, `code` the repository's.

  IDENTIFICATIONS. `ZfactorQ ps` cast to ℝ is `EulerProductR.Zfactor` of `p ↦ p^{−2}`
  (`ZfactorQ_cast`), so on `primes_upto B` it is mathlib's Euler product
  `∏_{p ∈ Nat.primesBelow (B+1)} (1 − p^{−2})⁻¹` (`ZfactorQ_primes_upto_eq`). The sequence of
  `euler_product_constructive` is therefore literally wave 6's
  `EulerProductZeta.euler_product_zeta2_pi` sequence, and `zeta2c = π²/6`
  (`ZetaMasterConstructive.zeta2c_eq_pi_sq_div_six`), so the limit is `π²/6`
  (`euler_product_constructive_pi`; cross-checked against wave 6's independent proof in
  `euler_product_constructive_pi'`). Wave 5's `PrimorialZeta.EP_nthPrime_tendsto` is the same
  product indexed by the `n`-th prime.

  AXIOM ASYMMETRY (LEDGER.md §2). Rocq states this over the constructive `CReal` and
  `Print Assumptions euler_product_constructive` is "Closed under the global context". **The
  Rocq result is strictly stronger on axioms.** Here `CReal ↦ ℝ` and every result reports
  `[propext, Classical.choice, Quot.sound]`; the Lean port adds the identification of the
  limit, not axiom strength.

  FINDINGS. All true as stated, nothing vacuous. `Zpartial_cv_Zfactor` is proved here through
  `Tendsto` (geometric decay of each `p^{−2K}`), not through the Rocq modulus; its Rocq rate
  lemmas are ported separately and are true. Nothing about ζ's zeros.
-/
import TDLean.Spectral.EulerProductZeta
import TDLean.Spectral.ZetaMasterConstructive
import TDLean.Spectral.MobiusReciprocal

namespace TDLean.Spectral.EulerProductConstructive

open Filter Topology TDLean.Spectral.PrimonGas TDLean.Spectral.PrimeFactorizationN
  TDLean.Spectral.PrimeFactorizationExists TDLean.Spectral.EulerReindex
  TDLean.Spectral.EulerProductZeta TDLean.Spectral.CRealCv TDLean.Spectral.ZetaConstructive
  TDLean.Spectral.ZetaSquareConstructive TDLean.Spectral.ZetaMasterConstructive

/-! ## ℚ list helpers -/

/-- ORACLE: spectral-theory/EulerProductConstructive.v : qprod_map_ext_in. -/
theorem qprod_map_ext_in {A : Type*} (f g : A → ℚ) (l : List A) (H : ∀ a ∈ l, f a = g a) :
    qprod (l.map f) = qprod (l.map g) := by
  rw [List.map_congr_left H]

/-- ORACLE: spectral-theory/EulerProductConstructive.v : qprod_nonneg. -/
theorem qprod_nonneg (l : List ℚ) (H : ∀ x ∈ l, 0 ≤ x) : 0 ≤ qprod l := by
  rw [qprod_eq_prod]; exact List.prod_nonneg H

/-- ORACLE: spectral-theory/EulerProductConstructive.v : qprod_le_1. -/
theorem qprod_le_1 (l : List ℚ) (H : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) : qprod l ≤ 1 := by
  induction l with
  | nil => simp [qprod]
  | cons a l ih =>
    have ha := H a (by simp)
    have hl := ih fun x hx => H x (by simp [hx])
    have hl0 := qprod_nonneg l fun x hx => (H x (by simp [hx])).1
    simp only [qprod]
    nlinarith

/-- ORACLE: spectral-theory/EulerProductConstructive.v : qpow_bounds. -/
theorem qpow_bounds (x : ℚ) (K : ℕ) (hx : 0 ≤ x ∧ x ≤ 1) : 0 ≤ qpow x K ∧ qpow x K ≤ 1 := by
  rw [qpow_eq_pow]; exact ⟨pow_nonneg hx.1 K, pow_le_one₀ hx.1 hx.2⟩

/-! ## Part A — the ℚ Euler-factor algebra -/

/-- ORACLE (definition): spectral-theory/EulerProductConstructive.v : efacQ.
The Euler factor `(1 − p^{−2})⁻¹`. -/
def efacQ (p : ℤ) : ℚ := (1 - fug p)⁻¹

/-- ORACLE (definition): spectral-theory/EulerProductConstructive.v : ZfactorQ. -/
def ZfactorQ (ps : List ℤ) : ℚ := qprod (ps.map efacQ)

/-- ORACLE (definition): spectral-theory/EulerProductConstructive.v : ZpartialQ.
The truncated factors `Σ_{k<K} p^{−2k}`, multiplied. -/
def ZpartialQ (ps : List ℤ) (K : ℕ) : ℚ := qprod (ps.map fun p => psum (fug p) K)

theorem fug_eq (p : ℤ) : fug p = ((p : ℚ) ^ 2)⁻¹ := by rw [fug, qpow_eq_pow]

/-- ORACLE: spectral-theory/EulerProductConstructive.v : fug_pos. -/
theorem fug_pos (p : ℤ) (hp : ZPrime p) : 0 < fug p := by
  have : (0 : ℚ) < p := by exact_mod_cast hp.2
  rw [fug_eq]; positivity

/-- ORACLE: spectral-theory/EulerProductConstructive.v : fug_le. -/
theorem fug_le (p : ℤ) (hp : ZPrime p) : fug p ≤ 1 / 4 := by
  have h2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.one_lt
  rw [fug_eq]
  calc ((p : ℚ) ^ 2)⁻¹ ≤ ((2 : ℚ) ^ 2)⁻¹ :=
        inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) h2 2)
    _ = 1 / 4 := by norm_num

/-- ORACLE: spectral-theory/EulerProductConstructive.v : fug_lt1. -/
theorem fug_lt1 (p : ℤ) (hp : ZPrime p) : fug p < 1 := by
  linarith [fug_le p hp]

/-- ORACLE: spectral-theory/EulerProductConstructive.v : efacQ_pos. -/
theorem efacQ_pos (p : ℤ) (hp : ZPrime p) : 0 < efacQ p := by
  rw [efacQ]; exact inv_pos.2 (by linarith [fug_lt1 p hp])

/-- ORACLE: spectral-theory/EulerProductConstructive.v : efacQ_le2. -/
theorem efacQ_le2 (p : ℤ) (hp : ZPrime p) : efacQ p ≤ 2 := by
  have := fug_le p hp
  rw [efacQ, inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- ORACLE: spectral-theory/EulerProductConstructive.v : psum_efac.
`Σ_{k<K} x^k = (1 − x)⁻¹ (1 − x^K)` at `x = p^{−2}`. -/
theorem psum_efac (p : ℤ) (K : ℕ) (hp : ZPrime p) :
    psum (fug p) K = efacQ p * (1 - qpow (fug p) K) := by
  have hne : 1 - fug p ≠ 0 := by linarith [fug_lt1 p hp]
  rw [efacQ, ← geom_closed, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- ORACLE: spectral-theory/EulerProductConstructive.v : Zpartial_factored. -/
theorem Zpartial_factored (ps : List ℤ) (K : ℕ) (hps : ∀ p ∈ ps, ZPrime p) :
    ZpartialQ ps K = ZfactorQ ps * qprod (ps.map fun p => 1 - qpow (fug p) K) := by
  rw [ZpartialQ, ZfactorQ, qprod_map_ext_in _ (fun p => efacQ p * (1 - qpow (fug p) K)) ps
    fun a ha => psum_efac a K (hps a ha)]
  simp only [qprod_eq_prod, List.prod_map_mul]

/-- ORACLE: spectral-theory/EulerProductConstructive.v : ZfactorQ_nonneg. -/
theorem ZfactorQ_nonneg (ps : List ℤ) (hps : ∀ p ∈ ps, ZPrime p) : 0 ≤ ZfactorQ ps := by
  refine qprod_nonneg _ fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact (efacQ_pos p (hps p hp)).le

theorem one_sub_bounds (p : ℤ) (K : ℕ) (hp : ZPrime p) :
    0 ≤ 1 - qpow (fug p) K ∧ 1 - qpow (fug p) K ≤ 1 := by
  have := qpow_bounds (fug p) K ⟨(fug_pos p hp).le, (fug_lt1 p hp).le⟩
  constructor <;> linarith

/-- ORACLE: spectral-theory/EulerProductConstructive.v : ZpartialQ_le_ZfactorQ. -/
theorem ZpartialQ_le_ZfactorQ (ps : List ℤ) (K : ℕ) (hps : ∀ p ∈ ps, ZPrime p) :
    ZpartialQ ps K ≤ ZfactorQ ps := by
  rw [Zpartial_factored ps K hps]
  refine mul_le_of_le_one_right (ZfactorQ_nonneg ps hps) (qprod_le_1 _ fun x hx => ?_)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact one_sub_bounds p K (hps p hp)

/-! ## Part B — the finite product as a sum over codes -/

/-- ORACLE (definition): spectral-theory/EulerProductConstructive.v : codenats. -/
def codenats (ps : List ℤ) (K : ℕ) : List ℕ :=
  (gstates (ps.map fug) K).map fun ks => (code ps ks).toNat

/-- ORACLE: spectral-theory/EulerProductConstructive.v : prime_Forall_1. -/
theorem prime_Forall_1 (ps : List ℤ) (hps : ∀ p ∈ ps, ZPrime p) : ∀ p ∈ ps, 1 ≤ p :=
  fun p hp => (hps p hp).one_lt.le

/-- ORACLE: spectral-theory/EulerProductConstructive.v : qw_code. -/
theorem qw_code (ps : List ℤ) (ks : List ℕ) (hps : ∀ p ∈ ps, ZPrime p) :
    (qpow ((code ps ks : ℤ) : ℚ) 2)⁻¹ = qw (code ps ks).toNat := by
  have hge := code_ge_1 ps ks (prime_Forall_1 ps hps)
  have hc : (((code ps ks).toNat : ℕ) : ℚ) = ((code ps ks : ℤ) : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  rw [qw, qN, hc, qpow_eq_pow, sq]

/-- ORACLE: spectral-theory/EulerProductConstructive.v : ZpartialQ_as_codes. -/
theorem ZpartialQ_as_codes (ps : List ℤ) (K : ℕ) (hps : ∀ p ∈ ps, ZPrime p) :
    ZpartialQ ps K = qsum ((codenats ps K).map qw) := by
  rw [ZpartialQ, euler_reindex, codenats, List.map_map]
  exact qsum_map_ext _ _ _ fun ks => qw_code ps ks hps

/-- ORACLE: spectral-theory/EulerProductConstructive.v : codenats_nodup. -/
theorem codenats_nodup (ps : List ℤ) (K : ℕ) (hps : ∀ p ∈ ps, ZPrime p) (hnd : ps.Nodup) :
    (codenats ps K).Nodup := by
  refine (nodup_gstates _ K).map_on fun ks hks ks' hks' h => ?_
  refine codes_distinct ps K hps hnd ks ks' hks hks' ?_
  have := code_ge_1 ps ks (prime_Forall_1 ps hps)
  have := code_ge_1 ps ks' (prime_Forall_1 ps hps)
  simp only at h
  omega

/-- ORACLE: spectral-theory/EulerProductConstructive.v : codenats_pos. -/
theorem codenats_pos (ps : List ℤ) (K m : ℕ) (hps : ∀ p ∈ ps, ZPrime p)
    (hm : m ∈ codenats ps K) : 1 ≤ m := by
  obtain ⟨ks, _, rfl⟩ := List.mem_map.1 hm
  have := code_ge_1 ps ks (prime_Forall_1 ps hps)
  omega

/-! ## Part C — the two bounds -/

/-- ORACLE: spectral-theory/EulerProductConstructive.v : Ptrunc_le_zeta2c.
Every truncated finite Euler product (distinct primes) is `≤ ζ(2)`. -/
theorem Ptrunc_le_zeta2c (ps : List ℤ) (K : ℕ) (hps : ∀ p ∈ ps, ZPrime p) (hnd : ps.Nodup) :
    ((ZpartialQ ps K : ℚ) : ℝ) ≤ zeta2c := by
  rw [ZpartialQ_as_codes ps K hps]
  exact recip_sq_le_zeta2c _ (codenats_nodup ps K hps hnd)
    fun m hm => codenats_pos ps K m hps hm

/-- ORACLE: spectral-theory/EulerProductConstructive.v : smooth_incl.
Every `1 ≤ m ≤ N+1` is a coded number over the primes `≤ N+1` with exponents `< N+1`. -/
theorem smooth_incl (N : ℕ) :
    List.range' 1 (N + 1) ⊆ codenats (primes_upto (N + 1)) (N + 1) := by
  intro m hm
  rw [List.mem_range'_1] at hm
  set ps := primes_upto (N + 1)
  have hpr : ∀ p ∈ ps, ZPrime p := primes_upto_Forall _
  have hnd : ps.Nodup := primes_upto_nodup _
  have hpr2 : ∀ p ∈ ps, 2 ≤ p := fun p hp => (hpr p hp).one_lt
  have hsm : ∀ q, ZPrime q → q ∣ (m : ℤ) → q ∈ ps := fun q hq hd =>
    small_smooth N m hm.1 (by omega) q hq hd
  obtain ⟨ks, hlen, hcode⟩ := code_surj ps hpr hnd m (by omega) hsm
  have hb : ∀ e ∈ ks, e < N + 1 := by
    intro e he
    have hpow := entry_pow_le_code ps ks hpr2 hlen e he
    rw [hcode] at hpow
    have h2 : 2 ^ e ≤ m := by exact_mod_cast hpow
    have := nat_lt_pow2 e
    omega
  refine List.mem_map.2 ⟨ks, gstates_complete _ _ ks (by simp [hlen]) hb, ?_⟩
  rw [hcode]; simp

/-- ORACLE: spectral-theory/EulerProductConstructive.v : zpartQ_le_Zpartial. -/
theorem zpartQ_le_Zpartial (N : ℕ) : zpartQ N ≤ ZpartialQ (primes_upto (N + 1)) (N + 1) := by
  rw [← SMQ_eq_zpartQ, SMQ, ZpartialQ_as_codes _ _ (primes_upto_Forall _)]
  exact qsum_incl_le_qw _ _ List.nodup_range' (smooth_incl N)

/-! ## Part D — the truncated Euler product converges to ζ(2) -/

/-- ORACLE: spectral-theory/EulerProductConstructive.v : euler_product_trunc. -/
theorem euler_product_trunc :
    cvQ (fun N => ZpartialQ (primes_upto (N + 1)) (N + 1)) zeta2c :=
  cvQ_squeeze_const_upper zpartQ _ zeta2c zeta2c_cv zpartQ_le_Zpartial fun _ =>
    Ptrunc_le_zeta2c _ _ (primes_upto_Forall _) (primes_upto_nodup _)

/-! ## Part E — the full Euler factor -/

/-- ORACLE: spectral-theory/EulerProductConstructive.v : qpow_nonneg. -/
theorem qpow_nonneg (x : ℚ) (K : ℕ) (hx : 0 ≤ x) : 0 ≤ qpow x K := by
  rw [qpow_eq_pow]; exact pow_nonneg hx K

/-- ORACLE: spectral-theory/EulerProductConstructive.v : qpow_le_base. -/
theorem qpow_le_base (x y : ℚ) (K : ℕ) (hx : 0 ≤ x) (hxy : x ≤ y) : qpow x K ≤ qpow y K := by
  rw [qpow_eq_pow, qpow_eq_pow]; exact pow_le_pow_left₀ hx hxy K

/-- ORACLE: spectral-theory/EulerProductConstructive.v : qsum_map_le. -/
theorem qsum_map_le {A : Type*} (f g : A → ℚ) (l : List A) (H : ∀ a ∈ l, f a ≤ g a) :
    qsum (l.map f) ≤ qsum (l.map g) := by
  rw [qsum_eq_sum, qsum_eq_sum]; exact List.sum_le_sum H

/-- ORACLE: spectral-theory/EulerProductConstructive.v : one_minus_prod_le_sum.
`0 ≤ 1 − ∏(1 − xᵢ) ≤ Σ xᵢ` for `xᵢ ∈ [0, 1]`. -/
theorem one_minus_prod_le_sum (l : List ℚ) (H : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) :
    0 ≤ 1 - qprod (l.map fun x => 1 - x) ∧ 1 - qprod (l.map fun x => 1 - x) ≤ qsum l := by
  induction l with
  | nil => simp [qprod, qsum]
  | cons a l ih =>
    have ha := H a (by simp)
    have hrec := ih fun x hx => H x (by simp [hx])
    have hp0 : 0 ≤ qprod (l.map fun x => 1 - x) := qprod_nonneg _ fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      linarith [(H z (by simp [hz])).2]
    simp only [List.map_cons, qprod, qsum]
    constructor <;> nlinarith

/-- ORACLE: spectral-theory/EulerProductConstructive.v : quarter_pow_le.
`(1/4)^K ≤ 1/(K+1)`. -/
theorem quarter_pow_le (K : ℕ) : qpow (1 / 4) K ≤ ((K + 1 : ℕ) : ℚ)⁻¹ := by
  rw [qpow_eq_pow, div_pow, one_pow, one_div]
  refine inv_anti₀ (by positivity) ?_
  have h1 : K + 1 ≤ 4 ^ K := by
    have := Nat.lt_two_pow_self (n := K)
    have : 2 ^ K ≤ 4 ^ K := Nat.pow_le_pow_left (by norm_num) K
    omega
  exact_mod_cast h1

/-- ORACLE: spectral-theory/EulerProductConstructive.v : qN_mult. -/
theorem qN_mult (a b : ℕ) : qN (a * b) = qN a * qN b := by
  simp [qN]

/-- ORACLE: spectral-theory/EulerProductConstructive.v : ZfactorQ_bound.
`∏_{p∈ps} (1 − p^{−2})⁻¹ ≤ 2^{|ps|}`. -/
theorem ZfactorQ_bound (ps : List ℤ) (hps : ∀ p ∈ ps, ZPrime p) :
    ZfactorQ ps ≤ qN (2 ^ ps.length) := by
  induction ps with
  | nil => simp [ZfactorQ, qprod, qN]
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hps' : ∀ q ∈ ps, ZPrime q := fun q hq => hps q (by simp [hq])
    have h0 := ZfactorQ_nonneg ps hps'
    have hI := ih hps'
    have he0 := (efacQ_pos p hp).le
    have he2 := efacQ_le2 p hp
    simp only [ZfactorQ, List.map_cons, qprod, List.length_cons] at h0 hI ⊢
    rw [pow_succ, qN_mult, show qN 2 = 2 by simp [qN]]
    nlinarith

/-- ORACLE: spectral-theory/EulerProductConstructive.v : modulus_bound.
If `Cn · p ≤ K` then `Cn/(K+1) ≤ 1/p`. -/
theorem modulus_bound (Cn K : ℕ) (p : ℕ+) (hK : Cn * (p : ℕ) ≤ K) :
    qN Cn * ((K + 1 : ℕ) : ℚ)⁻¹ ≤ 1 / (p : ℚ) := by
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), qN, one_mul]
  exact_mod_cast (show Cn * (p : ℕ) ≤ K + 1 by omega)

theorem tendsto_prod_one_sub (ps : List ℤ) (hps : ∀ p ∈ ps, ZPrime p) :
    Tendsto (fun K => qprod (ps.map fun p => 1 - qpow (fug p) K)) atTop (𝓝 1) := by
  induction ps with
  | nil => simp [qprod]
  | cons p ps ih =>
    have hp := hps p (by simp)
    have h1 : Tendsto (fun K => 1 - qpow (fug p) K) atTop (𝓝 (1 - 0)) := by
      simp only [qpow_eq_pow]
      exact tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one
        (fug_pos p hp).le (fug_lt1 p hp))
    have h2 := ih fun q hq => hps q (by simp [hq])
    simpa [qprod] using h1.mul h2

/-- ORACLE: spectral-theory/EulerProductConstructive.v : Zpartial_cv_Zfactor.
For fixed primes, the truncated product converges to the full one as `K → ∞`. -/
theorem Zpartial_cv_Zfactor (ps : List ℤ) (hps : ∀ p ∈ ps, ZPrime p) :
    cvQ (fun K => ZpartialQ ps K) ((ZfactorQ ps : ℚ) : ℝ) := by
  rw [cvQ_iff_tendsto]
  have h := (tendsto_prod_one_sub ps hps).const_mul (ZfactorQ ps)
  rw [mul_one] at h
  have h' := (Rat.continuous_coe_real.tendsto _).comp h
  refine h'.congr fun K => ?_
  simp [Zpartial_factored ps K hps]

/-- ORACLE: spectral-theory/EulerProductConstructive.v : ZfactorQ_le_zeta2c.
`∏_{p∈ps} (1 − p^{−2})⁻¹ ≤ ζ(2)` for distinct primes. -/
theorem ZfactorQ_le_zeta2c (ps : List ℤ) (hps : ∀ p ∈ ps, ZPrime p) (hnd : ps.Nodup) :
    ((ZfactorQ ps : ℚ) : ℝ) ≤ zeta2c :=
  cvQ_le_const _ _ _ (Zpartial_cv_Zfactor ps hps) fun K => Ptrunc_le_zeta2c ps K hps hnd

/-- ORACLE: spectral-theory/EulerProductConstructive.v : zpartQ_le_ZfactorQ_primes. -/
theorem zpartQ_le_ZfactorQ_primes (N : ℕ) : zpartQ N ≤ ZfactorQ (primes_upto (N + 1)) :=
  (zpartQ_le_Zpartial N).trans (ZpartialQ_le_ZfactorQ _ _ (primes_upto_Forall _))

/-- ORACLE: spectral-theory/EulerProductConstructive.v : euler_product_constructive.
The Euler product `∏_{p ≤ N+1} (1 − p^{−2})⁻¹ → ζ(2)` (over ℝ here; over `CReal` in Rocq). -/
theorem euler_product_constructive :
    cvQ (fun N => ZfactorQ (primes_upto (N + 1))) zeta2c :=
  cvQ_squeeze_const_upper zpartQ _ zeta2c zeta2c_cv zpartQ_le_ZfactorQ_primes fun _ =>
    ZfactorQ_le_zeta2c _ (primes_upto_Forall _) (primes_upto_nodup _)

/-! ## Identifications -/

/-- `ZfactorQ` cast to ℝ is the real Euler factor product of `EulerProductR`. -/
theorem ZfactorQ_cast (ps : List ℤ) :
    ((ZfactorQ ps : ℚ) : ℝ) = EulerProductR.Zfactor (ps.map fun p : ℤ => ((p : ℝ) ^ 2)⁻¹) := by
  induction ps with
  | nil => simp [ZfactorQ, qprod, EulerProductR.Zfactor]
  | cons p ps ih =>
    simp only [ZfactorQ, EulerProductR.Zfactor, List.map_cons, qprod, List.prod_cons,
      Rat.cast_mul] at ih ⊢
    rw [ih, efacQ, fug_eq]
    push_cast; rfl

/-- On `primes_upto B` it is mathlib's Euler product over `Nat.primesBelow (B + 1)`. -/
theorem ZfactorQ_primes_upto_eq (B : ℕ) :
    ((ZfactorQ (primes_upto B) : ℚ) : ℝ)
      = ∏ p ∈ Nat.primesBelow (B + 1), (1 - PrimorialZeta.invSq p)⁻¹ := by
  rw [ZfactorQ_cast, Zfactor_primes_upto_eq]

/-- The limit is `π²/6` (through `zeta2c = π²/6`). -/
theorem euler_product_constructive_pi :
    Tendsto (fun N => ((ZfactorQ (primes_upto (N + 1)) : ℚ) : ℝ)) atTop
      (𝓝 (Real.pi ^ 2 / 6)) := by
  rw [← zeta2c_eq_pi_sq_div_six, ← cvQ_iff_tendsto]
  exact euler_product_constructive

/-- The same, from wave 6's independent real-variable proof
(`EulerProductZeta.euler_product_zeta2_pi`): the sequences coincide. -/
theorem euler_product_constructive_pi' :
    Tendsto (fun N => ((ZfactorQ (primes_upto (N + 1)) : ℚ) : ℝ)) atTop
      (𝓝 (Real.pi ^ 2 / 6)) := by
  simp only [ZfactorQ_cast]
  exact euler_product_zeta2_pi

end TDLean.Spectral.EulerProductConstructive
