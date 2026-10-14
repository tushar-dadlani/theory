/-
  TDLean.Spectral.ArakelovDegree

  ORACLE: spectral-theory/ArakelovDegree.v

  WHAT THE ROCQ FILE DEFINES AND PROVES. For a list `ps` of integers and exponent lists
  `ea`, `eb`, with `a = code ps ea`, `b = code ps eb` (PrimeFactorizationN's
  `code ps ks = ∏ psᵢ ^ ksᵢ`):
    `deg_inf ps ea eb = ln a − ln b`,
    `deg_fin ps ea eb = logsum ps eb − logsum ps ea`, `logsum ps ks = Σᵢ ksᵢ · ln psᵢ`,
    `arith_deg = deg_inf + deg_fin`,
  and `arith_deg_zero`: if every `psᵢ` is prime and the lengths match, `arith_deg = 0`. The
  proof is `ln_code : ln (code ps ks) = logsum ps ks` (log of a product is the sum of logs),
  with `IZR_pos`, `code_pos`, `ln_pow_p` as lemmas. All 5 results ported (Rocq names kept).

  WHAT "DEGREE" MEANS HERE. `arith_deg` is a real number built from two lists of exponents;
  no divisor, curve or compactified `Spec ℤ` is formalised in the Rocq file. The reading
  "Arakelov degree of the principal divisor of `x = a/b`" is made exact here:
  * `deg_inf_eq_log_abs`: `deg_inf = log |x|_∞` with `x = a / b ∈ ℚ`;
  * `deg_fin_eq_sum_padicNorm`: `deg_fin = Σ_{p ∈ T} log |x|_p` (mathlib's `padicNorm`), for
    any finite set `T` of primes containing the `psᵢ` (so every place where `|x|_p ≠ 1`);
  * the product formula itself, for every `x ∈ ℚˣ` (`product_formula_log`):
    `log |x| + Σ_{p ∈ T} log (padicNorm p x) = 0` for every finite set of primes `T`
    containing the primes of `x.num` and `x.den`; multiplicatively `|x| · ∏_{p∈T} |x|_p = 1`
    (`product_formula`). mathlib has no product formula for `ℚ`; it is proved here from
    `Real.log_nat_eq_sum_factorization` and `padicNorm.eq_zpow_of_nonzero`.
  Ported over ℕ-primes `qs` with `ps = qs.map (↑)` (`PrimeFactorizationN.code_natCast`).

  TRANSCRIPTION. Rocq `ln` is `Real.log` on positive arguments (`CoqReals.ln_of_pos`); every
  argument of `ln` in these definitions is positive under the hypotheses (`code_pos`,
  primes are positive), so the definitions use `Real.log`. `Forall prime ps` is
  `∀ p ∈ ps, ZPrime p` (PrimeFactorizationN), `combine` is `List.zip`.

  FINDINGS. All statements true and correctly stated. `arith_deg_zero` uses neither
  primality nor distinctness, only `0 < psᵢ` (`arith_deg_zero_of_pos`): the identity is
  `log ∏ = Σ log`, not unique factorization (the header's "log of the unique factorization"
  overstates it). The per-place reading `log |x|_{pᵢ} = (ebᵢ − eaᵢ) log pᵢ` additionally needs
  the `psᵢ` distinct (`log_padicNorm_codeN`); the sum-level identifications above do not.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PrimeFactorizationN
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Padics.PadicNorm

namespace TDLean.Spectral.ArakelovDegree

open TDLean.Spectral.PrimeFactorizationN Finset

/-- ORACLE: spectral-theory/ArakelovDegree.v : IZR_pos. -/
theorem IZR_pos (z : ℤ) (hz : 0 < z) : (0 : ℝ) < z := by exact_mod_cast hz

/-- ORACLE: spectral-theory/ArakelovDegree.v : code_pos. Only positivity of the `psᵢ` is used. -/
theorem code_pos (ps : List ℤ) (ks : List ℕ) (hps : ∀ p ∈ ps, 0 < p) : 0 < code ps ks := by
  induction ps generalizing ks with
  | nil => simp
  | cons p ps ih => cases ks with
    | nil => simp [code]
    | cons k ks =>
      rw [code_cons]
      exact mul_pos (pow_pos (hps p (by simp)) k) (ih ks fun q hq => hps q (by simp [hq]))

/-- ORACLE: spectral-theory/ArakelovDegree.v : ln_pow_p. -/
theorem ln_pow_p (p : ℤ) (k : ℕ) (_hp : 0 < p) :
    Real.log (((p ^ k : ℤ) : ℝ)) = (k : ℝ) * Real.log p := by
  rw [Int.cast_pow, Real.log_pow]

/-- ORACLE: spectral-theory/ArakelovDegree.v : logsum. `Σᵢ ksᵢ · log psᵢ` over the paired lists. -/
noncomputable def logsum (ps : List ℤ) (ks : List ℕ) : ℝ :=
  ((ps.zip ks).map fun pk => (pk.2 : ℝ) * Real.log pk.1).sum

/-- `ln_code` with only positivity (no primality, duplicates allowed, lengths arbitrary). -/
theorem ln_code_of_pos (ps : List ℤ) (ks : List ℕ) (hps : ∀ p ∈ ps, 0 < p) :
    Real.log (code ps ks) = logsum ps ks := by
  induction ps generalizing ks with
  | nil => simp [logsum]
  | cons p ps ih => cases ks with
    | nil => simp [logsum]
    | cons k ks =>
      have hp := hps p (by simp)
      have hps' : ∀ q ∈ ps, 0 < q := fun q hq => hps q (by simp [hq])
      have h1 : (0 : ℝ) < ((p ^ k : ℤ) : ℝ) := by exact_mod_cast pow_pos hp k
      have h2 : (0 : ℝ) < (code ps ks : ℝ) := by exact_mod_cast code_pos ps ks hps'
      rw [code_cons, Int.cast_mul, Real.log_mul h1.ne' h2.ne', ln_pow_p p k hp, ih ks hps']
      simp [logsum]

/-- ORACLE: spectral-theory/ArakelovDegree.v : ln_code. -/
theorem ln_code (ps : List ℤ) (ks : List ℕ) (hps : ∀ p ∈ ps, ZPrime p)
    (_hlen : ps.length = ks.length) : Real.log (code ps ks) = logsum ps ks :=
  ln_code_of_pos ps ks fun p hp => (hps p hp).2

/-- ORACLE: spectral-theory/ArakelovDegree.v : deg_inf. `log a − log b`. -/
noncomputable def deg_inf (ps : List ℤ) (ea eb : List ℕ) : ℝ :=
  Real.log (code ps ea) - Real.log (code ps eb)

/-- ORACLE: spectral-theory/ArakelovDegree.v : deg_fin. `logsum eb − logsum ea`. -/
noncomputable def deg_fin (ps : List ℤ) (ea eb : List ℕ) : ℝ :=
  logsum ps eb - logsum ps ea

/-- ORACLE: spectral-theory/ArakelovDegree.v : arith_deg. -/
noncomputable def arith_deg (ps : List ℤ) (ea eb : List ℕ) : ℝ :=
  deg_inf ps ea eb + deg_fin ps ea eb

/-- Honest form: `arith_deg = 0` needs only `0 < psᵢ`. -/
theorem arith_deg_zero_of_pos (ps : List ℤ) (ea eb : List ℕ) (hps : ∀ p ∈ ps, 0 < p) :
    arith_deg ps ea eb = 0 := by
  unfold arith_deg deg_inf deg_fin
  rw [ln_code_of_pos ps ea hps, ln_code_of_pos ps eb hps]; ring

/-- ORACLE: spectral-theory/ArakelovDegree.v : arith_deg_zero. -/
theorem arith_deg_zero (ps : List ℤ) (ea eb : List ℕ) (hps : ∀ p ∈ ps, ZPrime p)
    (_hla : ps.length = ea.length) (_hlb : ps.length = eb.length) :
    arith_deg ps ea eb = 0 :=
  arith_deg_zero_of_pos ps ea eb fun p hp => (hps p hp).2

/-! ## The product formula for `ℚ`, with mathlib's `padicNorm` -/

/-- `log |n|_p = −v_p(n) log p` for `n ≠ 0`. -/
theorem log_padicNorm_nat {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    Real.log ((padicNorm p (n : ℚ) : ℚ) : ℝ) = -((n.factorization p : ℝ) * Real.log p) := by
  haveI := Fact.mk hp
  have hv : ((padicValRat p (n : ℚ) : ℤ) : ℝ) = (padicValNat p n : ℝ) := by
    rw [padicValRat.of_nat]; rfl
  rw [padicNorm.eq_zpow_of_nonzero (Nat.cast_ne_zero.2 hn), Rat.cast_zpow, Rat.cast_natCast,
    Real.log_zpow, Nat.factorization_def n hp, Int.cast_neg, hv]
  ring

/-- `log n = Σ_{p ∈ T} v_p(n) log p` for any finite `T` containing the prime factors of `n`. -/
theorem log_nat_eq_sum (n : ℕ) (T : Finset ℕ) (hT : n.primeFactors ⊆ T) :
    Real.log n = ∑ p ∈ T, (n.factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  exact Finsupp.sum_of_support_subset _ (by rwa [Nat.support_factorization]) _
    (fun _ _ => by simp)

/-- The product formula for `a / b` with `a, b` positive naturals, in log form. -/
theorem product_formula_nat (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) (haT : a.primeFactors ⊆ T) (hbT : b.primeFactors ⊆ T) :
    Real.log (((a : ℚ) / b : ℚ) : ℝ)
      + ∑ p ∈ T, Real.log ((padicNorm p ((a : ℚ) / b) : ℚ) : ℝ) = 0 := by
  have hterm : ∀ p ∈ T, Real.log ((padicNorm p ((a : ℚ) / b) : ℚ) : ℝ)
      = -((a.factorization p : ℝ) * Real.log p) + (b.factorization p : ℝ) * Real.log p := by
    intro p hpT
    have hp := hT p hpT
    haveI := Fact.mk hp
    have hna : padicNorm p (a : ℚ) ≠ 0 := padicNorm.nonzero (Nat.cast_ne_zero.2 ha)
    have hnb : padicNorm p (b : ℚ) ≠ 0 := padicNorm.nonzero (Nat.cast_ne_zero.2 hb)
    rw [padicNorm.div, Rat.cast_div, Real.log_div (Rat.cast_ne_zero.2 hna)
      (Rat.cast_ne_zero.2 hnb), log_padicNorm_nat hp ha, log_padicNorm_nat hp hb]
    ring
  rw [sum_congr rfl hterm, sum_add_distrib, sum_neg_distrib, ← log_nat_eq_sum a T haT,
    ← log_nat_eq_sum b T hbT, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    Real.log_div (Nat.cast_ne_zero.2 ha) (Nat.cast_ne_zero.2 hb)]
  ring

/-- The product formula for `ℚˣ`, additive form: `log |x|_∞ + Σ_{p ∈ T} log |x|_p = 0` for every
finite set `T` of primes containing the primes of `x.num` and `x.den`. -/
theorem product_formula_log (x : ℚ) (hx : x ≠ 0) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (hnum : x.num.natAbs.primeFactors ⊆ T) (hden : x.den.primeFactors ⊆ T) :
    Real.log |(x : ℝ)| + ∑ p ∈ T, Real.log ((padicNorm p x : ℚ) : ℝ) = 0 := by
  have habs : |x| = (x.num.natAbs : ℚ) / x.den := by
    conv_lhs => rw [← Rat.num_div_den x]
    rw [abs_div, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]
  have hnorm : ∀ p, padicNorm p x = padicNorm p |x| := by
    intro p; rcases abs_choice x with h | h <;> rw [h]; rw [padicNorm.neg]
  have hn : x.num.natAbs ≠ 0 := by simpa using hx
  have h := product_formula_nat _ _ hn x.den_ne_zero T hT hnum hden
  rw [← habs] at h
  rw [← Rat.cast_abs]
  simpa only [hnorm] using h

/-- The product formula, multiplicative form: `|x| · ∏_{p ∈ T} |x|_p = 1`. -/
theorem product_formula (x : ℚ) (hx : x ≠ 0) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (hnum : x.num.natAbs.primeFactors ⊆ T) (hden : x.den.primeFactors ⊆ T) :
    |x| * ∏ p ∈ T, padicNorm p x = 1 := by
  have hpos : ∀ p ∈ T, (0 : ℝ) < ((padicNorm p x : ℚ) : ℝ) := fun p hp => by
    haveI := Fact.mk (hT p hp)
    exact_mod_cast lt_of_le_of_ne (padicNorm.nonneg x) (padicNorm.nonzero hx).symm
  have hax : (0 : ℝ) < |(x : ℝ)| := abs_pos.2 (Rat.cast_ne_zero.2 hx)
  have hprod : (0 : ℝ) < ∏ p ∈ T, ((padicNorm p x : ℚ) : ℝ) := prod_pos hpos
  have h := product_formula_log x hx T hT hnum hden
  rw [← Real.log_prod (fun p hp => (hpos p hp).ne'), ← Real.log_mul hax.ne' hprod.ne'] at h
  have h1 := Real.eq_one_of_pos_of_log_eq_zero (mul_pos hax hprod) h
  exact_mod_cast (show ((|x| * ∏ p ∈ T, padicNorm p x : ℚ) : ℝ) = 1 by push_cast; exact h1)

/-! ## The Rocq degrees are the local log-sizes -/

theorem prime_dvd_codeN {p : ℕ} (hp : p.Prime) (qs ks : List ℕ) (hqs : ∀ q ∈ qs, q.Prime)
    (h : p ∣ codeN qs ks) : p ∈ qs := by
  induction qs generalizing ks with
  | nil => rw [codeN_nil_left, Nat.dvd_one] at h; exact absurd h hp.ne_one
  | cons q qs ih => cases ks with
    | nil => exact absurd (Nat.eq_one_of_dvd_one h) hp.ne_one
    | cons k ks =>
      rw [codeN_cons] at h
      rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hp (hqs q (by simp))).1 (hp.dvd_of_dvd_pow h)
        simp [this]
      · exact List.mem_cons_of_mem _ (ih ks (fun r hr => hqs r (by simp [hr])) h)

theorem primeFactors_codeN_subset (qs ks : List ℕ) (hqs : ∀ q ∈ qs, q.Prime) :
    (codeN qs ks).primeFactors ⊆ qs.toFinset := fun p hp => by
  rw [Nat.mem_primeFactors] at hp
  exact List.mem_toFinset.2 (prime_dvd_codeN hp.1 qs ks hqs hp.2.1)

theorem zprime_natCast (qs : List ℕ) (hqs : ∀ q ∈ qs, q.Prime) :
    ∀ p ∈ qs.map (fun q : ℕ => (q : ℤ)), ZPrime p := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact ⟨Nat.prime_iff_prime_int.1 (hqs q hq), by exact_mod_cast (hqs q hq).pos⟩

/-- `deg_inf` is the archimedean log-size `log |x|_∞` of `x = a / b`. -/
theorem deg_inf_eq_log_abs (qs ea eb : List ℕ) (hqs : ∀ q ∈ qs, q.Prime) :
    deg_inf (qs.map (↑)) ea eb
      = Real.log |(((codeN qs ea : ℚ) / codeN qs eb : ℚ) : ℝ)| := by
  have ha := codeN_ne_zero qs ea hqs
  have hb := codeN_ne_zero qs eb hqs
  rw [deg_inf, code_natCast, code_natCast, Real.log_abs, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_natCast, Real.log_div (Nat.cast_ne_zero.2 ha) (Nat.cast_ne_zero.2 hb)]
  push_cast; ring

/-- `deg_fin` is the sum of the non-archimedean log-sizes `Σ_{p ∈ T} log |x|_p`, for any
finite set `T` of primes containing the `qsᵢ`. -/
theorem deg_fin_eq_sum_padicNorm (qs ea eb : List ℕ) (hqs : ∀ q ∈ qs, q.Prime)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (hsub : qs.toFinset ⊆ T) :
    deg_fin (qs.map (↑)) ea eb
      = ∑ p ∈ T, Real.log ((padicNorm p ((codeN qs ea : ℚ) / codeN qs eb) : ℚ) : ℝ) := by
  have ha := codeN_ne_zero qs ea hqs
  have hb := codeN_ne_zero qs eb hqs
  have h := product_formula_nat _ _ ha hb T hT
    ((primeFactors_codeN_subset qs ea hqs).trans hsub)
    ((primeFactors_codeN_subset qs eb hqs).trans hsub)
  have hpos : ∀ p ∈ qs.map (fun q : ℕ => (q : ℤ)), 0 < p := fun p hp =>
    (zprime_natCast qs hqs p hp).2
  rw [deg_fin, ← ln_code_of_pos _ _ hpos, ← ln_code_of_pos _ _ hpos, code_natCast,
    code_natCast, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    Real.log_div (Nat.cast_ne_zero.2 ha) (Nat.cast_ne_zero.2 hb)] at *
  push_cast at h ⊢
  linarith

/-- Per place (needs the `qsᵢ` distinct): for `p = qsᵢ`, `log |x|_p = (ebᵢ − eaᵢ) log p`. -/
theorem log_padicNorm_codeN (qs ea eb : List ℕ) (hqs : ∀ q ∈ qs, q.Prime) (hnd : qs.Nodup)
    (hla : qs.length = ea.length) (hlb : qs.length = eb.length) (i : ℕ) (hi : i < qs.length) :
    Real.log ((padicNorm qs[i] ((codeN qs ea : ℚ) / codeN qs eb) : ℚ) : ℝ)
      = ((eb[i]'(hlb ▸ hi) : ℝ) - (ea[i]'(hla ▸ hi) : ℝ)) * Real.log qs[i] := by
  have hp := hqs _ (List.getElem_mem hi)
  haveI := Fact.mk hp
  have ha := codeN_ne_zero qs ea hqs
  have hb := codeN_ne_zero qs eb hqs
  have hfa : (codeN qs ea).factorization qs[i] = ea[i]'(hla ▸ hi) := by
    have := congrArg (fun l : List ℕ => l[i]?) (factorization_codeN qs ea hqs hnd hla)
    simpa [List.getElem?_map, hi, List.getElem?_eq_getElem (hla ▸ hi)] using this
  have hfb : (codeN qs eb).factorization qs[i] = eb[i]'(hlb ▸ hi) := by
    have := congrArg (fun l : List ℕ => l[i]?) (factorization_codeN qs eb hqs hnd hlb)
    simpa [List.getElem?_map, hi, List.getElem?_eq_getElem (hlb ▸ hi)] using this
  have hna : padicNorm qs[i] (codeN qs ea : ℚ) ≠ 0 := padicNorm.nonzero (Nat.cast_ne_zero.2 ha)
  have hnb : padicNorm qs[i] (codeN qs eb : ℚ) ≠ 0 := padicNorm.nonzero (Nat.cast_ne_zero.2 hb)
  rw [padicNorm.div, Rat.cast_div, Real.log_div (Rat.cast_ne_zero.2 hna)
    (Rat.cast_ne_zero.2 hnb), log_padicNorm_nat hp ha, log_padicNorm_nat hp hb, hfa, hfb]
  ring

end TDLean.Spectral.ArakelovDegree
