/-
  TDLean.Spectral.ProductFormulaQ

  ORACLE: spectral-theory/ProductFormulaQ.v

  WHAT IS PROVED. All 11 Rocq results (and the two definitions). With
  `fabs ps ks = ∏ᵢ psᵢ^(−ksᵢ) ∈ ℚ` (the Rocq name for the product of the `p`-adic absolute
  values of `code ps ks = ∏ psᵢ^ksᵢ`):
  * `pf_int`: `code ps ks · fabs ps ks = 1`;
  * `product_formula_int`: every `n > 0` is `code ps ks` over the primes `≤ n`
    (`primes_upto`, via `PrimeFactorizationExists.code_surj`) and `n · fabs ps ks = 1`;
  * `product_formula_Q`: `(a / b) · (fabs ps ea / fabs ps eb) = 1` for `a = code ps ea`,
    `b = code ps eb`; `product_formula` is the conjunction;
  * helpers `injZ_nonzero`, `qpow_nonzero`, `inject_Z_pow`, `primes_upto_Forall`,
    `NoDup_map_inj` (mathlib's `List.Nodup.map_on`), `primes_upto_nodup`,
    `primes_upto_complete`.

  MATHLIB IDENTIFICATIONS. `fabs` IS the product of mathlib's `padicNorm`s: for natural
  primes `qs`, `fabs (qs.map (↑)) ks = ∏_{p ∈ qs.toFinset} padicNorm p (codeN qs ks)`
  (`fabs_eq_prod_padicNorm`), and for `x = a / b`,
  `fabs ea / fabs eb = ∏_{p ∈ T} padicNorm p x` for any finite set of primes `T ⊇ qs`
  (`fabs_div_eq_prod_padicNorm`). So `product_formula_Q` is the product formula
  `|x| · ∏_p |x|_p = 1` on `ℚ`, which the repository already proves for every `x ∈ ℚˣ` as
  `ArakelovDegree.product_formula`; `product_formula_Q_padicNorm` restates the Rocq theorem in
  that form and `product_formula_rat` links it. `primes_upto B` is the list of primes `≤ B`
  (`mem_primes_upto`).

  TRANSCRIPTION. `inject_Z` is the cast `ℤ → ℚ`; `qpow` is `PrimonGas.qpow` (`= x ^ k`);
  Rocq's `prime_dec` filter over `map Z.of_nat (seq 0 (S B))` is the map of the `Nat.Prime`
  filter over `range (B+1)` (same list, same order).

  FINDINGS. All true as stated, not vacuous. `pf_int` and `product_formula_Q` need neither
  the length hypotheses (both `code` and `fabs` truncate to the shorter list) nor primality:
  only `psᵢ ≠ 0` (`pf_int'`). They are `x · x⁻¹ = 1` with `fabs ps ks = (code ps ks)⁻¹`
  (`fabs_eq_inv_code`); the content linking them to the `p`-adic absolute values is the
  identification above, which uses unique factorization. The rational statement only covers
  positive `x` whose numerator and denominator are given already factored over one list.
  The closing remarks of the Rocq file on `ℝ`, adeles and Γ-factors are commentary.
  Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ArakelovDegree
import TDLean.Spectral.PrimeFactorizationExists
import TDLean.Spectral.PrimonGas

namespace TDLean.Spectral.ProductFormulaQ

open Finset TDLean.Spectral.PrimeFactorizationN TDLean.Spectral.PrimeFactorizationExists
  TDLean.Spectral.PrimonGas

/-! ## ℚ-arithmetic plumbing -/

/-- ORACLE: spectral-theory/ProductFormulaQ.v : injZ_nonzero. -/
theorem injZ_nonzero (z : ℤ) (hz : z ≠ 0) : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz

/-- ORACLE: spectral-theory/ProductFormulaQ.v : qpow_nonzero. -/
theorem qpow_nonzero (x : ℚ) (k : ℕ) (hx : x ≠ 0) : qpow x k ≠ 0 := by
  rw [qpow_eq_pow]; exact pow_ne_zero k hx

/-- ORACLE: spectral-theory/ProductFormulaQ.v : inject_Z_pow. -/
theorem inject_Z_pow (p : ℤ) (k : ℕ) : ((p ^ k : ℤ) : ℚ) = qpow (p : ℚ) k := by
  rw [qpow_eq_pow]; push_cast; rfl

/-! ## The finite-place product -/

/-- ORACLE: spectral-theory/ProductFormulaQ.v : fabs. `∏ᵢ psᵢ^(−ksᵢ)`. -/
def fabs : List ℤ → List ℕ → ℚ
  | p :: ps, k :: ks => (qpow (p : ℚ) k)⁻¹ * fabs ps ks
  | _, _ => 1

@[simp] theorem fabs_nil_left (ks : List ℕ) : fabs [] ks = 1 := by cases ks <;> rfl
@[simp] theorem fabs_nil_right (ps : List ℤ) : fabs ps [] = 1 := by cases ps <;> rfl

/-- `pf_int` with neither primality nor equal lengths: only nonzero bases. -/
theorem pf_int' (ps : List ℤ) (ks : List ℕ) (hps : ∀ p ∈ ps, p ≠ 0) :
    (code ps ks : ℚ) * fabs ps ks = 1 := by
  induction ps generalizing ks with
  | nil => simp
  | cons p ps ih =>
    cases ks with
    | nil => simp
    | cons k ks =>
      have hq := qpow_nonzero (p : ℚ) k (injZ_nonzero p (hps p (by simp)))
      rw [code_cons, fabs, Int.cast_mul, inject_Z_pow]
      calc (qpow (p : ℚ) k * code ps ks) * ((qpow (p : ℚ) k)⁻¹ * fabs ps ks)
          = (qpow (p : ℚ) k * (qpow (p : ℚ) k)⁻¹) * (code ps ks * fabs ps ks) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hq, ih ks fun q hq => hps q (by simp [hq]), one_mul]

/-- ORACLE: spectral-theory/ProductFormulaQ.v : pf_int.
    `|n|_∞ · ∏_p |n|_p = 1` for `n = code ps ks`. -/
theorem pf_int (ps : List ℤ) (ks : List ℕ) (hpr : ∀ p ∈ ps, ZPrime p)
    (_hlen : ps.length = ks.length) : (code ps ks : ℚ) * fabs ps ks = 1 :=
  pf_int' ps ks fun p hp => (hpr p hp).1.ne_zero

/-- `fabs ps ks = (code ps ks)⁻¹` (nonzero bases). -/
theorem fabs_eq_inv_code (ps : List ℤ) (ks : List ℕ) (hps : ∀ p ∈ ps, p ≠ 0) :
    fabs ps ks = (code ps ks : ℚ)⁻¹ :=
  (eq_inv_of_mul_eq_one_right (pf_int' ps ks hps))

/-! ## Existence over the primes up to `B` -/

/-- ORACLE: spectral-theory/ProductFormulaQ.v : primes_upto. The primes `≤ B`, in `ℤ`. -/
def primes_upto (B : ℕ) : List ℤ := ((List.range (B + 1)).filter Nat.Prime).map (↑)

theorem mem_primes_upto (B : ℕ) (q : ℤ) : q ∈ primes_upto B ↔ ZPrime q ∧ q ≤ B := by
  simp only [primes_upto, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨n, ⟨hn, hp⟩, rfl⟩
    exact ⟨⟨Nat.prime_iff_prime_int.mp hp, by exact_mod_cast hp.pos⟩,
      by exact_mod_cast Nat.lt_succ_iff.mp hn⟩
  · rintro ⟨⟨hq, hq0⟩, hqB⟩
    refine ⟨q.natAbs, ⟨by omega, Int.prime_iff_natAbs_prime.mp hq⟩, by omega⟩

/-- ORACLE: spectral-theory/ProductFormulaQ.v : primes_upto_Forall. -/
theorem primes_upto_Forall (B : ℕ) : ∀ p ∈ primes_upto B, ZPrime p :=
  fun p hp => ((mem_primes_upto B p).mp hp).1

/-- ORACLE: spectral-theory/ProductFormulaQ.v : NoDup_map_inj. (`List.Nodup.map_on`.) -/
theorem NoDup_map_inj {A B : Type*} (f : A → B) (l : List A)
    (Hinj : ∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) (Hnd : l.Nodup) : (l.map f).Nodup :=
  Hnd.map_on fun x hx y hy => Hinj x y hx hy

/-- ORACLE: spectral-theory/ProductFormulaQ.v : primes_upto_nodup. -/
theorem primes_upto_nodup (B : ℕ) : (primes_upto B).Nodup :=
  NoDup_map_inj _ _ (fun _ _ _ _ h => Nat.cast_injective h) ((List.nodup_range).filter _)

/-- ORACLE: spectral-theory/ProductFormulaQ.v : primes_upto_complete. -/
theorem primes_upto_complete (B : ℕ) (q : ℤ) (Hp : ZPrime q) (Hq : q ≤ B) :
    q ∈ primes_upto B :=
  (mem_primes_upto B q).mpr ⟨Hp, Hq⟩

/-- ORACLE: spectral-theory/ProductFormulaQ.v : product_formula_int. -/
theorem product_formula_int (n : ℤ) (Hn : 0 < n) :
    ∃ ps ks, (∀ p ∈ ps, ZPrime p) ∧ ps.length = ks.length ∧ code ps ks = n ∧
      (n : ℚ) * fabs ps ks = 1 := by
  have Hsm : ∀ q, ZPrime q → q ∣ n → q ∈ primes_upto n.toNat := fun q Hq Hqn =>
    primes_upto_complete _ q Hq (by have := Int.le_of_dvd Hn Hqn; omega)
  obtain ⟨ks, Hlen, Hcode⟩ :=
    code_surj _ (primes_upto_Forall _) (primes_upto_nodup _) n Hn Hsm
  refine ⟨primes_upto n.toNat, ks, primes_upto_Forall _, Hlen, Hcode, ?_⟩
  have h := pf_int _ ks (primes_upto_Forall n.toNat) Hlen
  rwa [Hcode] at h

/-! ## The rational product formula -/

/-- ORACLE: spectral-theory/ProductFormulaQ.v : product_formula_Q. -/
theorem product_formula_Q (ps : List ℤ) (ea eb : List ℕ) (Hpr : ∀ p ∈ ps, ZPrime p)
    (Hla : ps.length = ea.length) (Hlb : ps.length = eb.length) :
    ((code ps ea : ℚ) / code ps eb) * (fabs ps ea / fabs ps eb) = 1 := by
  have Pa := pf_int ps ea Hpr Hla
  have Pb := pf_int ps eb Hpr Hlb
  calc ((code ps ea : ℚ) / code ps eb) * (fabs ps ea / fabs ps eb)
      = ((code ps ea : ℚ) * fabs ps ea) * ((code ps eb : ℚ) * fabs ps eb)⁻¹ := by
        rw [div_mul_div_comm, div_eq_mul_inv, mul_inv]
    _ = 1 := by rw [Pa, Pb]; norm_num

/-- ORACLE: spectral-theory/ProductFormulaQ.v : product_formula. -/
theorem product_formula :
    (∀ n : ℤ, 0 < n → ∃ ps ks, (∀ p ∈ ps, ZPrime p) ∧ ps.length = ks.length ∧
        code ps ks = n ∧ (n : ℚ) * fabs ps ks = 1) ∧
    (∀ (ps : List ℤ) (ea eb : List ℕ), (∀ p ∈ ps, ZPrime p) → ps.length = ea.length →
        ps.length = eb.length →
        ((code ps ea : ℚ) / code ps eb) * (fabs ps ea / fabs ps eb) = 1) :=
  ⟨product_formula_int, product_formula_Q⟩

/-! ## `fabs` is the product of mathlib's `padicNorm`s -/

private theorem primeFactors_natCast_num (n : ℕ) :
    ((n : ℚ).num.natAbs).primeFactors = n.primeFactors := by simp

/-- `fabs ps ks = ∏_{p} |code ps ks|_p` over the (natural) primes of `ps`. -/
theorem fabs_eq_prod_padicNorm (qs ks : List ℕ) (hqs : ∀ q ∈ qs, q.Prime) :
    fabs (qs.map (↑)) ks = ∏ p ∈ qs.toFinset, padicNorm p (codeN qs ks : ℚ) := by
  have hn := codeN_ne_zero qs ks hqs
  have hT : ∀ p ∈ qs.toFinset, p.Prime := fun p hp => hqs p (List.mem_toFinset.mp hp)
  have hpf := ArakelovDegree.product_formula (codeN qs ks : ℚ) (by exact_mod_cast hn)
    qs.toFinset hT (by simpa using ArakelovDegree.primeFactors_codeN_subset qs ks hqs)
    (by simp)
  rw [abs_of_nonneg (by positivity)] at hpf
  rw [fabs_eq_inv_code _ _ fun p hp => (ArakelovDegree.zprime_natCast qs hqs p hp).1.ne_zero,
    code_natCast, Int.cast_natCast]
  exact (eq_inv_of_mul_eq_one_right hpf).symm

/-- `fabs ea / fabs eb = ∏_{p ∈ T} |a / b|_p` for any finite set of primes `T ⊇ qs`. -/
theorem fabs_div_eq_prod_padicNorm (qs ea eb : List ℕ) (hqs : ∀ q ∈ qs, q.Prime)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (hsub : qs.toFinset ⊆ T) :
    fabs (qs.map (↑)) ea / fabs (qs.map (↑)) eb =
      ∏ p ∈ T, padicNorm p ((codeN qs ea : ℚ) / codeN qs eb) := by
  have hsupp : ∀ ks, ∏ p ∈ T, padicNorm p (codeN qs ks : ℚ) =
      ∏ p ∈ qs.toFinset, padicNorm p (codeN qs ks : ℚ) := by
    intro ks
    refine (prod_subset hsub fun p hpT hpq => ?_).symm
    haveI := Fact.mk (hT p hpT)
    refine padicNorm.nat_eq_one_iff (codeN qs ks) |>.mpr fun hd => hpq ?_
    exact List.mem_toFinset.mpr
      (ArakelovDegree.prime_dvd_codeN (hT p hpT) qs ks hqs hd)
  rw [fabs_eq_prod_padicNorm qs ea hqs, fabs_eq_prod_padicNorm qs eb hqs, ← hsupp, ← hsupp,
    ← prod_div_distrib]
  refine prod_congr rfl fun p hp => ?_
  haveI := Fact.mk (hT p hp)
  rw [padicNorm.div]

/-- `product_formula_Q` as the product formula over mathlib's `padicNorm`:
    `|x| · ∏_{p ∈ T} |x|_p = 1` for `x = a / b`, `a = codeN qs ea`, `b = codeN qs eb`. -/
theorem product_formula_Q_padicNorm (qs ea eb : List ℕ) (hqs : ∀ q ∈ qs, q.Prime)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (hsub : qs.toFinset ⊆ T) :
    ((codeN qs ea : ℚ) / codeN qs eb) *
      ∏ p ∈ T, padicNorm p ((codeN qs ea : ℚ) / codeN qs eb) = 1 := by
  rw [← fabs_div_eq_prod_padicNorm qs ea eb hqs T hT hsub]
  have h := product_formula_Q (qs.map (↑)) ea eb (ArakelovDegree.zprime_natCast qs hqs)
  have hpos := fun p hp => (ArakelovDegree.zprime_natCast qs hqs p hp).1.ne_zero
  rw [fabs_eq_inv_code _ ea hpos, fabs_eq_inv_code _ eb hpos, code_natCast, code_natCast]
  have ha : (codeN qs ea : ℚ) ≠ 0 := by exact_mod_cast codeN_ne_zero qs ea hqs
  have hb : (codeN qs eb : ℚ) ≠ 0 := by exact_mod_cast codeN_ne_zero qs eb hqs
  push_cast
  field_simp

/-- The product formula for every `x ∈ ℚˣ` (`ArakelovDegree.product_formula`), of which the
    Rocq theorem is the case `x > 0` with `num`, `den` pre-factored. -/
theorem product_formula_rat (x : ℚ) (hx : x ≠ 0) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (hnum : x.num.natAbs.primeFactors ⊆ T) (hden : x.den.primeFactors ⊆ T) :
    |x| * ∏ p ∈ T, padicNorm p x = 1 :=
  ArakelovDegree.product_formula x hx T hT hnum hden

end TDLean.Spectral.ProductFormulaQ
