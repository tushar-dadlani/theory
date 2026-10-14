/-
  TDLean.Spectral.DirichletAP

  ORACLE: spectral-theory/DirichletAP.v

  WHAT IS PROVED. Dirichlet's theorem for the residue class `1` only: for every modulus
  `n ≥ 1` and every bound `B` there is a prime `q > B` with `n ∣ q − 1`
  (`dirichlet_primes_1_mod_n`), hence infinitely many primes `q ≡ 1 (mod n)`
  (`infinite_primes_one_mod`). The proof is elementary (cyclotomic polynomials, no
  `L`-functions, no characters), ported step by step from Rocq: `A = n·M!` with `M` large,
  `q` a prime factor of `Φₙ(A) ≥ 2` (`monic_eval_lower`, a growth bound through the sum of
  absolute values of the coefficients `sumabs`); `Φₙ(A) ≡ Φₙ(0) = ±1 (mod A)`
  (`a_dvd_eval_sub`, `phi0_unit`) gives `q ∤ A`, so `q > B` and `q ∤ n`; then
  `PrimeDivisorPhi.phi_primitive` and `OrderPrimeMod.order_prime_mod` give `n ∣ q − 1`.
  All 14 Rocq results and the definition `sumabs` are ported.

  NOT PROVED (in Rocq or here): Dirichlet's theorem for a general residue class `a` with
  `gcd(a, n) = 1`. mathlib's general theorem (`Nat.setOf_prime_and_eq_mod_infinite`) lives in
  the banned `Mathlib.NumberTheory.LSeries.PrimesInAP` and is not imported. The file's name
  ("DirichletAP") promises more than the `≡ 1` case its header announces and proves.

  TRANSCRIPTION. Rocq `prime (Z.of_nat q)` is `ZPrime (q : ℤ)` (`= Nat.Prime q`,
  `EuclidPrimes.zprime_natCast_iff`); `Nat.divide` is `∣`; `q − 1` is truncated subtraction in
  both; `fact` is `Nat.factorial`; polynomials are the repository's coefficient lists
  (`IntPoly.poly`, `IntPoly.eval`, `PolyDiv.coeff`, `Cyclotomic.Phi`).

  MATHLIB IDENTIFICATIONS.
  * `dirichlet_primes_1_mod_n_mathlib`: the statement is mathlib's
    `Nat.exists_prime_gt_modEq_one` (`Mathlib.NumberTheory.PrimesCongruentOne`, allowed), via
    `dvd_sub_one_iff_modEq` (`n ∣ q − 1 ↔ q ≡ 1 [MOD n]` for `q ≥ 1`);
    `infinite_primes_one_mod_mathlib` is `Nat.infinite_setOf_prime_modEq_one`.
  * `sumabs_eq_sum`: `sumabs p = Σᵢ |coeff p i|` over the coefficients of `toPoly p`
    (`Polynomial.sum`); `Phi n` is `Polynomial.cyclotomic n ℤ` (`Cyclotomic.toPoly_Phi`), and
    `phi0_unit` is `Φₙ(0) = ±1` (mathlib: `cyclotomic_coeff_zero` gives `1` for `n ≥ 2`).
  * Wave 8's `DirichletMod4.dirichlet_1_mod_4` is the case `n = 4` (`dirichlet_1_mod_4'`).

  FINDINGS. True as stated, not vacuous (`q > B` for every `B`); the helpers are true as
  stated (`one_le_pow` is `one_le_pow₀`, `le_fact` is `Nat.self_le_factorial`). Rocq "AXIOM-FREE";
  Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PrimeDivisorPhi
import TDLean.Spectral.OrderPrimeMod
import TDLean.Spectral.EuclidPrimes
import TDLean.Spectral.DirichletMod4
import Mathlib.NumberTheory.PrimesCongruentOne

namespace TDLean.Spectral.DirichletAP

open TDLean.Spectral.IntPoly TDLean.Spectral.PolyDiv TDLean.Spectral.Cyclotomic
open TDLean.Spectral.Totient (phi)
open TDLean.Spectral.PrimeFactorizationN (ZPrime)
open TDLean.Spectral.EuclidPrimes (zprime_natCast_iff)

/-! ## Sum of absolute values of the coefficients -/

/-- ORACLE (definition): spectral-theory/DirichletAP.v : sumabs. `Σ |cᵢ|`. -/
def sumabs : poly → ℤ
  | [] => 0
  | c :: p => |c| + sumabs p

/-- ORACLE: spectral-theory/DirichletAP.v : sumabs_nonneg. -/
theorem sumabs_nonneg (p : poly) : 0 ≤ sumabs p := by
  induction p with
  | nil => simp [sumabs]
  | cons c p ih => simp only [sumabs]; positivity

/-- ORACLE: spectral-theory/DirichletAP.v : sumabs_padd_le. -/
theorem sumabs_padd_le (p q : poly) : sumabs (padd p q) ≤ sumabs p + sumabs q := by
  induction p generalizing q with
  | nil => simp [padd, sumabs]
  | cons a p ih =>
    cases q with
    | nil => simp [padd, sumabs]
    | cons b q =>
      simp only [padd, sumabs]
      have := ih q
      have := abs_add_le a b
      linarith

/-- ORACLE: spectral-theory/DirichletAP.v : sumabs_pneg. -/
theorem sumabs_pneg (p : poly) : sumabs (pneg p) = sumabs p := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [pneg, List.map_cons, sumabs, abs_neg] at ih ⊢
    rw [ih]

/-- ORACLE: spectral-theory/DirichletAP.v : sumabs_psub_le. -/
theorem sumabs_psub_le (p q : poly) : sumabs (psub p q) ≤ sumabs p + sumabs q := by
  unfold psub
  have := sumabs_padd_le p (pneg q)
  rwa [sumabs_pneg] at this

/-- ORACLE: spectral-theory/DirichletAP.v : sumabs_pmonom. -/
theorem sumabs_pmonom (d : ℕ) : sumabs (pmonom d) = 1 := by
  induction d with
  | zero => simp [pmonom, sumabs]
  | succ d ih => simp [pmonom, sumabs, ih]

/-- IDENTIFICATION: `sumabs p` is the sum of the absolute values of the coefficients of
`toPoly p`. -/
theorem sumabs_eq_sum (p : poly) :
    sumabs p = ∑ i ∈ Finset.range p.length, |coeff p i| := by
  induction p with
  | nil => simp [sumabs]
  | cons c p ih =>
    rw [List.length_cons, Finset.sum_range_succ', sumabs, ih, add_comm]
    simp [coeff]

/-! ## Growth of a monic polynomial -/

/-- ORACLE: spectral-theory/DirichletAP.v : one_le_pow. (mathlib `one_le_pow₀`.) -/
theorem one_le_pow (a : ℤ) (k : ℕ) (ha : 1 ≤ a) : 1 ≤ a ^ k := one_le_pow₀ ha

/-- ORACLE: spectral-theory/DirichletAP.v : abs_eval_degle.
`|p(a)| ≤ sumabs p · a^k` when `deg p ≤ k` and `a ≥ 1`. -/
theorem abs_eval_degle (p : poly) (a : ℤ) (k : ℕ) (ha : 1 ≤ a)
    (hk : ∀ j, k < j → coeff p j = 0) : |eval p a| ≤ sumabs p * a ^ k := by
  induction p generalizing k with
  | nil => simp [eval, sumabs]
  | cons c p ih =>
    have hcs : ∀ i, coeff (c :: p) (i + 1) = coeff p i := fun i => by simp [coeff]
    rcases k with _ | k
    · have h0 : eval p a = 0 :=
        IntPolyDerivResp.peval_all_zero p (fun i => by rw [← hcs]; exact hk _ (by omega)) a
      simp only [eval, h0, mul_zero, add_zero, sumabs, pow_zero, mul_one]
      linarith [sumabs_nonneg p]
    · have IH := ih k fun j hj => by rw [← hcs]; exact hk _ (by omega)
      have hpow : 1 ≤ a ^ (k + 1) := one_le_pow a _ ha
      have hsp := sumabs_nonneg p
      simp only [eval, sumabs]
      calc |c + a * eval p a| ≤ |c| + a * |eval p a| := by
            have := abs_add_le c (a * eval p a)
            rwa [abs_mul, abs_of_pos (by omega : (0 : ℤ) < a)] at this
        _ ≤ |c| * a ^ (k + 1) + a * (sumabs p * a ^ k) := by
            have := abs_nonneg c
            gcongr
            nlinarith
        _ = (|c| + sumabs p) * a ^ (k + 1) := by ring

/-- ORACLE: spectral-theory/DirichletAP.v : monic_eval_lower.
A monic polynomial of degree `d ≥ 1` takes values `≥ 2` at every `a ≥ sumabs p + 3`. -/
theorem monic_eval_lower (p : poly) (d : ℕ) (a : ℤ) (hm : monic p d) (hd : 1 ≤ d)
    (ha : sumabs p + 3 ≤ a) : 2 ≤ eval p a := by
  obtain ⟨hlead, hdeg⟩ := hm
  have hsp := sumabs_nonneg p
  have ha1 : 1 ≤ a := by omega
  set low := psub p (pmonom d)
  have hev : eval p a = eval low a + a ^ d := by
    simp only [low, eval_sub, eval_monom]; ring
  have hlowdeg : ∀ j, d - 1 < j → coeff low j = 0 := by
    intro j hj
    simp only [low, coeff_psub]
    rcases eq_or_ne j d with rfl | hne
    · rw [hlead, PolyDivQuot.coeff_pmonom_eq]; ring
    · rw [hdeg j (by omega), PolyDivComp.coeff_pmonom_hi d j (by omega)]; ring
  have hb := abs_eval_degle low a (d - 1) ha1 hlowdeg
  have hsl : sumabs low ≤ sumabs p + 1 := by
    have := sumabs_psub_le p (pmonom d); rw [sumabs_pmonom] at this; exact this
  set P := a ^ (d - 1)
  have hP1 : 1 ≤ P := one_le_pow a _ ha1
  have had : a ^ d = a * P := by
    simp only [P]; rw [← pow_succ', Nat.sub_add_cancel hd]
  have hlo : -((sumabs p + 1) * P) ≤ eval low a := by
    have h1 := neg_abs_le (eval low a)
    have h2 : sumabs low * P ≤ (sumabs p + 1) * P := by gcongr
    linarith
  rw [hev, had]
  nlinarith

/-! ## `Φₙ(A) ≡ Φₙ(0) = ±1 (mod A)` -/

/-- ORACLE: spectral-theory/DirichletAP.v : a_dvd_eval_sub. `a ∣ p(a) − p(0)`. -/
theorem a_dvd_eval_sub (p : poly) (a : ℤ) : a ∣ eval p a - eval p 0 := by
  cases p with
  | nil => simp [eval]
  | cons c p => exact ⟨eval p a, by simp [eval]⟩

/-- ORACLE: spectral-theory/DirichletAP.v : phi0_unit. `Φₙ(0) = ±1` for `n ≥ 1`. -/
theorem phi0_unit (n : ℕ) (hn : 1 ≤ n) : eval (Phi n) 0 = 1 ∨ eval (Phi n) 0 = -1 := by
  have h := CyclotomicProd.cyclotomic_prod_Z n hn 0
  rw [eval_Xn1, zero_pow (by omega)] at h
  have hu : IsUnit (eval (Phi n) 0) :=
    IsUnit.of_mul_eq_one (b := -eval (CyclotomicProd.Dprod n) 0) (by linarith)
  exact Int.isUnit_iff.1 hu

/-! ## Divisibility bridges -/

/-- ORACLE: spectral-theory/DirichletAP.v : dvd_nat_Z. -/
theorem dvd_nat_Z (x y : ℕ) (h : x ∣ y) : (x : ℤ) ∣ (y : ℤ) := Int.natCast_dvd_natCast.2 h

/-- ORACLE: spectral-theory/DirichletAP.v : dvd_Z_nat. -/
theorem dvd_Z_nat (x y : ℕ) (h : (x : ℤ) ∣ (y : ℤ)) : x ∣ y := Int.natCast_dvd_natCast.1 h

/-- ORACLE: spectral-theory/DirichletAP.v : le_fact. (mathlib `Nat.self_le_factorial`.) -/
theorem le_fact (m : ℕ) : m ≤ m.factorial := Nat.self_le_factorial m

/-! ## The theorem -/

/-- ORACLE: spectral-theory/DirichletAP.v : dirichlet_primes_1_mod_n.
**Primes `≡ 1 (mod n)`.** For every `n ≥ 1` and every `B` there is a prime `q > B` with
`n ∣ q − 1`. Elementary (cyclotomic) proof; only the residue class `1`. -/
theorem dirichlet_primes_1_mod_n (n : ℕ) (hn : 1 ≤ n) (B : ℕ) :
    ∃ q : ℕ, ZPrime (q : ℤ) ∧ B < q ∧ n ∣ q - 1 := by
  set s := (sumabs (Phi n)).toNat
  set M := B + s + 3
  set A := n * M.factorial
  have hfM := M.factorial_pos
  have hnA : n ∣ A := ⟨M.factorial, rfl⟩
  have hsz : (s : ℤ) = sumabs (Phi n) := Int.toNat_of_nonneg (sumabs_nonneg _)
  have hAbig : sumabs (Phi n) + 3 ≤ (A : ℤ) := by
    have h1 : M ≤ M.factorial := le_fact M
    have h2 : M.factorial ≤ A := Nat.le_mul_of_pos_left _ (by omega)
    have : s + 3 ≤ A := by omega
    rw [← hsz]; exact_mod_cast this
  set a : ℤ := (A : ℤ)
  have hg2 : 2 ≤ eval (Phi n) a :=
    monic_eval_lower _ _ a (cyclotomic_monic n hn) (phi_ge_1 n hn) hAbig
  set g := eval (Phi n) a
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (n := g.toNat) (by omega)
  have hqg : (q : ℤ) ∣ g := by
    have := dvd_nat_Z _ _ hqd; rwa [Int.toNat_of_nonneg (by omega)] at this
  -- `q ∤ A`
  have hqnA : ¬ q ∣ A := by
    intro hd
    have hqa : (q : ℤ) ∣ a := dvd_nat_Z _ _ hd
    have hc : (q : ℤ) ∣ eval (Phi n) 0 := by
      have := (dvd_sub hqg (hqa.trans (a_dvd_eval_sub (Phi n) a)))
      rwa [sub_sub_cancel] at this
    have h1 : (q : ℤ) ∣ 1 := by
      rcases phi0_unit n hn with h | h <;> rw [h] at hc
      · exact hc
      · exact (dvd_neg).1 hc
    have := Int.eq_one_of_dvd_one (by positivity) h1
    exact hq.one_lt.ne' (by exact_mod_cast this)
  -- `q > B`
  have hqB : B < q := by
    by_contra hle
    have hqM : q ∣ M.factorial := Nat.dvd_factorial hq.pos (by omega)
    exact hqnA (hqM.trans (Dvd.intro_left n rfl))
  have hqn : ¬ q ∣ n := fun hd => hqnA (hd.trans hnA)
  refine ⟨q, (zprime_natCast_iff q).2 hq, hqB, ?_⟩
  have hA1 : 1 ≤ A := Nat.mul_pos (by omega) hfM
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 hq
  have hqaZ : ¬ (q : ℤ) ∣ a := fun h => hqnA (dvd_Z_nat _ _ h)
  have hqnZ : ¬ (q : ℤ) ∣ (n : ℤ) := fun h => hqn (dvd_Z_nat _ _ h)
  have hcast : ∀ d, ((A ^ d - 1 : ℕ) : ℤ) = a ^ d - 1 := fun d => by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hA1)]; push_cast; rfl
  have hqan : q ∣ A ^ n - 1 := by
    apply dvd_Z_nat; rw [hcast]
    exact hqg.trans (CyclotomicProd.Phi_dvd_pow n hn a)
  refine OrderPrimeMod.order_prime_mod q A n hq hqnA hn hqan fun d hd hdlt hcon => ?_
  have := dvd_nat_Z _ _ hcon
  rw [hcast] at this
  exact PrimeDivisorPhi.phi_primitive (q : ℤ) a n hqZ hqaZ hn hqg hqnZ d hd hdlt this

/-! ## mathlib form -/

/-- `n ∣ q − 1 ↔ q ≡ 1 [MOD n]` for `q ≥ 1`. -/
theorem dvd_sub_one_iff_modEq {n q : ℕ} (hq : 1 ≤ q) : n ∣ q - 1 ↔ q ≡ 1 [MOD n] :=
  (Nat.modEq_iff_dvd' hq).symm.trans ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩

/-- `dirichlet_primes_1_mod_n` with `Nat.Prime` and `ModEq`. -/
theorem dirichlet_primes_1_mod_n' (n : ℕ) (hn : 1 ≤ n) (B : ℕ) :
    ∃ q : ℕ, q.Prime ∧ B < q ∧ q ≡ 1 [MOD n] := by
  obtain ⟨q, hq, hB, hd⟩ := dirichlet_primes_1_mod_n n hn B
  have hq' := (zprime_natCast_iff q).1 hq
  exact ⟨q, hq', hB, (dvd_sub_one_iff_modEq hq'.one_lt.le).1 hd⟩

/-- The same statement from mathlib's `Nat.exists_prime_gt_modEq_one` (allowed
`PrimesCongruentOne`, also cyclotomic). -/
theorem dirichlet_primes_1_mod_n_mathlib (n : ℕ) (hn : 1 ≤ n) (B : ℕ) :
    ∃ q : ℕ, ZPrime (q : ℤ) ∧ B < q ∧ n ∣ q - 1 := by
  obtain ⟨q, hq, hB, hmod⟩ := Nat.exists_prime_gt_modEq_one (k := n) B (by omega)
  exact ⟨q, (zprime_natCast_iff q).2 hq, hB, (dvd_sub_one_iff_modEq hq.one_lt.le).2 hmod⟩

/-- **Infinitely many primes `≡ 1 (mod n)`**, for every `n ≥ 1`, from the Rocq proof. -/
theorem infinite_primes_one_mod (n : ℕ) (hn : 1 ≤ n) :
    {q : ℕ | q.Prime ∧ q ≡ 1 [MOD n]}.Infinite :=
  Set.infinite_of_forall_exists_gt fun B => by
    obtain ⟨q, hq, hB, hmod⟩ := dirichlet_primes_1_mod_n' n hn B
    exact ⟨q, ⟨hq, hmod⟩, hB⟩

/-- The same set is mathlib's `Nat.infinite_setOf_prime_modEq_one`. -/
theorem infinite_primes_one_mod_mathlib (n : ℕ) (hn : 1 ≤ n) :
    {q : ℕ | q.Prime ∧ q ≡ 1 [MOD n]}.Infinite :=
  Nat.infinite_setOf_prime_modEq_one (by omega)

/-- Wave 8's `DirichletMod4.dirichlet_1_mod_4` is the case `n = 4`. -/
theorem dirichlet_1_mod_4' (m : ℕ) : ∃ q, q.Prime ∧ m < q ∧ q % 4 = 1 := by
  obtain ⟨q, hq, hB, hmod⟩ := dirichlet_primes_1_mod_n' 4 (by norm_num) m
  exact ⟨q, hq, hB, hmod⟩

end TDLean.Spectral.DirichletAP
