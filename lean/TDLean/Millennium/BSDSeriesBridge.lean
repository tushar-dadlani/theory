import TDLean.Millennium.BSDSeries
import TDLean.Millennium.BSDConv
import TDLean.Millennium.BSDCountBridge
import TDLean.Constructive.CxRhoDec

/-!
# Bridge: the choice-free `aₙ` of `BSDSeries` is `BSD.an`

`CF.aN W n = mulN (a_{p_iᵏ}) n` is read off the factorisation graph of `n` (`TDLean.Factor`);
`BSD.an W n` off mathlib's `Nat.factorization`. Classical tier.

* `exp_ofNat`: the exponent of the `i`-th prime in the factorisation graph of `n` is
  `n.factorization (nthPrime i)`;
* **`aN_eq`**: `CF.aN W n = BSD.an W n` for `n ≥ 1`.

So `CF.aN_sq_le` (`aₙ² ≤ n³`) and `CF.lT_dbound`/`CF.Lfive` (choice-free convergence on
`Re s > 5/2`) are about the coefficients of `BSD.L`.
-/

namespace TDLean.Millennium.BSD

open TDLean.Constructive TDLean.Constructive.Cx TDLean.Factor TDLean.Factor.FactorGraph Finset

theorem exp_ofNat :
    ∀ n, 0 < n → ∀ i, FactorGraph.exp (ofNat n) i = n.factorization (nthPrime i) := by
  intro n
  induction n using Nat.recOnMul with
  | zero => intro h; exact absurd h (Nat.lt_irrefl 0)
  | one =>
    intro _ i
    have h := ofNat_prime_pow 0 0
    rw [pow_zero] at h
    rw [h, exp_single, Nat.factorization_one]
    split_ifs <;> rfl
  | prime p hp =>
    intro _ i
    have hq := FactorGraph.primeIdx_spec hp
    have h := ofNat_prime_pow (FactorGraph.primeIdx p) 1
    rw [pow_one, hq] at h
    rw [h, exp_single, hp.factorization, Finsupp.single_apply]
    by_cases hi : i = FactorGraph.primeIdx p
    · rw [if_pos hi, if_pos (by rw [hi, hq])]
    · rw [if_neg hi, if_neg (fun h' => hi (nthPrime_injective (by rw [hq]; exact h'.symm)))]
  | mul a b ha hb =>
    intro hab i
    have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => by simp [h] at hab)
    have hb0 : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at hab)
    rw [ofNat_mul' ha0 hb0, ha ha0, hb hb0, Nat.factorization_mul ha0.ne' hb0.ne',
      Finsupp.add_apply]

theorem lt_nthPrime : ∀ i, i < nthPrime i
  | 0 => (nthPrime_prime 0).pos
  | i + 1 => Nat.lt_of_le_of_lt (lt_nthPrime i) (nthPrime_lt_succ i)

theorem zprod_eq_prod (f : ℕ → ℤ) : ∀ n, zprod f n = ∏ i ∈ range n, f i
  | 0 => rfl
  | n + 1 => by rw [prod_range_succ, ← zprod_eq_prod f n]; rfl

/-- **The choice-free `aₙ` is `BSD.an`.** -/
theorem aN_eq (W : WeierstrassCurve ℤ) {n : ℕ} (hn : 0 < n) : CF.aN W n = an W n := by
  set g : ℕ → ℤ := fun p => apk W p (n.factorization p)
  have hc : ∀ i k, CF.cW W i k = apk W (nthPrime i) k := fun i k => by
    haveI : NeZero (nthPrime i) := ⟨(nthPrime_prime i).ne_zero⟩
    exact apkZ_eq W (nthPrime i) k
  have h1 : CF.aN W n = ∏ i ∈ range n, g (nthPrime i) := by
    unfold CF.aN mulN mulV
    rw [zprod_eq_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [hc, exp_ofNat n hn]
  have h2 : an W n = ∏ p ∈ n.primeFactors, g p := by
    unfold an Finsupp.prod
    rw [Nat.support_factorization]
  rw [h1, h2, ← prod_image (fun i _ j _ h => nthPrime_injective h)]
  symm
  refine prod_subset (fun p hp => ?_) (fun p _ hp => ?_)
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    have hq := FactorGraph.primeIdx_spec hpp
    refine mem_image.mpr ⟨FactorGraph.primeIdx p, mem_range.mpr ?_, hq⟩
    have := lt_nthPrime (FactorGraph.primeIdx p)
    rw [hq] at this; omega
  · have : n.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (by rwa [Nat.support_factorization])
    change apk W p (n.factorization p) = 1
    rw [this, apk]

/-- `aₙ² ≤ n³` for the coefficients of `BSD.L`, through the choice-free proof. -/
theorem an_sq_le (W : WeierstrassCurve ℤ) {n : ℕ} (hn : 0 < n) : an W n ^ 2 ≤ (n : ℤ) ^ 3 := by
  rw [← aN_eq W hn]; exact CF.aN_sq_le W hn

end TDLean.Millennium.BSD
