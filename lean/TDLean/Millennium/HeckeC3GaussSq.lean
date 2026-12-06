import TDLean.Millennium.HeckeC3Place
import TDLean.Constructive.CxBSDpFour2

/-!
# Route C+: `τ_p² = p` for `ζ = zeta (p − 1)` (`HeckeC3Place.GaussSq`), choice-free

The quadratic Gauss sum squared, first over an arbitrary commutative ring, then for route C's root of
unity `zeta (p − 1) = e(1/p)` in `CxQ`.

* **`gauss_sq_abs`**: in any commutative ring `R`, for an odd prime `p`, `ζ ∈ R` with `ζ^p = 1` and
  `Σ_{k<p} ζ^k = 0`, the Gauss sum `τ = Σ_{a<p} (a/p) ζ^a` (`HeckeC4.gaussTau`) satisfies
  `τ² = ((p−1)/p)·p`. Proof: `(a/p)·τ = Σ_b (b/p) ζ^{ab}` (`HeckeC4.gauss_twist`), so
  `τ² = Σ_b (b/p) Σ_a ζ^{a(b+1)}`, and the orthogonality `Σ_a ζ^{am} = p·[p ∣ m]` (`orth`, `orth0`;
  reindexing by `a ↦ am mod p`, `HeckeC4.rsum_perm`) leaves only `b = p − 1`.
* **`zeta_sum`**: `Σ_{k<p} zeta(p−1)^k = 0` (from `Cx.sum_eP`, `Σ_{t<q+1} e(t/(q+1)) ≈ 0`).
* **`gaussSq_of`**: `GaussSq p` for every prime `p ≡ 1 (mod 4)` (`((p−1)/p) = 1`, `BSD.CF.leg_neg_one`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.HeckeC3GaussSq

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC4 (rsum rsum_succ rsum_congr rsum_mul_left rsum_swap rsum_single
  gaussTau gauss_twist pow_mod_p not_dvd_of_mod rsum_perm mulmod_key)
open TDLean.Millennium.BSD.CF (leg leg_congr leg_neg_one invp invp_mul)
open TDLean.Millennium.HeckeC3Transfer (zeta zeta_pow zeta_pow_p)

section abs

variable {R : Type*} [CommRing R]

theorem rsum_one : ∀ n : ℕ, rsum (fun _ => (1 : R)) n = (n : R)
  | 0 => by rw [Nat.cast_zero]; rfl
  | n + 1 => by rw [rsum_succ, rsum_one n, Nat.cast_succ]

/-- **Orthogonality**, `p ∤ m`: `Σ_{a<p} ζ^{am} = 0`. -/
theorem orth {p : ℕ} (hp : IsPrime p) {ζ : R} (hζ : ζ ^ p = 1) (hsum : rsum (fun k => ζ ^ k) p = 0)
    {m : ℕ} (hm : m % p ≠ 0) : rsum (fun a => ζ ^ (a * m)) p = 0 := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hmd := not_dvd_of_mod hp0 hm
  rw [rsum_congr p (h := fun a => ζ ^ ((a * m) % p)) (fun a _ => pow_mod_p hζ _)]
  exact (rsum_perm p (fun b => ζ ^ b) (fun a => (a * m) % p) (fun z => (z * invp p m) % p)
      (fun _ _ => Nat.mod_lt _ hp0) (fun _ _ => Nat.mod_lt _ hp0)
      (fun y z hy hz => mulmod_key hy hz (invp_mul hp m hmd))).trans hsum

/-- **Orthogonality**, `p ∣ m`: `Σ_{a<p} ζ^{am} = p`. -/
theorem orth0 {p : ℕ} {ζ : R} (hζ : ζ ^ p = 1) {m : ℕ} (hm : m % p = 0) :
    rsum (fun a => ζ ^ (a * m)) p = (p : R) := by
  rw [rsum_congr p (h := fun _ => (1 : R)) (fun a _ => by
    rw [pow_mod_p hζ, Nat.mul_mod, hm, Nat.mul_zero, Nat.zero_mod, pow_zero]), rsum_one]

/-- **`τ² = ((p−1)/p)·p`** in any commutative ring, from `ζ^p = 1` and `Σ_{k<p} ζ^k = 0`. -/
theorem gauss_sq_abs {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) {ζ : R} (hζ : ζ ^ p = 1)
    (hsum : rsum (fun k => ζ ^ k) p = 0) :
    gaussTau p ζ * gaussTau p ζ = ((leg p ((p - 1 : ℕ) : ℤ) : ℤ) : R) * (p : R) := by
  have e1 : gaussTau p ζ * gaussTau p ζ
      = rsum (fun a => rsum (fun b => ((leg p (b : ℤ) : ℤ) : R) * ζ ^ (a * (b + 1))) p) p := by
    change rsum (fun a => ((leg p (a : ℤ) : ℤ) : R) * ζ ^ a) p * gaussTau p ζ = _
    rw [mul_comm, ← rsum_mul_left]
    refine rsum_congr p fun a _ => ?_
    have ht := gauss_twist hp h3 hζ a
    calc gaussTau p ζ * (((leg p (a : ℤ) : ℤ) : R) * ζ ^ a)
        = ζ ^ a * (((leg p (a : ℤ) : ℤ) : R) * gaussTau p ζ) := by ring
      _ = ζ ^ a * rsum (fun b => ((leg p (b : ℤ) : ℤ) : R) * ζ ^ (b * a)) p := by rw [ht]
      _ = rsum (fun b => ζ ^ a * (((leg p (b : ℤ) : ℤ) : R) * ζ ^ (b * a))) p :=
          (rsum_mul_left _ _ p).symm
      _ = rsum (fun b => ((leg p (b : ℤ) : ℤ) : R) * ζ ^ (a * (b + 1))) p :=
          rsum_congr p fun b _ => by rw [Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_comm b a]; ring
  rw [e1, rsum_swap]
  rw [rsum_congr p (h := fun b : ℕ => if b = p - 1 then ((leg p (b : ℤ) : ℤ) : R) * (p : R) else 0)
    (fun b hb => ?_)]
  · exact rsum_single (fun b : ℕ => ((leg p (b : ℤ) : ℤ) : R) * (p : R)) (p - 1) p (by omega)
  · beta_reduce
    rw [rsum_mul_left]
    by_cases hb1 : b = p - 1
    · rw [if_pos hb1, orth0 hζ (m := b + 1) (by rw [hb1, Nat.sub_add_cancel (by omega), Nat.mod_self])]
    · rw [if_neg hb1, orth hp hζ hsum (m := b + 1) (by rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.succ_ne_zero b),
        mul_zero]

end abs

/-- **`Σ_{k<p} zeta(p−1)^k = 0`** (`p = q + 1` with `q = 2`, `4` or `q ≥ 6`). -/
theorem zeta_sum {q : ℕ} (hq : q = 2 ∨ q = 4 ∨ 6 ≤ q) : rsum (fun k => zeta q ^ k) (q + 1) = 0 := by
  rw [rsum_congr (q + 1) (h := fun k => CxQ.mk (Cx.eQ q k)) (fun k _ => zeta_pow q k),
    ← HeckeC3Transfer.mk_esum]
  exact (CxQ.mk_eq_mk (Cx.sum_eP q hq)).trans HeckeC3Transfer.mk_zero

theorem q_cases {q : ℕ} (h4 : q % 4 = 0) (h : 4 ≤ q) : q = 2 ∨ q = 4 ∨ 6 ≤ q := by
  by_cases e : q = 4
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (by omega))

/-- **`GaussSq p`** (`τ_p² = p` for `ζ = zeta (p−1)`) for every prime `p ≡ 1 (mod 4)`. -/
theorem gaussSq_of {p : ℕ} (hp : IsPrime p) (h4 : p % 4 = 1) : HeckeC3Place.GaussSq p := by
  have h2 := hp.1
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  unfold HeckeC3Place.GaussSq
  rw [Nat.add_sub_cancel]
  have h := gauss_sq_abs hp (by omega) (zeta_pow_p q) (zeta_sum (q_cases (by omega) (by omega)))
  have hl : leg (q + 1) ((q + 1 - 1 : ℕ) : ℤ) = 1 := by
    rw [Nat.add_sub_cancel, leg_congr (q + 1) (v := -1) ⟨1, by rw [Nat.cast_succ]; ring⟩]
    exact leg_neg_one hp h4
  rw [h, hl, Int.cast_one, one_mul]

end TDLean.Millennium.HeckeC3GaussSq

/-! ## Axiom audit -/

/-- info: 'TDLean.Millennium.HeckeC3GaussSq.orth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3GaussSq.orth

/-- info: 'TDLean.Millennium.HeckeC3GaussSq.gauss_sq_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3GaussSq.gauss_sq_abs

/-- info: 'TDLean.Millennium.HeckeC3GaussSq.zeta_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3GaussSq.zeta_sum

/-- info: 'TDLean.Millennium.HeckeC3GaussSq.gaussSq_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3GaussSq.gaussSq_of
