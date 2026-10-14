/-
  TDLean.Spectral.SelfPowerDynamics

  ORACLE: spectral-theory/SelfPowerDynamics.v

  WHAT IS PROVED. All 15 Rocq results and the 2 definitions, for a prime `p`, on the units
  `{1, …, p−1}` and with `selfpow p x = x^x mod p` (`FpField.selfpow`):
  * `selfpow_exp_reduce`: `selfpow p x = pw p x (x mod (p−1))` (Fermat on the exponent);
    `selfpow_pm1`: `selfpow p (p−1) = 1`; `selfpow_0`: `selfpow p 0 = 1` (the `0^0 = 1`
    convention; `0` is not a unit); `selfpow_fixed_1` (`= FpField.selfpow_1`);
  * `selfpow_unit`: the map preserves `{1, …, p−1}`;
  * `selfpow_fixed_iff`: `x^x ≡ x ↔ x^(x−1) ≡ 1`; `selfpow_fixed_ord`: `↔ ord p x ∣ x − 1`;
  * orbits `orbit p x k = selfpow^[k] x` (`orbit_0`, `orbit_S`, `orbit_unit`, `orbit_shift`),
    the Boolean collision search `has_coll`, `orbit_collision` (`i < j ≤ p − 1` with equal
    iterates, pigeonhole), `orbit_eventually_periodic`;
  * `orbit_dlog_step`: `dlog (x^x) = dlog x · x mod (p−1)` for a primitive root `g`;
  * `self_power_dynamics` bundles them.

  MATHLIB IDENTIFICATIONS. `orbit p x k = (selfpow p)^[k] x` by definition (`Nat.iter` is
  `Nat.iterate`); `selfpow_fixed_orderOf`: `selfpow p x = x ↔ orderOf (x : ZMod p) ∣ x − 1`
  (through `ZmodOrder.ord_eq_orderOf`); `selfpow_cast_eq_self_iff`: the fixed points are the
  `x` with `(x : ZMod p)^x = x` in `ZMod p`.

  BEYOND ROCQ. `orbit_isPeriodicPt`: the pre-period and period satisfy `i + d ≤ p − 1` and
  `orbit p x i` is a `Function.IsPeriodicPt (selfpow p) d` (Rocq's `orbit_eventually_periodic`
  drops the bound); `has_coll_true`: the Boolean search succeeds on every unit.

  FINDINGS. All true as stated, none vacuous. `selfpow_fixed_1` restates `FpField.selfpow_1`.
  `orbit_collision` / `orbit_eventually_periodic` use only that `selfpow` maps a finite set of
  size `p − 1` into itself (true for any self-map); nothing specific to `x^x` is involved.
  `selfpow_pm1` also holds for `p = 2` (`1^1 = 1`), not only via "`(−1)^even`".
  Axioms: `[propext, Classical.choice, Quot.sound]` or fewer.
-/
import TDLean.Spectral.FpField

namespace TDLean.Spectral.SelfPowerDynamics

open Finset
open TDLean.Spectral.ZmodPStar TDLean.Spectral.ZmodOrder TDLean.Spectral.PrimitiveRoot
  TDLean.Spectral.DirichletModP TDLean.Spectral.FpField

/-! ## §1 Exponent reduction -/

/-- ORACLE: spectral-theory/SelfPowerDynamics.v : selfpow_exp_reduce.
`x^x mod p = x^(x mod (p−1)) mod p`: the exponent reduces mod `p − 1`, the base stays `x`. -/
theorem selfpow_exp_reduce (p x : ℕ) (hp : p.Prime) (hx : 1 ≤ x ∧ x ≤ p - 1) :
    selfpow p x = pw p x (x % (p - 1)) :=
  pw_mod_pm1 p x x hp hx

/-- ORACLE: spectral-theory/SelfPowerDynamics.v : selfpow_pm1. `(p−1)^(p−1) ≡ 1`. -/
theorem selfpow_pm1 (p : ℕ) (hp : p.Prime) : selfpow p (p - 1) = 1 := by
  have hp2 := hp.two_le
  rw [selfpow_exp_reduce p (p - 1) hp ⟨by omega, le_rfl⟩, Nat.mod_self]
  exact pw_0 p _ hp2

/-! ## §2 Boundary -/

/-- ORACLE: spectral-theory/SelfPowerDynamics.v : selfpow_0.
`selfpow p 0 = 1`, only the convention `0^0 = 1` (`0` is not a unit). -/
theorem selfpow_0 (p : ℕ) (hp : 2 ≤ p) : selfpow p 0 = 1 := by
  simp [selfpow, pw, Nat.mod_eq_of_lt (show 1 < p by omega)]

/-! ## §3 Unit closure -/

/-- ORACLE: spectral-theory/SelfPowerDynamics.v : selfpow_unit. -/
theorem selfpow_unit (p x : ℕ) (hp : p.Prime) (hx : 1 ≤ x ∧ x ≤ p - 1) :
    1 ≤ selfpow p x ∧ selfpow p x ≤ p - 1 :=
  pw_unit p x x hp hx

/-! ## §4 Fixed points -/

/-- ORACLE: spectral-theory/SelfPowerDynamics.v : selfpow_fixed_iff. `x^x ≡ x ↔ x^(x−1) ≡ 1`. -/
theorem selfpow_fixed_iff (p x : ℕ) (hp : p.Prime) (hx : 1 ≤ x ∧ x ≤ p - 1) :
    selfpow p x = x ↔ pw p x (x - 1) = 1 := by
  have hp2 := hp.two_le
  have hxx : x ^ x = x * x ^ (x - 1) := by
    rw [← pow_succ', show x - 1 + 1 = x by omega]
  have hxp : x % p = x := Nat.mod_eq_of_lt (by omega)
  have ha : ¬ p ∣ x := unit_not_div p x hx.1 hx.2
  have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  constructor
  · intro hfix
    have hc : (x * x ^ (x - 1)) % p = (x * 1) % p := by
      rw [← hxx, mul_one, hxp]; exact hfix
    have hm := cancel_mod p x _ 1 hp ha hc
    rw [h1p] at hm; exact hm
  · intro hpw
    change x ^ x % p = x
    rw [hxx, Nat.mul_mod, show x ^ (x - 1) % p = 1 from hpw, mul_one, Nat.mod_mod, hxp]

/-- ORACLE: spectral-theory/SelfPowerDynamics.v : selfpow_fixed_ord.
`x` is fixed iff `ord p x ∣ x − 1`. -/
theorem selfpow_fixed_ord (p x : ℕ) (hp : p.Prime) (hx : 1 ≤ x ∧ x ≤ p - 1) :
    selfpow p x = x ↔ ord p x ∣ x - 1 := by
  have hp2 := hp.two_le
  rw [selfpow_fixed_iff p x hp hx]
  constructor
  · exact ord_divides p x _ hp hx
  · rintro ⟨m, hm⟩
    rw [hm]; exact pw_pow_ord_mul p x _ m hp2 (ord_period p x hp hx)

/-- The fixed-point criterion with mathlib's `orderOf` in `ZMod p`. -/
theorem selfpow_fixed_orderOf (p x : ℕ) (hp : p.Prime) (hx : 1 ≤ x ∧ x ≤ p - 1) :
    selfpow p x = x ↔ orderOf (x : ZMod p) ∣ x - 1 := by
  rw [selfpow_fixed_ord p x hp hx, ord_eq_orderOf p x hp hx]

/-- The fixed points are the solutions of `x^x = x` in `ZMod p`. -/
theorem selfpow_cast_eq_self_iff (p x : ℕ) (hx : x < p) :
    selfpow p x = x ↔ (x : ZMod p) ^ x = x := by
  rw [← selfpow_cast]
  constructor
  · intro h; rw [h]
  · intro h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, selfpow, pw, Nat.mod_mod] at h
    exact h

/-- ORACLE: spectral-theory/SelfPowerDynamics.v : selfpow_fixed_1. Restates `selfpow_1`. -/
theorem selfpow_fixed_1 (p : ℕ) (hp : 2 ≤ p) : selfpow p 1 = 1 := selfpow_1 p hp

/-! ## §5 Orbits and eventual periodicity -/

/-- ORACLE (definition): spectral-theory/SelfPowerDynamics.v : orbit.
`Nat.iter k (selfpow p) x`, i.e. `(selfpow p)^[k] x`. -/
def orbit (p x k : ℕ) : ℕ := (selfpow p)^[k] x

/-- ORACLE: spectral-theory/SelfPowerDynamics.v : orbit_0. -/
theorem orbit_0 (p x : ℕ) : orbit p x 0 = x := rfl

/-- ORACLE: spectral-theory/SelfPowerDynamics.v : orbit_S. -/
theorem orbit_S (p x k : ℕ) : orbit p x (k + 1) = selfpow p (orbit p x k) :=
  Function.iterate_succ_apply' _ _ _

/-- ORACLE: spectral-theory/SelfPowerDynamics.v : orbit_unit. -/
theorem orbit_unit (p x k : ℕ) (hp : p.Prime) (hx : 1 ≤ x ∧ x ≤ p - 1) :
    1 ≤ orbit p x k ∧ orbit p x k ≤ p - 1 := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [orbit_S]; exact selfpow_unit p _ hp ih

/-- ORACLE: spectral-theory/SelfPowerDynamics.v : orbit_shift. -/
theorem orbit_shift (p x i j : ℕ) (hij : orbit p x i = orbit p x j) (e : ℕ) :
    orbit p x (i + e) = orbit p x (j + e) := by
  induction e with
  | zero => simpa using hij
  | succ e ih => rw [← add_assoc, ← add_assoc, orbit_S, orbit_S, ih]

/-- ORACLE (definition): spectral-theory/SelfPowerDynamics.v : has_coll.
Is there `i < j < p` with equal iterates? -/
def has_coll (p x : ℕ) : Bool :=
  (List.range p).any fun i =>
    (List.range p).any fun j => decide (i < j) && (orbit p x i == orbit p x j)

/-- ORACLE: spectral-theory/SelfPowerDynamics.v : orbit_collision.
Pigeonhole: `p` iterates in the `p − 1` units, so two of them agree, with `i < j ≤ p − 1`. -/
theorem orbit_collision (p x : ℕ) (hp : p.Prime) (hx : 1 ≤ x ∧ x ≤ p - 1) :
    ∃ i j, i < j ∧ j ≤ p - 1 ∧ orbit p x i = orbit p x j := by
  have hp2 := hp.two_le
  have hmaps : ∀ k ∈ range p, orbit p x k ∈ Icc 1 (p - 1) := fun k _ =>
    mem_Icc.2 (orbit_unit p x k hp hx)
  have hcard : (Icc 1 (p - 1)).card < (range p).card := by simp; omega
  obtain ⟨a, ha, b, hb, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [mem_range] at ha hb
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨a, b, h, by omega, heq⟩
  · exact ⟨b, a, h, by omega, heq.symm⟩

/-- Beyond Rocq: the Boolean search `has_coll` succeeds on every unit. -/
theorem has_coll_true (p x : ℕ) (hp : p.Prime) (hx : 1 ≤ x ∧ x ≤ p - 1) :
    has_coll p x = true := by
  obtain ⟨i, j, hij, hj, he⟩ := orbit_collision p x hp hx
  have hp2 := hp.two_le
  simp only [has_coll, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  exact ⟨i, by omega, j, by omega, hij, he⟩

/-- ORACLE: spectral-theory/SelfPowerDynamics.v : orbit_eventually_periodic. -/
theorem orbit_eventually_periodic (p x : ℕ) (hp : p.Prime) (hx : 1 ≤ x ∧ x ≤ p - 1) :
    ∃ i d, 1 ≤ d ∧ ∀ e, orbit p x (i + e + d) = orbit p x (i + e) := by
  obtain ⟨i, j, hij, _, he⟩ := orbit_collision p x hp hx
  refine ⟨i, j - i, by omega, fun e => ?_⟩
  rw [show i + e + (j - i) = j + e by omega]
  exact (orbit_shift p x i j he e).symm

/-- Beyond Rocq: pre-period plus period is at most `p − 1`, and `orbit p x i` is a periodic
point of `selfpow p` (mathlib's `Function.IsPeriodicPt`) of period `d`. -/
theorem orbit_isPeriodicPt (p x : ℕ) (hp : p.Prime) (hx : 1 ≤ x ∧ x ≤ p - 1) :
    ∃ i d, 1 ≤ d ∧ i + d ≤ p - 1 ∧ Function.IsPeriodicPt (selfpow p) d (orbit p x i) := by
  obtain ⟨i, j, hij, hj, he⟩ := orbit_collision p x hp hx
  refine ⟨i, j - i, by omega, by omega, ?_⟩
  change (selfpow p)^[j - i] ((selfpow p)^[i] x) = (selfpow p)^[i] x
  rw [← Function.iterate_add_apply, show j - i + i = j by omega]
  exact he.symm

/-! ## §6 Discrete-log form of one step -/

/-- ORACLE: spectral-theory/SelfPowerDynamics.v : orbit_dlog_step.
For a primitive root `g`, `dlog (x^x) = dlog x · x mod (p−1)`. -/
theorem orbit_dlog_step (p g x : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (hx : 1 ≤ x ∧ x ≤ p - 1) :
    dlog p g (selfpow p x) = dlog p g x * x % (p - 1) :=
  (dlog_triad p g x hp hg hord hx).2.2

/-- ORACLE: spectral-theory/SelfPowerDynamics.v : self_power_dynamics. -/
theorem self_power_dynamics (p : ℕ) (hp : p.Prime) :
    (∀ x, 1 ≤ x ∧ x ≤ p - 1 → selfpow p x = pw p x (x % (p - 1))) ∧
    (∀ x, 1 ≤ x ∧ x ≤ p - 1 → 1 ≤ selfpow p x ∧ selfpow p x ≤ p - 1) ∧
    selfpow p 0 = 1 ∧ selfpow p 1 = 1 ∧ selfpow p (p - 1) = 1 ∧
    (∀ x, 1 ≤ x ∧ x ≤ p - 1 → (selfpow p x = x ↔ ord p x ∣ x - 1)) ∧
    (∀ x, 1 ≤ x ∧ x ≤ p - 1 →
      ∃ i d, 1 ≤ d ∧ ∀ e, orbit p x (i + e + d) = orbit p x (i + e)) :=
  ⟨fun x hx => selfpow_exp_reduce p x hp hx, fun x hx => selfpow_unit p x hp hx,
    selfpow_0 p hp.two_le, selfpow_1 p hp.two_le, selfpow_pm1 p hp,
    fun x hx => selfpow_fixed_ord p x hp hx, fun x hx => orbit_eventually_periodic p x hp hx⟩

end TDLean.Spectral.SelfPowerDynamics
