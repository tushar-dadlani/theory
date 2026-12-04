import TDLean.Millennium.HeckeC4Cocycle
import TDLean.Millennium.BSDGaussLeg

/-!
# Hecke C4: cocycle uniqueness and the Gauss-sum step ("Hecke form of `S_p`")

Piece **C4** of `docs/hecke_scoping.md` §3 (the algebraic side of route C). Two parts:

1. **Cocycle uniqueness** (`HeckeC4Cocycle.lean`, re-exported here): an odd function on
   `G ∖ {0}` (`G` torsion) satisfying `E(u + v) = E(u) + E(v) + s(u, v)` on `u, v, u + v ≠ 0` is
   unique when values lie in a torsion-free group (`cocycle_unique`, `cocycle_unique_exact`).
2. **The Gauss-sum step** (this file). Over any commutative ring `R`, for an odd prime `p`
   (`TDLean.Factor.EuclidLoop.IsPrime`, `3 ≤ p`), `ζ ∈ R` with `ζ^p = 1`, `χ = (·/p)` the
   choice-free Legendre symbol `BSD.CF.leg` of `BSDGaussLeg.lean`
   (`leg p u = #{Y < p : Y² ≡ u} − 1`, with `leg_mul`, `sum_leg`), and
   `τ = Σ_{a<p} χ(a) ζ^a` (`gaussTau`):

   * `gauss_twist`: `Σ_{a<p} χ(a) ζ^{a·m} = χ(m) · τ` for every `m : ℕ`
     (`p ∤ m`: reindex `a ↦ a·m mod p`, a bijection of `[0, p)` with inverse `z ↦ z·m^{p−2}`;
     `p ∣ m`: both sides vanish by `Σ χ = 0`);
   * **`hecke_Sp`**: if `κ(a) = c · Σ_{β ∈ l} ζ^{a·N(β)} · e(β)` for all `a < p`
     (`l : List B` a finite index list, `N : B → ℕ`, `e : B → R`), then
     `Σ_{a<p} χ(a) κ(a) = c · τ · Σ_{β ∈ l} χ(N β) · e(β)`.

   With (K′) of `docs/hecke_scoping.md` §0 (`κ(4a/p) = ((1 − i)/p) Σ_{β ∈ ℤ[i]/p} ζ_p^{a·Nβ}
   E(t + [β]P_p)`), `hecke_Sp` is exactly Hecke's formula
   `S_p = ((1 − i) τ_p / p) Σ_β (Nβ/p) E(t + [β]P_p)` (the `a = 0` term has `χ(0) = 0`, so the sum
   over `a < p` is Birch's sum over `1 ≤ a ≤ p − 1`).

Sums are hand-rolled recursions (`rsum` over `[0, m)`, `lsum` over a `List`): mathlib's
`Finset.sum` leaks `Classical.choice`.

**Not proved here:** (K′) itself, the termwise identity (pieces C1–C3 of §3); this file is the
algebra that turns (K′) into Hecke's formula for `S_p` and fixes `E` uniquely.

Choice-free (`[propext, Quot.sound]`; guards at the end).
-/

namespace TDLean.Millennium.HeckeC4

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF (leg leg_mul leg_dvd leg_unit leg_periodic sum_leg sumZ
  cast_nat_mod eq_of_dvd_lt invp invp_mul)

section sums

variable {R : Type*} [CommRing R]

/-! ## 1. Hand-rolled sums over `[0, m)` and over a list -/

/-- `Σ_{y<m} g y` in `R`. -/
def rsum (g : ℕ → R) : ℕ → R
  | 0 => 0
  | m + 1 => rsum g m + g m

theorem rsum_succ (g : ℕ → R) (m : ℕ) : rsum g (m + 1) = rsum g m + g m := rfl

theorem rsum_congr {g h : ℕ → R} : ∀ m, (∀ y, y < m → g y = h y) → rsum g m = rsum h m
  | 0, _ => rfl
  | m + 1, H => by
    rw [rsum_succ, rsum_succ, rsum_congr m (fun y hy => H y (by omega)), H m (by omega)]

theorem rsum_add (g h : ℕ → R) : ∀ m, rsum (fun y => g y + h y) m = rsum g m + rsum h m
  | 0 => by change (0 : R) = 0 + 0; rw [add_zero]
  | m + 1 => by rw [rsum_succ, rsum_succ, rsum_succ, rsum_add g h m]; ring

theorem rsum_mul_left (c : R) (g : ℕ → R) : ∀ m, rsum (fun y => c * g y) m = c * rsum g m
  | 0 => by change (0 : R) = c * 0; rw [mul_zero]
  | m + 1 => by rw [rsum_succ, rsum_succ, rsum_mul_left c g m]; ring

theorem rsum_zero : ∀ m : ℕ, rsum (fun _ => (0 : R)) m = 0
  | 0 => rfl
  | m + 1 => by rw [rsum_succ, rsum_zero m, add_zero]

theorem rsum_swap (F : ℕ → ℕ → R) (n : ℕ) : ∀ m,
    rsum (fun y => rsum (fun z => F y z) n) m = rsum (fun z => rsum (fun y => F y z) m) n
  | 0 => (rsum_zero n).symm
  | m + 1 => by
    rw [rsum_succ, rsum_swap F n m, ← rsum_add]
    rfl

theorem rsum_single (h : ℕ → R) (t : ℕ) : ∀ m, t < m →
    rsum (fun z => if z = t then h z else 0) m = h t
  | 0, ht => absurd ht (Nat.not_lt_zero _)
  | m + 1, ht => by
    rw [rsum_succ]
    by_cases hm : m = t
    · subst hm
      rw [if_pos rfl, rsum_congr m (h := fun _ => 0) (fun y hy => if_neg (by omega)),
        rsum_zero, zero_add]
    · rw [if_neg hm, rsum_single h t m (by omega), add_zero]

/-- Casting an integer sum `BSD.CF.sumZ` into `R`. -/
theorem rsum_cast (g : ℕ → ℤ) : ∀ m, rsum (fun y => ((g y : ℤ) : R)) m = ((sumZ g m : ℤ) : R)
  | 0 => by change (0 : R) = ((0 : ℤ) : R); rw [Int.cast_zero]
  | m + 1 => by
    rw [rsum_succ, rsum_cast g m]
    change _ = ((sumZ g m + g m : ℤ) : R)
    rw [Int.cast_add]

/-- **A sum is invariant under a bijection of `[0, n)`** (given with its inverse). -/
theorem rsum_perm (n : ℕ) (g : ℕ → R) (τ σ : ℕ → ℕ) (hτ : ∀ y, y < n → τ y < n)
    (hσ : ∀ z, z < n → σ z < n) (key : ∀ y z, y < n → z < n → (τ y = z ↔ y = σ z)) :
    rsum (fun y => g (τ y)) n = rsum g n := by
  calc rsum (fun y => g (τ y)) n
      = rsum (fun y => rsum (fun z => if z = τ y then g z else 0) n) n :=
        rsum_congr n fun y hy => (rsum_single g (τ y) n (hτ y hy)).symm
    _ = rsum (fun z => rsum (fun y => if z = τ y then g z else 0) n) n := rsum_swap _ n n
    _ = rsum g n := by
        refine rsum_congr n fun z hz => ?_
        rw [rsum_congr n (h := fun y => if y = σ z then (fun _ => g z) y else 0) fun y hy => ?_]
        · exact rsum_single (fun _ => g z) (σ z) n (hσ z hz)
        · change (if z = τ y then g z else 0) = (if y = σ z then g z else 0)
          by_cases h : y = σ z
          · rw [if_pos h, if_pos ((key y z hy hz).mpr h).symm]
          · rw [if_neg h, if_neg (fun h' => h ((key y z hy hz).mp h'.symm))]

/-- `Σ_{β ∈ l} f β` in `R`. -/
def lsum {B : Type*} (f : B → R) : List B → R
  | [] => 0
  | b :: l => f b + lsum f l

theorem lsum_congr {B : Type*} {f g : B → R} : ∀ l : List B, (∀ b, f b = g b) → lsum f l = lsum g l
  | [], _ => rfl
  | b :: l, H => by
    change f b + lsum f l = g b + lsum g l
    rw [H b, lsum_congr l H]

theorem lsum_mul_left {B : Type*} (c : R) (f : B → R) :
    ∀ l : List B, lsum (fun b => c * f b) l = c * lsum f l
  | [] => by change (0 : R) = c * 0; rw [mul_zero]
  | b :: l => by
    change c * f b + lsum (fun b => c * f b) l = c * (f b + lsum f l)
    rw [lsum_mul_left c f l]; ring

/-- Swapping a range sum and a list sum. -/
theorem rsum_lsum {B : Type*} (F : ℕ → B → R) (l : List B) : ∀ m,
    rsum (fun a => lsum (fun b => F a b) l) m = lsum (fun b => rsum (fun a => F a b) m) l
  | 0 => by
    change (0 : R) = lsum (fun b => rsum (fun a => F a b) 0) l
    induction l with
    | nil => rfl
    | cons b l ih => change (0 : R) = 0 + lsum _ l; rw [← ih, add_zero]
  | m + 1 => by
    rw [rsum_succ, rsum_lsum F l m]
    induction l with
    | nil => change (0 : R) + 0 = 0; rw [add_zero]
    | cons b l ih =>
      change (rsum (fun a => F a b) _ + lsum _ l) + (F _ b + lsum _ l)
        = (rsum (fun a => F a b) _ + F _ b) + lsum _ l
      rw [← ih]; ring

end sums

/-! ## 2. Multiplication by a unit is a bijection of `[0, p)` -/

/-- `(y·m) mod p = z ↔ y = (z·i) mod p` for `y, z < p` and `m·i ≡ 1 (mod p)`. -/
theorem mulmod_key {p m i y z : ℕ} (hy : y < p) (hz : z < p) (hmi : (p : ℤ) ∣ (m : ℤ) * i - 1) :
    (y * m) % p = z ↔ y = (z * i) % p := by
  have hp0 : 0 < p := by omega
  obtain ⟨c, hc⟩ := hmi
  constructor
  · intro h
    obtain ⟨q1, hq1⟩ := cast_nat_mod (z * i) p
    obtain ⟨q2, hq2⟩ := cast_nat_mod (y * m) p
    rw [h] at hq2
    push_cast at hq2
    refine eq_of_dvd_lt hy (Nat.mod_lt _ hp0) ⟨-(y : ℤ) * c + q2 * i + q1, ?_⟩
    rw [hq1]
    push_cast
    linear_combination (-(y : ℤ)) * hc - (i : ℤ) * hq2
  · intro h
    obtain ⟨q1, hq1⟩ := cast_nat_mod (y * m) p
    obtain ⟨q2, hq2⟩ := cast_nat_mod (z * i) p
    rw [← h] at hq2
    push_cast at hq2
    refine eq_of_dvd_lt (Nat.mod_lt _ hp0) hz ⟨(z : ℤ) * c - q2 * m - q1, ?_⟩
    rw [hq1]
    push_cast
    linear_combination (z : ℤ) * hc + (m : ℤ) * hq2

/-! ## 3. The Gauss sum -/

section gauss

variable {R : Type*} [CommRing R]

/-- The Gauss sum `τ = Σ_{a<p} (a/p) ζ^a`. -/
def gaussTau (p : ℕ) (ζ : R) : R := rsum (fun a => ((leg p (a : ℤ) : ℤ) : R) * ζ ^ a) p

theorem pow_mod_p {p : ℕ} {ζ : R} (hζ : ζ ^ p = 1) (b : ℕ) : ζ ^ b = ζ ^ (b % p) := by
  conv_lhs => rw [← Nat.div_add_mod b p]
  rw [pow_add, pow_mul, hζ, one_pow, one_mul]

theorem not_dvd_of_mod {p m : ℕ} (hp0 : 0 < p) (hm : m % p ≠ 0) : ¬ (p : ℤ) ∣ (m : ℤ) := by
  intro ⟨k, hk⟩
  obtain ⟨q, hq⟩ := cast_nat_mod m p
  exact BSD.CF.not_dvd_of_lt (Nat.pos_of_ne_zero hm) (Nat.mod_lt m hp0)
    ⟨k - q, by rw [hq, hk]; ring⟩

/-- **The twisted Gauss sum**: `Σ_{a<p} (a/p) ζ^{a·m} = (m/p) · τ` for every `m`. -/
theorem gauss_twist {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) {ζ : R} (hζ : ζ ^ p = 1) (m : ℕ) :
    rsum (fun a => ((leg p (a : ℤ) : ℤ) : R) * ζ ^ (a * m)) p
      = ((leg p (m : ℤ) : ℤ) : R) * gaussTau p ζ := by
  have hp0 : 0 < p := by omega
  by_cases hm : m % p = 0
  · -- `p ∣ m`: `ζ^{am} = 1`, `Σ χ = 0`, `χ(m) = 0`
    obtain ⟨k, hk⟩ : p ∣ m := Nat.dvd_of_mod_eq_zero hm
    have hl : leg p (m : ℤ) = 0 := leg_dvd hp ⟨(k : ℤ), by rw [hk]; push_cast; ring⟩
    rw [hl, Int.cast_zero, zero_mul,
      rsum_congr p (h := fun a => ((leg p (a : ℤ) : ℤ) : R)) (fun a _ => by
        rw [hk, show a * (p * k) = p * (a * k) by ring, pow_mul, hζ, one_pow, mul_one]),
      rsum_cast (fun a => leg p (a : ℤ)) p, sum_leg hp, Int.cast_zero]
  · -- `p ∤ m`: reindex by `a ↦ a·m mod p`
    have hmd := not_dvd_of_mod hp0 hm
    set g : ℕ → R := fun b => ((leg p (b : ℤ) : ℤ) : R) * ζ ^ b with hg
    have hper : ∀ b, g b = g (b % p) := fun b => by
      simp only [hg]
      rw [leg_periodic p (b : ℤ), ← Int.natCast_emod, ← pow_mod_p hζ b]
    have hsq : leg p (m : ℤ) * leg p (m : ℤ) = 1 := by
      rcases leg_unit hp h3 (m : ℤ) hmd with h | h <;> rw [h] <;> rfl
    have term : ∀ a : ℕ, ((leg p (a : ℤ) : ℤ) : R) * ζ ^ (a * m)
        = ((leg p (m : ℤ) : ℤ) : R) * g ((a * m) % p) := fun a => by
      rw [← hper]
      simp only [hg]
      rw [Nat.cast_mul, leg_mul hp h3, ← mul_assoc, ← Int.cast_mul,
        show leg p (m : ℤ) * (leg p (a : ℤ) * leg p (m : ℤ))
          = leg p (a : ℤ) * (leg p (m : ℤ) * leg p (m : ℤ)) by ring, hsq, Int.mul_one]
    rw [rsum_congr p (fun a _ => term a), rsum_mul_left]
    congr 1
    exact rsum_perm p g (fun a => (a * m) % p) (fun z => (z * invp p m) % p)
      (fun _ _ => Nat.mod_lt _ hp0) (fun _ _ => Nat.mod_lt _ hp0)
      (fun y z hy hz => mulmod_key hy hz (invp_mul hp m hmd))

/-- **Hecke form of `S_p`.** If `κ(a) = c · Σ_{β ∈ l} ζ^{a·N(β)} e(β)` for every `a < p`, then
`Σ_{a<p} (a/p) κ(a) = c · τ · Σ_{β ∈ l} (N β / p) e(β)`. -/
theorem hecke_Sp {B : Type*} {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) {ζ : R} (hζ : ζ ^ p = 1)
    (c : R) (l : List B) (N : B → ℕ) (e : B → R) (κ : ℕ → R)
    (hκ : ∀ a, a < p → κ a = c * lsum (fun β => ζ ^ (a * N β) * e β) l) :
    rsum (fun a => ((leg p (a : ℤ) : ℤ) : R) * κ a) p
      = c * gaussTau p ζ * lsum (fun β => ((leg p (N β : ℤ) : ℤ) : R) * e β) l := by
  have step1 : ∀ a, a < p → ((leg p (a : ℤ) : ℤ) : R) * κ a
      = c * lsum (fun β => e β * (((leg p (a : ℤ) : ℤ) : R) * ζ ^ (a * N β))) l := by
    intro a ha
    rw [hκ a ha, ← lsum_mul_left c (fun β => ζ ^ (a * N β) * e β) l,
      ← lsum_mul_left ((leg p (a : ℤ) : ℤ) : R) _ l,
      ← lsum_mul_left c (fun β => e β * (((leg p (a : ℤ) : ℤ) : R) * ζ ^ (a * N β))) l]
    exact lsum_congr l fun β => by ring
  have hs := rsum_lsum (fun a β => e β * (((leg p (a : ℤ) : ℤ) : R) * ζ ^ (a * N β))) l p
  beta_reduce at hs
  rw [rsum_congr p step1, rsum_mul_left, hs,
    lsum_congr l (g := fun β => gaussTau p ζ * (((leg p (N β : ℤ) : ℤ) : R) * e β))
      (fun β => by
        rw [rsum_mul_left, gauss_twist hp h3 hζ (N β)]; ring),
    lsum_mul_left, mul_assoc]

end gauss

end TDLean.Millennium.HeckeC4

/-- info: 'TDLean.Millennium.HeckeC4.rsum_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC4.rsum_perm
/-- info: 'TDLean.Millennium.HeckeC4.gauss_twist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC4.gauss_twist
/-- info: 'TDLean.Millennium.HeckeC4.hecke_Sp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC4.hecke_Sp
