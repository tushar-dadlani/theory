import TDLean.Millennium.LemniscateIntegral

/-!
# Lemma A in integrality form: the `μ₄`-orbit sum (piece V2, §2.2)

Piece **V2** of `docs/v_scoping.md` §2.2 (§2.1 is `LemniscateIntegral.lean`).

## Statement

In a commutative ring with `i² = −1` and `1/2` (`HalfI`), with all inverses given as **data**
(hypotheses `a·a' = 1`, no `≠ 0`, no `Field`): let `x` have doubling image `x_2 = x(2P)`
(`x_2·4x(x² − 1) = (x² + 1)²`), `s = 1/(x² + 1)`, `t = 1/(2ix)`, `x_M = (x² − 1)·t = x((1+i)P)`,
`u = (1+i)³·s`. Then

* `u_sq`: `u²·(x²·x_M·x_2) = −1`; `u_sq_inv`: `u² = −(1/x)²·(1/x_M)·(1/x_2)`;
* `orbit_sum_eq`: `2(1+i)(x² − 1)·s = 2·x·x_M·u` (the `μ₄`-orbit sum is `2 ×` a product of
  integral elements);
* `w_sq`: `w² = −x_M·(1/x_2)` for `w = (1+i)(x² − 1)·s`.

**Orbits with explicit inverses** (`InvOrbit`): a periodic doubling orbit carrying inverses
`xinv j` of `x_j` and `minv j` of `x_j² − 1` (the inverse `pinv j` of `x_j² + 1` is derived).
`InvOrbit.periodic`, `InvOrbit.shift1` (the orbit of `2P`), `InvOrbit.mapM` (the orbit of
`(1+i)P`, via `comm_step_inv`, the explicit-inverse form of `LemniscateOddTorsion.lemn_comm_step`),
and `InvOrbit.int_x`, `InvOrbit.int_xinv`: every `x_j` is integral over `Z₂` and every `1/x_j` over
`ℤ` (applied to `mapM` and `shift1` this covers `x_M`, `1/x_M`, `x_2`, `1/x_2`).

## Role

Replaces `LemniscateOddTorsion.lemnA_mu4_sum` (valuation form) by the integrality form consumed by
V3/V4 (`16 ∣ S_p`). **Not done here:** V1, V3, V5, C1–C3, C5.

Choice-free (`[propext, Quot.sound]`; guards at the end).
-/

namespace TDLean.Millennium.LemniscateIntegral

open TDLean.Millennium.LocalNakayama

/-- `i` with `i² = −1` and `h = 1/2`. -/
structure HalfI (R : Type*) [CommRing R] where
  i : R
  hi : i ^ 2 = -1
  h : R
  hh : 2 * h = 1

/-- A periodic doubling orbit with explicit inverses of `x_j` and `x_j² − 1`. -/
structure InvOrbit (R : Type*) [CommRing R] where
  xs : ℕ → R
  k : ℕ
  hk : 1 ≤ k
  step : ∀ j, xs (j + 1) * (4 * xs j * (xs j ^ 2 - 1)) = (xs j ^ 2 + 1) ^ 2
  per : xs k = xs 0
  xinv : ℕ → R
  minv : ℕ → R
  hx : ∀ j, xs j * xinv j = 1
  hm : ∀ j, (xs j ^ 2 - 1) * minv j = 1

section general

variable {R : Type*} [CommRing R] (H : HalfI R)

theorem inv_unique {a b c : R} (hb : a * b = 1) (hc : a * c = 1) : b = c := by
  linear_combination c * hb - b * hc

/-- The doubling step determines the next point: `x' = (x² + 1)²·(1/4)·(1/x)·(1/(x² − 1))`. -/
theorem next_eq {x x' w v : R} (hw : x * w = 1) (hv : (x ^ 2 - 1) * v = 1)
    (st : x' * (4 * x * (x ^ 2 - 1)) = (x ^ 2 + 1) ^ 2) :
    x' = (x ^ 2 + 1) ^ 2 * H.h ^ 2 * w * v := by
  linear_combination H.h ^ 2 * w * v * st
    - x' * ((2 * H.h + 1) * (x * w) * ((x ^ 2 - 1) * v) * H.hh
      + ((x ^ 2 - 1) * v) * hw + hv)

/-- **`D ∘ M = M ∘ D`** with an explicit inverse `q` of `2ix` (cf. `lemn_comm_step`). -/
theorem comm_step_inv {x x' y y' q : R} (hq : (2 * H.i * x) * q = 1)
    (hy : y * (2 * H.i * x) = x ^ 2 - 1)
    (hxx : x' * (4 * x * (x ^ 2 - 1)) = (x ^ 2 + 1) ^ 2)
    (hyy : y' * (2 * H.i * x') = x' ^ 2 - 1) :
    y' * (4 * y * (y ^ 2 - 1)) = (y ^ 2 + 1) ^ 2 := by
  have hi := H.hi
  have hh : y' * (2 * H.i * (x ^ 2 + 1) ^ 2 * (4 * x * (x ^ 2 - 1)))
      = ((x ^ 2 + 1) ^ 2) ^ 2 - (4 * x * (x ^ 2 - 1)) ^ 2 := by
    linear_combination (4 * x * (x ^ 2 - 1)) ^ 2 * hyy
      + ((x ^ 2 + 1) ^ 2 + x' * (4 * x * (x ^ 2 - 1))
        - 2 * H.i * y' * (4 * x * (x ^ 2 - 1))) * hxx
  have hp : y' * (4 * (x ^ 2 - 1) * (2 * H.i * x) * ((x ^ 2 - 1) ^ 2 - (2 * H.i * x) ^ 2))
      = ((x ^ 2 - 1) ^ 2 + (2 * H.i * x) ^ 2) ^ 2 := by
    linear_combination hh + (-32 * H.i * x ^ 3 * (x ^ 2 - 1) * y'
      - 4 * x ^ 2 * (2 * (x ^ 2 - 1) ^ 2 + 4 * H.i ^ 2 * x ^ 2 - 4 * x ^ 2)) * hi
  rw [← hy] at hp
  linear_combination q ^ 4 * hp
    - ((2 * H.i * x * q) ^ 3 + (2 * H.i * x * q) ^ 2 + 2 * H.i * x * q + 1)
      * (y' * (4 * y * (y ^ 2 - 1)) - (y ^ 2 + 1) ^ 2) * hq

/-! ## The `μ₄`-orbit sum identities -/

variable {x x2 s t : R}

theorem one_add_i_pow_six : (1 + H.i) ^ 6 = -8 * H.i := by
  have h2 : (1 + H.i) ^ 2 = 2 * H.i := by linear_combination H.hi
  calc (1 + H.i) ^ 6 = ((1 + H.i) ^ 2) ^ 3 := by ring
    _ = (2 * H.i) ^ 3 := by rw [h2]
    _ = -8 * H.i := by linear_combination 8 * H.i * H.hi

/-- **`u² = −1/(x²·x_M·x_2)`**, division-free: `u²·(x²·x_M·x_2) = −1`. -/
theorem u_sq (hs : (x ^ 2 + 1) * s = 1) (ht : (2 * H.i * x) * t = 1)
    (st : x2 * (4 * x * (x ^ 2 - 1)) = (x ^ 2 + 1) ^ 2) :
    ((1 + H.i) ^ 3 * s) ^ 2 * (x ^ 2 * ((x ^ 2 - 1) * t) * x2) = -1 := by
  linear_combination (s ^ 2 * x ^ 2 * (x ^ 2 - 1) * t * x2) * one_add_i_pow_six H
    + (-2 * H.i * s ^ 2 * t * x) * st - (s * (x ^ 2 + 1)) ^ 2 * ht
    - ((x ^ 2 + 1) * s + 1) * hs

/-- `u² = −(1/x)²·(1/x_M)·(1/x_2)`: `u` is a root of a monic quadratic over the ring generated
by the (integral) inverses. -/
theorem u_sq_inv (hs : (x ^ 2 + 1) * s = 1) (ht : (2 * H.i * x) * t = 1)
    (st : x2 * (4 * x * (x ^ 2 - 1)) = (x ^ 2 + 1) ^ 2) {a bM c2 : R} (ha : x * a = 1)
    (hbM : ((x ^ 2 - 1) * t) * bM = 1) (hc2 : x2 * c2 = 1) :
    ((1 + H.i) ^ 3 * s) ^ 2 = -(a ^ 2 * bM * c2) := by
  have hu := u_sq H hs ht st
  linear_combination (a ^ 2 * bM * c2) * hu
    - ((1 + H.i) ^ 3 * s) ^ 2 * ((x * a + 1) * (((x ^ 2 - 1) * t) * bM) * (x2 * c2) * ha
      + (x2 * c2) * hbM + hc2)

/-- **The `μ₄`-orbit sum**: `2(1+i)(x² − 1)/(x² + 1) = 2·x·x_M·u`. -/
theorem orbit_sum_eq (ht : (2 * H.i * x) * t = 1) :
    2 * (1 + H.i) * (x ^ 2 - 1) * s = 2 * x * ((x ^ 2 - 1) * t) * ((1 + H.i) ^ 3 * s) := by
  linear_combination (-2 * (1 + H.i) * (x ^ 2 - 1) * s) * ht
    - 2 * x * (x ^ 2 - 1) * t * s * (1 + H.i) * H.hi

/-- `1/x_2 = 4x(x² − 1)/(x² + 1)²`. -/
theorem inv_x2_eq (hs : (x ^ 2 + 1) * s = 1)
    (st : x2 * (4 * x * (x ^ 2 - 1)) = (x ^ 2 + 1) ^ 2) {c2 : R} (hc2 : x2 * c2 = 1) :
    c2 = 4 * x * (x ^ 2 - 1) * s ^ 2 := by
  linear_combination (-c2 * s ^ 2) * st - c2 * ((x ^ 2 + 1) * s + 1) * hs
    + 4 * x * (x ^ 2 - 1) * s ^ 2 * hc2

/-- **`w² = −x_M/x_2`** for `w = (1+i)(x² − 1)/(x² + 1)`. -/
theorem w_sq (hs : (x ^ 2 + 1) * s = 1) (ht : (2 * H.i * x) * t = 1)
    (st : x2 * (4 * x * (x ^ 2 - 1)) = (x ^ 2 + 1) ^ 2) {c2 : R} (hc2 : x2 * c2 = 1) :
    ((1 + H.i) * (x ^ 2 - 1) * s) ^ 2 = -((x ^ 2 - 1) * t) * c2 := by
  rw [inv_x2_eq hs st hc2]
  linear_combination ((x ^ 2 - 1) ^ 2 * s ^ 2 * (1 + 4 * x * t)) * H.hi
    + (-2 * H.i * (x ^ 2 - 1) ^ 2 * s ^ 2) * ht

end general

/-! ## Orbits with explicit inverses -/

namespace InvOrbit

variable {R : Type*} [CommRing R] (H : HalfI R) (O : InvOrbit R)

/-- The inverse of `x_j² + 1`: `(x_j² + 1)·(1/x_{j+1})·(1/4)·(1/x_j)·(1/(x_j² − 1))`. -/
def pinv (j : ℕ) : R := (O.xs j ^ 2 + 1) * O.xinv (j + 1) * H.h ^ 2 * O.xinv j * O.minv j

theorem hp (j : ℕ) : (O.xs j ^ 2 + 1) * O.pinv H j = 1 := by
  unfold pinv
  linear_combination (-(O.xinv (j + 1) * H.h ^ 2 * O.xinv j * O.minv j)) * O.step j
    + (2 * H.h + 1) * (O.xs (j + 1) * O.xinv (j + 1)) * (O.xs j * O.xinv j)
      * ((O.xs j ^ 2 - 1) * O.minv j) * H.hh
    + (O.xs j * O.xinv j) * ((O.xs j ^ 2 - 1) * O.minv j) * O.hx (j + 1)
    + ((O.xs j ^ 2 - 1) * O.minv j) * O.hx j + O.hm j

include H in
/-- Periodicity: `x_{j+k} = x_j`. -/
theorem periodic : ∀ j, O.xs (j + O.k) = O.xs j
  | 0 => by rw [Nat.zero_add, O.per]
  | j + 1 => by
    have ih := periodic j
    have hw := O.hx (j + O.k)
    have hv := O.hm (j + O.k)
    have s1 := O.step (j + O.k)
    rw [ih] at hw hv s1
    rw [Nat.add_right_comm, next_eq H hw hv s1, next_eq H hw hv (O.step j)]

/-- The orbit of `2P`: `x'_j = x_{j+1}`. -/
def shift1 : InvOrbit R where
  xs j := O.xs (j + 1)
  k := O.k
  hk := O.hk
  step j := O.step (j + 1)
  per := by
    have h := O.periodic H 1
    rw [Nat.add_comm] at h
    exact h
  xinv j := O.xinv (j + 1)
  minv j := O.minv (j + 1)
  hx j := O.hx (j + 1)
  hm j := O.hm (j + 1)

/-- `1/(2i x_j) = (1/2)·(−i)·(1/x_j)`. -/
def tinv (j : ℕ) : R := H.h * (-H.i) * O.xinv j

theorem ht (j : ℕ) : (2 * H.i * O.xs j) * O.tinv H j = 1 := by
  unfold tinv
  linear_combination (-(H.i ^ 2) * O.xs j * O.xinv j) * H.hh
    - (O.xs j * O.xinv j) * H.hi + O.hx j

/-- `x_M = M(x_j) = (x_j² − 1)/(2i x_j)`. -/
def ys (j : ℕ) : R := (O.xs j ^ 2 - 1) * O.tinv H j

theorem ys_spec (j : ℕ) : O.ys H j * (2 * H.i * O.xs j) = O.xs j ^ 2 - 1 := by
  unfold ys
  linear_combination (O.xs j ^ 2 - 1) * O.ht H j

/-- The orbit of `(1+i)P`: `x'_j = M(x_j)`, with inverses `1/x_M = 2i x_j/(x_j² − 1)` and
`1/(x_M² − 1) = (2i x_j)²/(x_j² + 1)²`. -/
def mapM : InvOrbit R where
  xs := O.ys H
  k := O.k
  hk := O.hk
  step j := comm_step_inv H (O.ht H j) (O.ys_spec H j) (O.step j) (O.ys_spec H (j + 1))
  per := by
    unfold ys tinv
    rw [O.per, inv_unique (O.hx O.k) (O.per ▸ O.hx 0)]
  xinv j := 2 * H.i * O.xs j * O.minv j
  minv j := (2 * H.i * O.xs j) ^ 2 * O.pinv H j ^ 2
  hx j := by
    show O.ys H j * (2 * H.i * O.xs j * O.minv j) = 1
    linear_combination O.minv j * O.ys_spec H j + O.hm j
  hm j := by
    show (O.ys H j ^ 2 - 1) * ((2 * H.i * O.xs j) ^ 2 * O.pinv H j ^ 2) = 1
    unfold ys
    linear_combination (O.xs j ^ 2 - 1) ^ 2 * O.pinv H j ^ 2
        * (2 * H.i * O.xs j * O.tinv H j + 1) * O.ht H j
      - 4 * O.xs j ^ 2 * O.pinv H j ^ 2 * H.hi
      + ((O.xs j ^ 2 + 1) * O.pinv H j + 1) * O.hp H j

theorem mapM_xs (j : ℕ) : (O.mapM H).xs j = O.ys H j := rfl

include H in
/-- **Every `x_j` is integral over `Z₂`**: `x_j^{4ᵏ} = Σ_{m<4ᵏ} (−c_{k,m}/lc_k)·x_j^m`. -/
theorem int_x (D : GaussInvData R) (j : ℕ) :
    O.xs j ^ (4 ^ O.k) = fsum (fun m => D.ev (cG O.hk m) * O.xs j ^ m) (4 ^ O.k) :=
  LemniscateIntegral.int_x D (fun m => O.xs (j + m)) (fun m => O.step (j + m)) O.hk
    (O.periodic H j)

include H in
/-- **Every `1/x_j` is integral over `ℤ`**: `(1/x_j)^{4ᵏ} = Σ_{m<4ᵏ} e_{k,m}·(1/x_j)^m`. -/
theorem int_xinv (j : ℕ) :
    O.xinv j ^ (4 ^ O.k) = fsum (fun m => (ec O.k m : R) * O.xinv j ^ m) (4 ^ O.k) :=
  LemniscateIntegral.int_xinv (fun m => O.xs (j + m)) (fun m => O.step (j + m)) O.hk
    (O.periodic H j) (O.hx j)

/-- The `μ₄`-orbit sum along an orbit: `2(1+i)(x_j² − 1)/(x_j² + 1) = 2·x_j·x_M·u`, with
`x_M = (mapM O).xs j`, `u = (1+i)³/(x_j² + 1)`. -/
theorem orbit_sum (j : ℕ) :
    2 * (1 + H.i) * (O.xs j ^ 2 - 1) * O.pinv H j
      = 2 * O.xs j * (O.mapM H).xs j * ((1 + H.i) ^ 3 * O.pinv H j) :=
  orbit_sum_eq H (O.ht H j)

/-- `u² = −(1/x_j)²·(1/x_M)·(1/x_{j+1})` along an orbit (all three factors integral). -/
theorem u_sq_orbit (j : ℕ) :
    ((1 + H.i) ^ 3 * O.pinv H j) ^ 2
      = -(O.xinv j ^ 2 * (O.mapM H).xinv j * O.xinv (j + 1)) :=
  u_sq_inv H (O.hp H j) (O.ht H j) (O.step j) (O.hx j) ((O.mapM H).hx j) (O.hx (j + 1))

end InvOrbit

end TDLean.Millennium.LemniscateIntegral

/-- info: 'TDLean.Millennium.LemniscateIntegral.comm_step_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.comm_step_inv
/-- info: 'TDLean.Millennium.LemniscateIntegral.u_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.u_sq
/-- info: 'TDLean.Millennium.LemniscateIntegral.u_sq_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.u_sq_inv
/-- info: 'TDLean.Millennium.LemniscateIntegral.orbit_sum_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.orbit_sum_eq
/-- info: 'TDLean.Millennium.LemniscateIntegral.w_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.w_sq
/-- info: 'TDLean.Millennium.LemniscateIntegral.InvOrbit.periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.InvOrbit.periodic
/-- info: 'TDLean.Millennium.LemniscateIntegral.InvOrbit.shift1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.InvOrbit.shift1
/-- info: 'TDLean.Millennium.LemniscateIntegral.InvOrbit.mapM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.InvOrbit.mapM
/-- info: 'TDLean.Millennium.LemniscateIntegral.InvOrbit.int_x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.InvOrbit.int_x
/-- info: 'TDLean.Millennium.LemniscateIntegral.InvOrbit.int_xinv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.InvOrbit.int_xinv
/-- info: 'TDLean.Millennium.LemniscateIntegral.InvOrbit.orbit_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.InvOrbit.orbit_sum
/-- info: 'TDLean.Millennium.LemniscateIntegral.InvOrbit.u_sq_orbit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.LemniscateIntegral.InvOrbit.u_sq_orbit
