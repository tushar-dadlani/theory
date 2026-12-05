import TDLean.Millennium.HeckeC5Assembly
import TDLean.Millennium.V5BirchSum

/-!
# `sixteen_dvd_Sp` for Birch's sum itself (audit 2026-12, M1)

`HeckeC5Assembly.sixteen_dvd_Sp` concludes `16 ∣ S` for an abstract integer `S` and an abstract
`κ : ℕ → CxQ` tied together by (S). Here `κ` is fixed to the image in `CxQ` of the modular symbols
`K41.kappa a p` (`κ(4a/p)`, a Gaussian integer) and `S` to `Re` of Birch's sum `K41.S p`; (S) is
then a theorem (`birch_hS`), so the conditional result is about `S_p` itself:

* `birch_rsum`: `Σ_{a<p} χ(a)·κ(4a/p) = Re S_p + Im S_p · i` in `CxQ` (`χ = BSD.CF.leg`, the
  `a = 0` term vanishes, `K41.leg = CF.leg` below `p`, `KM8.S_eq`);
* `birch_hS`: `(Re S_p : CxQ) = Σ_{a<p} χ(a)·κ(4a/p)` for `p ≡ 1 (mod 4)` (`Im S_p = 0`,
  `V5Assembly.S_im_zero`);
* **`sixteen_dvd_birch`**: the hypotheses of `sixteen_dvd_Sp` other than (S), with
  `κ a := κ(4a/p)`, give **`16 ∣ Re S_p`** (and `Im S_p = 0`).

The analytic hypotheses (K′), (Dist), `E(u₂)`, cocycle, `[i]`-action, `InvOrbit` data are kept
as hypotheses: this file does not discharge them.

Choice-free (`[propext, Quot.sound]`; guards at the end).
-/

namespace TDLean.Millennium.HeckeC5Birch

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC4 (rsum rsum_succ rsum_congr rsum_add rsum_cast)
open TDLean.Millennium.HeckeC5Split (chi)
open TDLean.Millennium.HeckeC5CRT (φ1 φ2)
open TDLean.Millennium.LemniscateIntegral (InvOrbit)
open TDLean.Millennium.BSD

/-- `κ(4a/p) ∈ ℤ[i]`, as an element of `CxQ`. -/
def kc (p a : ℕ) : CxQ := ((K41.kappa a p).1 : CxQ) + ((K41.kappa a p).2 : CxQ) * CxQ.i

theorem rsum_shift {A : Type*} [CommRing A] (g : ℕ → A) :
    ∀ m, rsum g (m + 1) = g 0 + rsum (fun j => g (j + 1)) m
  | 0 => by
    change (0 : A) + g 0 = g 0 + 0
    rw [zero_add, add_zero]
  | m + 1 => by rw [rsum_succ, rsum_shift g m, rsum_succ, add_assoc]

theorem rsum_mul_right {A : Type*} [CommRing A] (c : A) (g : ℕ → A) :
    ∀ m, rsum (fun y => g y * c) m = rsum g m * c
  | 0 => by
    change (0 : A) = 0 * c
    rw [zero_mul]
  | m + 1 => by rw [rsum_succ, rsum_succ, rsum_mul_right c g m, add_mul]

/-- **Birch's sum as a `χ`-weighted sum in `CxQ`.** -/
theorem birch_rsum {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) :
    rsum (fun a => chi p a * kc p a) p = ((K41.S p).1 : CxQ) + ((K41.S p).2 : CxQ) * CxQ.i := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [rsum_shift, KM8.S_eq q]
  have h0 : (chi (q + 1) 0 : CxQ) = 0 := by
    unfold chi
    rw [CF.leg_dvd hp (by rw [Nat.cast_zero]; exact dvd_zero _), Int.cast_zero]
  rw [h0, zero_mul, zero_add, ← rsum_cast, ← rsum_cast, ← rsum_mul_right, ← rsum_add]
  refine rsum_congr q fun j hj => ?_
  dsimp only
  unfold chi kc
  rw [← KM8.leg_eq_CF hp h3 (by omega)]
  push_cast
  ring

/-- **(S) for Birch's sum**: `(Re S_p : CxQ) = Σ_{a<p} χ(a)·κ(4a/p)` for a prime `p ≡ 1 (mod 4)`. -/
theorem birch_hS {p : ℕ} (hp : IsPrime p) (h4 : p % 4 = 1) :
    (((K41.S p).1 : ℤ) : CxQ) = rsum (fun a => chi p a * kc p a) p := by
  have h3 : 3 ≤ p := by have := hp.1; omega
  rw [birch_rsum hp h3, V5Assembly.S_im_zero p hp h4, Int.cast_zero, zero_mul, add_zero]

/-- **C5 ⇒ V5 for Birch's sum.** `sixteen_dvd_Sp` with `κ a := κ(4a/p)` (modular symbols,
`K41.kappa`) and `S := Re S_p` (`K41.S`); (S) is discharged by `birch_hS`. From the remaining
analytic hypotheses (K′), (Dist), `2e(0,0) = 1 + i`, cocycle, `[i]`-action and the `InvOrbit`
data: **`16 ∣ Re S_p`** and `Im S_p = 0`. -/
theorem sixteen_dvd_birch {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀)
    {ζ : CxQ} (hζ : ζ ^ p = 1) (e Ev Y : ℕ → ℕ → CxQ)
    (Ob : ℕ → ℕ → InvOrbit CxQ)
    (hK : ∀ a, a < p → (p : CxQ) * kc p a = (1 - CxQ.i) * rsum (fun u => rsum (fun v =>
      ζ ^ (a * (u * u + v * v)) * e (φ1 p r u v) (φ2 p r u v)) p) p)
    (hDpb : ∀ x, x < p → rsum (fun y => e x y) p = ((a₀ : CxQ) - b₀ * CxQ.i) * e (c * x % p) 0)
    (hDp : ∀ y, y < p → rsum (fun x => e x y) p = ((a₀ : CxQ) + b₀ * CxQ.i) * e 0 (c * y % p))
    (h2e : 2 * e 0 0 = 1 + CxQ.i)
    (hcoc : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      ((Ob x y).xs 0 - CxQ.i) * (e x y - e 0 0 - Ev x y) = Y x y - (1 - CxQ.i))
    (hEσ : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      Ev (r * x % p) ((p - r) * y % p) = -CxQ.i * Ev x y)
    (hXσ : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      (Ob (r * x % p) ((p - r) * y % p)).xs 0 = -(Ob x y).xs 0)
    (hYσ : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      Y (r * x % p) ((p - r) * y % p) = CxQ.i * Y x y) :
    16 ∣ (K41.S p).1 ∧ (K41.S p).2 = 0 := by
  have h4 : p % 4 = 1 := by omega
  exact ⟨HeckeC5Assembly.sixteen_dvd_Sp hp h8 hsum hb2 hprim hrp hr hc hζ (kc p) (K41.S p).1 e Ev
    Y Ob (birch_hS hp h4) hK hDpb hDp h2e hcoc hEσ hXσ hYσ, V5Assembly.S_im_zero p hp h4⟩

end TDLean.Millennium.HeckeC5Birch

/-- info: 'TDLean.Millennium.HeckeC5Birch.birch_rsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Birch.birch_rsum
/-- info: 'TDLean.Millennium.HeckeC5Birch.birch_hS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Birch.birch_hS
/-- info: 'TDLean.Millennium.HeckeC5Birch.sixteen_dvd_birch' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Birch.sixteen_dvd_birch
