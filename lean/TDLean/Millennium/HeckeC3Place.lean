import TDLean.Millennium.HeckeC3Conj
import TDLean.Millennium.HeckeC3Pair

/-!
# Route C+, piece N3 as a named hypothesis: the place at 2 (`PlaceAt2`), and what it gives

`docs/sp_nonzero_probe_p1.md` §6–7. N1 (`HeckeC3Conj`) proves `c(w_v) = −i·w_{v̄}` for route C's orbit
units; N2 (`HeckeC3Pair`) is the local pairing algebra. This file states the remaining input, the place
`v₀ | 2` with inertia generator `τ = σ_e ∘ c` (S1–S2), as data (`Place2`), and assembles N1 + N2 + `Place2`
into **`S_p ≡ 16 (mod 32)`** and **`S_p ≠ 0`**.

## The hypothesis

* **`PlaceHom Lp B i`**: a map `f : CxQ → B` that is additive and multiplicative on a subset `Lp ⊆ CxQ`
  (`SubR Lp`: closed under `+`, `·`, containing `ℤ` and `i`), with `f(n) = n`, `f(i) = i_B`.
  `Lp` may be large (route C's whole tower `B_m`, including `x_M`, `1/x₂`): the congruence below is only
  asserted on a subset `U ⊆ B`.
* **`Place2 p Ob`** (S1–S2), for the orbit data `Ob` (route C's `obB`), stated as the review's G4 datum:
  - a ring `B` with **`LocConj B`**: `i² = −1`, a ring endomorphism `τ` with `τ i = −i`, a subset `U ⊆ B`
    (closed under `+`, `·`, containing `ℤ`, `i`; `(1+i)`-saturated: `(1+i)t ∈ U ⇒ t ∈ U`) with
    **`τ(z) − z ∈ 2B` for `z ∈ U`** (intended: `U = O_{L,v₀}`, which is `O_{U₀}[i]` with `τ` the conjugation
    by S1; `U = B` is allowed); `2` cancellable (so `1+i` is a non-zero-divisor; `2 = −i(1+i)²`) and
    `1 ∉ (1+i)B`;
  - `Lp` with `SubR Lp`, containing `ζ = zeta (p−1)` and every orbit unit `w_v` (`v ≠ 0`), and
    `φ(w_v) ∈ U`;
  - two places `φ` (`= v₀`) and `ψ` (`= v₀ ∘ σ_e`) on `Lp`;
  - **`S2`**: `ψ(w(x, y)) = φ(w(x, −y))` (`σ_e(w_O) = w_{eO}`, `e = (1, −1)` in CRT coordinates);
  - **`inert`**: `τ(φ(w_v)) = ψ(c(w_v))` (`v₀` is `τ`-stable, `τ = σ_e ∘ c`; `c = cjQ`).
* **`Place2.ResA`**: `φ(w_v) ≡ 1 (mod 1+i)`. Review G1: **`Place2.resA_of_lemmaA`** derives it from
  Lemma A's integrality form (`Place2.LemmaA`: `φ(x_M)² ≡ 1`, `φ(x₂)² ≡ 1 (mod 1+i)`, i.e.
  `v(x² − 1) = v(2) > 0`) and `(1+i)` radical in `B` (`z² ∈ (1+i)B ⇒ z ∈ (1+i)B`, true in `O_U[i]`), via
  `w² = −x_M/x₂` (`HeckeC5Assembly.wk_sq`) and `HeckeC3Pair.res_of_lemmaA`.
* **`PlaceAt2 p`**: for every normalisation of route C's global data (the quantifier block of
  `HeckeC3Digit.ZhaoStep4`), some `D : Place2` with `D.ResA`.

Two further inputs, both standard and independent of the place, are named separately:

* **`GaussSq p`**: `τ_p² = p` for `τ_p = gaussTau p (zeta (p−1))` (not formalised for `zeta`; it is
  also why `ZhaoStep4` is stated on `z = τ_p·W`).
* **`RouteCComb p r`**: three finite reindexing identities for route C's sums (true in every commutative
  ring; elementary, not formalised here): the pair decomposition of `W_H` under `ι(x, y) = (y, −x)`
  (with an even number of pairs), the transfer `Σ_x ind(x)(x/p) a(0, −x) = W_π̄(a)`, and
  `Σ_x ind(x)(x/p) = 0`.
* **`Delta1 p`**: `δ(p) = 1`, i.e. `N(π−1)/16 = q₁² + q₂²` odd, for every primary normalisation.

## Results

* **`mod32_of_locDigit`**: the local replacement of `Step4`. `LocDigit z` (a place `φ` on some `Lp ∋ z`
  into a ring like `O_U[i]` with `φ(z) = (1+i)u + 2t`, `u` a unit mod `1+i`) + `N·s = (1+i)⁷·z` +
  `16 ∣ s` ⟹ `s % 32 = 16`.
* **`ZhaoLoc p`** (`ZhaoStep4` with `LocDigit` in place of `Step4At`), **`birch_mod32_of_zhaoLoc`**,
  **`S_ne_of_zhaoLoc`**.
* **`locDigit_of_place`**: `Place2` + `ResA` + `GaussSq` + `RouteCComb` + `δ = 1` ⟹ `LocDigit (z)` for route
  C's `z = τ_p·W` (N1 for the pairing, N2 for steps 3–5).
* **`zhaoLoc_of_placeAt2`**, **`birch_mod32_of_placeAt2`**: **`Re S_p ≡ 16 (mod 32)`**, and
  **`S_ne_of_placeAt2`**: **`S_p ≠ 0`**, from `PlaceAt2`, `GaussSq`, `RouteCComb`, `Delta1`.

## Why not `zhaoStep4_of_placeAt2`

`ZhaoStep4` asks for `z = (1+i)u + 2t` with `u, t, v, t'` **in route C's monomial span `B_m`**, a global
integrality statement in a specific order. The argument of §6 produces the congruence only in the
completion at **one** place `v₀`: `W_H ≡ 0` and `V ≡ 0 (mod 2(1+i))` hold in `O_{L,v₀}`, not in `B_m` (at
other places `v | 2` the pairing `τ` is not inertia). Even the congruences at all places would not give
witnesses in `B_m`, which need not be integrally closed at 2. So `ZhaoStep4` does not follow from
`PlaceAt2`; what the digit lemma actually needs is the local statement, and `mod32_of_locDigit` shows that
it suffices (the contradiction `1 ∈ (1+i)B` is found in the local ring instead of in `B_m`). (Recovering
`ZhaoStep4` *from* `S_p ≡ 16 (mod 32)` would be circular, so no such theorem is stated.) The global
form is available as `HeckeC3Pair.step4_of_final` for anyone who can produce the congruences in `B_m`.

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC3Place

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.LocalNakayama TDLean.Millennium.MonomialSpan
open TDLean.Millennium.LemniscateIntegral (InvOrbit)
open TDLean.Millennium.HeckeC4 (rsum rsum_succ rsum_congr gaussTau)
open TDLean.Millennium.HeckeC5Split (chi qr)
open TDLean.Millennium.HeckeC5Orbit (sm ind WH Wpi Wpib OrbHyp ind_zero sm_zero neg_mod)
open TDLean.Millennium.HeckeC5Assembly (cxqHalfI wlab Wtot gen deg obk c5_out)
open TDLean.Millennium.HeckeC3Cx
open TDLean.Millennium.HeckeC3Digit (obB tP zW per2_tP)
open TDLean.Millennium.HeckeC3Conj (cjQ wlab_conj wlab_sig)
open TDLean.Millennium.HeckeC3Pair (LocConj lsum LocStep4)
open TDLean.Millennium.HeckeC3Norm (eT hK_eT hDpb_eT hDp_eT h2e_eT zeta_pow_p')
open TDLean.Millennium.HeckeC3Transfer (zeta)
open TDLean.Millennium.BSD

/-! ## 1. Places on a subring of `CxQ` -/

/-- `Lp ⊆ CxQ` is closed under `+`, `·` and contains `ℤ` and `i`. -/
structure SubR (Lp : CxQ → Prop) : Prop where
  add : ∀ x y, Lp x → Lp y → Lp (x + y)
  mul : ∀ x y, Lp x → Lp y → Lp (x * y)
  int : ∀ n : ℤ, Lp (n : CxQ)
  i : Lp CxQ.i

/-- **A place on `Lp`**: additive and multiplicative on `Lp`, `f(n) = n`, `f(i) = i_B`. -/
structure PlaceHom (Lp : CxQ → Prop) (B : Type) [CommRing B] (iB : B) where
  f : CxQ → B
  add : ∀ x y, Lp x → Lp y → f (x + y) = f x + f y
  mul : ∀ x y, Lp x → Lp y → f (x * y) = f x * f y
  int : ∀ n : ℤ, f (n : CxQ) = (n : B)
  i : f CxQ.i = iB

section sub

variable {Lp : CxQ → Prop} (hL : SubR Lp)
include hL

theorem SubR.zero : Lp 0 := by have := hL.int 0; rwa [Int.cast_zero] at this
theorem SubR.one : Lp 1 := by have := hL.int 1; rwa [Int.cast_one] at this

theorem SubR.neg {x : CxQ} (hx : Lp x) : Lp (-x) := by
  have := hL.mul _ _ (hL.int (-1)) hx
  rwa [Int.cast_neg, Int.cast_one, _root_.neg_one_mul] at this

theorem SubR.sub {x y : CxQ} (hx : Lp x) (hy : Lp y) : Lp (x - y) := by
  rw [sub_eq_add_neg]; exact hL.add _ _ hx (hL.neg hy)

theorem SubR.rsum (f : ℕ → CxQ) : ∀ n, (∀ k, k < n → Lp (f k)) → Lp (rsum f n)
  | 0, _ => hL.zero
  | n + 1, h => hL.add _ _ (SubR.rsum f n fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n (Nat.lt_succ_self n))

theorem SubR.pow {x : CxQ} (hx : Lp x) : ∀ n : ℕ, Lp (x ^ n)
  | 0 => by rw [pow_zero]; exact hL.one
  | n + 1 => by rw [pow_succ]; exact hL.mul _ _ (SubR.pow hx n) hx

theorem SubR.ite (P : Prop) [Decidable P] : Lp (if P then (1 : CxQ) else 0) := by
  by_cases h : P
  · rw [if_pos h]; exact hL.one
  · rw [if_neg h]; exact hL.zero

theorem SubR.sm (p v : ℕ) : Lp (sm p v : CxQ) := by
  unfold HeckeC5Orbit.sm
  by_cases h : v = 0
  · rw [if_pos h]; exact hL.zero
  · rw [if_neg h]; exact hL.ite _

theorem SubR.ind (p r x : ℕ) : Lp (ind p r x : CxQ) := hL.mul _ _ (hL.sm _ _) (hL.sm _ _)
theorem SubR.qr (p x : ℕ) : Lp (qr p x : CxQ) := hL.ite _
theorem SubR.chi (p x : ℕ) : Lp (chi p x : CxQ) := hL.int _

theorem SubR.WH {p r : ℕ} {w : ℕ → ℕ → CxQ} (hw : ∀ x y, x < p → y < p → Lp (w x y)) : Lp (WH p r w) :=
  hL.rsum _ p fun x hx => hL.rsum _ p fun y hy =>
    hL.mul _ _ (hL.ind _ _ _) (hL.mul _ _ (hL.qr _ _) (hL.mul _ _ (hL.qr _ _) (hw x y hx hy)))

theorem SubR.Wpi {p r : ℕ} {w : ℕ → ℕ → CxQ} (hw : ∀ x y, x < p → y < p → Lp (w x y)) (hp : 0 < p) :
    Lp (Wpi p r w) :=
  hL.rsum _ p fun x hx => hL.mul _ _ (hL.ind _ _ _) (hL.mul _ _ (hL.chi _ _) (hw x 0 hx hp))

theorem SubR.Wpib {p r : ℕ} {w : ℕ → ℕ → CxQ} (hw : ∀ x y, x < p → y < p → Lp (w x y)) (hp : 0 < p) :
    Lp (Wpib p r w) :=
  hL.rsum _ p fun y hy => hL.mul _ _ (hL.ind _ _ _) (hL.mul _ _ (hL.chi _ _) (hw 0 y hp hy))

theorem SubR.Wtot {p r : ℕ} {w : ℕ → ℕ → CxQ} (hw : ∀ x y, x < p → y < p → Lp (w x y)) (hp : 0 < p)
    (q₁ q₂ : ℤ) : Lp (Wtot CxQ.i p r q₁ q₂ w) := by
  unfold HeckeC5Assembly.Wtot
  exact hL.sub (hL.sub (hL.sub (hL.WH hw) (hL.mul _ _ (hL.int _) (hL.add _ _ hL.one hL.i)))
    (hL.mul _ _ (hL.sub (hL.int _) (hL.mul _ _ (hL.int _) hL.i)) (hL.Wpi hw hp)))
    (hL.mul _ _ (hL.add _ _ (hL.int _) (hL.mul _ _ (hL.int _) hL.i)) (hL.Wpib hw hp))

theorem SubR.gaussTau {p : ℕ} {ζ : CxQ} (hζ : Lp ζ) : Lp (gaussTau p ζ) :=
  hL.rsum _ p fun a _ => hL.mul _ _ (hL.int _) (hL.pow hζ a)

end sub

section hom

variable {Lp : CxQ → Prop} (hL : SubR Lp) {B : Type} [CommRing B] {iB : B} (φ : PlaceHom Lp B iB)

theorem PlaceHom.zero : φ.f 0 = 0 := by have := φ.int 0; rwa [Int.cast_zero, Int.cast_zero] at this
theorem PlaceHom.one : φ.f 1 = 1 := by have := φ.int 1; rwa [Int.cast_one, Int.cast_one] at this

include hL

theorem PlaceHom.neg {x : CxQ} (hx : Lp x) : φ.f (-x) = -φ.f x := by
  have h := φ.mul _ _ (hL.int (-1)) hx
  rw [φ.int, Int.cast_neg, Int.cast_one, Int.cast_neg, Int.cast_one, _root_.neg_one_mul, _root_.neg_one_mul] at h
  exact h

theorem PlaceHom.sub {x y : CxQ} (hx : Lp x) (hy : Lp y) : φ.f (x - y) = φ.f x - φ.f y := by
  rw [sub_eq_add_neg, φ.add _ _ hx (hL.neg hy), φ.neg hL hy, ← sub_eq_add_neg]

theorem PlaceHom.rsum (f : ℕ → CxQ) : ∀ n, (∀ k, k < n → Lp (f k)) →
    φ.f (rsum f n) = rsum (fun k => φ.f (f k)) n
  | 0, _ => φ.zero
  | n + 1, h => by
    rw [rsum_succ, rsum_succ, φ.add _ _ (hL.rsum f n fun k hk => h k (Nat.lt_succ_of_lt hk))
      (h n (Nat.lt_succ_self n)), PlaceHom.rsum f n fun k hk => h k (Nat.lt_succ_of_lt hk)]

theorem PlaceHom.pow {x : CxQ} (hx : Lp x) : ∀ n : ℕ, φ.f (x ^ n) = φ.f x ^ n
  | 0 => by rw [pow_zero, pow_zero, φ.one]
  | n + 1 => by rw [pow_succ, pow_succ, φ.mul _ _ (hL.pow hx n) hx, PlaceHom.pow hx n]

theorem PlaceHom.ite (P : Prop) [Decidable P] : φ.f (if P then (1 : CxQ) else 0) = if P then (1 : B) else 0 := by
  by_cases h : P
  · rw [if_pos h, if_pos h, φ.one]
  · rw [if_neg h, if_neg h, φ.zero]

theorem PlaceHom.sm (p v : ℕ) : φ.f (sm p v : CxQ) = (sm p v : B) := by
  unfold HeckeC5Orbit.sm
  by_cases h : v = 0
  · rw [if_pos h, if_pos h, φ.zero]
  · rw [if_neg h, if_neg h, φ.ite hL]

theorem PlaceHom.ind (p r x : ℕ) : φ.f (ind p r x : CxQ) = (ind p r x : B) := by
  unfold HeckeC5Orbit.ind
  rw [φ.mul _ _ (hL.sm _ _) (hL.sm _ _), φ.sm hL, φ.sm hL]

theorem PlaceHom.qr (p x : ℕ) : φ.f (qr p x : CxQ) = (qr p x : B) := φ.ite hL _

theorem PlaceHom.chi (p x : ℕ) : φ.f (chi p x : CxQ) = (chi p x : B) := φ.int _

theorem PlaceHom.WH {p r : ℕ} {w : ℕ → ℕ → CxQ} (hw : ∀ x y, x < p → y < p → Lp (w x y)) :
    φ.f (WH p r w) = WH p r (fun x y => φ.f (w x y)) := by
  unfold HeckeC5Orbit.WH
  rw [φ.rsum hL _ p fun x hx => hL.rsum _ p fun y hy =>
    hL.mul _ _ (hL.ind _ _ _) (hL.mul _ _ (hL.qr _ _) (hL.mul _ _ (hL.qr _ _) (hw x y hx hy)))]
  refine rsum_congr p fun x hx => ?_
  rw [φ.rsum hL _ p fun y hy =>
    hL.mul _ _ (hL.ind _ _ _) (hL.mul _ _ (hL.qr _ _) (hL.mul _ _ (hL.qr _ _) (hw x y hx hy)))]
  refine rsum_congr p fun y hy => ?_
  rw [φ.mul _ _ (hL.ind _ _ _) (hL.mul _ _ (hL.qr _ _) (hL.mul _ _ (hL.qr _ _) (hw x y hx hy))),
    φ.mul _ _ (hL.qr _ _) (hL.mul _ _ (hL.qr _ _) (hw x y hx hy)), φ.mul _ _ (hL.qr _ _) (hw x y hx hy),
    φ.ind hL, φ.qr hL, φ.qr hL]

theorem PlaceHom.Wpi {p r : ℕ} {w : ℕ → ℕ → CxQ} (hw : ∀ x y, x < p → y < p → Lp (w x y)) (hp : 0 < p) :
    φ.f (Wpi p r w) = Wpi p r (fun x y => φ.f (w x y)) := by
  unfold HeckeC5Orbit.Wpi
  rw [φ.rsum hL _ p fun x hx => hL.mul _ _ (hL.ind _ _ _) (hL.mul _ _ (hL.chi _ _) (hw x 0 hx hp))]
  refine rsum_congr p fun x hx => ?_
  rw [φ.mul _ _ (hL.ind _ _ _) (hL.mul _ _ (hL.chi _ _) (hw x 0 hx hp)),
    φ.mul _ _ (hL.chi _ _) (hw x 0 hx hp), φ.ind hL, φ.chi hL]

theorem PlaceHom.Wpib {p r : ℕ} {w : ℕ → ℕ → CxQ} (hw : ∀ x y, x < p → y < p → Lp (w x y)) (hp : 0 < p) :
    φ.f (Wpib p r w) = Wpib p r (fun x y => φ.f (w x y)) := by
  unfold HeckeC5Orbit.Wpib
  rw [φ.rsum hL _ p fun y hy => hL.mul _ _ (hL.ind _ _ _) (hL.mul _ _ (hL.chi _ _) (hw 0 y hp hy))]
  refine rsum_congr p fun y hy => ?_
  rw [φ.mul _ _ (hL.ind _ _ _) (hL.mul _ _ (hL.chi _ _) (hw 0 y hp hy)),
    φ.mul _ _ (hL.chi _ _) (hw 0 y hp hy), φ.ind hL, φ.chi hL]

theorem PlaceHom.Wtot {p r : ℕ} {w : ℕ → ℕ → CxQ} (hw : ∀ x y, x < p → y < p → Lp (w x y)) (hp : 0 < p)
    (q₁ q₂ : ℤ) : φ.f (Wtot CxQ.i p r q₁ q₂ w) = Wtot iB p r q₁ q₂ (fun x y => φ.f (w x y)) := by
  unfold HeckeC5Assembly.Wtot
  have h1 := hL.add _ _ hL.one hL.i
  have h2 := hL.sub (hL.int q₁) (hL.mul _ _ (hL.int q₂) hL.i)
  have h3 := hL.add _ _ (hL.int q₁) (hL.mul _ _ (hL.int q₂) hL.i)
  rw [φ.sub hL (hL.sub (hL.sub (hL.WH hw) (hL.mul _ _ (hL.int _) h1)) (hL.mul _ _ h2 (hL.Wpi hw hp)))
      (hL.mul _ _ h3 (hL.Wpib hw hp)),
    φ.sub hL (hL.sub (hL.WH hw) (hL.mul _ _ (hL.int _) h1)) (hL.mul _ _ h2 (hL.Wpi hw hp)),
    φ.sub hL (hL.WH hw) (hL.mul _ _ (hL.int _) h1),
    φ.mul _ _ (hL.int _) h1, φ.mul _ _ h2 (hL.Wpi hw hp), φ.mul _ _ h3 (hL.Wpib hw hp),
    φ.add _ _ hL.one hL.i, φ.sub hL (hL.int q₁) (hL.mul _ _ (hL.int q₂) hL.i),
    φ.add _ _ (hL.int q₁) (hL.mul _ _ (hL.int q₂) hL.i), φ.mul _ _ (hL.int q₂) hL.i,
    φ.WH hL hw, φ.Wpi hL hw hp, φ.Wpib hL hw hp, φ.int, φ.int, φ.int, φ.one, φ.i]

end hom

/-! ## 2. Zero-weight labels -/

section zw

variable {A : Type*} [CommRing A]

/-- `w` with the value at the zero label replaced by `0` (route C's sums never weight it). -/
def wz (w : ℕ → ℕ → A) (x y : ℕ) : A := if x = 0 ∧ y = 0 then 0 else w x y

theorem wz_ne (w : ℕ → ℕ → A) {x y : ℕ} (h : x ≠ 0 ∨ y ≠ 0) : wz w x y = w x y := by
  unfold wz
  rw [if_neg]
  intro hxy
  rcases h with h | h
  · exact h hxy.1
  · exact h hxy.2

theorem WH_wz (p r : ℕ) (w : ℕ → ℕ → A) : WH p r (wz w) = WH p r w := by
  unfold HeckeC5Orbit.WH
  refine rsum_congr p fun x _ => ?_
  by_cases hx : x = 0
  · subst hx
    refine rsum_congr p fun y _ => ?_
    rw [ind_zero, zero_mul, zero_mul]
  · exact rsum_congr p fun y _ => by rw [wz_ne w (Or.inl hx)]

theorem Wpi_wz (p r : ℕ) (w : ℕ → ℕ → A) : Wpi p r (wz w) = Wpi p r w := by
  unfold HeckeC5Orbit.Wpi
  refine rsum_congr p fun x _ => ?_
  by_cases hx : x = 0
  · subst hx; rw [ind_zero, zero_mul, zero_mul]
  · rw [wz_ne w (Or.inl hx)]

theorem Wpib_wz (p r : ℕ) (w : ℕ → ℕ → A) : Wpib p r (wz w) = Wpib p r w := by
  unfold HeckeC5Orbit.Wpib
  refine rsum_congr p fun y _ => ?_
  by_cases hy : y = 0
  · subst hy; rw [ind_zero, zero_mul, zero_mul]
  · rw [wz_ne w (Or.inr hy)]

theorem Wtot_wz (i : A) (p r : ℕ) (q₁ q₂ : ℤ) (w : ℕ → ℕ → A) :
    Wtot i p r q₁ q₂ (wz w) = Wtot i p r q₁ q₂ w := by
  unfold HeckeC5Assembly.Wtot; rw [WH_wz, Wpi_wz, Wpib_wz]

end zw

/-! ## 3. The local digit (replacing `Step4`) -/

/-- **A local digit for `z`**: a place `φ` on some `Lp ∋ z` into a ring `B` with `i² = −1`, `2` cancellable
and `1 ∉ (1+i)B`, with `φ(z) = (1+i)u + 2t`, `u` a unit modulo `1+i`. -/
structure LocWit (z : CxQ) where
  B : Type
  [inst : CommRing B]
  iB : B
  hi : iB * iB = -1
  can2 : ∀ x : B, 2 * x = 0 → x = 0
  nondeg : ∀ w : B, (1 + iB) * w = 1 → False
  Lp : CxQ → Prop
  hL : SubR Lp
  φ : PlaceHom Lp B iB
  hz : Lp z
  step : LocStep4 iB (φ.f z)

attribute [instance] LocWit.inst

/-- `LocDigit z`: there is a local digit witness. -/
def LocDigit (z : CxQ) : Prop := Nonempty (LocWit z)

/-- **The digit lemma from a local digit**: `N` odd, `N·s = (1+i)⁷·z`, `s = 16c`, `LocDigit z` ⟹
`s % 32 = 16`. -/
theorem mod32_of_locDigit {z : CxQ} {N s c : ℤ} (hc16 : s = 16 * c)
    (hid : (N : CxQ) * (s : CxQ) = (1 + CxQ.i) ^ 7 * z) (h : LocDigit z) : s % 32 = 16 := by
  obtain ⟨W⟩ := h
  have hL := W.hL
  have h1i := hL.add _ _ hL.one hL.i
  have e := congrArg W.φ.f hid
  rw [W.φ.mul _ _ (hL.int N) (hL.int s), W.φ.mul _ _ (hL.pow h1i 7) W.hz, W.φ.pow hL h1i,
    W.φ.add _ _ hL.one hL.i, W.φ.one, W.φ.i, W.φ.int, W.φ.int] at e
  exact HeckeC3Pair.mod32_loc W.hi W.can2 W.nondeg hc16 e W.step

/-- `(ORB)` + the analytic inputs + a local digit for `z` (`c5_out`'s `z`) ⟹ `S ≡ 16 (mod 32)`. -/
theorem birch_mod32_of_orb_loc {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀)
    {ζ : CxQ} (hζ : ζ ^ p = 1) (κ : ℕ → CxQ) (S : ℤ) (e : ℕ → ℕ → CxQ)
    (Ob : ℕ → ℕ → InvOrbit CxQ)
    (hS : (S : CxQ) = rsum (fun a => chi p a * κ a) p)
    (hK : ∀ a, a < p → (p : CxQ) * κ a = (1 - CxQ.i) * rsum (fun u => rsum (fun v =>
      ζ ^ (a * (u * u + v * v)) * e (HeckeC5CRT.φ1 p r u v) (HeckeC5CRT.φ2 p r u v)) p) p)
    (hDpb : ∀ x, x < p → rsum (fun y => e x y) p = ((a₀ : CxQ) - b₀ * CxQ.i) * e (c * x % p) 0)
    (hDp : ∀ y, y < p → rsum (fun x => e x y) p = ((a₀ : CxQ) + b₀ * CxQ.i) * e 0 (c * y % p))
    (h2e : 2 * e 0 0 = 1 + CxQ.i)
    (hO : OrbHyp p r e (wlab cxqHalfI Ob))
    (h4 : LocDigit (gaussTau p ζ * Wtot CxQ.i p r ((a₀ - 1) / 4) (b₀ / 4) (wlab cxqHalfI Ob))) :
    S % 32 = 16 := by
  obtain ⟨hT, hz, hid⟩ := c5_out cxqHalfI cxqGaussInv rfl hp h8 hsum hb2 hprim hrp hr hc hζ κ S
    e Ob hS hK hDpb hDp h2e hO
  have hid' : ((p : ℤ) : CxQ) * (S : CxQ) = (1 + CxQ.i) ^ 7 *
      (gaussTau p ζ * Wtot CxQ.i p r ((a₀ - 1) / 4) (b₀ / 4) (wlab cxqHalfI Ob)) := by
    rw [Int.cast_natCast]; exact hid
  obtain ⟨c16, hc16⟩ := V5Assembly.sixteen_dvd cxqGaussInv hT hz (N := (p : ℤ)) (by omega)
    (fun x hx => by linear_combination CxQ.invInt 2 * hx - x * V5Assembly.cxq_two_mul_half)
    CxQ.one_ne_zero' hid'
  exact mod32_of_locDigit hc16 hid' h4

theorem birch_mod32_orb_signed_loc {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀)
    (hA : (p : ℤ) ∣ a₀ - b₀ * r) (Ob : ℕ → ℕ → InvOrbit CxQ)
    (hO : OrbHyp p r (eT p r) (wlab cxqHalfI Ob)) (h4 : LocDigit (zW p r a₀ b₀ Ob)) :
    (K41.S p).1 % 32 = 16 := by
  have h4' : p % 4 = 1 := by omega
  exact birch_mod32_of_orb_loc hp h8 hsum hb2 hprim hrp hr hc (zeta_pow_p' (by have := hp.1; omega))
    (HeckeC5Birch.kc p) (K41.S p).1 (eT p r) Ob (HeckeC5Birch.birch_hS hp h4') (fun a _ => hK_eT h8 hrp hr a)
    (hDpb_eT hp h8 hsum hb2 hprim hrp hr hA hc) (hDp_eT hp h8 hsum hb2 hprim hr hA hc)
    (h2e_eT hp h8 hsum hb2 hprim hrp hr hA hc) hO h4

/-- **`ZhaoStep4` with a local digit in place of `Step4At`**: for every normalisation, route C's
`z = τ_p·W` has a local digit (`LocDigit`). -/
def ZhaoLoc (p : ℕ) : Prop :=
  ∀ (P r : ℕ) (a₀ b₀ : ℤ), p = 2 * P + 1 → (p : ℤ) = a₀ ^ 2 + b₀ ^ 2 → b₀ % 2 = 0 →
    (a₀ + b₀) % 4 = 1 → r < p → (p : ℤ) ∣ (r : ℤ) ^ 2 + 1 → (p : ℤ) ∣ a₀ - b₀ * r →
    ∀ (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
      (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P)),
      LocDigit (zW (2 * P + 1) r a₀ b₀ (obB P r hP hm hr' h2k))

/-- **`ZhaoLoc p ⟹ Re S_p ≡ 16 (mod 32)`, `Im S_p = 0`.** -/
theorem birch_mod32_of_zhaoLoc {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hZ : ZhaoLoc p)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀) :
    (K41.S p).1 % 32 = 16 ∧ (K41.S p).2 = 0 := by
  have hP2 := odd_of_p8 h8
  generalize p / 2 = P at hP2
  subst hP2
  have hP := one_le_of_p8 h8 hp.1
  have hm := four_of_p8 h8
  have hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1 := by rw [← pow_two]; exact hr
  have h2k := per2_tP hp h8
  have hO := orbHyp_of_cx hp hrp hr (torOrbitB P r hP _ hm hr' P hP (tP P) h2k) (HvB P r) viB
    (heH_of_heHB P r Cx.id4h_inv.spec fun x y _ _ _ =>
      ⟨8 * P + 3, la_wB_heh P r x y, heHB hp h8 hsum hb2 hprim hrp hr hc Cx.id4h_inv.spec x y⟩)
    (orbShapeB_W P r hP hp hrp hr' _ hm P hP (tP P) h2k)
  refine ⟨?_, V5Assembly.S_im_zero _ hp (by omega)⟩
  have hsum' : ((2 * P + 1 : ℕ) : ℤ) = a₀ * a₀ + b₀ * b₀ := by rw [hsum]; ring
  rcases Cx.sign_choice hp hsum' hr' with hA | hA
  · exact birch_mod32_orb_signed_loc hp h8 hsum hb2 hprim hrp hr hc hA _ hO
      (hZ P r a₀ b₀ rfl hsum hb2 hprim hrp hr hA hP hm hr' h2k)
  · have hsumN : ((2 * P + 1 : ℕ) : ℤ) = a₀ ^ 2 + (-b₀) ^ 2 := by rw [hsum]; ring
    have hAN : ((2 * P + 1 : ℕ) : ℤ) ∣ a₀ - -b₀ * r := Cx.dvd_of_eq_lin _ hA (by ring)
    exact birch_mod32_orb_signed_loc hp h8 hsumN (HeckeC3Digit.neg_b2_dig hb2)
      (HeckeC3Digit.neg_prim_dig hb2 hprim) hrp hr hc hAN _ hO
      (hZ P r a₀ (-b₀) rfl hsumN (HeckeC3Digit.neg_b2_dig hb2) (HeckeC3Digit.neg_prim_dig hb2 hprim)
        hrp hr hAN hP hm hr' h2k)

/-- **`ZhaoLoc p ⟹ S_p ≠ 0`.** -/
theorem S_ne_of_zhaoLoc {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hZ : ZhaoLoc p)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀) :
    K41.S p ≠ (0, 0) := by
  intro h
  have h16 := (birch_mod32_of_zhaoLoc hp h8 hZ hsum hb2 hprim hrp hr hc).1
  rw [h] at h16
  exact absurd h16 (by decide)

/-! ## 4. The place at 2 -/

/-- The orbit unit `w(x, y)` of orbit data `Ob`. -/
abbrev wv (Ob : ℕ → ℕ → InvOrbit CxQ) (x y : ℕ) : CxQ := wlab cxqHalfI Ob x y

/-- **The place at 2 (S1–S2), as data.** See the module docstring. -/
structure Place2 (p : ℕ) (Ob : ℕ → ℕ → InvOrbit CxQ) where
  /-- the completed local ring (`O_U[i]`) -/
  B : Type
  [inst : CommRing B]
  /-- `i`, and the inertia generator `τ` acting as `τ ≡ id (mod 2)` (S1) -/
  L : LocConj B
  can2 : ∀ x : B, 2 * x = 0 → x = 0
  nondeg : ∀ w : B, (1 + L.i) * w = 1 → False
  /-- the subring of `CxQ` on which the places are defined (the integers of `L = K(p)`) -/
  Lp : CxQ → Prop
  hL : SubR Lp
  Lp_zeta : Lp (zeta (p - 1))
  Lp_w : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → Lp (wv Ob x y)
  /-- the place `v₀` -/
  φ : PlaceHom Lp B L.i
  /-- the place `v₀ ∘ σ_e` -/
  ψ : PlaceHom Lp B L.i
  /-- the orbit units land in `U` (they are integers of `L`) -/
  U_w : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → L.U (φ.f (wv Ob x y))
  /-- S2: `σ_e(w(x, y)) = w(x, −y)` -/
  S2 : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → ψ.f (wv Ob x y) = φ.f (wv Ob x ((p - 1) * y % p))
  /-- `v₀` is stable under `τ = σ_e ∘ c`: `τ(φ(w)) = φ(σ_e(c(w)))` -/
  inert : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → L.τ (φ.f (wv Ob x y)) = ψ.f (cjQ (wv Ob x y))

attribute [instance] Place2.inst

/-- **Lemma A at `v₀`**: every orbit unit is `≡ 1 (mod 1+i)` at the place. -/
def Place2.ResA {p : ℕ} {Ob : ℕ → ℕ → InvOrbit CxQ} (D : Place2 p Ob) : Prop :=
  ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → ∃ t : D.B, D.φ.f (wv Ob x y) = 1 + (1 + D.L.i) * t

/-- **Lemma A at `v₀`, integrality form** (review G1): for every nonzero label, `x_M = x((1+i)P)`, `x₂ = x(2P)`
and `1/x₂` are in `Lp`, and `φ(x_M)² ≡ 1`, `φ(x₂)² ≡ 1 (mod 1+i)` (`v(x² − 1) = v(2) > 0`). -/
def Place2.LemmaA {p : ℕ} {Ob : ℕ → ℕ → InvOrbit CxQ} (D : Place2 p Ob) : Prop :=
  ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
    D.Lp (((Ob x y).mapM cxqHalfI).xs 0) ∧ D.Lp ((Ob x y).xs 1) ∧ D.Lp ((Ob x y).xinv 1) ∧
    (∃ α, D.φ.f (((Ob x y).mapM cxqHalfI).xs 0) * D.φ.f (((Ob x y).mapM cxqHalfI).xs 0) - 1 = (1 + D.L.i) * α) ∧
    (∃ β, D.φ.f ((Ob x y).xs 1) * D.φ.f ((Ob x y).xs 1) - 1 = (1 + D.L.i) * β)

/-- **G1 in Lean**: Lemma A's integrality form + `(1+i)` radical in `B` ⟹ `ResA`. -/
theorem Place2.resA_of_lemmaA {p : ℕ} {Ob : ℕ → ℕ → InvOrbit CxQ} (D : Place2 p Ob)
    (rad : ∀ z : D.B, (∃ c, z * z = (1 + D.L.i) * c) → ∃ c, z = (1 + D.L.i) * c) (hA : D.LemmaA) :
    D.ResA := by
  intro x y hx hy hne
  obtain ⟨hM, h1, hi1, ⟨α, hα⟩, ⟨β, hβ⟩⟩ := hA x y hx hy hne
  have hL := D.hL
  -- `w² = −x_M·(1/x₂)` (`HeckeC5Assembly.wk_sq` for the constant family)
  have hsq := HeckeC5Assembly.wk_sq (H := cxqHalfI) (Ob := fun _ => Ob x y) 0
  change (wv Ob x y) ^ (1 + 1) = -(((Ob x y).mapM cxqHalfI).xs 0 * (Ob x y).xinv 1) at hsq
  have hw : D.φ.f (wv Ob x y) * D.φ.f (wv Ob x y)
      = -(D.φ.f (((Ob x y).mapM cxqHalfI).xs 0) * D.φ.f ((Ob x y).xinv 1)) := by
    rw [← D.φ.mul _ _ (D.Lp_w x y hx hy hne) (D.Lp_w x y hx hy hne), ← D.φ.mul _ _ hM hi1,
      ← D.φ.neg hL (hL.mul _ _ hM hi1), ← hsq, pow_succ, pow_one]
  have hc2 : D.φ.f ((Ob x y).xs 1) * D.φ.f ((Ob x y).xinv 1) = 1 := by
    rw [← D.φ.mul _ _ h1 hi1, (Ob x y).hx 1, D.φ.one]
  exact HeckeC3Pair.res_of_lemmaA D.L rad hw hc2 hα hβ

/-- **`PlaceAt2 p`**: for every normalisation of route C's data, a place at 2 with Lemma A. -/
def PlaceAt2 (p : ℕ) : Prop :=
  ∀ (P r : ℕ) (a₀ b₀ : ℤ), p = 2 * P + 1 → (p : ℤ) = a₀ ^ 2 + b₀ ^ 2 → b₀ % 2 = 0 →
    (a₀ + b₀) % 4 = 1 → r < p → (p : ℤ) ∣ (r : ℤ) ^ 2 + 1 → (p : ℤ) ∣ a₀ - b₀ * r →
    ∀ (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
      (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P)),
      ∃ D : Place2 (2 * P + 1) (obB P r hP hm hr' h2k), D.ResA

/-- **`τ_p² = p`** (the quadratic Gauss sum for `zeta (p − 1)`). -/
def GaussSq (p : ℕ) : Prop := gaussTau p (zeta (p - 1)) * gaussTau p (zeta (p - 1)) = (p : CxQ)

/-- `a` is invariant under `σ(x, y) = (r x, −r y)` at nonzero labels. -/
def SigInv {A : Type} [CommRing A] (p r : ℕ) (a : ℕ → ℕ → A) : Prop :=
  ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → a (r * x % p) ((p - r) * y % p) = a x y

/-- **Route C's reindexing identities** (finite combinatorics, true in every commutative ring):
(C1) `W_H` splits into an even number of pairs `{v, ι v}`, `ι(x, y) = (y, −x)`; (C2) the axis transfer
`Σ_x ind(x)(x/p)·a(0, −x) = W_π̄(a)`; (C3) `Σ_x ind(x)(x/p) = 0`. -/
def RouteCComb (p r : ℕ) : Prop :=
  (∃ (Ls : List (ℕ × ℕ)) (k : ℕ), Ls.length = 2 * k ∧
      (∀ v, List.Mem v Ls → v.1 < p ∧ v.2 < p ∧ (v.1 ≠ 0 ∨ v.2 ≠ 0)) ∧
      ∀ (A : Type) [CommRing A] (a : ℕ → ℕ → A), SigInv p r a →
        WH p r a = lsum (fun v => a v.1 v.2 + a v.2 ((p - 1) * v.1 % p)) Ls) ∧
  (∀ (A : Type) [CommRing A] (a : ℕ → ℕ → A), SigInv p r a →
      rsum (fun x => ind p r x * (chi p x * a 0 ((p - 1) * x % p))) p = Wpib p r a) ∧
  (∀ (A : Type) [CommRing A], rsum (fun x => (ind p r x : A) * chi p x) p = 0)

/-- **`δ(p) = 1`**: `N(π − 1)/16 = q₁² + q₂²` is odd for every primary normalisation. -/
def Delta1 (p : ℕ) : Prop :=
  ∀ a₀ b₀ : ℤ, (p : ℤ) = a₀ ^ 2 + b₀ ^ 2 → b₀ % 2 = 0 → (a₀ + b₀) % 4 = 1 →
    (((a₀ - 1) / 4) ^ 2 + (b₀ / 4) ^ 2) % 2 = 1

/-! ## 5. The local computation -/

section local_

variable {B : Type} [CommRing B] (L : LocConj B)

theorem tau_rsum (f : ℕ → B) : ∀ n, L.τ (rsum f n) = rsum (fun k => L.τ (f k)) n
  | 0 => map_zero L.τ
  | n + 1 => by rw [rsum_succ, rsum_succ, map_add, tau_rsum f n]

theorem tau_ite (P : Prop) [Decidable P] : L.τ (if P then (1 : B) else 0) = if P then (1 : B) else 0 := by
  by_cases h : P
  · rw [if_pos h, map_one]
  · rw [if_neg h, map_zero]

theorem tau_sm (p v : ℕ) : L.τ (sm p v : B) = (sm p v : B) := by
  unfold HeckeC5Orbit.sm
  by_cases h : v = 0
  · rw [if_pos h, map_zero]
  · rw [if_neg h, tau_ite]

theorem tau_ind (p r x : ℕ) : L.τ (ind p r x : B) = (ind p r x : B) := by
  unfold HeckeC5Orbit.ind; rw [map_mul, tau_sm, tau_sm]

theorem tau_chi (p x : ℕ) : L.τ (chi p x : B) = (chi p x : B) := HeckeC3Pair.tau_int L _

/-- Residues summed against weights `c` with `c 0 = 0`. -/
theorem res_sum (c a : ℕ → B) (hc0 : c 0 = 0) :
    ∀ n, (∀ x, x < n → x ≠ 0 → ∃ t, a x = 1 + (1 + L.i) * t) →
      ∃ T, rsum (fun x => c x * a x) n = rsum c n + (1 + L.i) * T
  | 0, _ => ⟨0, by change (0 : B) = 0 + (1 + L.i) * 0; ring⟩
  | n + 1, h => by
    obtain ⟨T, hT⟩ := res_sum c a hc0 n fun x hx hx0 => h x (Nat.lt_succ_of_lt hx) hx0
    by_cases hn : n = 0
    · subst hn
      refine ⟨T, ?_⟩
      rw [rsum_succ, rsum_succ, hT, hc0]; ring
    · obtain ⟨t, ht⟩ := h n (Nat.lt_succ_self n) hn
      refine ⟨T + c n * t, ?_⟩
      rw [rsum_succ, rsum_succ, hT, ht]; ring

end local_

section assembly

variable {P r : ℕ} {a₀ b₀ : ℤ} (hp : IsPrime (2 * P + 1)) (hrp : r < 2 * P + 1)
  (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
  (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P))

include hp hrp in
/-- **The pairing at `v₀`** (N1 + S2 + `inert`): `a(y, −x) = i·τ(a(x, y))` for `a = φ ∘ w`. -/
theorem pair_rel (D : Place2 (2 * P + 1) (obB P r hP hm hr' h2k)) {x y : ℕ} (hx : x < 2 * P + 1)
    (hy : y < 2 * P + 1) (hne : x ≠ 0 ∨ y ≠ 0) :
    D.φ.f (wv (obB P r hP hm hr' h2k) y ((2 * P + 1 - 1) * x % (2 * P + 1)))
      = D.L.i * D.L.τ (D.φ.f (wv (obB P r hP hm hr' h2k) x y)) := by
  have hne' : y ≠ 0 ∨ x ≠ 0 := hne.symm
  have hL := D.hL
  rw [D.inert x y hx hy hne]
  unfold wv
  rw [wlab_conj hP hp hrp hm hr' h2k hx hy hne]
  have hw' := D.Lp_w y x hy hx hne'
  rw [D.ψ.neg hL (hL.mul _ _ hL.i hw'), D.ψ.mul _ _ hL.i hw', D.ψ.i]
  have hS := D.S2 y x hy hx hne'
  unfold wv at hS
  rw [hS]
  linear_combination (D.φ.f (wlab cxqHalfI (obB P r hP hm hr' h2k) y ((2 * P + 1 - 1) * x % (2 * P + 1)))) * D.L.hi

theorem ne_of_iota {p x y : ℕ} (hx : x < p) (hne : x ≠ 0 ∨ y ≠ 0) : y ≠ 0 ∨ (p - 1) * x % p ≠ 0 := by
  rcases hne with h | h
  · refine Or.inr ?_
    rw [neg_mod h hx]
    exact Nat.sub_ne_zero_of_lt hx
  · exact Or.inl h

/-- `a = φ ∘ wz w`, the local images of route C's orbit units. -/
def aφ {p : ℕ} {Ob : ℕ → ℕ → InvOrbit CxQ} (D : Place2 p Ob) (x y : ℕ) : D.B := D.φ.f (wz (wv Ob) x y)

theorem aφ_ne {p : ℕ} {Ob : ℕ → ℕ → InvOrbit CxQ} (D : Place2 p Ob) {x y : ℕ} (h : x ≠ 0 ∨ y ≠ 0) :
    aφ D x y = D.φ.f (wv Ob x y) := by
  unfold aφ; rw [wz_ne _ h]

theorem U_zero' {B : Type} [CommRing B] (L : LocConj B) : L.U 0 := by
  have := L.U_int 0; rwa [Int.cast_zero] at this

theorem U_rsum {B : Type} [CommRing B] (L : LocConj B) (f : ℕ → B) :
    ∀ n, (∀ k, k < n → L.U (f k)) → L.U (rsum f n)
  | 0, _ => U_zero' L
  | n + 1, h => L.U_add _ _ (U_rsum L f n fun k hk => h k (Nat.lt_succ_of_lt hk)) (h n (Nat.lt_succ_self n))

theorem U_ite {B : Type} [CommRing B] (L : LocConj B) (P : Prop) [Decidable P] :
    L.U (if P then (1 : B) else 0) := by
  by_cases h : P
  · rw [if_pos h]; exact HeckeC3Pair.U_one L
  · rw [if_neg h]; exact U_zero' L

theorem U_sm {B : Type} [CommRing B] (L : LocConj B) (p v : ℕ) : L.U (sm p v : B) := by
  unfold HeckeC5Orbit.sm
  by_cases h : v = 0
  · rw [if_pos h]; exact U_zero' L
  · rw [if_neg h]; exact U_ite L _

theorem U_ind {B : Type} [CommRing B] (L : LocConj B) (p r x : ℕ) : L.U (ind p r x : B) :=
  L.U_mul _ _ (U_sm L _ _) (U_sm L _ _)

include hp hrp in
/-- **The local digit for route C's `z = τ_p·W`** from the place, Lemma A, `τ_p² = p`, the reindexing
identities and `δ = 1`. -/
theorem locDigit_of_place (D : Place2 (2 * P + 1) (obB P r hP hm hr' h2k)) (hres : D.ResA)
    (hG : GaussSq (2 * P + 1)) (hC : RouteCComb (2 * P + 1) r)
    (hδ : (((a₀ - 1) / 4) ^ 2 + (b₀ / 4) ^ 2) % 2 = 1) :
    LocDigit (zW (2 * P + 1) r a₀ b₀ (obB P r hP hm hr' h2k)) := by
  have hL := D.hL
  have hp0 : 0 < 2 * P + 1 := Nat.succ_pos _
  -- all values of `wz w` are in `Lp`
  have hLw : ∀ x y, x < 2 * P + 1 → y < 2 * P + 1 → D.Lp (wz (wv (obB P r hP hm hr' h2k)) x y) := by
    intro x y hx hy
    by_cases h0 : x = 0 ∧ y = 0
    · unfold wz; rw [if_pos h0]; exact hL.zero
    · have hne : x ≠ 0 ∨ y ≠ 0 := by
        by_cases hx0 : x = 0
        · exact Or.inr fun hy0 => h0 ⟨hx0, hy0⟩
        · exact Or.inl hx0
      rw [wz_ne _ hne]; exact D.Lp_w x y hx hy hne
  -- `z = τ_p·Wtot(wz w)`
  have hz : zW (2 * P + 1) r a₀ b₀ (obB P r hP hm hr' h2k)
      = gaussTau (2 * P + 1) (zeta (2 * P + 1 - 1))
        * Wtot CxQ.i (2 * P + 1) r ((a₀ - 1) / 4) (b₀ / 4) (wz (wv (obB P r hP hm hr' h2k))) := by
    unfold zW; rw [Wtot_wz]
  have hτL : D.Lp (gaussTau (2 * P + 1) (zeta (2 * P + 1 - 1))) := hL.gaussTau D.Lp_zeta
  have hWL := hL.Wtot (r := r) hLw hp0 ((a₀ - 1) / 4) (b₀ / 4)
  -- σ-invariance of `a`
  have hsig : SigInv (2 * P + 1) r (aφ D) := by
    intro x y hx hy hne
    have hne' := sig_ne hp hrp.le hr' hx hy hne
    rw [aφ_ne D hne', aφ_ne D hne]
    unfold wv
    rw [wlab_sig hP hp hrp hm hr' h2k hx hy hne]
  obtain ⟨⟨Ls, k, hk, hLs, hWH⟩, hax, hchi⟩ := hC
  -- the pairing on `Ls`
  have hpair : ∀ v, List.Mem v Ls →
      aφ D v.2 ((2 * P + 1 - 1) * v.1 % (2 * P + 1)) = D.L.i * D.L.τ (aφ D v.1 v.2) := by
    intro v hv
    obtain ⟨hx, hy, hne⟩ := hLs v hv
    rw [aφ_ne D (ne_of_iota hx hne), aφ_ne D hne]
    exact pair_rel hp hrp hP hm hr' h2k D hx hy hne
  have hresL : ∀ v, List.Mem v Ls → D.L.U (aφ D v.1 v.2) ∧ ∃ t, aφ D v.1 v.2 = 1 + (1 + D.L.i) * t := by
    intro v hv
    obtain ⟨hx, hy, hne⟩ := hLs v hv
    rw [aφ_ne D hne]
    exact ⟨D.U_w v.1 v.2 hx hy hne, hres v.1 v.2 hx hy hne⟩
  -- `W_π ∈ U` and `W_π ≡ 0 (mod 1+i)`
  have hUa : ∀ x, x < 2 * P + 1 → D.L.U (aφ D x 0) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      unfold aφ wz
      rw [if_pos ⟨rfl, rfl⟩, D.φ.zero]
      exact U_zero' D.L
    · rw [aφ_ne D (Or.inl hx0)]; exact D.U_w x 0 hx hp0 (Or.inl hx0)
  have hUp : D.L.U (Wpi (2 * P + 1) r (aφ D)) :=
    U_rsum D.L _ _ fun x hx => D.L.U_mul _ _ (U_ind D.L _ _ _) (D.L.U_mul _ _ (D.L.U_int _) (hUa x hx))
  have hWp : ∃ t, Wpi (2 * P + 1) r (aφ D) = (1 + D.L.i) * t := by
    obtain ⟨T, hT⟩ := res_sum D.L (fun x => (ind (2 * P + 1) r x : D.B) * chi (2 * P + 1) x)
      (fun x => aφ D x 0) (by dsimp only; rw [ind_zero, zero_mul]) (2 * P + 1) (fun x hx hx0 => by
        dsimp only; rw [aφ_ne D (Or.inl hx0)]; exact hres x 0 hx hp0 (Or.inl hx0))
    refine ⟨T, ?_⟩
    unfold HeckeC5Orbit.Wpi
    rw [rsum_congr (2 * P + 1) (fun x _ => (mul_assoc _ _ _).symm), hT, hchi D.B]
    ring
  obtain ⟨tp, htp⟩ := hWp
  -- `W_π̄ = i·τ(W_π)`
  have hWpb : Wpib (2 * P + 1) r (aφ D) = D.L.i * D.L.τ (Wpi (2 * P + 1) r (aφ D)) := by
    rw [← hax D.B (aφ D) hsig]
    unfold HeckeC5Orbit.Wpi
    rw [tau_rsum, ← HeckeC4.rsum_mul_left]
    refine rsum_congr (2 * P + 1) fun x hx => ?_
    rw [map_mul, map_mul, tau_ind, tau_chi]
    by_cases hx0 : x = 0
    · subst hx0; rw [ind_zero, zero_mul, zero_mul, mul_zero]
    · have e := pair_rel hp hrp hP hm hr' h2k D (x := x) (y := 0) hx hp0 (Or.inl hx0)
      rw [aφ_ne D (Or.inl hx0), aφ_ne D (ne_of_iota hx (Or.inl hx0)), e]
      ring
  -- steps 3–5
  obtain ⟨T, hT⟩ := HeckeC3Pair.wtot_loc D.L (fun v : ℕ × ℕ => (v.2, (2 * P + 1 - 1) * v.1 % (2 * P + 1)))
    (fun v => aφ D v.1 v.2) Ls k hk hpair hresL (hWH D.B (aφ D) hsig) hUp htp hWpb ((a₀ - 1) / 4) (b₀ / 4) hδ
  -- `φ(z) = φ(τ_p)·W_loc`
  have hφz : D.φ.f (zW (2 * P + 1) r a₀ b₀ (obB P r hP hm hr' h2k))
      = D.φ.f (gaussTau (2 * P + 1) (zeta (2 * P + 1 - 1)))
        * Wtot D.L.i (2 * P + 1) r ((a₀ - 1) / 4) (b₀ / 4) (aφ D) := by
    rw [hz, D.φ.mul _ _ hτL hWL, D.φ.Wtot hL hLw hp0]
    rfl
  have hgg : D.φ.f (gaussTau (2 * P + 1) (zeta (2 * P + 1 - 1)))
      * D.φ.f (gaussTau (2 * P + 1) (zeta (2 * P + 1 - 1))) = (((2 * P + 1 : ℕ) : ℤ) : D.B) := by
    rw [← D.φ.mul _ _ hτL hτL]
    have e : gaussTau (2 * P + 1) (zeta (2 * P + 1 - 1)) * gaussTau (2 * P + 1) (zeta (2 * P + 1 - 1))
        = (((2 * P + 1 : ℕ) : ℤ) : CxQ) := by rw [Int.cast_natCast]; exact hG
    rw [e, D.φ.int]
  have hodd : ((2 * P + 1 : ℕ) : ℤ) % 2 = 1 := by omega
  have hstep := HeckeC3Pair.locStep4_mul_unit D.L hodd hgg
    (HeckeC3Pair.locStep4_of_final D.L (show Wtot D.L.i (2 * P + 1) r ((a₀ - 1) / 4) (b₀ / 4) (aφ D)
      = (1 + D.L.i) * (-1) + 2 * T from hT))
  exact ⟨LocWit.mk D.B D.L.i D.L.hi D.can2 D.nondeg D.Lp hL D.φ (by rw [hz]; exact hL.mul _ _ hτL hWL)
    (by rw [hφz]; exact hstep)⟩

end assembly

/-- **`PlaceAt2 ⟹ ZhaoLoc`** (with `τ_p² = p`, the reindexing identities and `δ = 1`). -/
theorem zhaoLoc_of_placeAt2 {p : ℕ} (hp : IsPrime p) (hG : GaussSq p)
    (hC : ∀ r, r < p → (p : ℤ) ∣ (r : ℤ) ^ 2 + 1 → RouteCComb p r) (hδ : Delta1 p)
    (hPl : PlaceAt2 p) : ZhaoLoc p := by
  intro P r a₀ b₀ hpP hsum hb2 hprim hrp hr hA hP hm hr' h2k
  obtain ⟨D, hres⟩ := hPl P r a₀ b₀ hpP hsum hb2 hprim hrp hr hA hP hm hr' h2k
  subst hpP
  exact locDigit_of_place hp hrp hP hm hr' h2k D hres hG (hC r hrp hr) (hδ a₀ b₀ hsum hb2 hprim)

/-- **`PlaceAt2 ⟹ Re S_p ≡ 16 (mod 32)`, `Im S_p = 0`.** -/
theorem birch_mod32_of_placeAt2 {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hG : GaussSq p)
    (hC : ∀ r, r < p → (p : ℤ) ∣ (r : ℤ) ^ 2 + 1 → RouteCComb p r) (hδ : Delta1 p) (hPl : PlaceAt2 p)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀) :
    (K41.S p).1 % 32 = 16 ∧ (K41.S p).2 = 0 :=
  birch_mod32_of_zhaoLoc hp h8 (zhaoLoc_of_placeAt2 hp hG hC hδ hPl) hsum hb2 hprim hrp hr hc

/-- **`PlaceAt2 ⟹ S_p ≠ 0`.** -/
theorem S_ne_of_placeAt2 {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hG : GaussSq p)
    (hC : ∀ r, r < p → (p : ℤ) ∣ (r : ℤ) ^ 2 + 1 → RouteCComb p r) (hδ : Delta1 p) (hPl : PlaceAt2 p)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀) :
    K41.S p ≠ (0, 0) :=
  S_ne_of_zhaoLoc hp h8 (zhaoLoc_of_placeAt2 hp hG hC hδ hPl) hsum hb2 hprim hrp hr hc

end TDLean.Millennium.HeckeC3Place

/-! ## Axiom audit -/

/-- info: 'TDLean.Millennium.HeckeC3Place.mod32_of_locDigit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Place.mod32_of_locDigit

/-- info: 'TDLean.Millennium.HeckeC3Place.birch_mod32_of_orb_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Place.birch_mod32_of_orb_loc

/-- info: 'TDLean.Millennium.HeckeC3Place.birch_mod32_of_zhaoLoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Place.birch_mod32_of_zhaoLoc

/-- info: 'TDLean.Millennium.HeckeC3Place.S_ne_of_zhaoLoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Place.S_ne_of_zhaoLoc

/-- info: 'TDLean.Millennium.HeckeC3Place.PlaceHom.Wtot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Place.PlaceHom.Wtot

/-- info: 'TDLean.Millennium.HeckeC3Place.Wtot_wz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Place.Wtot_wz

/-- info: 'TDLean.Millennium.HeckeC3Place.pair_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Place.pair_rel

/-- info: 'TDLean.Millennium.HeckeC3Place.Place2.resA_of_lemmaA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Place.Place2.resA_of_lemmaA

/-- info: 'TDLean.Millennium.HeckeC3Place.locDigit_of_place' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Place.locDigit_of_place

/-- info: 'TDLean.Millennium.HeckeC3Place.zhaoLoc_of_placeAt2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Place.zhaoLoc_of_placeAt2

/-- info: 'TDLean.Millennium.HeckeC3Place.birch_mod32_of_placeAt2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Place.birch_mod32_of_placeAt2

/-- info: 'TDLean.Millennium.HeckeC3Place.S_ne_of_placeAt2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Place.S_ne_of_placeAt2
