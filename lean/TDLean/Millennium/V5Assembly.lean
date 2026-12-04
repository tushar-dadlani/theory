import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TDLean.Millennium.MonomialSpan
import TDLean.Millennium.LemniscateIntegralMu4
import TDLean.Constructive.CxQ

/-!
# Assembly into `16 ∣ S_p`, conditional on the C5 output shape (piece V5)

Piece **V5** of `docs/v_scoping.md` (§0, §1, §3): V1 (`Constructive.CxQ`), V2
(`LemniscateIntegral`, `LemniscateIntegralMu4`), V3 (`MonomialSpan`) and V4 (`LocalNakayama`)
are combined into the divisibility `16 ∣ s` for any integer `s` satisfying the **(C5-out)**
identity. This closes gap V *conditionally*: what remains is for C5 to deliver (C5-out).

## The hypothesis left for C5: (C5-out)

Stated in `CxQ` (`Cx` modulo equality, V1), with `D = cxqGaussInv`, `i = CxQ.i`:

> **(C5-out).** There are `m : ℕ`, generators `g : ℕ → CxQ`, degrees `d : ℕ → ℕ`, an element
> `z : CxQ` and an **odd** integer `N` such that
> 1. `Tower cxqGaussInv g d m`: for every `l < m`, `g_l ^ d_l = Σ_{e<d_l} a_e · g_l^e` with every
>    `a_e ∈ B_l` (the `ℤ_(2)[i]`-span of the monomials
>    `∏_{l'<l} g_{l'}^{e_{l'}}`, `e_{l'} < d_{l'}`);
> 2. `InB cxqGaussInv g d m z`: `z` is a `ℤ_(2)[i]`-combination of the level-`m` monomials;
> 3. `(N : CxQ) * (S_p : CxQ) = (1 + i)^7 * z` (`S_p` real, i.e. `Im S_p = 0`; the general
>    Gaussian form `N·(Re S + Im S·i)` is handled in `V5BirchSum`).
>
> Then `16 ∣ S_p` (`sixteen_dvd_cxq`).

All four items are Props about elements of `CxQ`; no data is extracted (the conclusion is a
divisibility), so C5 may supply them by any choice-free argument. The tower is easy to build with
the kit of §4: each generator needs one monic relation, with coefficients that are
(a) `ℤ_(2)[i]` constants (`Tower.succ_Z2`: `x` via `int_x`, `√π` via `√π² = π`),
(b) integers (`Tower.succ_int`: `1/x` via `int_xinv`),
(c) pure powers `g^{n+1} = c`, `c ∈ B_l` (`Tower.succ_pure`: `ζ_p^p = 1`, `τ_p² = ±p`,
    `u² = −(1/x)²·(1/x_M)·(1/x_2)`), or
(d) arbitrary coefficients in `B_l` (`Tower.succ`).
`Tower.succ_x`, `Tower.succ_xinv`, `Tower.succ_u` instantiate (a)–(c) with the V2 outputs
(`InvOrbit.int_x`, `InvOrbit.int_xinv`, `InvOrbit.u_sq_orbit`), generic in the orbit.

## Results

* §1 **Arithmetic core** (`exists_tau`): if `N` is odd and `s % 16 ≠ 0`, there is `τ ∈ (1+i)Z₂`
  with `τ · (N·s) ≈ (1+i)⁷` in `G2` (`G2.Eqv`: equality of fractions). Proof: write
  `w · s = 8 · o` with `o` odd (`two_adic_split`, four cases on `s mod 16`, no recursion needed),
  `τ = (w − w i)/(N·o)`; indeed `(1+i)⁷ = 8(1 − i)`.
* §2 **Generic V5** (`sixteen_dvd`): over any commutative ring `A` with `D : GaussInvData A`, in
  which `2` is cancellable (`2x = 0 → x = 0`) and `1 ≠ 0`: `Tower D g d m`, `z ∈ B_m`, `N` odd and
  `N·s = (1 + D.i)⁷·z` give `16 ∣ s`. (`sixteen_dvd_of_half`: the same with an inverse of `2`.)
  Proof: otherwise `ev τ · z = 1` (cancel `(1+i)⁸ = 16`), and `MonomialSpan.nakayama_of_tower`
  gives `1 = 0`.
* §3 **`CxQ` instance** (`sixteen_dvd_cxq`): only the (C5-out) data as hypotheses.
* §4 **Tower-builder kit** (see above).

Choice-free (`[propext, Quot.sound]` or less; guards at the end).
-/

namespace TDLean.Millennium.V5Assembly

open TDLean.Millennium.LocalNakayama TDLean.Millennium.MonomialSpan
open TDLean.Millennium.LemniscateIntegral

/-! ## 1. The arithmetic core -/

/-- **2-adic split without valuations.** If `s % 16 ≠ 0` then `w · s = 8 · o` for some integer
`w` (one of `8, 4, 2, 1`) and odd `o` (`s, s/2, s/4, s/8`). -/
theorem two_adic_split {s : ℤ} (h : s % 16 ≠ 0) : ∃ w o : ℤ, o % 2 = 1 ∧ w * s = 8 * o :=
  if h1 : s % 2 = 1 then ⟨8, s, h1, rfl⟩
  else if h2 : s % 4 = 2 then
    ⟨4, s / 2, by omega, by omega⟩
  else if h3 : s % 8 = 4 then
    ⟨2, s / 4, by omega, by omega⟩
  else
    ⟨1, s / 8, by omega, by omega⟩

namespace G2

/-- Equality of fractions in `Z₂`: `x.num · y.den = y.num · x.den` (componentwise). -/
def Eqv (x y : G2) : Prop := x.re * y.den = y.re * x.den ∧ x.im * y.den = y.im * x.den

/-- `(1+i)⁷ = 8 − 8i` as an element of `G2`. -/
def onePlusI7 : G2 := ⟨8, -8, 1, rfl⟩

/-- The witness `τ = (w − w i)/(N·o)`. -/
def tauOf (w : ℤ) {No : ℤ} (h : No % 2 = 1) : G2 := ⟨w, -w, No, h⟩

theorem tauOf_InT (w : ℤ) {No : ℤ} (h : No % 2 = 1) : (tauOf w h).InT := by
  change (w + -w) % 2 = 0
  rw [add_neg_cancel]
  rfl

end G2

/-- **Arithmetic core.** If `N` is odd and `16 ∤ s` (as `s % 16 ≠ 0`), then some `τ ∈ (1+i)Z₂`
satisfies `τ · (N·s) = (1+i)⁷` in `Z₂`. -/
theorem exists_tau {N s : ℤ} (hN : N % 2 = 1) (hs : s % 16 ≠ 0) :
    ∃ τ : G2, τ.InT ∧ G2.Eqv (G2.mul τ (G2.ofInt (N * s))) G2.onePlusI7 := by
  obtain ⟨w, o, ho, hw⟩ := two_adic_split hs
  refine ⟨G2.tauOf w (G2.odd_mul hN ho), G2.tauOf_InT w _, ?_, ?_⟩
  · change (w * (N * s) - -w * 0) * 1 = 8 * (N * o * 1)
    linear_combination N * hw
  · change (w * 0 + N * s * -w) * 1 = -8 * (N * o * 1)
    linear_combination (-N) * hw

namespace GaussInvData

variable {A : Type*} [CommRing A] (D : GaussInvData A)

/-- Evaluation respects equality of fractions. -/
theorem ev_congr {x y : G2} (h : G2.Eqv x y) : D.ev x = D.ev y := by
  apply D.ev_eq
  have hy := D.den_mul_ev y
  have hd := D.inv_spec y.den y.odd
  have h1 : ((x.re * y.den : ℤ) : A) = ((y.re * x.den : ℤ) : A) := by rw [h.1]
  have h2 : ((x.im * y.den : ℤ) : A) = ((y.im * x.den : ℤ) : A) := by rw [h.2]
  simp only [Int.cast_mul] at h1 h2
  linear_combination ((x.den : A) * D.inv y.den) * hy
    - ((x.den : A) * D.ev y - (x.re : A) - (x.im : A) * D.i) * hd
    - D.inv y.den * h1 - D.inv y.den * D.i * h2

theorem one_add_i_pow_seven : (1 + D.i) ^ 7 = 8 * (1 - D.i) := by
  have h2 : (1 + D.i) ^ 2 = 2 * D.i := by linear_combination D.i_sq
  rw [show (1 + D.i) ^ 7 = (1 + D.i) * ((1 + D.i) ^ 2) ^ 3 by ring, h2]
  linear_combination (8 * D.i + 8 * (D.i ^ 2 - 1)) * D.i_sq

theorem ev_onePlusI7 : D.ev G2.onePlusI7 = (1 + D.i) ^ 7 := by
  rw [GaussInvData.one_add_i_pow_seven D]
  apply D.ev_eq
  simp only [G2.onePlusI7, Int.cast_one, Int.cast_neg, Int.cast_ofNat]
  ring

theorem one_add_i_pow_eight : (1 + D.i) ^ 8 = 16 := by
  rw [pow_succ, GaussInvData.one_add_i_pow_seven D]
  linear_combination (-8) * D.i_sq

end GaussInvData

/-- The core in `A`: `ev τ · (N·s) = (1 + i)⁷`. -/
theorem ev_tau_mul {A : Type*} [CommRing A] (D : GaussInvData A) {N s : ℤ} {τ : G2}
    (h : G2.Eqv (G2.mul τ (G2.ofInt (N * s))) G2.onePlusI7) :
    D.ev τ * ((N : A) * (s : A)) = (1 + D.i) ^ 7 := by
  have e := GaussInvData.ev_congr D h
  rw [D.ev_mul, D.ev_ofInt, GaussInvData.ev_onePlusI7 D, Int.cast_mul] at e
  exact e

/-! ## 2. The generic V5 theorem -/

section generic

variable {A : Type*} [CommRing A] (D : GaussInvData A) {g : ℕ → A} {d : ℕ → ℕ}

/-- `16 ∣ s` from `s % 16 = 0` (choice-free form). -/
theorem dvd16_of_emod {s : ℤ} (h : s % 16 = 0) : 16 ∣ s :=
  ⟨s / 16, by
    have e := Int.emod_add_mul_ediv s 16
    rw [h, zero_add] at e
    exact e.symm⟩

/-- **Generic V5.** In a commutative ring `A` with `ℤ_(2)[i]`-data `D`, `1 ≠ 0` and `2`
cancellable: if `z` lies in the monomial span `B_m` of a tower of integral generators, `N` is odd
and `N · s = (1 + i)⁷ · z`, then `16 ∣ s`. -/
theorem sixteen_dvd {m : ℕ} (hT : Tower D g d m) {z : A} (hz : InB D g d m z) {N s : ℤ}
    (hN : N % 2 = 1) (hcan : ∀ x : A, 2 * x = 0 → x = 0) (h1 : (1 : A) ≠ 0)
    (hid : (N : A) * (s : A) = (1 + D.i) ^ 7 * z) : 16 ∣ s :=
  if h : s % 16 = 0 then dvd16_of_emod h
  else by
    obtain ⟨τ, hτ, hE⟩ := exists_tau hN h
    have key := ev_tau_mul D hE
    have h8 := GaussInvData.one_add_i_pow_eight D
    have h16 : 2 * (2 * (2 * (2 * (D.ev τ * z - 1)))) = 0 := by
      linear_combination (-(1 + D.i) * D.ev τ) * hid + (1 + D.i) * key
        - (D.ev τ * z - 1) * h8
    have hEz : D.ev τ * z = 1 := by
      have := hcan _ (hcan _ (hcan _ (hcan _ h16)))
      linear_combination this
    exact absurd (nakayama_of_tower hT hz hτ hEz) h1

/-- **Generic V5, with an inverse of `2`** (which makes `2` cancellable). -/
theorem sixteen_dvd_of_half {m : ℕ} (hT : Tower D g d m) {z : A} (hz : InB D g d m z) {N s : ℤ}
    (hN : N % 2 = 1) {h : A} (hh : 2 * h = 1) (h1 : (1 : A) ≠ 0)
    (hid : (N : A) * (s : A) = (1 + D.i) ^ 7 * z) : 16 ∣ s :=
  sixteen_dvd D hT hz hN (fun x hx => by linear_combination h * hx - x * hh) h1 hid

end generic

/-! ## 3. The `CxQ` instance -/

open TDLean.Constructive

theorem cxq_two_mul_half : (2 : CxQ) * CxQ.invInt 2 = 1 := by
  have h := CxQ.intCast_mul_invInt (d := 2) (by decide)
  rw [Int.cast_ofNat] at h
  exact h

/-- **V5 in `CxQ`** (the target of C5): from the (C5-out) data alone — a tower of integral
generators in `CxQ`, `z` in its monomial span, `N` odd and `N · s = (1 + i)⁷ · z` — conclude
`16 ∣ s`. -/
theorem sixteen_dvd_cxq {g : ℕ → CxQ} {d : ℕ → ℕ} {m : ℕ} (hT : Tower cxqGaussInv g d m)
    {z : CxQ} (hz : InB cxqGaussInv g d m z) {N s : ℤ} (hN : N % 2 = 1)
    (hid : (N : CxQ) * (s : CxQ) = (1 + CxQ.i) ^ 7 * z) : 16 ∣ s :=
  sixteen_dvd_of_half cxqGaussInv hT hz hN cxq_two_mul_half CxQ.one_ne_zero' hid

/-- The Gaussian form: `N · (a + b i) = (1 + i)⁷ · z` with `b = 0` gives `16 ∣ a`. -/
theorem sixteen_dvd_cxq_gauss {g : ℕ → CxQ} {d : ℕ → ℕ} {m : ℕ} (hT : Tower cxqGaussInv g d m)
    {z : CxQ} (hz : InB cxqGaussInv g d m z) {N a b : ℤ} (hN : N % 2 = 1) (hb : b = 0)
    (hid : (N : CxQ) * ((a : CxQ) + (b : CxQ) * CxQ.i) = (1 + CxQ.i) ^ 7 * z) : 16 ∣ a := by
  refine sixteen_dvd_cxq hT hz hN ?_
  rw [← hid, hb, Int.cast_zero, zero_mul, add_zero]

/-! ## 4. The tower-builder kit -/

section kit

variable {A : Type*} [CommRing A] {D : GaussInvData A} {g : ℕ → A} {d : ℕ → ℕ}

theorem Tower.zero : Tower D g d 0 := by
  intro l hl
  exact absurd hl (Nat.not_lt_zero l)

/-- **(d) Extension by one generator** whose monic relation has coefficients in `B_m`. -/
theorem Tower.succ {m : ℕ} (hT : Tower D g d m) {a : ℕ → A}
    (ha : ∀ e, e < d m → InB D g d m (a e))
    (hrel : g m ^ d m = fsum (fun e => a e * g m ^ e) (d m)) : Tower D g d (m + 1) := by
  intro l hl
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with h | h
  · exact hT l h
  · rw [h]; exact ⟨a, ha, hrel⟩

/-- **(a) `Z₂`-constant coefficients** (`x` via `int_x`, `√π` via `√π² = π`). -/
theorem Tower.succ_Z2 {m : ℕ} (hT : Tower D g d m) (c : ℕ → G2)
    (hrel : g m ^ d m = fsum (fun e => D.ev (c e) * g m ^ e) (d m)) : Tower D g d (m + 1) :=
  Tower.succ hT (fun e _ => InB_ev hT (Nat.le_refl m) (c e)) hrel

theorem InB_intCast {m : ℕ} (hT : Tower D g d m) {l : ℕ} (hl : l ≤ m) (q : ℤ) :
    InB D g d l (q : A) := by
  have := InB_ev hT hl (G2.ofInt q)
  rwa [D.ev_ofInt] at this

/-- **(b) Integer coefficients** (`1/x` via `int_xinv`). -/
theorem Tower.succ_int {m : ℕ} (hT : Tower D g d m) (c : ℕ → ℤ)
    (hrel : g m ^ d m = fsum (fun e => (c e : A) * g m ^ e) (d m)) : Tower D g d (m + 1) :=
  Tower.succ hT (fun e _ => InB_intCast hT (Nat.le_refl m) (c e)) hrel

/-- Coefficients of the pure relation `X^{n+1} = c`. -/
def pureCoef (c : A) : ℕ → A
  | 0 => c
  | _ + 1 => 0

/-- **(c) Pure powers** `g_m^{n+1} = c` with `c ∈ B_m` (`ζ_p^p = 1`, `τ_p² = ±p`,
`u² = −(1/x)²(1/x_M)(1/x_2)`). -/
theorem Tower.succ_pure {m n : ℕ} (hT : Tower D g d m) (hd : d m = n + 1) {c : A}
    (hc : InB D g d m c) (hrel : g m ^ (n + 1) = c) : Tower D g d (m + 1) := by
  refine Tower.succ hT (a := pureCoef c) (fun e _ => ?_) ?_
  · cases e with
    | zero => exact hc
    | succ e => exact InB_zero m
  · rw [hd, fsum_shift, fsum_congr n (h := fun _ => (0 : A)) (fun e _ => by
      change (0 : A) * g m ^ (e + 1) = 0
      rw [zero_mul]), fsum_zero, hrel]
    change c = c * g m ^ 0 + 0
    rw [pow_zero, mul_one, add_zero]

theorem InB_neg {l : ℕ} {x : A} (hx : InB D g d l x) : InB D g d l (-x) := by
  have := InB_smul (G2.ofInt (-1)) hx
  rwa [D.ev_ofInt, Int.cast_neg, Int.cast_one, _root_.neg_one_mul] at this

/-- Roots of unity: `ζ^{n+1} = 1`. -/
theorem Tower.succ_root_of_unity {m n : ℕ} (hT : Tower D g d m) (hd : d m = n + 1)
    (hrel : g m ^ (n + 1) = 1) : Tower D g d (m + 1) :=
  Tower.succ_pure hT hd (InB_one hT (Nat.le_refl m)) hrel

/-- Square roots of integers: `τ² = q` (e.g. the Gauss sum, `τ_p² = ±p`). -/
theorem Tower.succ_sqrt_int {m : ℕ} (hT : Tower D g d m) (hd : d m = 2) (q : ℤ)
    (hrel : g m ^ 2 = (q : A)) : Tower D g d (m + 1) :=
  Tower.succ_pure hT hd (InB_intCast hT (Nat.le_refl m) q) hrel

/-- Square roots of `Z₂`-elements: `γ² = c`, `c ∈ Z₂` (e.g. `√π² = π`). -/
theorem Tower.succ_sqrt_Z2 {m : ℕ} (hT : Tower D g d m) (hd : d m = 2) (c : G2)
    (hrel : g m ^ 2 = D.ev c) : Tower D g d (m + 1) :=
  Tower.succ_pure hT hd (InB_ev hT (Nat.le_refl m) c) hrel

end kit

/-! ### The V2 outputs fit the kit -/

section kitV2

variable {R : Type*} [CommRing R] {D : GaussInvData R} {g : ℕ → R} {d : ℕ → ℕ}

/-- **`x_j` as the next generator** (case (a), via `InvOrbit.int_x`): degree `4ᵏ`. -/
theorem Tower.succ_x {m : ℕ} (hT : Tower D g d m) (H : HalfI R) (O : InvOrbit R) (j : ℕ)
    (hg : g m = O.xs j) (hd : d m = 4 ^ O.k) : Tower D g d (m + 1) :=
  Tower.succ_Z2 hT (fun e => cG O.hk e) (by rw [hg, hd]; exact O.int_x H D j)

/-- **`1/x_j` as the next generator** (case (b), via `InvOrbit.int_xinv`): degree `4ᵏ`. -/
theorem Tower.succ_xinv {m : ℕ} (hT : Tower D g d m) (H : HalfI R) (O : InvOrbit R) (j : ℕ)
    (hg : g m = O.xinv j) (hd : d m = 4 ^ O.k) : Tower D g d (m + 1) :=
  Tower.succ_int hT (ec O.k) (by rw [hg, hd]; exact O.int_xinv H j)

/-- **`u = (1+i)³/(x_j² + 1)` as the next generator** (case (c), via `InvOrbit.u_sq_orbit`):
degree `2`, once `1/x_j`, `1/x_M` and `1/x_{j+1}` are earlier generators (or otherwise in `B_m`). -/
theorem Tower.succ_u {m : ℕ} (hT : Tower D g d m) (H : HalfI R) (O : InvOrbit R) (j : ℕ)
    (hg : g m = (1 + H.i) ^ 3 * O.pinv H j) (hd : d m = 2)
    (ha : InB D g d m (O.xinv j)) (hb : InB D g d m ((O.mapM H).xinv j))
    (hc : InB D g d m (O.xinv (j + 1))) : Tower D g d (m + 1) := by
  have hmul := InB_mul hT m (Nat.le_refl m)
  refine Tower.succ_pure (n := 1) hT hd
    (InB_neg (hmul _ _ (hmul _ _ (hmul _ _ ha ha) hb) hc)) ?_
  rw [hg]
  linear_combination O.u_sq_orbit H j

end kitV2

end TDLean.Millennium.V5Assembly

/-- info: 'TDLean.Millennium.V5Assembly.two_adic_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.V5Assembly.two_adic_split
/-- info: 'TDLean.Millennium.V5Assembly.exists_tau' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.V5Assembly.exists_tau
/-- info: 'TDLean.Millennium.V5Assembly.GaussInvData.ev_congr' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.V5Assembly.GaussInvData.ev_congr
/-- info: 'TDLean.Millennium.V5Assembly.ev_tau_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.V5Assembly.ev_tau_mul
/-- info: 'TDLean.Millennium.V5Assembly.dvd16_of_emod' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.V5Assembly.dvd16_of_emod
/-- info: 'TDLean.Millennium.V5Assembly.sixteen_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.V5Assembly.sixteen_dvd
/-- info: 'TDLean.Millennium.V5Assembly.sixteen_dvd_of_half' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.V5Assembly.sixteen_dvd_of_half
/-- info: 'TDLean.Millennium.V5Assembly.cxq_two_mul_half' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.V5Assembly.cxq_two_mul_half
/-- info: 'TDLean.Millennium.V5Assembly.sixteen_dvd_cxq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.V5Assembly.sixteen_dvd_cxq
/-- info: 'TDLean.Millennium.V5Assembly.sixteen_dvd_cxq_gauss' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.V5Assembly.sixteen_dvd_cxq_gauss
/-- info: 'TDLean.Millennium.V5Assembly.Tower.succ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.V5Assembly.Tower.succ
/-- info: 'TDLean.Millennium.V5Assembly.Tower.succ_Z2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.V5Assembly.Tower.succ_Z2
/-- info: 'TDLean.Millennium.V5Assembly.Tower.succ_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.V5Assembly.Tower.succ_int
/-- info: 'TDLean.Millennium.V5Assembly.Tower.succ_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.V5Assembly.Tower.succ_pure
/-- info: 'TDLean.Millennium.V5Assembly.Tower.succ_x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.V5Assembly.Tower.succ_x
/-- info: 'TDLean.Millennium.V5Assembly.Tower.succ_xinv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.V5Assembly.Tower.succ_xinv
/-- info: 'TDLean.Millennium.V5Assembly.Tower.succ_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.V5Assembly.Tower.succ_u
