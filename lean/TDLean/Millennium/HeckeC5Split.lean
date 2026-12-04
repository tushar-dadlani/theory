import TDLean.Millennium.HeckeC4

/-!
# Hecke C5-3: the character split of `T(χ_π χ_π̄)` and the distribution relations

Piece **C5-3** of `docs/c5_scoping.md` (§1.2, §1.3, §4 "Single best next Lean step"). Pure
finite-sum algebra over an arbitrary commutative ring `A`; no analysis, no `Cx`, no division.

## Setting

* `p` an odd prime (`TDLean.Factor.EuclidLoop.IsPrime p`, `3 ≤ p`); CRT coordinates
  `(x, y) ∈ [0, p)²` (`β ↦ (β mod π, β mod π̄)`), an abstract label function `e : ℕ → ℕ → A`
  (in C5: `e(x, y) = E(u₂ + [β]P)`), `πA, π̄A : A` (the images of `π`, `π̄`), and `c : ℕ` with
  `p ∤ c` (in C5: `c = 2a₀ mod p`).
* `χ x = (x/p)` is the choice-free Legendre symbol `BSD.CF.leg` cast to `A` (`chi`);
  `nz x = [x ≠ 0]` and `qr x = [(x/p) = 1]`.
* `T2 p f e = Σ_{x,y<p} f(x,y)·e(x,y)`. Since `χ 0 = nz 0 = 0`, the doc's sums over
  `x, y ≠ 0` are `T(1) = T2 (nz·nz)`, `T(χ) = T2 (χ·nz)`, `T(χ′) = T2 (nz·χ)`,
  `T(χχ′) = T2 (χ·χ)`, and `s_H = T2 (qr·qr)`.
* `U_π = Σ_{x<p} χ(x)·e(x, 0)` (`Upi`), `U_π̄ = Σ_{y<p} χ(y)·e(0, y)` (`Upib`).

## Results

* `spl` (SPL, character orthogonality, needs nothing but `p` an odd prime):
  `T(χχ′) = 4·s_H − T(1) − T(χ) − T(χ′)`, from `nz x + χ x = 2·qr x` on `[0, p)`.
* Under the distribution relations, taken as **hypotheses**
  (Dpb) `Σ_{y<p} e(x, y) = π̄A · e(c·x mod p, 0)` and (Dp) `Σ_{x<p} e(x, y) = πA · e(0, c·y mod p)`
  for all `x, y < p`:
  - `T_one_eval`: `T(1) = (πA − 1)(π̄A − 1)·e(0, 0)`;
  - `T_chi_eval`: `T(χ) = (π̄A·(c/p) − 1)·U_π`;  `T_chib_eval`: `T(χ′) = (πA·(c/p) − 1)·U_π̄`.
* **`hecke_c5_split`**: `T(χχ′) = 4·s_H − (πA − 1)(π̄A − 1)e(0,0) − (π̄A·(c/p) − 1)U_π
  − (πA·(c/p) − 1)U_π̄`, and **`hecke_c5_split_leg`**: the same with `(c/p) = 1` as a hypothesis,
  `T(χχ′) = 4·s_H − (πA − 1)(π̄A − 1)e(0,0) − (π̄A − 1)U_π − (πA − 1)U_π̄`.
* `T_chichi_leg_mul`: `T(χχ′) = Σ_{x,y<p} ((x·y)/p)·e(x, y)`, the shape of Hecke's formula (HF)
  after the CRT index change (`Nβ ≡ x·y`).

The doc's formulas are confirmed as stated (no correction needed; `c5_identity.py`, check SPL,
uses the same conventions: `Σ_y e(x,y) = π̄·e(cx, 0)`, `Σ_x e(x,y) = π·e(0, cy)`). The general
form (`hecke_c5_split`) does not need `(c/p) = 1`: the symbol appears explicitly in the Euler
factors.

## Hypotheses left open

* (Dpb), (Dp): the distribution relations over `E[π̄]`, `E[π]`. They are not algebra on the
  torsion; they come from the analytic layer C1/C2 (lattice-coset reindexing of the class sums at
  fixed `t`, then `t ↦ t/p`; `docs/c5_scoping.md` §1.6).
* `(c/p) = (2a₀/p) = 1` for `p ≡ 1 (mod 8)`: number theory (C5-5: `leg_two_mod8` plus quadratic
  reciprocity).

## Use in the C5 assembly

(HF) (`HeckeC4.hecke_Sp` plus the CRT change of index C5-2) gives `S_p = ((1−i)τ_p/p)·T(χχ′)`.
This file rewrites `T(χχ′)` into `4·s_H`, `E(u₂)`, `U_π`, `U_π̄` with the Euler factors
`(π − 1)`, `(π̄ − 1)`. μ₄-averaging (C5-1/C5-4) turns `s_H = 2W_H`, `U_π = 2W_π`, `U_π̄ = 2W_π̄`,
and with `4 ∣ π − 1` this gives `T(χχ′) = 8·W` and `p·S_p = (1+i)⁷·τ_p·W` (C5-6, feeding V5).

Choice-free (`[propext, Quot.sound]`; guards at the end). Sums are the hand-rolled `HeckeC4.rsum`.
-/

namespace TDLean.Millennium.HeckeC5Split

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC4 (rsum rsum_succ rsum_congr rsum_add rsum_mul_left rsum_swap
  rsum_perm mulmod_key)
open TDLean.Millennium.BSD.CF (leg leg_mul leg_dvd leg_unit leg_periodic invp invp_mul
  not_dvd_of_lt)

variable {A : Type*} [CommRing A]

theorem p_pos {p : ℕ} (hp : IsPrime p) : 0 < p := by have := hp.1; omega

/-! ## 1. Weights and sums -/

/-- `χ(x) = (x/p)` in `A`. -/
def chi (p x : ℕ) : A := ((leg p (x : ℤ) : ℤ) : A)

/-- `[x ≠ 0]`. -/
def nz (x : ℕ) : A := if x = 0 then 0 else 1

/-- `[(x/p) = 1]`, the indicator of the nonzero squares. -/
def qr (p x : ℕ) : A := if leg p (x : ℤ) = 1 then 1 else 0

/-- `T2 p f e = Σ_{x,y<p} f(x,y)·e(x,y)`. -/
def T2 (p : ℕ) (f e : ℕ → ℕ → A) : A := rsum (fun x => rsum (fun y => f x y * e x y) p) p

/-- `U_π = Σ_{x<p} (x/p)·e(x, 0)`. -/
def Upi (p : ℕ) (e : ℕ → ℕ → A) : A := rsum (fun x => chi p x * e x 0) p

/-- `U_π̄ = Σ_{y<p} (y/p)·e(0, y)`. -/
def Upib (p : ℕ) (e : ℕ → ℕ → A) : A := rsum (fun y => chi p y * e 0 y) p

theorem nz_zero : (nz 0 : A) = 0 := if_pos rfl

theorem nz_succ (m : ℕ) : (nz (m + 1) : A) = 1 := if_neg (Nat.succ_ne_zero m)

theorem rsum_sub (g h : ℕ → A) : ∀ m, rsum (fun y => g y - h y) m = rsum g m - rsum h m
  | 0 => by change (0 : A) = 0 - 0; rw [sub_zero]
  | m + 1 => by rw [rsum_succ, rsum_succ, rsum_succ, rsum_sub g h m]; ring

/-- Dropping the `y = 0` term: `Σ_{y<m+1} [y ≠ 0]·g(y) = Σ_{y<m+1} g(y) − g(0)`. -/
theorem rsum_nz_succ (g : ℕ → A) : ∀ m, rsum (fun y => nz y * g y) (m + 1) = rsum g (m + 1) - g 0
  | 0 => by
    change (0 : A) + nz 0 * g 0 = (0 + g 0) - g 0
    rw [nz_zero]; ring
  | m + 1 => by
    have ih := rsum_nz_succ g m
    change rsum (fun y => nz y * g y) (m + 1) + nz (m + 1) * g (m + 1)
      = (rsum g (m + 1) + g (m + 1)) - g 0
    rw [ih, nz_succ]; ring

theorem rsum_nz (g : ℕ → A) {m : ℕ} (hm : 0 < m) :
    rsum (fun y => nz y * g y) m = rsum g m - g 0 := by
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [hk]; exact rsum_nz_succ g k

theorem T2_congr (p : ℕ) {f g : ℕ → ℕ → A} (e : ℕ → ℕ → A)
    (h : ∀ x y, x < p → y < p → f x y = g x y) : T2 p f e = T2 p g e :=
  rsum_congr p fun x hx => rsum_congr p fun y hy => by rw [h x y hx hy]

theorem T2_add (p : ℕ) (f g e : ℕ → ℕ → A) :
    T2 p (fun x y => f x y + g x y) e = T2 p f e + T2 p g e := by
  unfold T2
  rw [← rsum_add]
  refine rsum_congr p fun x _ => ?_
  rw [← rsum_add]
  exact rsum_congr p fun y _ => by ring

theorem T2_mul_left (p : ℕ) (a : A) (f e : ℕ → ℕ → A) :
    T2 p (fun x y => a * f x y) e = a * T2 p f e := by
  unfold T2
  rw [← rsum_mul_left]
  refine rsum_congr p fun x _ => ?_
  rw [← rsum_mul_left]
  exact rsum_congr p fun y _ => by ring

/-! ## 2. Character facts on `[0, p)` -/

section prime

variable {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p)
include hp h3

omit h3 in
theorem chi_zero : (chi p 0 : A) = 0 := by
  have hl : leg p ((0 : ℕ) : ℤ) = 0 := leg_dvd hp (dvd_zero _)
  unfold chi
  rw [hl, Int.cast_zero]

/-- **`[x ≠ 0] + (x/p) = 2·[(x/p) = 1]`** on `[0, p)`: the 1-D form of `4·1_H = (1+χ)(1+χ′)`. -/
theorem nz_add_chi {x : ℕ} (hx : x < p) : (nz x : A) + chi p x = 2 * qr p x := by
  by_cases h0 : x = 0
  · subst h0
    have hl : leg p ((0 : ℕ) : ℤ) = 0 := leg_dvd hp (dvd_zero _)
    unfold qr
    rw [nz_zero, chi_zero hp, hl, if_neg (by decide)]; ring
  · have hnd := not_dvd_of_lt (Nat.pos_of_ne_zero h0) hx
    unfold nz qr chi
    rw [if_neg h0]
    rcases leg_unit hp h3 (x : ℤ) hnd with h | h
    · rw [h, if_pos rfl, Int.cast_one]; ring
    · rw [h, if_neg (by decide), Int.cast_neg, Int.cast_one]; ring

/-- `(x/p)·(y/p) = ((x·y)/p)`. -/
theorem chi_mul (x y : ℕ) : (chi p x : A) * chi p y = chi p (x * y) := by
  unfold chi
  rw [Nat.cast_mul, leg_mul hp h3, Int.cast_mul]

/-- **(SPL)** `T(χχ′) = 4·s_H − T(1) − T(χ) − T(χ′)`. -/
theorem spl (e : ℕ → ℕ → A) :
    T2 p (fun x y => chi p x * chi p y) e
      = 4 * T2 p (fun x y => qr p x * qr p y) e - T2 p (fun x y => nz x * nz y) e
        - T2 p (fun x y => chi p x * nz y) e - T2 p (fun x y => nz x * chi p y) e := by
  have h4 : T2 p (fun x y => 4 * (qr p x * qr p y)) e
      = T2 p (fun x y => ((nz x * nz y + chi p x * nz y) + nz x * chi p y)
          + chi p x * chi p y) e := by
    refine T2_congr p e fun x y hx hy => ?_
    have h1 := nz_add_chi (A := A) hp h3 hx
    have h2 := nz_add_chi (A := A) hp h3 hy
    linear_combination (-(nz y : A) - chi p y) * h1 - 2 * qr p x * h2
  rw [T2_mul_left, T2_add, T2_add, T2_add] at h4
  linear_combination -h4

/-- `T(χχ′) = Σ_{x,y<p} ((x·y)/p)·e(x, y)`, the CRT shape of (HF). -/
theorem T_chichi_leg_mul (e : ℕ → ℕ → A) :
    T2 p (fun x y => chi p x * chi p y) e
      = rsum (fun x => rsum (fun y => ((leg p ((x * y : ℕ) : ℤ) : ℤ) : A) * e x y) p) p :=
  rsum_congr p fun x _ => rsum_congr p fun y _ => by
    change chi p x * chi p y * e x y = _
    rw [chi_mul hp h3]; rfl

end prime

/-! ## 3. Multiplication by `c` on `[0, p)` -/

section mulc

variable {p c : ℕ} (hp : IsPrime p) (hc : ¬ (p : ℤ) ∣ (c : ℤ))
include hp hc

/-- Reindexing by the bijection `x ↦ c·x mod p` of `[0, p)`. -/
theorem rsum_mulc (g : ℕ → A) : rsum (fun x => g (c * x % p)) p = rsum g p := by
  have hp0 := p_pos hp
  rw [rsum_congr p (h := fun x => g (x * c % p)) fun x _ => by rw [Nat.mul_comm]]
  exact rsum_perm p g (fun x => x * c % p) (fun z => z * invp p c % p)
    (fun _ _ => Nat.mod_lt _ hp0) (fun _ _ => Nat.mod_lt _ hp0)
    (fun y z hy hz => mulmod_key hy hz (invp_mul hp c hc))

theorem nz_mulc {x : ℕ} (hx : x < p) : (nz (c * x % p) : A) = nz x := by
  have hp0 := p_pos hp
  have key := mulmod_key (m := c) hx hp0 (invp_mul hp c hc)
  rw [Nat.zero_mul, Nat.zero_mod, Nat.mul_comm x c] at key
  unfold nz
  by_cases h : x = 0
  · rw [if_pos (key.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (key.mp h')), if_neg h]

variable (h3 : 3 ≤ p)
include h3

/-- `(x/p) = (c/p)·((c·x mod p)/p)` for `p ∤ c`. -/
theorem chi_mulc (x : ℕ) : (chi p x : A) = chi p c * chi p (c * x % p) := by
  unfold chi
  rw [← Int.cast_mul, Int.natCast_emod, ← leg_periodic, Nat.cast_mul, leg_mul hp h3,
    ← Int.mul_assoc]
  have hsq : leg p (c : ℤ) * leg p (c : ℤ) = 1 := by
    rcases leg_unit hp h3 (c : ℤ) hc with h | h <;> rw [h] <;> rfl
  rw [hsq, Int.one_mul]

/-! ## 4. The distribution relation in one direction -/

variable {e : ℕ → ℕ → A} {pb : A}
  (hD : ∀ x, x < p → rsum (fun y => e x y) p = pb * e (c * x % p) 0)
include hD

omit hc h3 in
theorem row_nz {x : ℕ} (hx : x < p) :
    rsum (fun y => nz y * e x y) p = pb * e (c * x % p) 0 - e x 0 := by
  rw [rsum_nz (fun y => e x y) (p_pos hp), hD x hx]

omit h3 in
/-- `Σ_{x,y} [x≠0][y≠0]·e(x,y) = (π̄A − 1)·Σ_x [x≠0]·e(x, 0)`. -/
theorem T_one_gen :
    T2 p (fun x y => nz x * nz y) e = (pb - 1) * rsum (fun x => nz x * e x 0) p := by
  unfold T2
  rw [rsum_congr p (h := fun x => pb * (nz (c * x % p) * e (c * x % p) 0) - nz x * e x 0)
    fun x hx => by
      beta_reduce
      rw [rsum_congr p (h := fun y => nz x * (nz y * e x y)) (fun y _ => by ring),
        rsum_mul_left, row_nz hp hD hx, nz_mulc hp hc hx]; ring,
    rsum_sub, rsum_mul_left, rsum_mulc hp hc (fun z => nz z * e z 0)]
  ring

/-- `Σ_{x,y} (x/p)[y≠0]·e(x,y) = (π̄A·(c/p) − 1)·U_π`. -/
theorem T_chi_gen :
    T2 p (fun x y => chi p x * nz y) e = (pb * chi p c - 1) * Upi p e := by
  unfold T2 Upi
  rw [rsum_congr p (h := fun x => (pb * chi p c) * (chi p (c * x % p) * e (c * x % p) 0)
      - chi p x * e x 0)
    fun x hx => by
      rw [rsum_congr p (h := fun y => chi p x * (nz y * e x y)) (fun y _ => by ring),
        rsum_mul_left, row_nz hp hD hx]
      beta_reduce
      linear_combination (pb * e (c * x % p) 0) * chi_mulc (A := A) hp hc h3 x,
    rsum_sub, rsum_mul_left, rsum_mulc hp hc (fun z => chi p z * e z 0)]
  ring

end mulc

/-! ## 5. The evaluated forms and the split formula -/

section main

variable {p c : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (hc : ¬ (p : ℤ) ∣ (c : ℤ))
  {e : ℕ → ℕ → A} {pm pb : A}
  (hDpb : ∀ x, x < p → rsum (fun y => e x y) p = pb * e (c * x % p) 0)
  (hDp : ∀ y, y < p → rsum (fun x => e x y) p = pm * e 0 (c * y % p))

include hDp in
/-- `Σ_{x<p} [x≠0]·e(x, 0) = (πA − 1)·e(0, 0)`, by (Dp) at `y = 0`. -/
theorem col0_nz (hp0 : 0 < p) : rsum (fun x => nz x * e x 0) p = (pm - 1) * e 0 0 := by
  rw [rsum_nz (fun x => e x 0) hp0, hDp 0 hp0, Nat.mul_zero, Nat.zero_mod]; ring

include hp h3 hc hDpb hDp

omit h3 in
/-- **`T(1) = (πA − 1)(π̄A − 1)·e(0, 0)`.** -/
theorem T_one_eval : T2 p (fun x y => nz x * nz y) e = (pm - 1) * (pb - 1) * e 0 0 := by
  rw [T_one_gen hp hc hDpb, col0_nz hDp (p_pos hp)]; ring

omit hDp in
/-- **`T(χ) = (π̄A·(c/p) − 1)·U_π`** (needs only (Dpb)). -/
theorem T_chi_eval : T2 p (fun x y => chi p x * nz y) e = (pb * chi p c - 1) * Upi p e :=
  T_chi_gen hp hc h3 hDpb

omit hDpb in
/-- **`T(χ′) = (πA·(c/p) − 1)·U_π̄`** (needs only (Dp)), by transposing `e`. -/
theorem T_chib_eval : T2 p (fun x y => nz x * chi p y) e = (pm * chi p c - 1) * Upib p e := by
  have hD' : ∀ x, x < p → rsum (fun y => (fun a b => e b a) x y) p
      = pm * (fun a b => e b a) (c * x % p) 0 := fun x hx => hDp x hx
  have h := T_chi_gen hp hc h3 hD'
  unfold T2 Upi at h
  unfold T2 Upib
  rw [rsum_swap, ← h]
  exact rsum_congr p fun y _ => rsum_congr p fun x _ => by ring

/-- **The C5 split formula** (`docs/c5_scoping.md` §1.2–1.3):
`T(χχ′) = 4·s_H − (πA − 1)(π̄A − 1)·e(0,0) − (π̄A·(c/p) − 1)·U_π − (πA·(c/p) − 1)·U_π̄`. -/
theorem hecke_c5_split :
    T2 p (fun x y => chi p x * chi p y) e
      = 4 * T2 p (fun x y => qr p x * qr p y) e - (pm - 1) * (pb - 1) * e 0 0
        - (pb * chi p c - 1) * Upi p e - (pm * chi p c - 1) * Upib p e := by
  rw [spl hp h3, T_one_eval hp hc hDpb hDp, T_chi_eval hp h3 hc hDpb,
    T_chib_eval hp h3 hc hDp]

/-- **The C5 split formula with `(c/p) = 1`** (`p ≡ 1 mod 8`, `c = 2a₀`):
`T(χχ′) = 4·s_H − (πA − 1)(π̄A − 1)·e(0,0) − (π̄A − 1)·U_π − (πA − 1)·U_π̄`. -/
theorem hecke_c5_split_leg (hleg : leg p (c : ℤ) = 1) :
    T2 p (fun x y => chi p x * chi p y) e
      = 4 * T2 p (fun x y => qr p x * qr p y) e - (pm - 1) * (pb - 1) * e 0 0
        - (pb - 1) * Upi p e - (pm - 1) * Upib p e := by
  have hc1 : (chi p c : A) = 1 := by unfold chi; rw [hleg, Int.cast_one]
  rw [hecke_c5_split hp h3 hc hDpb hDp, hc1, mul_one, mul_one]

end main

end TDLean.Millennium.HeckeC5Split

/-! ## Axiom guards -/

/-- info: 'TDLean.Millennium.HeckeC5Split.spl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Split.spl
/-- info: 'TDLean.Millennium.HeckeC5Split.T_chichi_leg_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Split.T_chichi_leg_mul
/-- info: 'TDLean.Millennium.HeckeC5Split.T_one_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Split.T_one_eval
/-- info: 'TDLean.Millennium.HeckeC5Split.T_chi_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Split.T_chi_eval
/-- info: 'TDLean.Millennium.HeckeC5Split.T_chib_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Split.T_chib_eval
/-- info: 'TDLean.Millennium.HeckeC5Split.hecke_c5_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Split.hecke_c5_split
/-- info: 'TDLean.Millennium.HeckeC5Split.hecke_c5_split_leg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Split.hecke_c5_split_leg
