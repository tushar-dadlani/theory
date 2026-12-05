import TDLean.Millennium.HeckeC5NT

/-!
# Hecke C5-2: CRT coordinates and Hecke's formula in `(x, y)`

Piece **C5-2** of `docs/c5_scoping.md` (§1.0 "CRT coordinates", §1.1). Pure finite-sum algebra
over an arbitrary commutative ring `A`, choice-free.

## Setting

`p` an odd prime, `r < p` with `r² ≡ −1 (mod p)`, `r' = p − r`, `h = (p + 1)/2` (any `h` with
`2h = p + 1`). A Gaussian residue `β = u + v·i` (`u, v < p`) has CRT coordinates

    φ(u, v) = ((u + r·v) mod p, (u + r'·v) mod p) = (β mod π, β mod π̄),

with inverse `ψ(x, y) = (h(x + y) mod p, h·r'·(x + (p−1)y) mod p)`.

## Results

* `crt_l1`, `crt_l2`, `crt_r1`, `crt_r2`: `ψ ∘ φ = id` and `φ ∘ ψ = id` on `[0, p)²`.
* `rsum2_perm`: a double sum over `[0, p)²` is invariant under a bijection given with its inverse
  (flattening `(a, b) ↦ a·p + b` plus `HeckeC4.rsum_perm`); `rsum_crt`: the CRT instance.
* `norm_crt`: `N β = u² + v² ≡ x·y (mod p)`, hence `((u² + v²)/p) = ((x·y)/p)`.
* `hecke2`: Hecke's Gauss-sum step (`HeckeC4.hecke_Sp`) for a double index `(u, v) ∈ [0, p)²`.
* **`hecke_crt`**: if `L(a) = c·Σ_{u,v<p} ζ^{a(u² + v²)}·e(φ(u, v))` for all `a < p` (the (K′)
  shape, labels `e` read in CRT coordinates), then
  `Σ_{a<p} (a/p)·L(a) = c·τ_p·T(χχ′)` with `T(χχ′) = T2 p (χ·χ) e`, the input of
  `HeckeC5Split.hecke_c5_split`.

Choice-free (`[propext, Quot.sound]`; guards at the end).
-/

namespace TDLean.Millennium.HeckeC5CRT

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC4 (rsum rsum_succ rsum_congr rsum_add rsum_mul_left rsum_zero
  rsum_swap rsum_perm gaussTau gauss_twist)
open TDLean.Millennium.HeckeC5Split (chi T2 T_chichi_leg_mul)
open TDLean.Millennium.BSD.CF (leg leg_congr cast_nat_mod)
open TDLean.Millennium.HeckeC5NT (mod_of_dvd)

variable {A : Type*} [CommRing A]

/-! ## 1. Flattening `[0, n) × [0, p)` -/

theorem dblk {n e j : ℕ} (hj : j < n) : (e * n + j) / n = e := by
  rw [Nat.add_comm, Nat.add_mul_div_right j e (Nat.lt_of_le_of_lt (Nat.zero_le j) hj),
    Nat.div_eq_of_lt hj, Nat.zero_add]

theorem mblk {n e j : ℕ} (hj : j < n) : (e * n + j) % n = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem rsum_append (g : ℕ → A) (a : ℕ) : ∀ b,
    rsum g (a + b) = rsum g a + rsum (fun j => g (a + j)) b
  | 0 => by change rsum g a = rsum g a + 0; rw [add_zero]
  | b + 1 => by
    rw [← Nat.add_assoc, rsum_succ, rsum_append g a b, rsum_succ]; ring

theorem rsum_flat (F : ℕ → ℕ → A) (p : ℕ) : ∀ n,
    rsum (fun u => rsum (fun v => F u v) p) n = rsum (fun k => F (k / p) (k % p)) (n * p)
  | 0 => by rw [Nat.zero_mul]; rfl
  | n + 1 => by
    rw [rsum_succ, rsum_flat F p n, Nat.succ_mul, rsum_append]
    congr 1
    exact rsum_congr p fun v hv => by rw [Nat.add_comm (n * p) v, Nat.add_comm v,
      dblk hv, mblk hv]

theorem enc_lt {a b p : ℕ} (ha : a < p) (hb : b < p) : a * p + b < p * p := by
  have h1 : (a + 1) * p ≤ p * p := Nat.mul_le_mul_right p ha
  rw [Nat.succ_mul] at h1
  omega

theorem pos_of_lt_sq {k p : ℕ} (hk : k < p * p) : 0 < p := by
  rcases Nat.eq_zero_or_pos p with h | h
  · rw [h, Nat.zero_mul] at hk; exact absurd hk (Nat.not_lt_zero _)
  · exact h

theorem dec_lt {k p : ℕ} (hk : k < p * p) : k / p < p :=
  (Nat.div_lt_iff_lt_mul (pos_of_lt_sq hk)).mpr hk

/-- **A double sum over `[0, p)²` is invariant under a bijection** (given with its inverse). -/
theorem rsum2_perm (p : ℕ) (F : ℕ → ℕ → A) (φ1 φ2 ψ1 ψ2 : ℕ → ℕ → ℕ)
    (hφ1 : ∀ u v, u < p → v < p → φ1 u v < p) (hφ2 : ∀ u v, u < p → v < p → φ2 u v < p)
    (hψ1 : ∀ x y, x < p → y < p → ψ1 x y < p) (hψ2 : ∀ x y, x < p → y < p → ψ2 x y < p)
    (l1 : ∀ u v, u < p → v < p → ψ1 (φ1 u v) (φ2 u v) = u)
    (l2 : ∀ u v, u < p → v < p → ψ2 (φ1 u v) (φ2 u v) = v)
    (r1 : ∀ x y, x < p → y < p → φ1 (ψ1 x y) (ψ2 x y) = x)
    (r2 : ∀ x y, x < p → y < p → φ2 (ψ1 x y) (ψ2 x y) = y) :
    rsum (fun u => rsum (fun v => F (φ1 u v) (φ2 u v)) p) p
      = rsum (fun x => rsum (fun y => F x y) p) p := by
  have hp0 : ∀ k, k < p * p → 0 < p := fun _ hk => pos_of_lt_sq hk
  have hm : ∀ k, k < p * p → k % p < p := fun k hk => Nat.mod_lt _ (hp0 k hk)
  rw [rsum_flat (fun u v => F (φ1 u v) (φ2 u v)), rsum_flat F]
  let τ : ℕ → ℕ := fun k => φ1 (k / p) (k % p) * p + φ2 (k / p) (k % p)
  let σ : ℕ → ℕ := fun k => ψ1 (k / p) (k % p) * p + ψ2 (k / p) (k % p)
  have hτ : ∀ k, k < p * p → τ k < p * p := fun k hk =>
    enc_lt (hφ1 _ _ (dec_lt hk) (hm k hk)) (hφ2 _ _ (dec_lt hk) (hm k hk))
  have hσ : ∀ k, k < p * p → σ k < p * p := fun k hk =>
    enc_lt (hψ1 _ _ (dec_lt hk) (hm k hk)) (hψ2 _ _ (dec_lt hk) (hm k hk))
  have hτd : ∀ k, k < p * p → τ k / p = φ1 (k / p) (k % p) ∧ τ k % p = φ2 (k / p) (k % p) :=
    fun k hk => ⟨dblk (hφ2 _ _ (dec_lt hk) (hm k hk)), mblk (hφ2 _ _ (dec_lt hk) (hm k hk))⟩
  have hσd : ∀ k, k < p * p → σ k / p = ψ1 (k / p) (k % p) ∧ σ k % p = ψ2 (k / p) (k % p) :=
    fun k hk => ⟨dblk (hψ2 _ _ (dec_lt hk) (hm k hk)), mblk (hψ2 _ _ (dec_lt hk) (hm k hk))⟩
  have hrec : ∀ k : ℕ, k / p * p + k % p = k := fun k => by
    rw [Nat.mul_comm]; exact Nat.div_add_mod k p
  rw [← rsum_perm (p * p) (fun k => F (k / p) (k % p)) τ σ hτ hσ (fun y z hy hz => by
    constructor
    · intro h
      have e1 := (hτd y hy).1
      have e2 := (hτd y hy).2
      rw [h] at e1 e2
      change y = ψ1 (z / p) (z % p) * p + ψ2 (z / p) (z % p)
      rw [e1, e2, l1 _ _ (dec_lt hy) (hm y hy), l2 _ _ (dec_lt hy) (hm y hy), hrec]
    · intro h
      have e1 := (hσd z hz).1
      have e2 := (hσd z hz).2
      rw [← h] at e1 e2
      change φ1 (y / p) (y % p) * p + φ2 (y / p) (y % p) = z
      rw [e1, e2, r1 _ _ (dec_lt hz) (hm z hz), r2 _ _ (dec_lt hz) (hm z hz), hrec])]
  exact rsum_congr (p * p) fun k hk => by
    change F (φ1 (k / p) (k % p)) (φ2 (k / p) (k % p)) = F (τ k / p) (τ k % p)
    rw [(hτd k hk).1, (hτd k hk).2]

/-! ## 2. The CRT bijection -/

section crt

variable {p r h : ℕ} (hp0 : 0 < p) (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1)
  (hh : 2 * h = p + 1)

/-- `x = (u + r v) mod p`. -/
def φ1 (p r u v : ℕ) : ℕ := (u + r * v) % p
/-- `y = (u + r' v) mod p`. -/
def φ2 (p r u v : ℕ) : ℕ := (u + (p - r) * v) % p
/-- `u = h(x + y) mod p`. -/
def ψ1 (p h x y : ℕ) : ℕ := h * (x + y) % p
/-- `v = h r' (x − y) mod p`. -/
def ψ2 (p r h x y : ℕ) : ℕ := h * (p - r) * (x + (p - 1) * y) % p

theorem mod_eq_of_dvd {a b : ℕ} (hb : b < p) (hd : (p : ℤ) ∣ (a : ℤ) - b) : a % p = b := by
  rw [mod_of_dvd (Nat.lt_of_le_of_lt (Nat.zero_le b) hb) hd, Nat.mod_eq_of_lt hb]

include hh in
theorem h2cast : (2 : ℤ) * h = p + 1 := by
  have := congrArg (Nat.cast : ℕ → ℤ) hh
  push_cast at this
  exact this

include hrp hh in
theorem crt_l1 {u v : ℕ} (hu : u < p) : ψ1 p h (φ1 p r u v) (φ2 p r u v) = u := by
  unfold ψ1 φ1 φ2
  apply mod_eq_of_dvd hu
  obtain ⟨q1, hq1⟩ := cast_nat_mod (u + r * v) p
  obtain ⟨q2, hq2⟩ := cast_nat_mod (u + (p - r) * v) p
  have h2 := h2cast hh
  refine ⟨u + h * v - h * (q1 + q2), ?_⟩
  rw [Nat.cast_mul, Nat.cast_add, hq1, hq2]
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [Nat.cast_sub hrp.le]
  linear_combination (u : ℤ) * h2

include hp0 hrp hr hh in
theorem crt_l2 {u v : ℕ} (hv : v < p) : ψ2 p r h (φ1 p r u v) (φ2 p r u v) = v := by
  unfold ψ2 φ1 φ2
  apply mod_eq_of_dvd hv
  obtain ⟨q1, hq1⟩ := cast_nat_mod (u + r * v) p
  obtain ⟨q2, hq2⟩ := cast_nat_mod (u + (p - r) * v) p
  obtain ⟨t, ht⟩ := hr
  have h2 := h2cast hh
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by rw [Nat.cast_sub hp0]; rfl
  refine ⟨2 * h * v * (r - t) + v + h * (p - r) * (u - q1 + (p - r - 1) * v - (p - 1) * q2),
    ?_⟩
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul (p - 1), hq1, hq2, hp1]
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [Nat.cast_sub hrp.le]
  linear_combination (v : ℤ) * h2 - 2 * (h : ℤ) * v * ht

include hp0 hrp hr hh in
theorem crt_r1 {x y : ℕ} (hx : x < p) : φ1 p r (ψ1 p h x y) (ψ2 p r h x y) = x := by
  unfold ψ2 φ1 ψ1
  apply mod_eq_of_dvd hx
  obtain ⟨a1, ha1⟩ := cast_nat_mod (h * (x + y)) p
  obtain ⟨a2, ha2⟩ := cast_nat_mod (h * (p - r) * (x + (p - 1) * y)) p
  obtain ⟨t, ht⟩ := hr
  have h2 := h2cast hh
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by rw [Nat.cast_sub hp0]; rfl
  refine ⟨-a1 - r * a2 + h * (x + (p - 1) * y) * (r - t) + x + h * y, ?_⟩
  rw [Nat.cast_add, Nat.cast_mul r, ha1, ha2]
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [hp1, Nat.cast_sub hrp.le]
  linear_combination (x : ℤ) * h2 - (h : ℤ) * (x + (p - 1) * y) * ht

include hp0 hrp hr hh in
theorem crt_r2 {x y : ℕ} (hy : y < p) : φ2 p r (ψ1 p h x y) (ψ2 p r h x y) = y := by
  unfold ψ2 φ2 ψ1
  apply mod_eq_of_dvd hy
  obtain ⟨a1, ha1⟩ := cast_nat_mod (h * (x + y)) p
  obtain ⟨a2, ha2⟩ := cast_nat_mod (h * (p - r) * (x + (p - 1) * y)) p
  obtain ⟨t, ht⟩ := hr
  have h2 := h2cast hh
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by rw [Nat.cast_sub hp0]; rfl
  refine ⟨-a1 - (p - r) * a2 + h * (x + (p - 1) * y) * (p - 2 * r + t) - h * y + y, ?_⟩
  rw [Nat.cast_add, Nat.cast_mul (p - r), ha1, ha2]
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [hp1, Nat.cast_sub hrp.le]
  linear_combination (y : ℤ) * h2 + (h : ℤ) * (x + (p - 1) * y) * ht

include hp0 hrp hr hh in
/-- **The CRT change of coordinates**: `Σ_{u,v<p} F(φ(u,v)) = Σ_{x,y<p} F(x,y)`. -/
theorem rsum_crt (F : ℕ → ℕ → A) :
    rsum (fun u => rsum (fun v => F (φ1 p r u v) (φ2 p r u v)) p) p
      = rsum (fun x => rsum (fun y => F x y) p) p :=
  rsum2_perm p F (φ1 p r) (φ2 p r) (ψ1 p h) (ψ2 p r h)
    (fun _ _ _ _ => Nat.mod_lt _ hp0) (fun _ _ _ _ => Nat.mod_lt _ hp0)
    (fun _ _ _ _ => Nat.mod_lt _ hp0) (fun _ _ _ _ => Nat.mod_lt _ hp0)
    (fun _ _ hu _ => crt_l1 hrp hh hu) (fun _ _ _ hv => crt_l2 hp0 hrp hr hh hv)
    (fun _ _ hx _ => crt_r1 hp0 hrp hr hh hx) (fun _ _ _ hy => crt_r2 hp0 hrp hr hh hy)

include hrp hr in
/-- **`N β ≡ x·y`**: `u² + v² ≡ φ₁(u,v)·φ₂(u,v) (mod p)`. -/
theorem norm_crt (u v : ℕ) :
    (p : ℤ) ∣ ((u * u + v * v : ℕ) : ℤ) - ((φ1 p r u v * φ2 p r u v : ℕ) : ℤ) := by
  unfold φ1 φ2
  obtain ⟨q1, hq1⟩ := cast_nat_mod (u + r * v) p
  obtain ⟨q2, hq2⟩ := cast_nat_mod (u + (p - r) * v) p
  obtain ⟨t, ht⟩ := hr
  refine ⟨-(u : ℤ) * v - (r - t) * v ^ 2 + q2 * (u + r * v) + q1 * (u + (p - r) * v)
    - p * q1 * q2, ?_⟩
  rw [Nat.cast_mul ((u + r * v) % p), hq1, hq2]
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [Nat.cast_sub hrp.le]
  linear_combination (v : ℤ) ^ 2 * ht

end crt

/-! ## 3. Hecke's formula over a double index, and in CRT coordinates -/

theorem rsum_mul_left2 (c : A) (F : ℕ → ℕ → A) (p n : ℕ) :
    c * rsum (fun u => rsum (fun v => F u v) p) n
      = rsum (fun u => rsum (fun v => c * F u v) p) n := by
  rw [← rsum_mul_left]
  exact rsum_congr n fun u _ => (rsum_mul_left c (fun v => F u v) p).symm

/-- **Hecke's Gauss-sum step over `[0, p)²`**: if `L(a) = c·Σ_{u,v} ζ^{a·N(u,v)}·E(u,v)` for
`a < p`, then `Σ_{a<p} (a/p)·L(a) = c·τ·Σ_{u,v} (N(u,v)/p)·E(u,v)`. -/
theorem hecke2 {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) {ζ : A} (hζ : ζ ^ p = 1) (c : A)
    (Nf : ℕ → ℕ → ℕ) (E : ℕ → ℕ → A) (L : ℕ → A)
    (hL : ∀ a, a < p → L a = c * rsum (fun u => rsum (fun v => ζ ^ (a * Nf u v) * E u v) p) p) :
    rsum (fun a => chi p a * L a) p
      = c * gaussTau p ζ * rsum (fun u => rsum (fun v => chi p (Nf u v) * E u v) p) p := by
  have s1 : ∀ a, a < p → chi p a * L a
      = c * rsum (fun u => rsum (fun v => E u v * (chi p a * ζ ^ (a * Nf u v))) p) p := by
    intro a ha
    have h := rsum_mul_left2 (chi p a) (fun u v => ζ ^ (a * Nf u v) * E u v) p p
    rw [hL a ha, mul_left_comm (chi p a) c, h]
    congr 1
    exact rsum_congr p fun u _ => rsum_congr p fun v _ => by ring
  have hR : c * gaussTau p ζ * rsum (fun u => rsum (fun v => chi p (Nf u v) * E u v) p) p
      = c * rsum (fun u => rsum (fun v => gaussTau p ζ * (chi p (Nf u v) * E u v)) p) p := by
    rw [mul_assoc, rsum_mul_left2 (gaussTau p ζ) (fun u v => chi p (Nf u v) * E u v)]
  rw [hR, rsum_congr p s1, rsum_mul_left,
    rsum_swap (fun a u => rsum (fun v => E u v * (chi p a * ζ ^ (a * Nf u v))) p) p p]
  congr 1
  exact rsum_congr p fun u _ => by
    rw [rsum_swap (fun a v => E u v * (chi p a * ζ ^ (a * Nf u v))) p p]
    exact rsum_congr p fun v _ => by
      have g : rsum (fun a => chi p a * ζ ^ (a * Nf u v)) p = chi p (Nf u v) * gaussTau p ζ :=
        gauss_twist hp h3 hζ (Nf u v)
      rw [rsum_mul_left, g]; ring

/-- **(HF) in CRT coordinates.** If `L(a) = c·Σ_{u,v<p} ζ^{a(u²+v²)}·e(φ(u,v))` for all `a < p`
(the (K′) shape with `β = u + v i`, labels `e` read in CRT coordinates), then
`Σ_{a<p} (a/p)·L(a) = c·τ_p·T(χχ′)`. -/
theorem hecke_crt {p r h : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (hrp : r < p)
    (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hh : 2 * h = p + 1) {ζ : A} (hζ : ζ ^ p = 1) (c : A)
    (e : ℕ → ℕ → A) (L : ℕ → A)
    (hL : ∀ a, a < p → L a = c * rsum (fun u => rsum (fun v =>
      ζ ^ (a * (u * u + v * v)) * e (φ1 p r u v) (φ2 p r u v)) p) p) :
    rsum (fun a => chi p a * L a) p
      = c * gaussTau p ζ * T2 p (fun x y => chi p x * chi p y) e := by
  have hp0 : 0 < p := by omega
  rw [hecke2 hp h3 hζ c (fun u v => u * u + v * v) (fun u v => e (φ1 p r u v) (φ2 p r u v)) L hL,
    T_chichi_leg_mul hp h3]
  congr 1
  rw [← rsum_crt hp0 hrp hr hh (fun x y => ((leg p ((x * y : ℕ) : ℤ) : ℤ) : A) * e x y)]
  exact rsum_congr p fun u _ => rsum_congr p fun v _ => by
    change ((leg p ((u * u + v * v : ℕ) : ℤ) : ℤ) : A) * _ = _
    rw [leg_congr p (norm_crt hrp hr u v)]

end TDLean.Millennium.HeckeC5CRT

/-- info: 'TDLean.Millennium.HeckeC5CRT.rsum2_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5CRT.rsum2_perm
/-- info: 'TDLean.Millennium.HeckeC5CRT.rsum_crt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5CRT.rsum_crt
/-- info: 'TDLean.Millennium.HeckeC5CRT.norm_crt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5CRT.norm_crt
/-- info: 'TDLean.Millennium.HeckeC5CRT.hecke2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5CRT.hecke2
/-- info: 'TDLean.Millennium.HeckeC5CRT.hecke_crt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5CRT.hecke_crt
