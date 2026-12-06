import TDLean.Millennium.HeckeC3PlaceFinal

set_option linter.style.longLine false

/-!
# Route C+: the consumer interface `PairCong` (step 2 of `docs/placeat2_scoping.md`)

`HeckeC3Place.PlaceAt2` asks for a place `φ : CxQ → B` that is a ring map on a subring `Lp ⊆ CxQ`
holding route C's values. The scoping note (§2, "P0") explains why this is essentially undischargeable
choice-free: `φ` must respect every polynomial relation among route C's values, and must be defined
off `Lp`. The digit argument (steps 3–5) only *consumes* much less. This file states that smaller
datum, proves the digit from it, and shows the old interface implies it.

## The interface

**`PairWit p r q₁ q₂ S`** (data, `B : Type`):

* a commutative ring `B` with `i² = −1`, `2` cancellable, `1 ∉ (1+i)B`;
* elements `a(x, y) ∈ B` indexed by route C's labels (abstract: no map out of `CxQ`; intended
  `a = φ ∘ w` for a ring map `φ` out of an explicitly presented ring, e.g. the torsor algebra `A`);
* `sig`: `a` is invariant under `σ(x, y) = (r x, −r y)` (route C's orbit identification);
* **`pc`** (the pairing congruence, `ι(x, y) = (y, −x)`): `a_h + a_{ιh} = (1+i) + 2(1+i)·t_h`
  for every nonzero label `h`;
* **`res`**: `a_h = 1 + (1+i)·s_h` for every nonzero label;
* **`ident`**: route C's identity, transported in **squared** form
  `(p·S)² = (1+i)¹⁴·p·W²`, `W = Wtot i p r q₁ q₂ a` (route C's shape `HeckeC5Assembly.Wtot`).
  This is what `p·S = (1+i)⁷·τ_p·W` gives after squaring with `τ_p² = p`; the Gauss sum (and the
  character value `χ(g)` of the relabelled identity `c5_out_relabel`) disappears.

**`PairCong p`**: for every primary normalisation `(r, a₀, b₀)` of route C's data (`p = a₀² + b₀²`,
`b₀` even, `a₀ + b₀ ≡ 1 (mod 4)`, `r < p`, `r² ≡ −1`, `p ∣ a₀ − b₀ r`), a
`PairWit p r ((a₀−1)/4) (b₀/4) (Re S_p)`. No `τ`, `U`, `ψ`, S2 or inertia: those are what one needs
to *prove* PC, not to use it.

## Does the squared identity suffice 2-adically? Yes.

Steps 3–5 give `W = (1+i)·(−1) + 2T = (1+i)·u`, `u = −1 + (1−i)T ≡ 1 (mod 1+i)`. So
`(1+i)¹⁴W² = (1+i)¹⁶u² = 256·u²` and the identity reads `(N s)² = 256·N'·u²` (`N = N' = p` odd).
**`mod32_of_sq`** shows this alone forces `s ≡ 16 (mod 32)`, *without* assuming `16 ∣ s`:
write `s = 2^k m`, `m` odd; for `k ≤ 3` cancel `2^{2k}` to get `(N m)² ∈ 2B`, an odd integer in
`(1+i)B`; for `k ≥ 5` cancel `2⁸` to get `N'u² = 4(N q)² ∈ (1+i)B` with `N'u² ≡ 1`. Either way
`1 ∈ (1+i)B`. (This is `v(s²) = 8 ⟺ v(s) = 4`: squaring doubles valuations and loses no 2-adic
information; only the sign of `s` is lost, which the digit does not see.)

## Results

* `mod32_of_sq`, `mod32_of_sqW`: the squared digit lemma in any ring with `i² = −1`, `2` cancellable,
  `1 ∉ (1+i)B`.
* `wtot_of_pc`: steps 3–5 from PC + residues + `RouteCComb` + `δ` odd:
  `Wtot = (1+i)(−1) + 2T`. (Step 4 now uses PC on the axis: `W_π + W_π̄ ≡ 0 (mod 2(1+i))`, and
  `W_π ≡ 0 (mod 1+i)` from residues; no `τ`.)
* **`mod32_of_pairWit`**: `PairWit` + `RouteCComb` + `δ` odd ⟹ `S % 32 = 16`.
* **`birch_mod32_of_pairCong`**, **`S_ne_of_pairCong`**: on route C's family (`p` prime,
  `p ≡ 1 (mod 8)`, `p ≠ x² + 32y²`), `PairCong p` ⟹ `Re S_p ≡ 16 (mod 32)`, `Im S_p = 0`, `S_p ≠ 0`.
  (`RouteCComb`: `HeckeC3Comb.routeCComb_all`; `δ`: `HeckeC3Delta.delta1_of_family`.)
* **`pairWit_of_place2`**, **`pairCong_of_placeAt2`**: the old interface implies the new one
  (N1 + `S2` + `inert` give PC through `HeckeC3Pair.pair_term`; the identity is `c5_out` pushed
  through `φ` and squared with `GaussSq`). So nothing is lost.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.HeckeC3PairCong

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.LocalNakayama TDLean.Millennium.MonomialSpan
open TDLean.Millennium.LemniscateIntegral (InvOrbit)
open TDLean.Millennium.HeckeC4 (rsum rsum_succ rsum_congr rsum_add gaussTau)
open TDLean.Millennium.HeckeC5Split (chi qr)
open TDLean.Millennium.HeckeC5Orbit (sm ind WH Wpi Wpib OrbHyp ind_zero sm_zero neg_mod)
open TDLean.Millennium.HeckeC5Assembly (cxqHalfI wlab Wtot gen deg obk c5_out)
open TDLean.Millennium.HeckeC3Cx
open TDLean.Millennium.HeckeC3Digit (obB tP zW per2_tP)
open TDLean.Millennium.HeckeC3Conj (cjQ wlab_conj wlab_sig)
open TDLean.Millennium.HeckeC3Pair (LocConj lsum lsum_nil lsum_cons)
open TDLean.Millennium.HeckeC3Norm (eT hK_eT hDpb_eT hDp_eT h2e_eT zeta_pow_p')
open TDLean.Millennium.HeckeC3Transfer (zeta)
open TDLean.Millennium.HeckeC3Place (SubR PlaceHom Place2 PlaceAt2 GaussSq SigInv RouteCComb wv wz
  wz_ne Wtot_wz aφ aφ_ne pair_rel ne_of_iota)
open TDLean.Millennium.BSD

/-! ## 1. The squared digit lemma -/

section sq

variable {B : Type*} [CommRing B] {i : B} (hi : i * i = -1) (hcan : ∀ x : B, 2 * x = 0 → x = 0)
  (hnd : ∀ w : B, (1 + i) * w = 1 → False)

/-- An odd integer, cast. -/
theorem odd_cast {n : ℤ} (h : n % 2 = 1) : (n : B) = 2 * ((n / 2 : ℤ) : B) + 1 := by
  have e : n = 2 * (n / 2) + 1 := by
    have := Int.emod_add_mul_ediv n 2
    rw [h] at this
    linear_combination -this
  have e' : (n : B) = ((2 * (n / 2) + 1 : ℤ) : B) := congrArg _ e
  rw [e']; push_cast; ring

/-- Cancel a power of `2`. -/
theorem cancel_pow : ∀ (_ : ∀ x : B, 2 * x = 0 → x = 0) (j : ℕ) {x y : B}, (2 : B) ^ j * x = 2 ^ j * y → x = y
  | _, 0, x, y, h => by rwa [pow_zero, one_mul, one_mul] at h
  | hc, j + 1, x, y, h => by
    have h0 : 2 * ((2 : B) ^ j * x - 2 ^ j * y) = 0 := by rw [pow_succ] at h; linear_combination h
    exact cancel_pow hc j (sub_eq_zero.mp (hc _ h0))

include hi hnd in
/-- `((2a+1)(2b+1))² ∈ 2B` forces `1 ∈ (1+i)B`. -/
theorem odd_sq_ne {a b X : B} (h : ((2 * a + 1) * (2 * b + 1)) ^ 2 = 2 * X) : False :=
  hnd ((1 - i) * (X - (2 * ((a * a + a) + (b * b + b)) + 8 * (a * a + a) * (b * b + b)))) (by
    linear_combination (-1 : B) * h - (X - (2 * ((a * a + a) + (b * b + b)) + 8 * (a * a + a) * (b * b + b))) * hi)

include hi hnd in
/-- `4Y = (2a'+1)u²` with `u ≡ 1 (mod 1+i)` forces `1 ∈ (1+i)B`. -/
theorem unit_sq_ne {a' u t Y : B} (hu : u = 1 + (1 + i) * t) (h : 4 * Y = (2 * a' + 1) * u ^ 2) : False :=
  hnd ((1 - i) * (2 * Y) - (1 - i) * a' * u ^ 2 - t * (2 + (1 + i) * t)) (by
    rw [hu] at h ⊢
    linear_combination h - (2 * Y - a' * (1 + (1 + i) * t) ^ 2) * hi)

include hi hnd in
/-- Odd `N`, `m`: `(N m)² ∉ 2B`. -/
theorem odd_prod_ne {N m : ℤ} (hN : N % 2 = 1) (hm : m % 2 = 1) {X : B}
    (h : ((N : B) * (m : B)) ^ 2 = 2 * X) : False := by
  rw [odd_cast hN, odd_cast hm] at h
  exact odd_sq_ne hi hnd h

include hi hcan hnd in
/-- **The squared digit lemma.** `N, N'` odd, `u ≡ 1 (mod 1+i)`, `(N s)² = 256·N'·u²` ⟹ `s % 32 = 16`.
No `16 ∣ s` is assumed: `v(s²) = 8` forces `v(s) = 4`. -/
theorem mod32_of_sq {N N' s : ℤ} (hN : N % 2 = 1) (hN' : N' % 2 = 1) {u t : B} (hu : u = 1 + (1 + i) * t)
    (hid : ((N : B) * (s : B)) ^ 2 = 256 * (N' : B) * u ^ 2) : s % 32 = 16 := by
  rcases Int.emod_two_eq_zero_or_one s with h0 | h0
  · obtain ⟨s1, rfl⟩ : ∃ s1, s = 2 * s1 := ⟨s / 2, by omega⟩
    rcases Int.emod_two_eq_zero_or_one s1 with h1 | h1
    · obtain ⟨s2, rfl⟩ : ∃ s2, s1 = 2 * s2 := ⟨s1 / 2, by omega⟩
      rcases Int.emod_two_eq_zero_or_one s2 with h2 | h2
      · obtain ⟨s3, rfl⟩ : ∃ s3, s2 = 2 * s3 := ⟨s2 / 2, by omega⟩
        rcases Int.emod_two_eq_zero_or_one s3 with h3 | h3
        · obtain ⟨s4, rfl⟩ : ∃ s4, s3 = 2 * s4 := ⟨s3 / 2, by omega⟩
          rcases Int.emod_two_eq_zero_or_one s4 with h4 | h4
          · exfalso
            obtain ⟨s5, rfl⟩ : ∃ s5, s4 = 2 * s5 := ⟨s4 / 2, by omega⟩
            push_cast at hid
            have e := cancel_pow hcan 8 (x := 4 * ((N : B) * s5) ^ 2) (y := (N' : B) * u ^ 2)
              (by linear_combination hid)
            rw [odd_cast hN'] at e
            exact unit_sq_ne hi hnd hu e
          · omega
        · exfalso
          push_cast at hid
          exact odd_prod_ne hi hnd hN h3 (cancel_pow hcan 6 (by linear_combination hid : (2 : B) ^ 6 * ((N : B) * s3) ^ 2 = 2 ^ 6 * (2 * (2 * (N' : B) * u ^ 2))))
      · exfalso
        push_cast at hid
        exact odd_prod_ne hi hnd hN h2 (cancel_pow hcan 4 (by linear_combination hid : (2 : B) ^ 4 * ((N : B) * s2) ^ 2 = 2 ^ 4 * (2 * (8 * (N' : B) * u ^ 2))))
    · exfalso
      push_cast at hid
      exact odd_prod_ne hi hnd hN h1 (cancel_pow hcan 2 (by linear_combination hid : (2 : B) ^ 2 * ((N : B) * s1) ^ 2 = 2 ^ 2 * (2 * (32 * (N' : B) * u ^ 2))))
  · exfalso
    exact odd_prod_ne hi hnd hN h0 (X := 128 * (N' : B) * u ^ 2) (by linear_combination hid)

include hi hcan hnd in
/-- **The squared digit lemma in route C's shape**: `(N s)² = (1+i)¹⁴·N'·W²` with
`W = (1+i)(−1) + 2T` (steps 3–5) ⟹ `s % 32 = 16`. -/
theorem mod32_of_sqW {N N' s : ℤ} (hN : N % 2 = 1) (hN' : N' % 2 = 1) {W T : B}
    (hid : ((N : B) * (s : B)) ^ 2 = (1 + i) ^ 14 * (N' : B) * W ^ 2) (hW : W = (1 + i) * (-1) + 2 * T) :
    s % 32 = 16 := by
  have hu : -1 + (1 - i) * T = 1 + (1 + i) * (-(1 - i) - i * T) := by linear_combination (-1 + T) * hi
  have hWu : W = (1 + i) * (-1 + (1 - i) * T) := by rw [hW]; linear_combination T * hi
  have h8 := HeckeC3Pair.one_add_i_pow_eight_loc hi
  have e : ((N : B) * (s : B)) ^ 2 = 256 * (N' : B) * (-1 + (1 - i) * T) ^ 2 := by
    rw [hid, hWu]
    have e1 : (1 + i) ^ 14 * (N' : B) * ((1 + i) * (-1 + (1 - i) * T)) ^ 2
        = ((1 + i) ^ 8) ^ 2 * (N' : B) * (-1 + (1 - i) * T) ^ 2 := by ring
    rw [e1, h8]; ring
  exact mod32_of_sq hi hcan hnd hN hN' hu e

end sq

/-! ## 2. Steps 3–5 from the pairing congruence -/

section steps

variable {B : Type} [CommRing B]

/-- Weighted sums of elements `≡ K (mod M)`, weights with `c 0 = 0`. -/
theorem rsum_cong (c f : ℕ → B) (K M : B) (hc0 : c 0 = 0) :
    ∀ n, (∀ x, x < n → x ≠ 0 → ∃ t, f x = K + M * t) →
      ∃ T, rsum (fun x => c x * f x) n = K * rsum c n + M * T
  | 0, _ => ⟨0, by change (0 : B) = K * 0 + M * 0; ring⟩
  | n + 1, h => by
    obtain ⟨T, hT⟩ := rsum_cong c f K M hc0 n fun x hx hx0 => h x (Nat.lt_succ_of_lt hx) hx0
    by_cases hn : n = 0
    · subst hn
      refine ⟨T, ?_⟩
      rw [rsum_succ, rsum_succ, hT, hc0]; ring
    · obtain ⟨t, ht⟩ := h n (Nat.lt_succ_self n) hn
      refine ⟨T + c n * t, ?_⟩
      rw [rsum_succ, rsum_succ, hT, ht]; ring

/-- List sums of elements `≡ K (mod M)`. -/
theorem lsum_cong {ι : Type*} (f : ι → B) (K M : B) :
    ∀ Ls : List ι, (∀ h, List.Mem h Ls → ∃ t, f h = K + M * t) →
      ∃ Y, lsum f Ls = K * (Ls.length : B) + M * Y
  | [], _ => ⟨0, by rw [lsum_nil, List.length_nil, Nat.cast_zero]; ring⟩
  | h :: Ls, hh => by
    obtain ⟨Y, hY⟩ := lsum_cong f K M Ls fun k hk => hh k (List.Mem.tail _ hk)
    obtain ⟨t, ht⟩ := hh h (List.Mem.head _)
    refine ⟨t + Y, ?_⟩
    rw [lsum_cons, hY, ht, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- **Steps 3–5 from PC** (no `τ`): `a` σ-invariant, PC and residues at nonzero labels, route C's
reindexing identities and `q₁² + q₂²` odd ⟹ `Wtot = (1+i)(−1) + 2T`. -/
theorem wtot_of_pc (i : B) {p r : ℕ} (hp0 : 0 < p) (a : ℕ → ℕ → B) (hsig : SigInv p r a)
    (hpc : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      ∃ t, a x y + a y ((p - 1) * x % p) = (1 + i) + 2 * (1 + i) * t)
    (hres : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → ∃ t, a x y = 1 + (1 + i) * t)
    (hC : RouteCComb p r) (q₁ q₂ : ℤ) (hn : (q₁ ^ 2 + q₂ ^ 2) % 2 = 1) :
    ∃ T, Wtot i p r q₁ q₂ a = (1 + i) * (-1) + 2 * T := by
  obtain ⟨⟨Ls, k, hk, hLs, hWH⟩, hax, hchi⟩ := hC
  -- step 3: `W_H ≡ 0 (mod 2(1+i))`
  obtain ⟨Y, hY⟩ := lsum_cong (fun v : ℕ × ℕ => a v.1 v.2 + a v.2 ((p - 1) * v.1 % p)) (1 + i)
    (2 * (1 + i)) Ls fun v hv => by
      obtain ⟨hx, hy, hne⟩ := hLs v hv
      exact hpc v.1 v.2 hx hy hne
  have hWH' := (hWH B a hsig).trans hY
  rw [hk, Nat.cast_mul, Nat.cast_ofNat] at hWH'
  -- step 4: `W_π ≡ 0 (mod 1+i)` and `W_π + W_π̄ ≡ 0 (mod 2(1+i))`
  have hc0 : (ind p r 0 : B) * (chi p 0 : B) = 0 := by rw [ind_zero, zero_mul]
  obtain ⟨T1, hT1⟩ := rsum_cong (fun x => (ind p r x : B) * (chi p x : B)) (fun x => a x 0) 1 (1 + i)
    hc0 p fun x hx hx0 => hres x 0 hx hp0 (Or.inl hx0)
  obtain ⟨T2, hT2⟩ := rsum_cong (fun x => (ind p r x : B) * (chi p x : B))
    (fun x => a x 0 + a 0 ((p - 1) * x % p)) (1 + i) (2 * (1 + i)) hc0 p
    fun x hx hx0 => hpc x 0 hx hp0 (Or.inl hx0)
  rw [hchi B] at hT1 hT2
  have hWp : Wpi p r a = (1 + i) * T1 := by
    unfold HeckeC5Orbit.Wpi
    rw [rsum_congr p (fun x _ => (mul_assoc _ _ _).symm)]
    rw [hT1]; ring
  have hWpb : Wpi p r a + Wpib p r a = 2 * (1 + i) * T2 := by
    rw [← hax B a hsig]
    unfold HeckeC5Orbit.Wpi
    rw [← rsum_add]
    rw [rsum_congr p (fun x _ => show (ind p r x : B) * (chi p x * a x 0)
        + ind p r x * (chi p x * a 0 ((p - 1) * x % p))
        = (ind p r x * chi p x) * (a x 0 + a 0 ((p - 1) * x % p)) by ring)]
    rw [hT2]; ring
  -- step 5
  have hn' := odd_cast (B := B) hn
  refine ⟨(1 + i) * ((k : B) + Y - (((q₁ ^ 2 + q₂ ^ 2) / 2 : ℤ) : B) + q₂ * i * T1 - (q₁ + q₂ * i) * T2), ?_⟩
  unfold HeckeC5Assembly.Wtot
  rw [hWH', hn']
  linear_combination (-(q₁ : B) + q₂ * i) * hWp - ((q₁ : B) + q₂ * i) * (hWpb - hWp)

end steps

/-! ## 3. The interface -/

/-- **The pairing-congruence datum** for route C at `(p, r, q₁, q₂)` and the integer `S`. See the module
docstring. -/
structure PairWit (p r : ℕ) (q₁ q₂ S : ℤ) where
  /-- the local ring (intended: a localisation of the torsor algebra `A = K[T]/F_off`) -/
  B : Type
  [inst : CommRing B]
  iB : B
  hi : iB * iB = -1
  can2 : ∀ x : B, 2 * x = 0 → x = 0
  nondeg : ∀ w : B, (1 + iB) * w = 1 → False
  /-- the images of route C's orbit units, indexed by labels -/
  a : ℕ → ℕ → B
  /-- route C's orbit identification `σ(x, y) = (r x, −r y)` -/
  sig : SigInv p r a
  /-- **PC**: `a_h + a_{ιh} ≡ 1 + i (mod 2(1+i))`, `ι(x, y) = (y, −x)` -/
  pc : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
    ∃ t, a x y + a y ((p - 1) * x % p) = (1 + iB) + 2 * (1 + iB) * t
  /-- **Res**: `a_h ≡ 1 (mod 1+i)` -/
  res : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) → ∃ t, a x y = 1 + (1 + iB) * t
  /-- route C's identity, transported and squared: `(p·S)² = (1+i)¹⁴·p·W²` -/
  ident : (((p : ℤ) : B) * (S : B)) ^ 2 = (1 + iB) ^ 14 * ((p : ℤ) : B) * Wtot iB p r q₁ q₂ a ^ 2

attribute [instance] PairWit.inst

/-- **`PairCong p`**: for every primary normalisation of route C's data, a pairing-congruence datum for
`Re S_p`. -/
def PairCong (p : ℕ) : Prop :=
  ∀ (r : ℕ) (a₀ b₀ : ℤ), (p : ℤ) = a₀ ^ 2 + b₀ ^ 2 → b₀ % 2 = 0 → (a₀ + b₀) % 4 = 1 → r < p →
    (p : ℤ) ∣ (r : ℤ) ^ 2 + 1 → (p : ℤ) ∣ a₀ - b₀ * r →
    Nonempty (PairWit p r ((a₀ - 1) / 4) (b₀ / 4) (K41.S p).1)

/-! ## 4. The digit from `PairCong` -/

/-- **The digit from a pairing-congruence datum**: `PairWit` + `RouteCComb` + `q₁² + q₂²` odd ⟹
`S % 32 = 16`. -/
theorem mod32_of_pairWit {p r : ℕ} {q₁ q₂ S : ℤ} (W : PairWit p r q₁ q₂ S) (hp : p % 2 = 1)
    (hC : RouteCComb p r) (hn : (q₁ ^ 2 + q₂ ^ 2) % 2 = 1) : S % 32 = 16 := by
  obtain ⟨T, hT⟩ := wtot_of_pc W.iB (by omega) W.a W.sig W.pc W.res hC q₁ q₂ hn
  have hodd : (p : ℤ) % 2 = 1 := by omega
  exact mod32_of_sqW W.hi W.can2 W.nondeg hodd hodd W.ident hT

/-- **`PairCong ⟹ Re S_p ≡ 16 (mod 32)`, `Im S_p = 0`** on the family `p ≡ 1 (mod 8)`, `p ≠ x² + 32y²`. -/
theorem birch_mod32_of_pairCong {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) (hPC : PairCong p)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1) {r : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) :
    (K41.S p).1 % 32 = 16 ∧ (K41.S p).2 = 0 := by
  refine ⟨?_, V5Assembly.S_im_zero _ hp (by omega)⟩
  have hδ := HeckeC3Delta.delta1_of_family hp h8 hne
  have hC := HeckeC3Comb.routeCComb_all hp h8 r hrp hr
  have hp2 : p % 2 = 1 := by omega
  have hr' : (p : ℤ) ∣ (r : ℤ) * r + 1 := by rw [← pow_two]; exact hr
  have hsum' : (p : ℤ) = a₀ * a₀ + b₀ * b₀ := by rw [hsum]; ring
  rcases Cx.sign_choice hp hsum' hr' with hA | hA
  · obtain ⟨W⟩ := hPC r a₀ b₀ hsum hb2 hprim hrp hr hA
    exact mod32_of_pairWit W hp2 hC (hδ a₀ b₀ hsum hb2 hprim)
  · have hsumN : (p : ℤ) = a₀ ^ 2 + (-b₀) ^ 2 := by rw [hsum]; ring
    have hAN : (p : ℤ) ∣ a₀ - -b₀ * r := Cx.dvd_of_eq_lin _ hA (by ring)
    have hb2N := HeckeC3Digit.neg_b2_dig hb2
    have hprimN := HeckeC3Digit.neg_prim_dig hb2 hprim
    obtain ⟨W⟩ := hPC r a₀ (-b₀) hsumN hb2N hprimN hrp hr hAN
    exact mod32_of_pairWit W hp2 hC (hδ a₀ (-b₀) hsumN hb2N hprimN)

/-- **`PairCong ⟹ S_p ≠ 0`** on the family `p ≡ 1 (mod 8)`, `p ≠ x² + 32y²`. -/
theorem S_ne_of_pairCong {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    (hne : ∀ x y : ℕ, p ≠ x ^ 2 + 32 * y ^ 2) (hPC : PairCong p)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1) {r : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) :
    K41.S p ≠ (0, 0) := by
  intro h
  have h16 := (birch_mod32_of_pairCong hp h8 hne hPC hsum hb2 hprim hrp hr).1
  rw [h] at h16
  exact absurd h16 (by decide)

/-! ## 5. The old interface implies the new one -/

section old

variable {P r : ℕ} {a₀ b₀ : ℤ} (hp : IsPrime (2 * P + 1)) (hrp : r < 2 * P + 1)
  (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
  (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P))

include hp hrp in
/-- **`Place2` + `ResA` + `GaussSq` + route C's identity ⟹ `PairWit`** (with `a = φ ∘ w`). PC is
`HeckeC3Pair.pair_term` applied through `pair_rel` (N1 + `S2` + `inert`). -/
def pairWit_of_place2 (D : Place2 (2 * P + 1) (obB P r hP hm hr' h2k)) (hres : D.ResA)
    (hG : GaussSq (2 * P + 1)) {S : ℤ}
    (hid : (((2 * P + 1 : ℕ) : ℤ) : CxQ) * (S : CxQ) = (1 + CxQ.i) ^ 7 * zW (2 * P + 1) r a₀ b₀ (obB P r hP hm hr' h2k)) :
    PairWit (2 * P + 1) r ((a₀ - 1) / 4) (b₀ / 4) S where
  B := D.B
  iB := D.L.i
  hi := D.L.hi
  can2 := D.can2
  nondeg := D.nondeg
  a := aφ D
  sig := by
    intro x y hx hy hne
    have hne' := sig_ne hp hrp.le hr' hx hy hne
    rw [aφ_ne D hne', aφ_ne D hne]
    unfold wv
    rw [wlab_sig hP hp hrp hm hr' h2k hx hy hne]
  pc := by
    intro x y hx hy hne
    rw [aφ_ne D hne, aφ_ne D (ne_of_iota hx hne), pair_rel hp hrp hP hm hr' h2k D hx hy hne]
    obtain ⟨t, ht⟩ := hres x y hx hy hne
    exact HeckeC3Pair.pair_term D.L (D.U_w x y hx hy hne) ht
  res := by
    intro x y hx hy hne
    rw [aφ_ne D hne]
    exact hres x y hx hy hne
  ident := by
    have hL := D.hL
    have hp0 : 0 < 2 * P + 1 := Nat.succ_pos _
    have hLw : ∀ x y, x < 2 * P + 1 → y < 2 * P + 1 → D.Lp (wz (wv (obB P r hP hm hr' h2k)) x y) := by
      intro x y hx hy
      by_cases h0 : x = 0 ∧ y = 0
      · unfold wz; rw [if_pos h0]; exact hL.zero
      · have hne : x ≠ 0 ∨ y ≠ 0 := by
          by_cases hx0 : x = 0
          · exact Or.inr fun hy0 => h0 ⟨hx0, hy0⟩
          · exact Or.inl hx0
        rw [wz_ne _ hne]; exact D.Lp_w x y hx hy hne
    have hz : zW (2 * P + 1) r a₀ b₀ (obB P r hP hm hr' h2k)
        = gaussTau (2 * P + 1) (zeta (2 * P + 1 - 1))
          * Wtot CxQ.i (2 * P + 1) r ((a₀ - 1) / 4) (b₀ / 4) (wz (wv (obB P r hP hm hr' h2k))) := by
      unfold zW; rw [Wtot_wz]
    have hτL : D.Lp (gaussTau (2 * P + 1) (zeta (2 * P + 1 - 1))) := hL.gaussTau D.Lp_zeta
    have hWL := hL.Wtot (r := r) hLw hp0 ((a₀ - 1) / 4) (b₀ / 4)
    have hzL : D.Lp (zW (2 * P + 1) r a₀ b₀ (obB P r hP hm hr' h2k)) := by
      rw [hz]; exact hL.mul _ _ hτL hWL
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
    have h1i := hL.add _ _ hL.one hL.i
    have e := congrArg D.φ.f hid
    rw [D.φ.mul _ _ (hL.int _) (hL.int _), D.φ.int, D.φ.int, D.φ.mul _ _ (hL.pow h1i 7) hzL,
      D.φ.pow hL h1i, D.φ.add _ _ hL.one hL.i, D.φ.one, D.φ.i, hφz] at e
    change (((2 * P + 1 : ℕ) : ℤ) : D.B) * (S : D.B) = _ at e
    change ((((2 * P + 1 : ℕ) : ℤ) : D.B) * (S : D.B)) ^ 2
      = (1 + D.L.i) ^ 14 * (((2 * P + 1 : ℕ) : ℤ) : D.B) * Wtot D.L.i (2 * P + 1) r ((a₀ - 1) / 4) (b₀ / 4) (aφ D) ^ 2
    rw [e]
    linear_combination ((1 + D.L.i) ^ 14 * Wtot D.L.i (2 * P + 1) r ((a₀ - 1) / 4) (b₀ / 4) (aφ D) ^ 2) * hgg

end old

/-- `p ∣ c − 2a₀` for `c = (2a₀ mod p)`. -/
theorem exists_c {p : ℕ} (hp0 : 0 < p) (a₀ : ℤ) : ∃ c : ℕ, (p : ℤ) ∣ (c : ℤ) - 2 * a₀ := by
  have hpz : (p : ℤ) ≠ 0 := fun h => Nat.pos_iff_ne_zero.mp hp0 (Int.ofNat.inj (h : Int.ofNat p = Int.ofNat 0))
  refine ⟨((2 * a₀) % (p : ℤ)).toNat, -(2 * a₀ / (p : ℤ)), ?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpz)]
  have := Int.emod_add_mul_ediv (2 * a₀) (p : ℤ)
  linear_combination this

/-- **Route C's identity** `p·S_p = (1+i)⁷·z` (`z = τ_p·W`, `HeckeC5Assembly.c5_out`) at a normalisation. -/
theorem routeC_ident {P r : ℕ} {a₀ b₀ : ℤ} (hp : IsPrime (2 * P + 1)) (h8 : (2 * P + 1) % 8 = 1)
    (hsum : ((2 * P + 1 : ℕ) : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0) (hprim : (a₀ + b₀) % 4 = 1)
    (hrp : r < 2 * P + 1) (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) ^ 2 + 1)
    (hA : ((2 * P + 1 : ℕ) : ℤ) ∣ a₀ - b₀ * r)
    (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
    (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P)) :
    (((2 * P + 1 : ℕ) : ℤ) : CxQ) * (((K41.S (2 * P + 1)).1 : ℤ) : CxQ)
      = (1 + CxQ.i) ^ 7 * zW (2 * P + 1) r a₀ b₀ (obB P r hP hm hr' h2k) := by
  obtain ⟨c, hc⟩ := exists_c (Nat.succ_pos (2 * P)) a₀
  have h4' : (2 * P + 1) % 4 = 1 := by omega
  have hO : OrbHyp (2 * P + 1) r (eT (2 * P + 1) r) (wlab cxqHalfI (obB P r hP hm hr' h2k)) :=
    orbHyp_of_cx hp hrp hr (torOrbitB P r hP _ hm hr' P hP (tP P) h2k) (HvB P r) viB
      (heH_of_heHB P r Cx.id4h_inv.spec fun x y _ _ _ =>
        ⟨8 * P + 3, la_wB_heh P r x y, heHB hp h8 hsum hb2 hprim hrp hr hc Cx.id4h_inv.spec x y⟩)
      (orbShapeB_W P r hP hp hrp hr' _ hm P hP (tP P) h2k)
  have hid := (c5_out cxqHalfI cxqGaussInv rfl hp h8 hsum hb2 hprim hrp hr hc
    (zeta_pow_p' (Nat.succ_pos (2 * P))) (HeckeC5Birch.kc (2 * P + 1)) (K41.S (2 * P + 1)).1
    (eT (2 * P + 1) r) (obB P r hP hm hr' h2k) (HeckeC5Birch.birch_hS hp h4')
    (fun a _ => hK_eT h8 hrp hr a) (hDpb_eT hp h8 hsum hb2 hprim hrp hr hA hc)
    (hDp_eT hp h8 hsum hb2 hprim hr hA hc) (h2e_eT hp h8 hsum hb2 hprim hrp hr hA hc) hO).2.2
  rw [Int.cast_natCast]
  exact hid

/-- **`PlaceAt2 ⟹ PairCong`** (`p` prime, `p ≡ 1 mod 8`): the old interface implies the new one. -/
theorem pairCong_of_placeAt2 {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hPl : PlaceAt2 p) :
    PairCong p := by
  intro r a₀ b₀ hsum hb2 hprim hrp hr hA
  have hG := HeckeC3GaussSq.gaussSq_of hp (by omega)
  have hP2 := odd_of_p8 h8
  generalize p / 2 = P at hP2
  subst hP2
  have hP := one_le_of_p8 h8 hp.1
  have hm := four_of_p8 h8
  have hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1 := by rw [← pow_two]; exact hr
  have h2k := per2_tP hp h8
  obtain ⟨D, hres⟩ := hPl P r a₀ b₀ rfl hsum hb2 hprim hrp hr hA hP hm hr' h2k
  exact ⟨pairWit_of_place2 hp hrp hP hm hr' h2k D hres hG
    (routeC_ident hp h8 hsum hb2 hprim hrp hr hA hP hm hr' h2k)⟩

end TDLean.Millennium.HeckeC3PairCong

/-! ## Axiom audit -/

/-- info: 'TDLean.Millennium.HeckeC3PairCong.mod32_of_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PairCong.mod32_of_sq

/-- info: 'TDLean.Millennium.HeckeC3PairCong.mod32_of_sqW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PairCong.mod32_of_sqW

/-- info: 'TDLean.Millennium.HeckeC3PairCong.wtot_of_pc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PairCong.wtot_of_pc

/-- info: 'TDLean.Millennium.HeckeC3PairCong.mod32_of_pairWit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PairCong.mod32_of_pairWit

/-- info: 'TDLean.Millennium.HeckeC3PairCong.birch_mod32_of_pairCong' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PairCong.birch_mod32_of_pairCong

/-- info: 'TDLean.Millennium.HeckeC3PairCong.S_ne_of_pairCong' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PairCong.S_ne_of_pairCong

/-- info: 'TDLean.Millennium.HeckeC3PairCong.pairWit_of_place2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PairCong.pairWit_of_place2

/-- info: 'TDLean.Millennium.HeckeC3PairCong.routeC_ident' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PairCong.routeC_ident

/-- info: 'TDLean.Millennium.HeckeC3PairCong.pairCong_of_placeAt2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PairCong.pairCong_of_placeAt2

