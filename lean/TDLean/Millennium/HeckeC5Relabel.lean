import TDLean.Millennium.HeckeC3GaussSq

/-!
# Route C+: the relabelling corollary of `c5_out` (`docs/placeat2_scoping.md` §5.2, §9 step 1)

`HeckeC5Assembly.c5_out` gives `p·S = (1+i)⁷·τ_p·W` for route C's labels `e` and orbit units
`w = wlab Ob`. Here the labels are relabelled by a unit `g = (g₁, g₂)` of `𝒪/p = 𝔽_p × 𝔽_p` (CRT
coordinates, `p ∤ g₁`, `p ∤ g₂`):

    e^g(x, y) = e(g₁x mod p, g₂y mod p),    w^g(x, y) = w(g₁x mod p, g₂y mod p).

(Dist), `E(u₂)` and (ORB) are invariant (multiplication by `g` commutes with `σ = [i]` and fixes the
zero label), and Hecke's sum picks up `χ(N g) = (g₁g₂/p)`: `T(χχ′)(e^g) = (g₁/p)(g₂/p)·T(χχ′)(e)`.
So, with `W^g = W(w ∘ g)`:

    p·χ(N g)·S = (1+i)⁷·τ_p·W^g              (`c5_out_relabel`),
    (p·S)² = (1+i)¹⁴·p·(W^g)²                 (`c5_out_relabel_sq`, given `τ_p² = p`).

The doc phrases this as "instantiate `c5_out` with `e∘g` and `κ'(a) = κ(a·N(g)⁻¹)`". Rewriting (K′)
for `e∘g` in the `(u, v)` coordinates would need the Gaussian multiplication bijection of `[0, p)²`;
the proof instead reindexes **after** Hecke's step (`HeckeC5CRT.hecke_crt`), where the sum is
already in CRT coordinates and the relabelling is a product of two one-dimensional bijections
`x ↦ g₁x mod p`, `y ↦ g₂y mod p` (`HeckeC5Split.rsum_mulc`). No `κ'` is needed. The rest is
`c5_out`'s proof run on `e^g` (split formula, orbit sums, `T = 8W`).

The generic statements hold over any commutative ring `A` with `i² = −1` and for **any** orbit units
`w` satisfying (ORB) (`c5_out` itself is the case `w = wlab H Ob`, `g = (1, 1)`).

## Route C's instance

`zW_relabel`, `zW_relabel_sq`: route C's data (`eT`, `kc`, `S = Re S_p`, `ζ = zeta (p−1)`, orbits
`obB`, (ORB) from `orbHyp_of_cx`) for every normalisation in the quantifier block of
`HeckeC3Place.PlaceAt2` (no `c` needed: one is built from `a₀`), and `τ_p² = p` from
`HeckeC3GaussSq.gaussSq_of`:

    (p·S_p)² = (1+i)¹⁴·p·(Wg p r a₀ b₀ (obB …) g₁ g₂)²,

with `Wg … g₁ g₂ = Wtot i p r q₁ q₂ (fun x y => wlab (obB …) (g₁x mod p) (g₂y mod p))`.

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC5Relabel

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC4 (rsum rsum_congr rsum_mul_left gaussTau)
open TDLean.Millennium.HeckeC5Split (chi T2 hecke_c5_split_leg rsum_mulc chi_mulc chi_mul p_pos)
open TDLean.Millennium.HeckeC5Orbit (OrbHyp sH_eq Upi_eq Upib_eq mul_zero_mod)
open TDLean.Millennium.HeckeC5CRT (φ1 φ2 hecke_crt rsum_mul_left2)
open TDLean.Millennium.HeckeC5NT
open TDLean.Millennium.HeckeC5Assembly (Wtot wlab cxqHalfI T_eq_eight_W one_add_i_pow_seven')
open TDLean.Millennium.LemniscateIntegral (InvOrbit)
open TDLean.Millennium.BSD.CF (leg leg_unit)

/-! ## 1. Multiplication mod `p` commutes -/

theorem mm_comm (p a b x : ℕ) : a * (b * x % p) % p = b * (a * x % p) % p := by
  rw [Nat.mul_mod_mod, Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm a b]

/-! ## 2. The relabelled inputs -/

section relabel

variable {A : Type*} [CommRing A] {p : ℕ} (hp : IsPrime p) {g1 g2 : ℕ}
  (hg1 : ¬ (p : ℤ) ∣ (g1 : ℤ)) (hg2 : ¬ (p : ℤ) ∣ (g2 : ℤ))
include hp hg1 hg2

/-- **Hecke's sum under relabelling**: `T(χχ′)(e∘g) = (g₁/p)(g₂/p)·T(χχ′)(e)`. -/
theorem T2_relabel (h3 : 3 ≤ p) (e : ℕ → ℕ → A) :
    T2 p (fun x y => chi p x * chi p y) (fun x y => e (g1 * x % p) (g2 * y % p))
      = chi p g1 * chi p g2 * T2 p (fun x y => chi p x * chi p y) e := by
  unfold T2
  calc rsum (fun x => rsum (fun y => chi p x * chi p y * e (g1 * x % p) (g2 * y % p)) p) p
      = rsum (fun x => rsum (fun y => (chi p g1 * chi p g2) *
          (chi p (g1 * x % p) * chi p (g2 * y % p) * e (g1 * x % p) (g2 * y % p))) p) p :=
        rsum_congr p fun x _ => rsum_congr p fun y _ => by
          rw [chi_mulc hp hg1 h3 x, chi_mulc hp hg2 h3 y]; ring
    _ = (chi p g1 * chi p g2) * rsum (fun x => rsum (fun y =>
          chi p (g1 * x % p) * chi p (g2 * y % p) * e (g1 * x % p) (g2 * y % p)) p) p :=
        (rsum_mul_left2 _ (fun x y =>
          chi p (g1 * x % p) * chi p (g2 * y % p) * e (g1 * x % p) (g2 * y % p)) p p).symm
    _ = chi p g1 * chi p g2 * rsum (fun x => rsum (fun y => chi p x * chi p y * e x y) p) p := by
        congr 1
        rw [rsum_congr p (h := fun x => rsum (fun y => chi p (g1 * x % p) * chi p y * e (g1 * x % p) y) p)
          fun x _ => rsum_mulc hp hg2 (fun y => chi p (g1 * x % p) * chi p y * e (g1 * x % p) y)]
        exact rsum_mulc hp hg1 (fun x => rsum (fun y => chi p x * chi p y * e x y) p)

omit hg1 in
/-- (Dist), row form, for `e∘g`. -/
theorem Dpb_relabel {e : ℕ → ℕ → A} {pb : A} {c : ℕ}
    (hD : ∀ x, x < p → rsum (fun y => e x y) p = pb * e (c * x % p) 0) :
    ∀ x, x < p → rsum (fun y => e (g1 * x % p) (g2 * y % p)) p
      = pb * e (g1 * (c * x % p) % p) (g2 * 0 % p) := by
  intro x _
  rw [rsum_mulc hp hg2 (fun y => e (g1 * x % p) y), hD _ (Nat.mod_lt _ (p_pos hp)), mm_comm p g1 c x,
    mul_zero_mod]

omit hg2 in
/-- (Dist), column form, for `e∘g`. -/
theorem Dp_relabel {e : ℕ → ℕ → A} {pm : A} {c : ℕ}
    (hD : ∀ y, y < p → rsum (fun x => e x y) p = pm * e 0 (c * y % p)) :
    ∀ y, y < p → rsum (fun x => e (g1 * x % p) (g2 * y % p)) p
      = pm * e (g1 * 0 % p) (g2 * (c * y % p) % p) := by
  intro y _
  rw [rsum_mulc hp hg1 (fun x => e x (g2 * y % p)), hD _ (Nat.mod_lt _ (p_pos hp)), mm_comm p g2 c y,
    mul_zero_mod]

/-- **(ORB) under relabelling**: multiplication by `g` commutes with `σ = [i]` and keeps labels nonzero. -/
theorem orb_relabel {r : ℕ} {e w : ℕ → ℕ → A} (hO : OrbHyp p r e w) :
    OrbHyp p r (fun x y => e (g1 * x % p) (g2 * y % p)) (fun x y => w (g1 * x % p) (g2 * y % p)) := by
  intro x y hx hy hne
  have hp0 := p_pos hp
  have hne' : g1 * x % p ≠ 0 ∨ g2 * y % p ≠ 0 := by
    rcases hne with h | h
    · exact Or.inl (mul_mod_ne_zero hp hg1 h hx)
    · exact Or.inr (mul_mod_ne_zero hp hg2 h hy)
  have h := hO _ _ (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) hne'
  change e (g1 * x % p) (g2 * y % p) + e (g1 * (r * x % p) % p) (g2 * ((p - r) * y % p) % p)
      + e (g1 * ((p - 1) * x % p) % p) (g2 * ((p - 1) * y % p) % p)
      + e (g1 * ((p - r) * x % p) % p) (g2 * (r * y % p) % p) = 2 * w (g1 * x % p) (g2 * y % p)
  rw [mm_comm p g1 r x, mm_comm p g2 (p - r) y, mm_comm p g1 (p - 1) x, mm_comm p g2 (p - 1) y,
    mm_comm p g1 (p - r) x, mm_comm p g2 r y]
  exact h

/-- `χ(g)² = 1` for a unit `g`. -/
theorem chi_sq_unit (h3 : 3 ≤ p) : (chi p (g1 * g2) : A) * chi p (g1 * g2) = 1 := by
  have hl : ∀ g : ℕ, ¬ (p : ℤ) ∣ (g : ℤ) → leg p (g : ℤ) * leg p (g : ℤ) = 1 := fun g hg => by
    rcases leg_unit hp h3 (g : ℤ) hg with h | h <;> rw [h] <;> rfl
  rw [← chi_mul hp h3 g1 g2]
  unfold chi
  rw [← Int.cast_mul, ← Int.cast_mul,
    show leg p (g1 : ℤ) * leg p (g2 : ℤ) * (leg p (g1 : ℤ) * leg p (g2 : ℤ))
      = (leg p (g1 : ℤ) * leg p (g1 : ℤ)) * (leg p (g2 : ℤ) * leg p (g2 : ℤ)) by ring,
    hl g1 hg1, hl g2 hg2, Int.mul_one, Int.cast_one]

end relabel

/-! ## 3. The relabelled (C5-out) identity over a commutative ring -/

section generic

variable {A : Type*} [CommRing A]

/-- **`c5_out_relabel`.** Over a commutative ring `A` with `i² = −1`, from `c5_out`'s hypotheses
(S), (K′), (Dist), `E(u₂)`, (ORB) for labels `e` and orbit units `w`: for every unit `g = (g₁, g₂)` of
`𝒪/p` (CRT coordinates, `p ∤ g₁g₂`),
`p·χ(g₁g₂)·S = (1+i)⁷·τ_p·W(w∘g)`, `W(w∘g) = Wtot i p r q₁ q₂ (fun x y => w (g₁x mod p) (g₂y mod p))`. -/
theorem c5_out_relabel {i : A} (hi : i ^ 2 = -1) {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀)
    {ζ : A} (hζ : ζ ^ p = 1) (κ : ℕ → A) (S : ℤ) (e w : ℕ → ℕ → A)
    (hS : (S : A) = rsum (fun a => chi p a * κ a) p)
    (hK : ∀ a, a < p → (p : A) * κ a = (1 - i) * rsum (fun u => rsum (fun v =>
      ζ ^ (a * (u * u + v * v)) * e (φ1 p r u v) (φ2 p r u v)) p) p)
    (hDpb : ∀ x, x < p → rsum (fun y => e x y) p = ((a₀ : A) - b₀ * i) * e (c * x % p) 0)
    (hDp : ∀ y, y < p → rsum (fun x => e x y) p = ((a₀ : A) + b₀ * i) * e 0 (c * y % p))
    (h2e : 2 * e 0 0 = 1 + i) (hO : OrbHyp p r e w)
    {g1 g2 : ℕ} (hg1 : ¬ (p : ℤ) ∣ (g1 : ℤ)) (hg2 : ¬ (p : ℤ) ∣ (g2 : ℤ)) :
    (p : A) * chi p (g1 * g2) * (S : A)
      = (1 + i) ^ 7 * (gaussTau p ζ * Wtot i p r ((a₀ - 1) / 4) (b₀ / 4)
          (fun x y => w (g1 * x % p) (g2 * y % p))) := by
  have h3 := prime3 hp h8
  have hleg : leg p (c : ℤ) = 1 := leg_c hp h8 hsum hb2 hprim hc
  have hcd := not_dvd_of_leg_one hp hleg
  have h4b := four_dvd_b h8 hsum hb2
  have h4a := a_mod_four h8 hsum hb2 hprim
  have ha : (a₀ : A) = 1 + 4 * (((a₀ - 1) / 4 : ℤ) : A) := by
    have e1 : a₀ = 1 + 4 * ((a₀ - 1) / 4) := by omega
    conv_lhs => rw [e1]
    push_cast; ring
  have hb : (b₀ : A) = 4 * ((b₀ / 4 : ℤ) : A) := by
    have e1 : b₀ = 4 * (b₀ / 4) := by omega
    conv_lhs => rw [e1]
    push_cast; ring
  -- Hecke's step for the original labels: `p·S = (1 − i)·τ·T(χχ′)(e)`
  have hHF := hecke_crt hp h3 hrp hr (h := (p + 1) / 2) (by omega) hζ (1 - i) e
    (fun a => (p : A) * κ a) hK
  have hpS : (p : A) * (S : A) = (1 - i) * gaussTau p ζ * T2 p (fun x y => chi p x * chi p y) e := by
    rw [← hHF, hS, ← rsum_mul_left]
    exact rsum_congr p fun a _ => by ring
  -- the relabelled labels satisfy (Dist), `E(u₂)`, (ORB): split formula and `T = 8W` for them
  have hsplit := hecke_c5_split_leg (e := fun x y => e (g1 * x % p) (g2 * y % p)) hp h3 hcd
    (Dpb_relabel hp hg2 hDpb) (Dp_relabel hp hg1 hDp) hleg
  have hO' := orb_relabel hp hg1 hg2 hO
  have h2e' : 2 * (fun x y => e (g1 * x % p) (g2 * y % p)) 0 0 = 1 + i := by
    change 2 * e (g1 * 0 % p) (g2 * 0 % p) = 1 + i
    rw [mul_zero_mod, mul_zero_mod]; exact h2e
  have hW := T_eq_eight_W hi h2e' ha hb hsplit (sH_eq hp h8 hrp hr hO') (Upi_eq hp h8 hrp hr hO')
    (Upib_eq hp h8 hrp hr hO')
  have hT := T2_relabel hp hg1 hg2 h3 e
  rw [← chi_mul hp h3 g1 g2, one_add_i_pow_seven' hi]
  unfold Wtot
  linear_combination (chi p g1 * chi p g2 : A) * hpS - (1 - i) * gaussTau p ζ * hT
    + (1 - i) * gaussTau p ζ * hW

/-- **`c5_out_relabel_sq`**: the squared form, free of `χ(g)` and of `τ_p` (given `τ_p² = p`):
`(p·S)² = (1+i)¹⁴·p·W(w∘g)²` for every unit `g` of `𝒪/p`. -/
theorem c5_out_relabel_sq {i : A} (hi : i ^ 2 = -1) {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀)
    {ζ : A} (hζ : ζ ^ p = 1) (hτ : gaussTau p ζ * gaussTau p ζ = (p : A))
    (κ : ℕ → A) (S : ℤ) (e w : ℕ → ℕ → A)
    (hS : (S : A) = rsum (fun a => chi p a * κ a) p)
    (hK : ∀ a, a < p → (p : A) * κ a = (1 - i) * rsum (fun u => rsum (fun v =>
      ζ ^ (a * (u * u + v * v)) * e (φ1 p r u v) (φ2 p r u v)) p) p)
    (hDpb : ∀ x, x < p → rsum (fun y => e x y) p = ((a₀ : A) - b₀ * i) * e (c * x % p) 0)
    (hDp : ∀ y, y < p → rsum (fun x => e x y) p = ((a₀ : A) + b₀ * i) * e 0 (c * y % p))
    (h2e : 2 * e 0 0 = 1 + i) (hO : OrbHyp p r e w)
    {g1 g2 : ℕ} (hg1 : ¬ (p : ℤ) ∣ (g1 : ℤ)) (hg2 : ¬ (p : ℤ) ∣ (g2 : ℤ)) :
    ((p : A) * (S : A)) ^ 2
      = (1 + i) ^ 14 * (p : A) * (Wtot i p r ((a₀ - 1) / 4) (b₀ / 4)
          (fun x y => w (g1 * x % p) (g2 * y % p))) ^ 2 := by
  have hid := c5_out_relabel hi hp h8 hsum hb2 hprim hrp hr hc hζ κ S e w hS hK hDpb hDp h2e hO hg1 hg2
  have hχ := chi_sq_unit (A := A) hp hg1 hg2 (prime3 hp h8)
  generalize Wtot i p r ((a₀ - 1) / 4) (b₀ / 4) (fun x y => w (g1 * x % p) (g2 * y % p)) = W at hid ⊢
  generalize (chi p (g1 * g2) : A) = χ at hid hχ
  linear_combination ((p : A) * χ * S + (1 + i) ^ 7 * gaussTau p ζ * W) * hid - ((p : A) * S) ^ 2 * hχ
    + (1 + i) ^ 14 * W ^ 2 * hτ

end generic

/-! ## 4. Route C's instance -/

section routeC

open TDLean.Millennium.BSD
open TDLean.Millennium.HeckeC3Cx
open TDLean.Millennium.HeckeC3Digit (obB tP)
open TDLean.Millennium.HeckeC3Norm (eT hK_eT hDpb_eT hDp_eT h2e_eT zeta_pow_p')
open TDLean.Millennium.HeckeC3Transfer (zeta)

/-- **Route C's `W`, relabelled by `g = (g₁, g₂)`**: `Wtot` on the orbit units `w(g₁x mod p, g₂y mod p)`
(`g = (1, 1)` is the `W` of `HeckeC3Digit.zW = τ_p·W`). -/
def Wg (p r : ℕ) (a₀ b₀ : ℤ) (Ob : ℕ → ℕ → InvOrbit CxQ) (g1 g2 : ℕ) : CxQ :=
  Wtot CxQ.i p r ((a₀ - 1) / 4) (b₀ / 4) (fun x y => wlab cxqHalfI Ob (g1 * x % p) (g2 * y % p))

/-- A CRT parameter `c ≡ 2a₀ (mod p)`. -/
def cOf (p : ℕ) (a₀ : ℤ) : ℕ := ((2 * a₀) % (p : ℤ)).toNat

theorem cOf_spec {p : ℕ} (hp0 : 0 < p) (a₀ : ℤ) : (p : ℤ) ∣ ((cOf p a₀ : ℕ) : ℤ) - 2 * a₀ := by
  have hp0' : (p : ℤ) ≠ 0 := by omega
  unfold cOf
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp0')]
  exact ⟨-(2 * a₀ / p), by rw [Int.emod_def]; ring⟩

/-- **`zW_relabel`**: route C's relabelled identity `p·χ(g₁g₂)·S_p = (1+i)⁷·τ_p·W^g` for every
normalisation of the `PlaceAt2` quantifier block (`p = 2P + 1`, orbits `obB`) and every unit `g`. -/
theorem zW_relabel {P r : ℕ} {a₀ b₀ : ℤ} (hp : IsPrime (2 * P + 1)) (h8 : (2 * P + 1) % 8 = 1)
    (hsum : ((2 * P + 1 : ℕ) : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0) (hprim : (a₀ + b₀) % 4 = 1)
    (hrp : r < 2 * P + 1) (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) ^ 2 + 1)
    (hA : ((2 * P + 1 : ℕ) : ℤ) ∣ a₀ - b₀ * r)
    (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
    (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P))
    {g1 g2 : ℕ} (hg1 : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ (g1 : ℤ)) (hg2 : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ (g2 : ℤ)) :
    ((2 * P + 1 : ℕ) : CxQ) * chi (2 * P + 1) (g1 * g2) * ((K41.S (2 * P + 1)).1 : CxQ)
      = (1 + CxQ.i) ^ 7 * (gaussTau (2 * P + 1) (zeta (2 * P + 1 - 1))
          * Wg (2 * P + 1) r a₀ b₀ (obB P r hP hm hr' h2k) g1 g2) := by
  have hc := cOf_spec (p := 2 * P + 1) (Nat.succ_pos _) a₀
  have h4' : (2 * P + 1) % 4 = 1 := by omega
  have hO := orbHyp_of_cx hp hrp hr (torOrbitB P r hP _ hm hr' P hP (tP P) h2k) (HvB P r) viB
    (heH_of_heHB P r Cx.id4h_inv.spec fun x y _ _ _ =>
      ⟨8 * P + 3, la_wB_heh P r x y, heHB hp h8 hsum hb2 hprim hrp hr hc Cx.id4h_inv.spec x y⟩)
    (orbShapeB_W P r hP hp hrp hr' _ hm P hP (tP P) h2k)
  exact c5_out_relabel cxqHalfI.hi hp h8 hsum hb2 hprim hrp hr hc (zeta_pow_p' (Nat.succ_pos _))
    (HeckeC5Birch.kc (2 * P + 1)) (K41.S (2 * P + 1)).1 (eT (2 * P + 1) r) _
    (HeckeC5Birch.birch_hS hp h4') (fun a _ => hK_eT h8 hrp hr a)
    (hDpb_eT hp h8 hsum hb2 hprim hrp hr hA hc) (hDp_eT hp h8 hsum hb2 hprim hr hA hc)
    (h2e_eT hp h8 hsum hb2 hprim hrp hr hA hc) hO hg1 hg2

/-- **`zW_relabel_sq`**: route C's identity, squared, at every relabelling `g`:
`(p·S_p)² = (1+i)¹⁴·p·(W^g)²` (`τ_p² = p` from `HeckeC3GaussSq.gaussSq_of`, `χ(g)² = 1`). This is the
`ident` field of the `PairCong` interface (`docs/placeat2_scoping.md` §1.2, §5.2), at every root. -/
theorem zW_relabel_sq {P r : ℕ} {a₀ b₀ : ℤ} (hp : IsPrime (2 * P + 1)) (h8 : (2 * P + 1) % 8 = 1)
    (hsum : ((2 * P + 1 : ℕ) : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0) (hprim : (a₀ + b₀) % 4 = 1)
    (hrp : r < 2 * P + 1) (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) ^ 2 + 1)
    (hA : ((2 * P + 1 : ℕ) : ℤ) ∣ a₀ - b₀ * r)
    (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
    (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P))
    {g1 g2 : ℕ} (hg1 : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ (g1 : ℤ)) (hg2 : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ (g2 : ℤ)) :
    (((2 * P + 1 : ℕ) : CxQ) * ((K41.S (2 * P + 1)).1 : CxQ)) ^ 2
      = (1 + CxQ.i) ^ 14 * ((2 * P + 1 : ℕ) : CxQ)
          * Wg (2 * P + 1) r a₀ b₀ (obB P r hP hm hr' h2k) g1 g2 ^ 2 := by
  have hc := cOf_spec (p := 2 * P + 1) (Nat.succ_pos _) a₀
  have h4' : (2 * P + 1) % 4 = 1 := by omega
  have hO := orbHyp_of_cx hp hrp hr (torOrbitB P r hP _ hm hr' P hP (tP P) h2k) (HvB P r) viB
    (heH_of_heHB P r Cx.id4h_inv.spec fun x y _ _ _ =>
      ⟨8 * P + 3, la_wB_heh P r x y, heHB hp h8 hsum hb2 hprim hrp hr hc Cx.id4h_inv.spec x y⟩)
    (orbShapeB_W P r hP hp hrp hr' _ hm P hP (tP P) h2k)
  exact c5_out_relabel_sq cxqHalfI.hi hp h8 hsum hb2 hprim hrp hr hc (zeta_pow_p' (Nat.succ_pos _))
    (HeckeC3GaussSq.gaussSq_of hp h4')
    (HeckeC5Birch.kc (2 * P + 1)) (K41.S (2 * P + 1)).1 (eT (2 * P + 1) r) _
    (HeckeC5Birch.birch_hS hp h4') (fun a _ => hK_eT h8 hrp hr a)
    (hDpb_eT hp h8 hsum hb2 hprim hrp hr hA hc) (hDp_eT hp h8 hsum hb2 hprim hr hA hc)
    (h2e_eT hp h8 hsum hb2 hprim hrp hr hA hc) hO hg1 hg2

end routeC

end TDLean.Millennium.HeckeC5Relabel

/-! ## Axiom audit -/

/-- info: 'TDLean.Millennium.HeckeC5Relabel.T2_relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Relabel.T2_relabel

/-- info: 'TDLean.Millennium.HeckeC5Relabel.orb_relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Relabel.orb_relabel

/-- info: 'TDLean.Millennium.HeckeC5Relabel.c5_out_relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Relabel.c5_out_relabel

/-- info: 'TDLean.Millennium.HeckeC5Relabel.c5_out_relabel_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Relabel.c5_out_relabel_sq

/-- info: 'TDLean.Millennium.HeckeC5Relabel.zW_relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Relabel.zW_relabel

/-- info: 'TDLean.Millennium.HeckeC5Relabel.zW_relabel_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Relabel.zW_relabel_sq
