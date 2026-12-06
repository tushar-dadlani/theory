import TDLean.Millennium.HeckeC3HeH
import TDLean.Millennium.BSDp1Tunnell

/-!
# Route C+: one more 2-adic digit (`S_p ≡ 16 mod 32`) from Zhao's step 4

`docs/sp_nonzero_scoping.md` §7, "first Lean step". Route C (`HeckeC3HeH.sixteen_dvd_birch_uncond`)
proves `16 ∣ S_p` from the (C5-out) identity

    p · S_p = (1+i)⁷ · z,      z = τ_p · W  ∈ B_m       (`HeckeC5Assembly.c5_out`)

and V5's `sixteen_dvd_cxq`. This file sharpens that by one digit and isolates exactly what is
missing for `S_p ≠ 0` as **one named algebraic statement about route C's `z = τ_p·W`**.

## Results

* §1 **`Step4 D g d m z`** (generic): `z = (1+i)·u + 2·t` with `u` a unit modulo `(1+i)`, given as
  data `u·v = 1 + (1+i)·t'`, all of `u, t, v, t'` in the monomial span `B_m`
  (i.e. `ord₂ z = 1/2` in the tower, phrased without valuations).
* §1 **`mod32_of_step4`** (generic ring with `GaussInvData`, `2` cancellable, `1 ≠ 0`): Tower,
  `z ∈ B_m`, `N` odd, `N·s = (1+i)⁷·z`, `Step4 z` ⟹ **`s % 32 = 16`**. Proof: `16 ∣ s` by
  `V5Assembly.sixteen_dvd`; if `32 ∣ s` then cancelling `16 = (1+i)⁸` gives `u ∈ (1+i)B_m`, hence
  `1 = u v − (1+i)t' ∈ (1+i)B_m`, contradicting `MonomialSpan.nakayama_of_tower` with `τ = 1 + i`.
  `mod32_cxq`: the `CxQ` instance (the exact form `sixteen_dvd_cxq` has).
* §2 **`birch_mod32_of_orb`**: `HeckeC5Assembly.sixteen_dvd_Sp_of_orb`'s hypotheses plus `Step4` for
  `z = gaussTau p ζ · Wtot …` (the `z` of `c5_out`) ⟹ `S % 32 = 16`.
* §3 The concrete route-C quantity: `obB` (C3-7's orbits `torOrbitB` at the corrected
  torsion points, period `2^P ≡ 1 mod p`), `zW` (`τ_p·W` for them), `Step4At`, and the named
  condition **`ZhaoStep4 p`**: for every normalisation `(P, r, a₀, b₀)` of the global data
  (`p = 2P+1 = a₀² + b₀²`, `b₀` even, `a₀ + b₀ ≡ 1 mod 4`, `r² ≡ −1`, `p ∣ a₀ − b₀ r`), route C's
  `z = τ_p·W` satisfies `Step4` in route C's tower.
* §3 **`birch_mod32_of_zhao`**: `ZhaoStep4 p` ⟹ `Re S_p ≡ 16 (mod 32)`, `Im S_p = 0`;
  **`S_ne_of_zhao`**: `K41.S p ≠ (0, 0)`; **`LamP_one_ne_of_zhao`**: `Λ_p(1) ≠ 0`.

`ZhaoStep4` is stated on `z = τ_p·W` rather than `W`: the two are equivalent once `τ_p² = p`
is known in `CxQ` (then `τ_p` is a unit of `B_m`), but that Gauss-sum identity is not formalised for
`HeckeC3Transfer.zeta`, so phrasing it on `z` keeps the uniform theorem resting on exactly one
named statement. (`step4_mul_unit` gives the transfer `W ↦ y·W` for any `y` with `y·y' = N'` odd.)

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC3Digit

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.LocalNakayama TDLean.Millennium.MonomialSpan
open TDLean.Millennium.LemniscateIntegral (InvOrbit)
open TDLean.Millennium.HeckeC4 (rsum gaussTau)
open TDLean.Millennium.HeckeC5Split (chi)
open TDLean.Millennium.HeckeC5CRT (φ1 φ2)
open TDLean.Millennium.HeckeC5Orbit (OrbHyp)
open TDLean.Millennium.HeckeC5Assembly (cxqHalfI wlab Wtot gen deg obk c5_out)
open TDLean.Millennium.BSD

/-! ## 1. The algebraic digit lemma -/

section generic

variable {A : Type*} [CommRing A] (D : GaussInvData A) {g : ℕ → A} {d : ℕ → ℕ}

/-- **Zhao's step-4 shape**, without valuations: `z = (1+i)·u + 2·t` with `u` a unit modulo `(1+i)`
(`u·v = 1 + (1+i)·t'`), all four witnesses in the monomial span `B_m`. -/
def Step4 (g : ℕ → A) (d : ℕ → ℕ) (m : ℕ) (z : A) : Prop :=
  ∃ u t v t' : A, InB D g d m u ∧ InB D g d m t ∧ InB D g d m v ∧ InB D g d m t' ∧
    z = (1 + D.i) * u + 2 * t ∧ u * v = 1 + (1 + D.i) * t'

theorem mod32_of_odd {s c : ℤ} (hs : s = 16 * c) (hc : c % 2 = 1) : s % 32 = 16 := by omega


/-- `1 + i ∈ (1+i)Z₂`, as a `G2`. -/
def onePlusI : G2 := ⟨1, 1, 1, rfl⟩

theorem onePlusI_InT : onePlusI.InT := rfl

theorem ev_onePlusI : D.ev onePlusI = 1 + D.i :=
  D.ev_eq (by simp only [onePlusI, Int.cast_one]; ring)

/-- **`1 ∉ (1+i)B_m`**: `(1+i)·w = 1` with `w ∈ B_m` forces `1 = 0`. -/
theorem one_ne_of_tower {m : ℕ} (hT : Tower D g d m) {w : A} (hw : InB D g d m w)
    (h : (1 + D.i) * w = 1) : (1 : A) = 0 :=
  nakayama_of_tower hT hw onePlusI_InT (by rw [ev_onePlusI]; exact h)

/-- **The digit lemma (generic).** In a commutative ring with `ℤ_(2)[i]`-data `D`, `2` cancellable and
`1 ≠ 0`: if `z ∈ B_m` for a tower of integral generators, `N` is odd, `N·s = (1+i)⁷·z`, and `z`
has Zhao's step-4 shape (`Step4`), then `s % 32 = 16`. -/
theorem mod32_of_step4 {m : ℕ} (hT : Tower D g d m) {z : A} (hz : InB D g d m z) {N s : ℤ}
    (hN : N % 2 = 1) (hcan : ∀ x : A, 2 * x = 0 → x = 0) (h1 : (1 : A) ≠ 0)
    (hid : (N : A) * (s : A) = (1 + D.i) ^ 7 * z) (h4 : Step4 D g d m z) : s % 32 = 16 := by
  obtain ⟨c, hc⟩ := V5Assembly.sixteen_dvd D hT hz hN hcan h1 hid
  rcases Int.emod_two_eq_zero_or_one c with h0 | h0
  · exfalso
    obtain ⟨u, t, v, t', hu, ht, hv, ht', hzu, huv⟩ := h4
    have hs : (s : A) = 32 * ((c / 2 : ℤ) : A) := by
      have e : s = 32 * (c / 2) := by omega
      rw [e]; push_cast; ring
    have h8 := V5Assembly.GaussInvData.one_add_i_pow_eight D
    have h7 := V5Assembly.GaussInvData.one_add_i_pow_seven D
    have h16 : 2 * (2 * (2 * (2 * (u - (2 * (N : A) * ((c / 2 : ℤ) : A) - (1 - D.i) * t))))) = 0 := by
      linear_combination -hid + (N : A) * hs - (1 + D.i) ^ 7 * hzu - u * h8 - 2 * t * h7
    have hX := hcan _ (hcan _ (hcan _ (hcan _ h16)))
    have hi := D.i_sq
    have hT' : ∀ {x y : A}, InB D g d m x → InB D g d m y → InB D g d m (x * y) :=
    fun hx hy => HeckeC5Assembly.InB_mul' hT hx hy
    have hw : InB D g d m (((1 - D.i) * ((N * (c / 2) : ℤ) : A) + D.i * t) * v - t') :=
      HeckeC5Assembly.InB_sub hT (hT' (InB_add (hT' (HeckeC5Assembly.InB_sub hT
        (InB_one hT (Nat.le_refl m)) (HeckeC5Assembly.InB_i hT)) (HeckeC5Assembly.InB_int hT _))
        (hT' (HeckeC5Assembly.InB_i hT) ht)) hv) ht'
    refine h1 (one_ne_of_tower D hT hw ?_)
    push_cast
    linear_combination huv - v * hX + v * (t - (N : A) * ((c / 2 : ℤ) : A)) * hi
  · exact mod32_of_odd hc h0

/-- **Transfer through a unit factor**: if `W` has the step-4 shape and `y·y' = N'` with `N'` odd
(e.g. `y = τ_p`, `y' = τ_p`, `N' = p`), then so does `y·W`. -/
theorem step4_mul_unit {m : ℕ} (hT : Tower D g d m) {W y y' : A} {N' : ℤ} (hN' : N' % 2 = 1)
    (hy : InB D g d m y) (hy' : InB D g d m y') (hyy : y * y' = N') (h4 : Step4 D g d m W) :
    Step4 D g d m (y * W) := by
  obtain ⟨u, t, v, t', hu, ht, hv, ht', hzu, huv⟩ := h4
  have hT' : ∀ {x y : A}, InB D g d m x → InB D g d m y → InB D g d m (x * y) :=
    fun hx hy => HeckeC5Assembly.InB_mul' hT hx hy
  have hinv := D.inv_spec N' hN'
  have hI : InB D g d m (D.inv N') := by
    have := InB_ev hT (Nat.le_refl m) ⟨1, 0, N', hN'⟩
    rwa [show D.ev ⟨1, 0, N', hN'⟩ = D.inv N' by
      unfold GaussInvData.ev; simp only [Int.cast_one, Int.cast_zero]; ring] at this
  refine ⟨y * u, y * t, y' * D.inv N' * v, t', hT' hy hu, hT' hy ht, hT' (hT' hy' hI) hv, ht', ?_, ?_⟩
  · rw [hzu]; ring
  · linear_combination (u * v * D.inv N') * hyy + (u * v) * hinv + huv

end generic

/-- **The digit lemma in `CxQ`**, in the exact form of `V5Assembly.sixteen_dvd_cxq`. -/
theorem mod32_cxq {g : ℕ → CxQ} {d : ℕ → ℕ} {m : ℕ} (hT : Tower cxqGaussInv g d m)
    {z : CxQ} (hz : InB cxqGaussInv g d m z) {N s : ℤ} (hN : N % 2 = 1)
    (hid : (N : CxQ) * (s : CxQ) = (1 + CxQ.i) ^ 7 * z) (h4 : Step4 cxqGaussInv g d m z) :
    s % 32 = 16 :=
  mod32_of_step4 cxqGaussInv hT hz hN
    (fun x hx => by linear_combination CxQ.invInt 2 * hx - x * V5Assembly.cxq_two_mul_half)
    CxQ.one_ne_zero' hid h4

/-! ## 2. On top of C5's assembly -/

/-- **`S ≡ 16 (mod 32)` from (ORB) and step 4.** The hypotheses of
`HeckeC5Assembly.sixteen_dvd_Sp_of_orb`, plus `Step4` for the `z = τ_p·W` of `c5_out` in its tower. -/
theorem birch_mod32_of_orb {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀)
    {ζ : CxQ} (hζ : ζ ^ p = 1) (κ : ℕ → CxQ) (S : ℤ) (e : ℕ → ℕ → CxQ)
    (Ob : ℕ → ℕ → InvOrbit CxQ)
    (hS : (S : CxQ) = rsum (fun a => chi p a * κ a) p)
    (hK : ∀ a, a < p → (p : CxQ) * κ a = (1 - CxQ.i) * rsum (fun u => rsum (fun v =>
      ζ ^ (a * (u * u + v * v)) * e (φ1 p r u v) (φ2 p r u v)) p) p)
    (hDpb : ∀ x, x < p → rsum (fun y => e x y) p = ((a₀ : CxQ) - b₀ * CxQ.i) * e (c * x % p) 0)
    (hDp : ∀ y, y < p → rsum (fun x => e x y) p = ((a₀ : CxQ) + b₀ * CxQ.i) * e 0 (c * y % p))
    (h2e : 2 * e 0 0 = 1 + CxQ.i)
    (hO : OrbHyp p r e (wlab cxqHalfI Ob))
    (h4 : Step4 cxqGaussInv (gen cxqHalfI ζ (obk p Ob)) (deg p (obk p Ob)) (3 * (p * p) + 1)
      (gaussTau p ζ * Wtot CxQ.i p r ((a₀ - 1) / 4) (b₀ / 4) (wlab cxqHalfI Ob))) :
    S % 32 = 16 := by
  obtain ⟨hT, hz, hid⟩ := c5_out cxqHalfI cxqGaussInv rfl hp h8 hsum hb2 hprim hrp hr hc hζ κ S
    e Ob hS hK hDpb hDp h2e hO
  refine mod32_cxq hT hz (N := (p : ℤ)) (by omega) ?_ h4
  rw [Int.cast_natCast]
  exact hid

/-! ## 3. Route C's concrete `z = τ_p·W`, the named condition, and `S_p ≠ 0` -/

open TDLean.Millennium.HeckeC3Cx
open TDLean.Millennium.HeckeC3Norm (eT hK_eT hDpb_eT hDp_eT h2e_eT zeta_pow_p')
open TDLean.Millennium.HeckeC3Transfer (zeta)

/-- `z = τ_p · W` of route C for orbit data `Ob` (`ζ = HeckeC3Transfer.zeta (p − 1)`,
`q₁ = (a₀ − 1)/4`, `q₂ = b₀/4`). -/
def zW (p r : ℕ) (a₀ b₀ : ℤ) (Ob : ℕ → ℕ → InvOrbit CxQ) : CxQ :=
  gaussTau p (zeta (p - 1)) * Wtot CxQ.i p r ((a₀ - 1) / 4) (b₀ / 4) (wlab cxqHalfI Ob)

/-- `Step4` for `zW` in route C's tower (`m = 3p² + 1`, generators `ζ; x_M, 1/x₂, w` per label). -/
def Step4At (p r : ℕ) (a₀ b₀ : ℤ) (Ob : ℕ → ℕ → InvOrbit CxQ) : Prop :=
  Step4 cxqGaussInv (gen cxqHalfI (zeta (p - 1)) (obk p Ob)) (deg p (obk p Ob)) (3 * (p * p) + 1)
    (zW p r a₀ b₀ Ob)

/-- The period parameter: `2^P = 1 + p·tP P` for `p = 2P + 1 ≡ 1 (mod 8)`. -/
def tP (P : ℕ) : ℤ := ((2 : ℤ) ^ P - 1) / ((2 * P + 1 : ℕ) : ℤ)

/-- Route C's orbits: C3-7's `torOrbitB` (`x₀(v) = X(wB v)`) with period `k = P`. -/
def obB (P r : ℕ) (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
    (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P)) :
    ℕ → ℕ → InvOrbit CxQ :=
  fun x y => (torOrbitB P r hP _ hm hr' P hP (tP P) h2k x y).toQ

/-- **Zhao's step 4 at `p`, as one named statement.** For every normalisation of the global data
(`p = 2P + 1 = a₀² + b₀²`, `b₀` even, `a₀ + b₀ ≡ 1 mod 4`, `r < p`, `r² ≡ −1`, `p ∣ a₀ − b₀ r`),
route C's `z = τ_p·W` (`zW`, for C3-7's orbits `obB`) satisfies `Step4` in route C's tower:
`z = (1+i)u + 2t`, `uv = 1 + (1+i)t'`, `u, t, v, t' ∈ B_m`. -/
def ZhaoStep4 (p : ℕ) : Prop :=
  ∀ (P r : ℕ) (a₀ b₀ : ℤ), p = 2 * P + 1 → (p : ℤ) = a₀ ^ 2 + b₀ ^ 2 → b₀ % 2 = 0 →
    (a₀ + b₀) % 4 = 1 → r < p → (p : ℤ) ∣ (r : ℤ) ^ 2 + 1 → (p : ℤ) ∣ a₀ - b₀ * r →
    ∀ (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
      (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P)),
      Step4At (2 * P + 1) r a₀ b₀ (obB P r hP hm hr' h2k)

theorem per2_tP {P : ℕ} (hp : IsPrime (2 * P + 1)) (h8 : (2 * P + 1) % 8 = 1) : Per2 P P (tP P) := by
  have e := two_pow_half_eq hp h8
  rw [show (2 * P + 1 - 1) / 2 = P by omega] at e
  exact per2_of_cast (Or.inl e)

/-- The signed step (mirrors `sixteen_dvd_birch_orb_signed`). -/
theorem birch_mod32_orb_signed {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀)
    (hA : (p : ℤ) ∣ a₀ - b₀ * r) (Ob : ℕ → ℕ → InvOrbit CxQ)
    (hO : OrbHyp p r (eT p r) (wlab cxqHalfI Ob)) (h4 : Step4At p r a₀ b₀ Ob) :
    (K41.S p).1 % 32 = 16 := by
  have h4' : p % 4 = 1 := by omega
  exact birch_mod32_of_orb hp h8 hsum hb2 hprim hrp hr hc (zeta_pow_p' (by have := hp.1; omega))
    (HeckeC5Birch.kc p) (K41.S p).1 (eT p r) Ob (HeckeC5Birch.birch_hS hp h4') (fun a _ => hK_eT h8 hrp hr a)
    (hDpb_eT hp h8 hsum hb2 hprim hrp hr hA hc) (hDp_eT hp h8 hsum hb2 hprim hr hA hc)
    (h2e_eT hp h8 hsum hb2 hprim hrp hr hA hc) hO h4

theorem neg_b2_dig {b0 : ℤ} (hb2 : b0 % 2 = 0) : (-b0) % 2 = 0 := by omega

theorem neg_prim_dig {a0 b0 : ℤ} (hb2 : b0 % 2 = 0) (hprim : (a0 + b0) % 4 = 1) : (a0 + -b0) % 4 = 1 := by
  omega

/-- **`birch_mod32_of_W`: Zhao's step 4 ⟹ `S_p ≡ 16 (mod 32)`.** For a prime `p ≡ 1 (mod 8)` with the
global data `a₀, b₀, r, c` of route C: if `ZhaoStep4 p`, then `Re S_p % 32 = 16` and `Im S_p = 0`. -/
theorem birch_mod32_of_zhao {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hZ : ZhaoStep4 p)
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
  · exact birch_mod32_orb_signed hp h8 hsum hb2 hprim hrp hr hc hA _ hO
      (hZ P r a₀ b₀ rfl hsum hb2 hprim hrp hr hA hP hm hr' h2k)
  · have hsumN : ((2 * P + 1 : ℕ) : ℤ) = a₀ ^ 2 + (-b₀) ^ 2 := by rw [hsum]; ring
    have hAN : ((2 * P + 1 : ℕ) : ℤ) ∣ a₀ - -b₀ * r := Cx.dvd_of_eq_lin _ hA (by ring)
    exact birch_mod32_orb_signed hp h8 hsumN (neg_b2_dig hb2) (neg_prim_dig hb2 hprim) hrp hr hc hAN _ hO
      (hZ P r a₀ (-b₀) rfl hsumN (neg_b2_dig hb2) (neg_prim_dig hb2 hprim) hrp hr hAN hP hm hr' h2k)

/-- **`ZhaoStep4 p ⟹ S_p ≠ 0`.** -/
theorem S_ne_of_zhao {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hZ : ZhaoStep4 p)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀) :
    K41.S p ≠ (0, 0) := by
  intro h
  have h16 := (birch_mod32_of_zhao hp h8 hZ hsum hb2 hprim hrp hr hc).1
  rw [h] at h16
  exact absurd h16 (by decide)

open TDLean.Millennium.BSD.K41 TDLean.Millennium.BSD.KM8 TDLean.Constructive.Cx TDLean.Millennium.BSD.MCx in
/-- **`ZhaoStep4 p ⟹ Λ_p(1) ≠ 0`.** -/
theorem LamP_one_ne_of_zhao {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) (hZ : ZhaoStep4 p)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀) :
    ¬ Cx.Eqv (LamP p (rootNP p) (cP p) (cP_bd (by omega)) oneB) (Cx.ofR (R.ofQ 0)) := fun h =>
  S_ne_of_zhao hp h8 hZ hsum hb2 hprim hrp hr hc
    ((LamP_one_zero_iff hp (V2.three_le1 hp h8) (V2.rootNP_p1 hp h8)).1 h)

end TDLean.Millennium.HeckeC3Digit

/-! ## Axiom audit -/

/-- info: 'TDLean.Millennium.HeckeC3Digit.one_ne_of_tower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Digit.one_ne_of_tower

/-- info: 'TDLean.Millennium.HeckeC3Digit.mod32_of_step4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Digit.mod32_of_step4

/-- info: 'TDLean.Millennium.HeckeC3Digit.step4_mul_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Digit.step4_mul_unit

/-- info: 'TDLean.Millennium.HeckeC3Digit.mod32_cxq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Digit.mod32_cxq

/-- info: 'TDLean.Millennium.HeckeC3Digit.birch_mod32_of_orb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Digit.birch_mod32_of_orb

/-- info: 'TDLean.Millennium.HeckeC3Digit.per2_tP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Digit.per2_tP

/-- info: 'TDLean.Millennium.HeckeC3Digit.birch_mod32_orb_signed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Digit.birch_mod32_orb_signed

/-- info: 'TDLean.Millennium.HeckeC3Digit.birch_mod32_of_zhao' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Digit.birch_mod32_of_zhao

/-- info: 'TDLean.Millennium.HeckeC3Digit.S_ne_of_zhao' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Digit.S_ne_of_zhao

/-- info: 'TDLean.Millennium.HeckeC3Digit.LamP_one_ne_of_zhao' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Digit.LamP_one_ne_of_zhao
