import TDLean.Millennium.HeckeC3CxBW
import TDLean.Millennium.HeckeC3CxOrb
import TDLean.Millennium.BSDp1Leg

/-!
# Route C, step C3-8 / heH′ step S5 (part 3): `16 ∣ S_p` from heH′ alone

`docs/heH_scoping.md` §5, S5/S6. The corrected identification

    heH′:   eTc p r x y ≈ Hs(z₂ + wB p r x y) · ϖ⁻¹      (every nonzero label, ϖ⁻¹ = viW eh = (1+i)·eh·½)

is the only remaining input of route C (its proof is S1–S4: `Cx.LgC_Hs`, `Cx.lgG_isog`, `Cx.Hs_conj`,
`HeckeC3CxH`). Given it, this file closes `16 ∣ S_p`:

* **`heH_of_heHB`**: heH′ (any rate, any `LA` proof, any inverse `eh` of `h = id4h`) gives the `heH` input of
  `sixteen_dvd_birch_orb_cx` for `Hv = HvB P r`, `vi = viB`;
* **`sixteen_dvd_birch_heH_per`**: heH′ + a period `2^k ≡ ±1 (mod p)` ⇒ `16 ∣ Re S_p`, `Im S_p = 0`
  (`orbShapeB_W` for (ORB), `orbHyp_of_cx`, `sixteen_dvd_birch_orb_cx`);
* **`two_pow_half`**: for `p ≡ 1 (mod 8)` prime, `p ∣ 2^((p−1)/2) − 1` (Euler's criterion `CF.euler_leg`
  and `leg p 2 = 1`, `P1.leg_two_p1`, both choice-free);
* **`sixteen_dvd_birch_heH`**: **heH′ ⇒ `16 ∣ Re S_p`, `Im S_p = 0`** (no period hypothesis).

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC3Cx

open TDLean.Constructive
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD

/-! ## 1. heH′ in the form consumed by `sixteen_dvd_birch_orb_cx` -/

/-- Inverses of `h` are unique: `viW eh ≈ viB`. -/
theorem viW_eqv_viB {eh : Cx} (heh : Cx.Eqv (Cx.id4h * eh) (Cx.ofR (R.ofQ 1))) : Cx.Eqv (viW eh) viB := by
  apply eqv_of_eq
  have q1 := CxQ.mk_eq_mk heh
  have q2 := CxQ.mk_eq_mk Cx.id4h_inv.spec
  unfold viB viW
  simp only [mkM, mkA, mk_one'] at q1 q2 ⊢
  have e : CxQ.mk eh = CxQ.mk Cx.id4h_inv.v := by
    linear_combination CxQ.mk Cx.id4h_inv.v * q1 - CxQ.mk eh * q2
  rw [e]

/-- **heH′ ⇒ the `heH` input of `sixteen_dvd_birch_orb_cx`** for `Hv = HvB P r`, `vi = viB`. -/
theorem heH_of_heHB (P r : ℕ) {eh : Cx} (heh : Cx.Eqv (Cx.id4h * eh) (Cx.ofR (R.ofQ 1)))
    (heH' : ∀ x y, x < 2 * P + 1 → y < 2 * P + 1 → (x ≠ 0 ∨ y ≠ 0) →
      ∃ k : ℕ, ∃ hz : Cx.LA k (Cx.ellZ2 + wB (2 * P + 1) r x y),
        Cx.Eqv (eTc (2 * P + 1) r x y) (Cx.Hs k (Cx.ellZ2 + wB (2 * P + 1) r x y) hz * viW eh)) :
    ∀ x y, x < 2 * P + 1 → y < 2 * P + 1 → (x ≠ 0 ∨ y ≠ 0) →
      Cx.Eqv (eTc (2 * P + 1) r x y) (HvB P r x y * viB) := by
  intro x y hx hy hne
  obtain ⟨k, hz, E⟩ := heH' x y hx hy hne
  exact Cx.eqv_trans E (Cx.mul_respects (HvB_wB P r x y hz) (viW_eqv_viB heh))

/-! ## 2. Arithmetic helpers (kept out of contexts with `∃`) -/

theorem odd_of_p8 {p : ℕ} (h8 : p % 8 = 1) : p = 2 * (p / 2) + 1 := by omega

theorem one_le_of_p8 {P : ℕ} (h8 : (2 * P + 1) % 8 = 1) (h2 : 2 ≤ 2 * P + 1) : 1 ≤ P := by omega

theorem four_of_p8 {P : ℕ} (h8 : (2 * P + 1) % 8 = 1) :
    ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1 := by omega

theorem per2_of_cast {P k : ℕ} {t : ℤ}
    (h : (2 : ℤ) ^ k = 1 + ((2 * P + 1 : ℕ) : ℤ) * t ∨ (2 : ℤ) ^ k = -1 + ((2 * P + 1 : ℕ) : ℤ) * t) :
    Per2 P k t := by
  have e : ((2 * P + 1 : ℕ) : ℤ) = ((2 * P : ℕ) : ℤ) + 1 := by push_cast; ring
  rw [e] at h
  exact h

/-! ## 3. The assembly, with a period hypothesis -/

/-- **`16 ∣ S_p` from heH′, given a period `2^k ≡ ±1 (mod p)`.** For a prime `p ≡ 1 (mod 8)`,
`p = a₀² + b₀²` (`b₀` even, `a₀ + b₀ ≡ 1 mod 4`), `r² ≡ −1`, `c ≡ 2a₀ (mod p)`, an inverse `eh` of
`h = H(z₂)`, and **heH′** (`eTc v ≈ Hs(z₂ + wB v)·ϖ⁻¹` at every nonzero label, any rate):
`16 ∣ Re S_p` and `Im S_p = 0`. -/
theorem sixteen_dvd_birch_heH_per {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀)
    {k : ℕ} (hk : 1 ≤ k) {t : ℤ} (h2k : (2 : ℤ) ^ k = 1 + (p : ℤ) * t ∨ (2 : ℤ) ^ k = -1 + (p : ℤ) * t)
    {eh : Cx} (heh : Cx.Eqv (Cx.id4h * eh) (Cx.ofR (R.ofQ 1)))
    (heH' : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      ∃ k : ℕ, ∃ hz : Cx.LA k (Cx.ellZ2 + wB p r x y),
        Cx.Eqv (eTc p r x y) (Cx.Hs k (Cx.ellZ2 + wB p r x y) hz * viW eh)) :
    16 ∣ (K41.S p).1 ∧ (K41.S p).2 = 0 := by
  have hP2 := odd_of_p8 h8
  generalize p / 2 = P at hP2
  subst hP2
  have hP := one_le_of_p8 h8 hp.1
  have hm := four_of_p8 h8
  have hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1 := by rw [← pow_two]; exact hr
  exact sixteen_dvd_birch_orb_cx hp h8 hsum hb2 hprim hrp hr hc
    (torOrbitB P r hP _ hm hr' k hk t (per2_of_cast h2k)) (HvB P r) viB (heH_of_heHB P r heh heH')
    (orbShapeB_W P r hP hp hrp hr' _ hm k hk t (per2_of_cast h2k))

/-! ## 4. The period from Euler's criterion -/

theorem three_le_of_p8 {p : ℕ} (h8 : p % 8 = 1) (h2 : 2 ≤ p) : 3 ≤ p := by omega

theorem half_pos_of_p8 {p : ℕ} (h8 : p % 8 = 1) (h2 : 2 ≤ p) : 1 ≤ (p - 1) / 2 := by omega

/-- **`2` is a square mod `p ≡ 1 (mod 8)`**, Euler form: `p ∣ 2^((p−1)/2) − 1`. -/
theorem two_pow_half {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) : (p : ℤ) ∣ (2 : ℤ) ^ ((p - 1) / 2) - 1 := by
  have h := CF.euler_leg hp (three_le_of_p8 h8 hp.1) 2
  rw [P1.leg_two_p1 hp h8] at h
  exact h

/-- The period `2^((p−1)/2) = 1 + p·t`. -/
theorem two_pow_half_eq {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1) :
    (2 : ℤ) ^ ((p - 1) / 2) = 1 + (p : ℤ) * (((2 : ℤ) ^ ((p - 1) / 2) - 1) / (p : ℤ)) := by
  rw [Int.mul_ediv_cancel' (two_pow_half hp h8)]
  ring

/-- **`16 ∣ S_p` from heH′ alone.** For a prime `p ≡ 1 (mod 8)`, `p = a₀² + b₀²` (`b₀` even,
`a₀ + b₀ ≡ 1 mod 4`), `r² ≡ −1`, `c ≡ 2a₀ (mod p)`, an inverse `eh` of `h = H(z₂)`, and **heH′**
(`eTc v ≈ Hs(z₂ + wB v)·ϖ⁻¹` at every nonzero label, any rate): `16 ∣ Re S_p` and `Im S_p = 0`. -/
theorem sixteen_dvd_birch_heH {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀)
    {eh : Cx} (heh : Cx.Eqv (Cx.id4h * eh) (Cx.ofR (R.ofQ 1)))
    (heH' : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      ∃ k : ℕ, ∃ hz : Cx.LA k (Cx.ellZ2 + wB p r x y),
        Cx.Eqv (eTc p r x y) (Cx.Hs k (Cx.ellZ2 + wB p r x y) hz * viW eh)) :
    16 ∣ (K41.S p).1 ∧ (K41.S p).2 = 0 :=
  sixteen_dvd_birch_heH_per hp h8 hsum hb2 hprim hrp hr hc (half_pos_of_p8 h8 hp.1)
    (Or.inl (two_pow_half_eq hp h8)) heh heH'

/-- **The same with C3-7's inverse of `h`** (`vi = viB`, no `eh`). -/
theorem sixteen_dvd_birch_heH' {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀)
    (heH' : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      ∃ k : ℕ, ∃ hz : Cx.LA k (Cx.ellZ2 + wB p r x y),
        Cx.Eqv (eTc p r x y) (Cx.Hs k (Cx.ellZ2 + wB p r x y) hz * viB)) :
    16 ∣ (K41.S p).1 ∧ (K41.S p).2 = 0 :=
  sixteen_dvd_birch_heH hp h8 hsum hb2 hprim hrp hr hc Cx.id4h_inv.spec heH'

end TDLean.Millennium.HeckeC3Cx
