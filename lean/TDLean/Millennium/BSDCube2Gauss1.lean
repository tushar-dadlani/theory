import TDLean.Millennium.BSDCubeGauss3

/-!
# Cube sums `x³ + y³ = p`, `p ≡ 2 (mod 9)`, Gauss sums I: the transform of `λ` mod `3p`, choice-free

For a prime `p ≡ 2 (mod 9)`, `p ≠ 2` (so `p ≥ 11`, inert in `ℤ[ω]`, `χ_p(1 + ω) = ω²`, i.e.
`χ_p(uW k) = uW (4k)`, `chiI_uWkK`), the unit `λ = lamC p = η · conj χ_p` of `BSDCubeTable`:

* `η(β) = etaF2 (kP β) = (−1)^{kP β}` (`etaC_eqK`) is the quadratic character mod `1 − ω`, and
  **`lamC_mulK`**: `λ` is multiplicative; `lamC_invK`: invertible mod `3p` off its zeros;
* the transform `L(γ) = Σ_{β mod 3p} λ(β) e((βγ)₂/3p)` (`dftW`) is no longer concentrated at
  `γ = 1`: `λ` has conductor `κp`, `κ = 1 + 2ω = √−3`, and
  - **`dftW_offK`**: `L(γ) = 0` unless `κ ∣ γ` (`kP γ = 6`);
  - **`dftW_lamK`**: `L(κγ') = conj λ(γ') · 3pκ` for every `γ'` (root number `+1`).

The proof: `LocM` (periodic + multiplicative, no witness hypothesis) gives the substitution
`L(gh) = conj λ(g) L(h)` for units `g` (`dftW_unitM`) and `L(γ) = 0` from a unit `ν ≡ 1` along `γ`
with `λ(ν) ∈ {ω, ω², −1}` (`dftW_zeroM`); `L(1) = 0` and `L(γ₀) = 3pκ` at `γ₀ = (1 + 6p) + 4pω`
(`≡ 1 mod p`, `≡ κ mod 3`) by the CRT (`p`-part `= p` as for `p ≡ 5`, `3`-part a kernel check), and
`L(κ) = L(γ₀)` through the unit `γ₁ = γ₀/κ` with `λ(γ₁) = 1` (`χ_p(γ₁)² = χ_p(γ₁²) = 1`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.QG (bsum bsum_respects md_eq md_dvd md_lt nat_cancel bsum_smul esum_mulM
  esum_constZ tau_alg)
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. Transforms of periodic multiplicative functions -/

/-- Periodic mod `q`, multiplicative, `λ(1) = 1` (no witness hypothesis). -/
structure LocM (q : ℕ) (lam : ZW → ZW) : Prop where
  cong : ∀ z z' : ZW, WDvd q (z - z') → lam z = lam z'
  mul : ∀ z w : ZW, lam (z * w) = lam z * lam w
  one : lam 1 = 1

/-- `−X ≈ X`, `ωX ≈ X` or `ω²X ≈ X` forces `X ≈ 0`. -/
theorem fixW_zeroK {X : Cx} {u : ZW} (hu : u = uW 2 ∨ u = uW 4 ∨ u = uW 3) (h : Eqv (ofW u * X) X) :
    Eqv X (ofR (R.ofQ 0)) := by
  rcases hu with hu | hu | hu
  · exact fixW_zero (Or.inl hu) h
  · exact fixW_zero (Or.inr hu) h
  · subst hu
    have hw : Eqv (ofW (uW 3) * X) (-X) := by
      show Eqv ((ofZ (-1) + ofZ 0 * Wc) * X) (-X)
      refine eqv_trans (mul_respects (add_respects (eqv_trans (ofZ_negE 1) (neg_respects ofZ_one))
        (mul_respects (eqv_symm ofZ_zero) (eqv_refl _))) (eqv_refl _)) ?_
      exact CE.eqv [X, Wc] (e1 := .mul (.add (.neg (.const 1)) (.mul (.const 0) (.var 1))) (.var 0))
        (e2 := .neg (.var 0)) (fun v => by cering2) (fun v => by cering2)
    have hz : Eqv (-X) X := eqv_trans (eqv_symm hw) h
    refine nat_cancel 1 ?_
    refine eqv_trans (CE.eqv [X] (e1 := .mul (.const (ofInt ((1 + 1 : ℕ) : ℤ))) (.var 0))
      (e2 := .add (.var 0) (.neg (.neg (.var 0)))) (fun v => by cering2) (fun v => by cering2)) ?_
    refine eqv_trans (add_respects (eqv_refl _) (neg_respects hz)) ?_
    exact CE.eqv [X] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
      (fun v => by cering2) (fun v => by cering2)

section LocM

variable {P : ℕ} {lam : ZW → ZW} (H : LocM (P + 1) lam)
include H

theorem dftW_congrM {g g' : ZW} (h : WDvd (P + 1 : ℕ) (g - g')) : Eqv (dftW P lam g) (dftW P lam g') :=
  bsum_respects fun x _ y _ => mul_respects (eqv_refl _) (phW_congr (by
    have := wdvd_mul_left (⟨x, y⟩ : ZW) h
    rw [mul_sub] at this
    obtain ⟨_, h2⟩ := wdvd_iff.mp this
    rwa [ZW.im_sub] at h2))

/-- **The substitution `β ↦ μβ`**: `L(γ) = λ(μ) L(μγ)` for a unit `μ` mod `q`. -/
theorem dftW_subM {μ ν : ZW} (h : WDvd (P + 1 : ℕ) (μ * ν - 1)) (g : ZW) :
    Eqv (dftW P lam g) (ofW (lam μ) * dftW P lam (μ * g)) := by
  have hq : 0 < P + 1 := Nat.succ_pos P
  refine eqv_trans (eqv_symm (bsumW_mul hq (fun β => ofW (lam β) * phW P (β * g)) h)) (eqv_trans ?_ (bsum_smul _ _ _))
  refine bsum_respects fun x _ y _ => ?_
  have hd := mdW_dvd hq (μ * ⟨x, y⟩)
  have hl : lam (mdW (P + 1) (μ * ⟨x, y⟩)) = lam μ * lam ⟨x, y⟩ := by
    rw [H.cong _ (μ * ⟨x, y⟩) hd, H.mul]
  beta_reduce
  rw [hl]
  refine eqv_trans (mul_respects (ofW_mul _ _) (phW_congr ?_)) (Cx.mul_assoc _ _ _)
  have := wdvd_mul_right' g hd
  rw [sub_mul] at this
  obtain ⟨_, h2⟩ := wdvd_iff.mp this
  rw [ZW.im_sub] at h2
  rwa [show (⟨x, y⟩ : ZW) * (μ * g) = μ * ⟨x, y⟩ * g by ring]

theorem lam_invM {g w : ZW} (hw : WDvd (P + 1 : ℕ) (g * w - 1)) {k : ℕ} (hk : k < 6) (hg : lam g = uW k) :
    lam w = cjW (lam g) := by
  have e : lam g * lam w = 1 := by rw [← H.mul, H.cong _ 1 hw, H.one]
  rw [hg] at e ⊢
  have e2 : cjW (uW k) * (uW k * lam w) = cjW (uW k) := by rw [e, _root_.mul_one]
  rwa [← _root_.mul_assoc, _root_.mul_comm (cjW (uW k)), uW_inv_fin k hk, _root_.one_mul] at e2

/-- **`L(gh) = conj λ(g) L(h)`** for a unit `g` mod `q`. -/
theorem dftW_unitM {g w : ZW} (hw : WDvd (P + 1 : ℕ) (g * w - 1)) {k : ℕ} (hk : k < 6) (hg : lam g = uW k)
    (h : ZW) : Eqv (dftW P lam (g * h)) (ofW (cjW (lam g)) * dftW P lam h) := by
  have hw' : WDvd (P + 1 : ℕ) (w * g - 1) := by rw [_root_.mul_comm]; exact hw
  refine eqv_trans (dftW_subM H hw' (g * h)) (mul_respects (ofW_eq (lam_invM H hw hk hg)) (dftW_congrM H ?_))
  rw [show w * (g * h) - h = (w * g - 1) * h by ring]
  exact wdvd_mul_right' _ hw'

/-- **`L(γ) = 0`** from a unit `ν ≡ 1` along `γ` with `λ(ν) ∈ {ω, ω², −1}`. -/
theorem dftW_zeroM {g ν w : ZW} (hνw : WDvd (P + 1 : ℕ) (ν * w - 1)) (hνg : WDvd (P + 1 : ℕ) ((ν - 1) * g))
    (hν : lam ν = uW 2 ∨ lam ν = uW 4 ∨ lam ν = uW 3) : Eqv (dftW P lam g) (ofR (R.ofQ 0)) := by
  have hs := dftW_subM H hνw g
  have hc : Eqv (dftW P lam (ν * g)) (dftW P lam g) := dftW_congrM H (by
    rw [show ν * g - g = (ν - 1) * g by ring]; exact hνg)
  have hu : lam ν = uW 2 ∨ lam ν = uW 4 ∨ lam ν = uW 3 := hν
  exact fixW_zeroK hu (eqv_symm (eqv_trans hs (mul_respects (eqv_refl _) hc)))

end LocM

/-! ## 2. `χ_p` on units and `η` for `p ≡ 2 (mod 9)` -/

/-- `η` as a function of `kP` (`= (−1)^k`, `0` at `k = 6`). -/
def etaF2 (k : ℕ) : ZW := cjW (uW ((4 * k) % 6)) * uW k

theorem etaF2_mul : ∀ a, a < 7 → ∀ b, b < 7 → etaF2 (kcomb a b) = etaF2 a * etaF2 b := by decide +kernel

theorem uW4_pow : ∀ k, k < 6 → uW 4 ^ k = uW ((4 * k) % 6) := by decide +kernel

theorem uW_sq_one : ∀ k, k < 7 → (k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6) → uW k * uW k = 1 → k = 0 := by decide +kernel

section P2

variable {p : ℕ} (hp : IsPrime p) (hp9 : p % 9 = 2) (h2 : p ≠ 2)
include hp hp9 h2

theorem p3K : p % 3 = 2 := by omega

theorem p_ge11 : 11 ≤ p := by omega

theorem chiI_powK (z : ZW) : ∀ k : ℕ, chiI p (z ^ k) = chiI p z ^ k
  | 0 => by
    rw [pow_zero, pow_zero, show (1 : ZW) = ((1 : ℤ) : ZW) by rfl]
    exact chiI_int hp (p3K hp hp9 h2) (fun h => by have := Int.le_of_dvd (by decide) h; have := p_ge11 hp hp9 h2; omega)
  | k + 1 => by rw [pow_succ, pow_succ, chiI_mul hp (p3K hp hp9 h2), chiI_powK z k]

theorem e9_pK : e9 (p : ℤ) = 1 := by
  unfold e9
  rw [if_neg (by omega), if_pos (by omega)]

/-- **`χ_p(uW k) = uW (4k)`** for `p ≡ 2 (mod 9)`. -/
theorem chiI_uWkK {k : ℕ} (hk : k < 6) : chiI p (uW k) = uW ((4 * k) % 6) := by
  have h1 : chiI p (uW 1) = uW 4 := by rw [chiI_uW1 hp (p3K hp hp9 h2), e9_pK hp hp9 h2]; rfl
  rw [uW_pow1 k hk, chiI_powK hp hp9 h2, h1, uW4_pow k hk]

theorem chiI_zeroK : chiI p 0 = 0 := chiI_dvd hp (p3K hp hp9 h2) (wdvd_zero _)

theorem etaC_eqK (z : ZW) : etaC p z = etaF2 (kP z) := by
  unfold etaC etaF2
  rcases Nat.lt_or_ge (kP z) 6 with h | h
  · rw [chiI_uWkK hp hp9 h2 h]
  · have h6 : kP z = 6 := by have := kP_lt7 z; omega
    rw [h6, show uW 6 = 0 from rfl, chiI_zeroK hp hp9 h2, MulZeroClass.mul_zero, MulZeroClass.mul_zero]

theorem etaC_mulK (z w : ZW) : etaC p (z * w) = etaC p z * etaC p w := by
  rw [etaC_eqK hp hp9 h2, etaC_eqK hp hp9 h2, etaC_eqK hp hp9 h2, kP_mul]
  exact etaF2_mul _ (kP_lt7 z) _ (kP_lt7 w)

/-- **`λ` is multiplicative.** -/
theorem lamC_mulK (z w : ZW) : lamC p (z * w) = lamC p z * lamC p w := by
  rw [lamC_eq hp (p3K hp hp9 h2), lamC_eq hp (p3K hp hp9 h2), lamC_eq hp (p3K hp hp9 h2), etaC_mulK hp hp9 h2,
    chiI_mul hp (p3K hp hp9 h2), cjW_mul]
  ring

theorem lamC_oneK : lamC p 1 = 1 := by
  rw [lamC_eq hp (p3K hp hp9 h2), etaC_eqK hp hp9 h2, show kP 1 = 0 by decide,
    show (1 : ZW) = ((1 : ℤ) : ZW) by rfl,
    chiI_int hp (p3K hp hp9 h2) (fun h => by have := Int.le_of_dvd (by decide) h; have := p_ge11 hp hp9 h2; omega)]
  decide

theorem lamC_eqvK {z z' : ZW} (h : WDvd ((p * 3 : ℕ) : ℤ) (z - z')) : lamC p z = lamC p z' :=
  lamC_congr hp (p3K hp hp9 h2) (by obtain ⟨w, hw⟩ := h; exact ⟨w, by rw [hw]; push_cast; ring⟩)

theorem lamC_locM : LocM (p * 3) (lamC p) where
  cong _ _ h := lamC_eqvK hp hp9 h2 h
  mul := lamC_mulK hp hp9 h2
  one := lamC_oneK hp hp9 h2

theorem chiI_ne_zeroK {z : ZW} (hz : ¬ WDvd p z) : chiI p z ≠ 0 := by
  obtain ⟨hk, -⟩ := chiKI_spec hp (p3K hp hp9 h2) hz
  unfold chiI
  rcases hk with h | h | h <;> rw [h] <;> decide

theorem lamC_zero_casesK {g : ZW} (h : lamC p g = 0) : kP g = 6 ∨ WDvd p g := by
  rcases Nat.lt_or_ge (kP g) 6 with hk | hk
  · refine Or.inr ?_
    unfold lamC at h
    rcases zw_mul_eq_zero h with h1 | h1
    · have h2' : chiI p (uW (kP g) * g) = 0 := by
        have := congrArg cjW h1; rwa [cjW_cjW] at this
      rcases wdvd_dec hp (p3K hp hp9 h2) (uW (kP g) * g) with hd | hd
      · have := wdvd_mul_left (cjW (uW (kP g))) hd
        rwa [← _root_.mul_assoc, _root_.mul_comm (cjW _), uW_inv_fin _ hk, _root_.one_mul] at this
      · exact absurd h2' (chiI_ne_zeroK hp hp9 h2 hd)
    · exact absurd h1 (uW_ne_zero _ hk)
  · exact Or.inl (by have := kP_lt7 g; omega)

theorem p_dvd_three_falseK : ¬ (p : ℤ) ∣ 3 := fun h => by
  have := Int.le_of_dvd (by decide) h; have := p_ge11 hp hp9 h2; omega

theorem dvd_p3K {X : ℤ} (h3 : (3 : ℤ) ∣ X) (hp' : (p : ℤ) ∣ X) : (((p * 3 : ℕ) : ℤ)) ∣ X := by
  obtain ⟨c, hc⟩ := h3
  rw [hc] at hp'
  rcases zdvd_mul hp _ _ hp' with h | ⟨d, hd⟩
  · exact absurd h (p_dvd_three_falseK hp hp9 h2)
  · exact ⟨d, by rw [hc, hd]; push_cast; ring⟩

theorem lamC_invK {z : ZW} (hz : lamC p z ≠ 0) : ∃ w : ZW, WDvd ((p * 3 : ℕ) : ℤ) (z * w - 1) := by
  have hp3 := p3K hp hp9 h2
  have hk : kP z < 6 := by
    rcases Nat.lt_or_ge (kP z) 6 with h | h
    · exact h
    · exfalso; apply hz
      unfold lamC; rw [show kP z = 6 by have := kP_lt7 z; omega, show uW 6 = 0 from rfl, MulZeroClass.mul_zero]
  have hnd : ¬ WDvd p z := fun hd => hz (by
    unfold lamC
    rw [chiI_dvd hp hp3 (wdvd_mul_left _ hd), show cjW 0 = 0 from rfl, MulZeroClass.zero_mul])
  have hN3 : nW z % 3 = 1 := by
    have hpr := kP_spec hk
    have : nW (uW (kP z) * z) % 3 = 1 := prim_norm hpr.1 hpr.2
    rwa [nW_mul, uW_norm _ hk, _root_.one_mul] at this
  have hNp : ¬ (p : ℤ) ∣ nW z := fun h => hnd (inert_dvd_norm hp hp3 h)
  have hN0 := nW_nonneg z
  have hn : (((nW z).toNat : ℕ) : ℤ) = nW z := Int.toNat_of_nonneg hN0
  have ht1 := invp_mul hp (nW z).toNat (by rw [hn]; exact hNp)
  rw [hn] at ht1
  generalize ((invp p (nW z).toNat : ℕ) : ℤ) = t1 at ht1
  refine ⟨cjW z * (((1 + (t1 - 1) * (p + 1) : ℤ)) : ZW), ?_⟩
  have e : z * (cjW z * (((1 + (t1 - 1) * (p + 1) : ℤ)) : ZW)) - 1 =
      ((nW z * (1 + (t1 - 1) * (p + 1)) - 1 : ℤ) : ZW) := by
    rw [← _root_.mul_assoc, mul_cjW]; push_cast; ring
  rw [e]
  refine wdvd_intCast (dvd_p3K hp hp9 h2 ?_ ?_)
  · obtain ⟨a, ha⟩ : (3 : ℤ) ∣ nW z - 1 := ⟨nW z / 3, by omega⟩
    obtain ⟨b, hb⟩ : (3 : ℤ) ∣ (p : ℤ) + 1 := ⟨((p : ℤ) + 1) / 3, by omega⟩
    exact ⟨a + nW z * (t1 - 1) * b, by linear_combination ha + nW z * (t1 - 1) * hb⟩
  · obtain ⟨c, hc⟩ := ht1
    exact ⟨c + nW z * (t1 - 1), by linear_combination hc⟩

/-- `λ(g) ≠ 0` gives the substitution `L(gh) = conj λ(g) L(h)`. -/
theorem dftW_unitK {P : ℕ} (hP : P + 1 = p * 3) {g : ZW} (hg : lamC p g ≠ 0) (h : ZW) :
    Eqv (dftW P (lamC p) (g * h)) (ofW (cjW (lamC p g)) * dftW P (lamC p) h) := by
  have H : LocM (P + 1) (lamC p) := by rw [hP]; exact lamC_locM hp hp9 h2
  obtain ⟨w, hw⟩ := lamC_invK hp hp9 h2 hg
  obtain ⟨k, hk⟩ := lamC_isU p g
  have hk6 : k < 6 := by
    rcases Nat.lt_or_ge k 6 with h' | h'
    · exact h'
    · exact absurd (by rw [hk, uW_big k h']) hg
  exact dftW_unitM H (by rw [hP]; exact hw) hk6 hk h

/-- **`L(γ) = 0` for `p ∣ γ`** (witness `ν = −p + (1 + p)ω`, `≡ ω mod p`, `≡ 1 mod 3`, `λ(ν) = ω²`). -/
theorem dftW_pdvdK {P : ℕ} (hP : P + 1 = p * 3) {g : ZW} (hd : WDvd p g) :
    Eqv (dftW P (lamC p) g) (ofR (R.ofQ 0)) := by
  have hp3 := p3K hp hp9 h2
  have H : LocM (P + 1) (lamC p) := by rw [hP]; exact lamC_locM hp hp9 h2
  obtain ⟨m, hm⟩ : (3 : ℤ) ∣ (p : ℤ) + 1 := ⟨((p : ℤ) + 1) / 3, by omega⟩
  refine dftW_zeroM H (ν := ⟨-p, 1 + p⟩) (w := ⟨-p, 1 + p⟩ * ⟨-p, 1 + p⟩) ?_ ?_ (Or.inr (Or.inl ?_))
  · rw [hP]
    refine ⟨⟨2 + 3 * p + (p : ℤ) * p, 1 + 3 * p + 2 * (p * p)⟩, ?_⟩
    refine ZW.ext ?_ ?_ <;> simp only [ZW.re_sub, ZW.im_sub, ZW.re_mul, ZW.im_mul, ZW.re_one, ZW.im_one,
      re_natCast, im_natCast, re_intCast, im_intCast] <;> push_cast <;> ring
  · rw [hP]
    obtain ⟨c, hc⟩ := hd
    refine ⟨(m : ZW) * ((⟨-1, 1⟩ : ZW) * c), ?_⟩
    have e : ((⟨-p, 1 + p⟩ : ZW) - 1) = (((p : ℤ) + 1 : ℤ) : ZW) * ⟨-1, 1⟩ := by
      refine ZW.ext ?_ ?_ <;> simp only [ZW.re_sub, ZW.im_sub, ZW.re_mul, ZW.im_mul, ZW.re_one, ZW.im_one,
        re_intCast, im_intCast] <;> ring
    rw [e, hc, hm]; push_cast; ring
  · rw [lamC_eq hp hp3, etaC_eqK hp hp9 h2]
    have hk : kP ⟨-p, 1 + p⟩ = kP ⟨1, 0⟩ := kP_congr (by show (-(p : ℤ)) % 3 = (1 : ℤ) % 3; omega)
      (by show (1 + (p : ℤ)) % 3 = (0 : ℤ) % 3; omega)
    have hc : chiI p ⟨-p, 1 + p⟩ = chiI p (uW 2) := chiI_congr hp hp3 ⟨⟨-1, 1⟩, by
      refine ZW.ext ?_ ?_ <;> simp only [uW, ZW.re_sub, ZW.im_sub, ZW.re_mul, ZW.im_mul,
        re_natCast, im_natCast, re_intCast, im_intCast] <;> ring⟩
    rw [hk, hc, chiI_uWkK hp hp9 h2 (by decide)]
    decide

/-- **`L(γ) = 0` for `3 ∣ γ`** (witness `ν = 1 + 2p`, `≡ 1 mod p`, `≡ −1 mod 3`, `λ(ν) = −1`). -/
theorem dftW_3dvdK {P : ℕ} (hP : P + 1 = p * 3) {g : ZW} (hd : WDvd 3 g) :
    Eqv (dftW P (lamC p) g) (ofR (R.ofQ 0)) := by
  have hp3 := p3K hp hp9 h2
  have H : LocM (P + 1) (lamC p) := by rw [hP]; exact lamC_locM hp hp9 h2
  obtain ⟨m, hm⟩ : (3 : ℤ) ∣ (p : ℤ) + 1 := ⟨((p : ℤ) + 1) / 3, by omega⟩
  refine dftW_zeroM H (ν := (((1 + 2 * p : ℤ)) : ZW)) (w := (((1 + 2 * p : ℤ)) : ZW)) ?_ ?_ (Or.inr (Or.inr ?_))
  · rw [hP]
    refine ⟨((4 * m : ℤ) : ZW), ?_⟩
    have e : (((1 + 2 * p : ℤ)) : ZW) * (((1 + 2 * p : ℤ)) : ZW) - 1 = (((4 * p * ((p : ℤ) + 1)) : ℤ) : ZW) := by
      push_cast; ring
    rw [e, hm]; push_cast; ring
  · rw [hP]
    obtain ⟨c, hc⟩ := hd
    refine ⟨((2 : ℤ) : ZW) * c, ?_⟩
    rw [hc]; push_cast; ring
  · rw [lamC_eq hp hp3, etaC_eqK hp hp9 h2]
    have hk : kP (((1 + 2 * p : ℤ)) : ZW) = kP ⟨2, 0⟩ := kP_congr
      (by show (1 + 2 * (p : ℤ)) % 3 = (2 : ℤ) % 3; omega) (by show (0 : ℤ) % 3 = (0 : ℤ) % 3; rfl)
    rw [hk, chiI_int hp hp3 (fun h => by
      obtain ⟨c, hc⟩ := h
      have h11 := p_ge11 hp hp9 h2
      rcases Int.lt_or_le c 1 with h' | h'
      · have : c ≤ 0 := by omega
        have : (p : ℤ) * c ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) this
        omega
      · rcases Int.lt_or_le c 3 with h'' | h''
        · have : c = 1 ∨ c = 2 := by omega
          rcases this with rfl | rfl <;> omega
        · have : (p : ℤ) * 3 ≤ (p : ℤ) * c := Int.mul_le_mul_of_nonneg_left h'' (by omega)
          omega)]
    decide

end P2

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.lamC_mulK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.lamC_mulK

/-- info: 'TDLean.Millennium.BSD.SX.CS.dftW_unitK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.dftW_unitK

/-- info: 'TDLean.Millennium.BSD.SX.CS.dftW_pdvdK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.dftW_pdvdK

/-- info: 'TDLean.Millennium.BSD.SX.CS.dftW_3dvdK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.dftW_3dvdK
