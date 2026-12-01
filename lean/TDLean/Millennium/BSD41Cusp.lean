import TDLean.Millennium.BSD41Eichler
import TDLean.Millennium.BSD41Kappa

/-!
# Cusp values of the Eichler integral of `32a2`: `E(p/q) = κ(4p/q)·Φ` (classical)

In `x = 4τ`, `G(x) = E(x/4)` satisfies `G(x + 1) = i G(x)` and `G(−1/(2x)) = −G(x) + Φ` on `ℍ`
(`BSD41Eichler`). Following the recursion `kapO` of `BSD41Kappa` we build, for every rational
`x = p/q` on which `kapO` terminates with value `v`, a real Möbius map
`h(σ) = (Aσ + B)/(Cσ + D)` with `C ≠ 0`, `h(∞) = A/C = x`, `AD − BC > 0`, and a unit `ρ` with

  `G(h σ) = ρ G(σ) + v Φ`   for all `σ ∈ ℍ`   (`cocycle41`).

The inverse of `h` maps the vertical ray `x + it` onto a vertical ray whose height
`(AD − BC)/(C² t)` tends to `∞` as `t → 0⁺`, where `G → 0`. Hence

  **`cusp41`: `G(x + it) → v·Φ` as `t → 0⁺`**, i.e. `E(p/q + it) → κ(4p/q)·Φ`.
-/

namespace TDLean.Millennium.BSD.E41

open Complex Set Filter Topology
open scoped Real
open TDLean.Millennium.BSD.K41

/-- `ℤ[i] → ℂ`. -/
noncomputable def toCG (v : GI) : ℂ := (v.1 : ℂ) + (v.2 : ℂ) * I

lemma toCG_gmul (a b : GI) : toCG (gmul a b) = toCG a * toCG b := by
  simp only [toCG, gmul]; push_cast
  linear_combination (-(a.2 * b.2 : ℂ)) * Complex.I_sq

lemma toCG_ipow (k : ℤ) : toCG (ipow k) = I ^ k := by
  have hk : k = 4 * (k / 4) + k % 4 := (Int.mul_ediv_add_emod k 4).symm
  have h4 : I ^ (4 * (k / 4)) = 1 := by
    rw [zpow_mul]; simp [show I ^ (4 : ℤ) = 1 by norm_num [zpow_ofNat, Complex.I_pow_four]]
  have hr : I ^ k = I ^ (k % 4) := by
    conv_lhs => rw [hk]
    rw [zpow_add₀ Complex.I_ne_zero, h4, one_mul]
  rw [hr]
  have h0 : 0 ≤ k % 4 := Int.emod_nonneg k (by norm_num)
  have h3 : k % 4 < 4 := Int.emod_lt_of_pos k (by norm_num)
  unfold ipow
  generalize k % 4 = r at h0 h3 ⊢
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [toCG, zpow_ofNat, Complex.I_sq, pow_three]

lemma norm_I_zpow (k : ℤ) : ‖I ^ k‖ = 1 := by rw [norm_zpow, Complex.norm_I, one_zpow]

/-- `G(x) = E(x/4)`. -/
noncomputable def G41 (z : ℂ) : ℂ := E41 (z / 4)

lemma G41_add_one (z : ℂ) : G41 (z + 1) = I * G41 z := by
  rw [G41, G41, show (z + 1) / 4 = z / 4 + 1 / 4 by ring, E41_shift]

lemma G41_add_nat (z : ℂ) : ∀ n : ℕ, G41 (z + n) = I ^ n * G41 z
  | 0 => by simp
  | n + 1 => by
    rw [show z + ((n + 1 : ℕ) : ℂ) = (z + n) + 1 by push_cast; ring, G41_add_one, G41_add_nat z n,
      pow_succ]; ring

lemma G41_add_int (z : ℂ) (k : ℤ) : G41 (z + k) = I ^ k * G41 z := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]; exact_mod_cast G41_add_nat z n
  · have h := G41_add_nat (z - n) n
    rw [show z - (n : ℂ) + n = z by ring] at h
    rw [show z + ((-(n : ℤ) : ℤ) : ℂ) = z - n by push_cast; ring, zpow_neg, zpow_natCast, h]
    field_simp [pow_ne_zero n Complex.I_ne_zero]

lemma div4_mem {z : ℂ} (hz : z ∈ UH) : z / 4 ∈ UH := by
  show 0 < (z / 4).im
  have : 0 < z.im := hz
  simp [Complex.div_ofNat_im]; linarith

lemma G41_fricke {z : ℂ} (hz : z ∈ UH) : G41 (-1 / (2 * z)) = -G41 z + Phi41 := by
  have h := E41_fricke (div4_mem hz)
  rw [G41, G41, ← h, W]
  congr 1
  have : z ≠ 0 := ne_zero_of_UH hz
  field_simp; ring

/-- Real Möbius map `(Aσ + B)/(Cσ + D)`. -/
noncomputable def mob (A B C D : ℝ) (σ : ℂ) : ℂ := (A * σ + B) / (C * σ + D)

lemma lin_ne_zero {A B : ℝ} (hA : A ≠ 0) {σ : ℂ} (hσ : σ ∈ UH) : (A : ℂ) * σ + B ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  rcases this with h1 | h1
  · exact hA h1
  · have : 0 < σ.im := hσ; linarith

lemma mob_im (A B C D : ℝ) (σ : ℂ) :
    (mob A B C D σ).im = (A * D - B * C) * σ.im / Complex.normSq (C * σ + D) := by
  rw [mob, Complex.div_im]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
  ring

lemma mob_mem {A B C D : ℝ} (hC : C ≠ 0) (hd : 0 < A * D - B * C) {σ : ℂ} (hσ : σ ∈ UH) :
    mob A B C D σ ∈ UH := by
  show 0 < (mob A B C D σ).im
  rw [mob_im]
  have : 0 < Complex.normSq (C * σ + D) := Complex.normSq_pos.mpr (lin_ne_zero hC hσ)
  have : 0 < σ.im := hσ
  positivity

/-- The cocycle statement for the cusp `x` with value `v`. -/
def Coc (x : ℝ) (v : ℂ) : Prop :=
  ∃ A B C D : ℝ, C ≠ 0 ∧ A = C * x ∧ 0 < A * D - B * C ∧ ∃ ρ : ℂ, ‖ρ‖ = 1 ∧
    ∀ σ ∈ UH, G41 (mob A B C D σ) = ρ * G41 σ + v * Phi41

lemma rnd_spec (p q : ℤ) (hq : 0 < q) :
    let r := p - rnd p q * q; -q ≤ 2 * r ∧ 2 * r < q := by
  simp only [rnd]
  have h2q : 0 < 2 * q := by omega
  have h1 := Int.ediv_mul_le (2 * p + q) (ne_of_gt h2q)
  have h2 := Int.lt_ediv_add_one_mul_self (2 * p + q) h2q
  constructor
  · nlinarith
  · nlinarith

/-- **The cocycle lemma.** If `kapO fuel p q = some v` (`q > 0`) then `Coc (p/q) (toCG v)`. -/
theorem cocycle41 : ∀ (fuel : ℕ) (p q : ℤ) (v : GI), 0 < q → kapO fuel p q = some v →
    Coc ((p : ℝ) / q) (toCG v)
  | 0, _, _, _, _, h => by simp [kapO] at h
  | fuel + 1, p, q, v, hq, h => by
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    simp only [kapO] at h
    set k := rnd p q with hk
    by_cases hr : p - k * q = 0
    · rw [if_pos hr] at h
      cases h
      have hx : (p : ℝ) / q = k := by
        rw [div_eq_iff hqR.ne']; have : (p : ℝ) = k * q := by exact_mod_cast (by linarith : p = k * q)
        exact this
      refine ⟨2 * k, -1, 2, 0, by norm_num, by rw [hx], by norm_num, -(I ^ k), ?_, fun σ hσ => ?_⟩
      · rw [norm_neg, norm_I_zpow]
      · have hσ0 : σ ≠ 0 := ne_zero_of_UH hσ
        have e : mob (2 * k) (-1) 2 0 σ = -1 / (2 * σ) + (k : ℂ) := by
          rw [mob]; push_cast; field_simp; ring
        rw [e, G41_add_int, G41_fricke hσ, toCG_ipow]; ring
    · rw [if_neg hr] at h
      set r := p - k * q with hrdef
      obtain ⟨hr1, hr2⟩ := rnd_spec p q hq
      -- the recursive call
      have key : ∃ p' q' : ℤ, 0 < q' ∧ (p' : ℝ) / q' = -(q : ℝ) / (2 * r) ∧
          ∃ v', kapO fuel p' q' = some v' ∧ v = gmul (ipow k) (1 - v'.1, -v'.2) := by
        by_cases hpos : 0 < r
        · rw [if_pos hpos] at h
          obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp h
          refine ⟨-q, 2 * r, by omega, by push_cast; ring, v', hv', rfl⟩
        · rw [if_neg hpos] at h
          obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp h
          have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr
          refine ⟨q, -2 * r, by omega, by push_cast; field_simp, v', hv', rfl⟩
      obtain ⟨p', q', hq', hz, v', hv', rfl⟩ := key
      obtain ⟨A, B, C, D, hC, hA, hdet, ρ, hρ, hG⟩ := cocycle41 fuel p' q' v' hq' hv'
      have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr
      have hxk : (p : ℝ) / q = k + r / q := by
        rw [hrdef]; push_cast; field_simp; ring
      have hA0 : A ≠ 0 := by
        rw [hA, hz]
        exact mul_ne_zero hC (div_ne_zero (neg_ne_zero.mpr hqR.ne') (mul_ne_zero two_ne_zero hrR))
      refine ⟨2 * k * A - C, 2 * k * B - D, 2 * A, 2 * B, mul_ne_zero two_ne_zero hA0, ?_, ?_,
        -(I ^ k) * ρ, ?_, fun σ hσ => ?_⟩
      · rw [hxk, hA, hz]; field_simp; ring
      · nlinarith
      · rw [norm_mul, norm_neg, norm_I_zpow, hρ, one_mul]
      · have hm := mob_mem hC hdet hσ
        have h1 := lin_ne_zero (B := B) hA0 hσ
        have h2 := lin_ne_zero (B := D) hC hσ
        have e : mob (2 * k * A - C) (2 * k * B - D) (2 * A) (2 * B) σ =
            -1 / (2 * mob A B C D σ) + (k : ℂ) := by
          rw [mob, mob]; push_cast; field_simp; ring
        rw [e, G41_add_int, G41_fricke hm, hG σ hσ, toCG_gmul, toCG_ipow]
        simp only [toCG]; push_cast; ring

/-- **Cusp values.** If `Coc x v` then `G(x + it) → v Φ` as `t → 0⁺`. -/
theorem cusp_of_coc {x : ℝ} {v : ℂ} (h : Coc x v) :
    Tendsto (fun t : ℝ => G41 (x + I * t)) (𝓝[>] 0) (𝓝 (v * Phi41)) := by
  obtain ⟨A, B, C, D, hC, hA, hdet, ρ, hρ, hG⟩ := h
  set d := A * D - B * C
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨Y, hY⟩ := E41_small hε
  have hC2 : 0 < C ^ 2 := by positivity
  refine ⟨d / (4 * C ^ 2 * (|Y| + 1)), by positivity, fun t ht htd => ?_⟩
  have ht0 : 0 < t := ht
  rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at htd
  -- the preimage of `x + it`
  set σ : ℂ := (-(D / C) : ℝ) + I * ((d / (C ^ 2 * t) : ℝ) : ℂ) with hσdef
  have hσim : σ.im = d / (C ^ 2 * t) := by
    rw [hσdef]
    simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul, zero_add]
  have hσ : σ ∈ UH := by show 0 < σ.im; rw [hσim]; positivity
  have hdd : d = C * x * D - B * C := by simp only [d, hA]
  have hden : (C : ℂ) * σ + D = I * ((d / (C * t) : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [hσdef]; simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; field_simp; ring
    · rw [hσdef]; simp only [add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im]
      field_simp; ring
  have hden0 : (C : ℂ) * σ + D ≠ 0 := by
    rw [hden]
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
      (div_ne_zero hdet.ne' (mul_ne_zero hC ht0.ne')))
  have hmob : mob A B C D σ = x + I * t := by
    rw [mob, div_eq_iff hden0, hden]
    apply Complex.ext
    · rw [hσdef, hA, hdd]
      simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      field_simp; ring
    · rw [hσdef, hA, hdd]
      simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      field_simp; ring
  rw [dist_eq_norm, ← hmob, hG σ hσ, add_sub_cancel_right, norm_mul, hρ, one_mul]
  apply hY
  have : (σ / 4).im = σ.im / 4 := by simp [Complex.div_ofNat_im]
  rw [this, hσim]
  have hY1 : Y < |Y| + 1 := by linarith [le_abs_self Y]
  have h1 : d / (4 * C ^ 2 * (|Y| + 1)) * (4 * C ^ 2 * (|Y| + 1)) = d := by
    field_simp
  rw [div_div, lt_div_iff₀ (by positivity)]
  have hYp : 0 < |Y| + 1 := by positivity
  calc Y * (C ^ 2 * t * 4) ≤ (|Y| + 1) * (C ^ 2 * t * 4) := by
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ < d := by
        have := mul_lt_mul_of_pos_left htd (show 0 < 4 * C ^ 2 * (|Y| + 1) by positivity)
        rw [mul_div_cancel₀ _ (by positivity)] at this
        linarith

/-- **`E(p/q + it) → κ Φ`** whenever `kapO fuel p q = some v`, `q > 0`. -/
theorem cusp41 {fuel : ℕ} {p q : ℤ} {v : GI} (hq : 0 < q) (h : kapO fuel p q = some v) :
    Tendsto (fun t : ℝ => G41 ((((p : ℝ) / q : ℝ) : ℂ) + I * t)) (𝓝[>] 0) (𝓝 (toCG v * Phi41)) :=
  cusp_of_coc (cocycle41 fuel p q v hq h)

end TDLean.Millennium.BSD.E41
