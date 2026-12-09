/-
  TDLean.Audit.RVZGal5 -- **route T, T3 + T4: `5184·T_p³ ∈ ℤ`** (Classical, Audit only).

  For `u` with `u⁶ g₃(ℤ[ω]) = 1728`, odd `p` with `3 ∤ p` (prime or not), and `χ : ℤ → ℤ → ℂ` a "cubic
  character of `(ℤ[ω]/p)^*` trivial on `ℤ`, extended by `0`" (hypotheses `IsChi p`, or the unpacked form
  `isChi_of`), the shared torsion sum

    `Tp u χ p = Σ_{0 ≤ a, b < p, (a, b) ≠ 0} χ a b / (u² ℘_O((a + bω)/p) − 12)`

  satisfies

  * `Tp_cube_rat`        : `Tp³ ∈ ℚ`                                          (T3, `RVZGal4`);
  * `Tp_integral`        : `12 s · Tp` is an algebraic integer for `s³ = 3`    (T4c, `RVZT4cInt.T4c_integral`);
  * **`Tp_cube_int`**    : `∃ n : ℤ, 5184 · Tp³ = n`  (`(12s)³ = 1728·3 = 5184`);
  * `Tp_norm_bound`      : `Tp ≠ 0 → 1 ≤ 5184 ‖Tp‖³`, and `Tp_norm_ge` : `Tp ≠ 0 → 5184^{−1/3} ≤ ‖Tp‖`.

  The choice of `u` (a sixth root) does not matter here: `(12, ±36)` is a rational 3-torsion point for every
  choice, and the `X`-coordinate of the image of `1/3` is `12·ζ` for a cube root of unity `ζ` depending on `u`
  (`= 12` for the real `u² = 4/Ω₁²`; checked numerically in `scripts/explore/rvz/rvz_gal_check.py`).
-/
import TDLean.Audit.RVZGal4
import TDLean.Audit.RVZT4cInt

open Polynomial WeierstrassCurve

noncomputable section

set_option linter.unusedSectionVars false

namespace TDLean.Audit.RVZGal

open TDLean.Audit.RVZEdsBridge PeriodPair

/-- **The shared torsion sum** `T_p = Σ_{0 ≤ a, b < p, (a,b) ≠ 0} χ(a, b) / (u² ℘_O((a + bω)/p) − 12)`. -/
def Tp (u : ℂ) (χ : ℤ → ℤ → ℂ) (p : ℕ) : ℂ :=
  ∑ x ∈ Sset p, χ x.1 x.2 / (u ^ 2 * hexPair.weierstrassP ((x.1 + x.2 * omegaHex) / p) - 12)

/-! ### The unpacked character hypotheses -/

lemma per_shift {f : ℤ → ℂ} {p : ℤ} (h : ∀ a, f (a + p) = f a) (a k : ℤ) : f (a + k * p) = f a := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [show a + (k + 1) * p = a + k * p + p by ring, h, ih]
  | pred k ih =>
    rw [← ih, show a + (-(k : ℤ)) * p = a + (-(k : ℤ) - 1) * p + p by ring, h]

/-- `IsChi` from hypotheses on `χ : ℤ → ℤ → ℂ` (`χ a b = χ(a + bω)`). -/
lemma isChi_of {p : ℕ} {χ : ℤ → ℤ → ℂ}
    (hper₁ : ∀ a b, χ (a + p) b = χ a b) (hper₂ : ∀ a b, χ a (b + p) = χ a b)
    (hmul : ∀ a b c d, χ (a * c - b * d) (a * d + b * c - b * d) = χ a b * χ c d)
    (htriv : ∀ t : ℤ, ¬ (p : ℤ) ∣ t → χ t 0 = 1)
    (hzero : ∀ a b, (p : ℤ) ∣ a ^ 2 - a * b + b ^ 2 → χ a b = 0)
    (hcube : ∀ a b, ¬ (p : ℤ) ∣ a ^ 2 - a * b + b ^ 2 → χ a b ^ 3 = 1) :
    IsChi p (fun x ↦ χ x.1 x.2) where
  per x y h1 h2 := by
    obtain ⟨k, hk⟩ := h1
    obtain ⟨l, hl⟩ := h2
    have e1 : x.1 = y.1 + k * p := by linear_combination hk
    have e2 : x.2 = y.2 + l * p := by linear_combination hl
    rw [e1, e2, per_shift (f := fun a ↦ χ a (y.2 + l * p)) (fun a ↦ hper₁ a _),
      per_shift (f := fun b ↦ χ y.1 b) (fun b ↦ hper₂ _ b)]
  mul x y := hmul x.1 x.2 y.1 y.2
  triv t ht := htriv t ht
  zero x hx := hzero x.1 x.2 hx
  cube x hx := hcube x.1 x.2 hx

/-! ### `Tp` as `Tgen` -/

variable {u : ℂ} (hu : u ^ 6 * hexPair.g₃ = 1728) {p : ℕ}
include hu

lemma not_dvd_of_mem_Sset (hp : p ≠ 0) {x : ℤ × ℤ} (hx : x ∈ Sset p) :
    ¬ ((p : ℤ) ∣ x.1 ∧ (p : ℤ) ∣ x.2) := by
  rw [← QC_ker hu hp]
  exact Q_ne_zero_of_mem _ (QC_ker hu hp) hx

lemma Tp_eq_Tgen (hp : p ≠ 0) (χ : ℤ → ℤ → ℂ) :
    Tp u χ p = Tgen p (QC hu p) (fun x ↦ χ x.1 x.2) := by
  unfold Tp Tgen
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨h, e⟩ := QC_some hu hp (not_dvd_of_mem_Sset hu hp hx)
  rw [e, xc_some, zHom_apply]

/-! ### Integrality -/

theorem Tgen_integral (m : ℕ) (hpm : p = 2 * m + 1) (h3 : p % 3 ≠ 0) {c : ℤ × ℤ → ℂ}
    (hc : IsChi p c) {s : ℂ} (hs : s ^ 3 = 3) : IsIntegral ℤ (12 * s * Tgen p (QC hu p) c) := by
  have hp : p ≠ 0 := by omega
  rw [Tgen, Finset.mul_sum]
  refine IsIntegral.sum _ fun x hx ↦ ?_
  obtain ⟨h, e⟩ := QC_some hu hp (not_dvd_of_mem_Sset hu hp hx)
  have ht : ((2 * m + 1 : ℕ) : ℤ) • QC hu p x = 0 := by
    rw [← hpm]; exact psmul_Q _ (QC_ker hu hp) x
  rw [e] at ht ⊢
  rw [xc_some]
  obtain ⟨-, hint⟩ := RVZT4c.T4c_integral hs m (by rw [← hpm]; exact h3) h ht
  have hcx : IsIntegral ℤ (c x) := isIntegral_of_chi (hc.zero_or_cube x) ℤ
  have : 12 * s * (c x / (u ^ 2 * hexPair.weierstrassP (zHom p x) - 12)) =
      c x * (12 * s / (u ^ 2 * hexPair.weierstrassP (zHom p x) - 12)) := by ring
  rw [this]
  exact hcx.mul hint

/-- **T3.** `Tp³ ∈ ℚ`. -/
theorem Tp_cube_rat (hp2 : p % 2 = 1) {χ : ℤ → ℤ → ℂ} (hχ : IsChi p (fun x ↦ χ x.1 x.2)) :
    ∃ q : ℚ, Tp u χ p ^ 3 = q := by
  rw [Tp_eq_Tgen hu (by omega)]
  exact Tgen_cube_rat hu (p / 2) (by omega) hχ

/-- **T4.** `12 s · Tp` is an algebraic integer for `s³ = 3`. -/
theorem Tp_integral (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0) {χ : ℤ → ℤ → ℂ}
    (hχ : IsChi p (fun x ↦ χ x.1 x.2)) {s : ℂ} (hs : s ^ 3 = 3) :
    IsIntegral ℤ (12 * s * Tp u χ p) := by
  rw [Tp_eq_Tgen hu (by omega)]
  exact Tgen_integral hu (p / 2) (by omega) hp3 hχ hs

/-- **`5184 · T_p³ ∈ ℤ`** for odd `p`, `3 ∤ p`, and any character `χ` as in `IsChi`. -/
theorem Tp_cube_int (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0) {χ : ℤ → ℤ → ℂ}
    (hχ : IsChi p (fun x ↦ χ x.1 x.2)) : ∃ n : ℤ, 5184 * Tp u χ p ^ 3 = n := by
  obtain ⟨q, hq⟩ := Tp_cube_rat hu hp2 hχ
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (3 : ℂ) (by norm_num : 0 < 3)
  have hint := (Tp_integral hu hp2 hp3 hχ hs).pow 3
  have e : (12 * s * Tp u χ p) ^ 3 = algebraMap ℚ ℂ (5184 * q) := by
    rw [mul_pow, mul_pow, hs, hq, map_mul, map_ofNat, eq_ratCast]; ring
  rw [e, isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective,
    IsIntegrallyClosed.isIntegral_iff] at hint
  obtain ⟨n, hn⟩ := hint
  refine ⟨n, ?_⟩
  rw [hq]
  have : ((n : ℚ) : ℂ) = (n : ℂ) := by push_cast; rfl
  rw [← this, show ((n : ℚ)) = algebraMap ℤ ℚ n by simp, hn]
  push_cast; ring

/-- **Corollary.** `Tp ≠ 0 ⇒ 5184 ‖Tp‖³ ≥ 1`. -/
theorem Tp_norm_bound (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0) {χ : ℤ → ℤ → ℂ}
    (hχ : IsChi p (fun x ↦ χ x.1 x.2)) (h0 : Tp u χ p ≠ 0) : 1 ≤ 5184 * ‖Tp u χ p‖ ^ 3 := by
  obtain ⟨n, hn⟩ := Tp_cube_int hu hp2 hp3 hχ
  have hn0 : n ≠ 0 := by
    rintro rfl
    have : Tp u χ p ^ 3 = 0 := by
      have := hn; push_cast at this
      exact (mul_eq_zero.1 this).resolve_left (by norm_num)
    exact h0 (pow_eq_zero_iff (by norm_num) |>.1 this)
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
  have h2 : ‖(5184 : ℂ) * Tp u χ p ^ 3‖ = 5184 * ‖Tp u χ p‖ ^ 3 := by
    rw [norm_mul, norm_pow]; norm_num
  rw [← h2, hn, Complex.norm_intCast]
  exact h1

/-- **Corollary.** `Tp ≠ 0 ⇒ ‖Tp‖ ≥ 5184^{−1/3}`. -/
theorem Tp_norm_ge (hp2 : p % 2 = 1) (hp3 : p % 3 ≠ 0) {χ : ℤ → ℤ → ℂ}
    (hχ : IsChi p (fun x ↦ χ x.1 x.2)) (h0 : Tp u χ p ≠ 0) :
    (5184 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ ‖Tp u χ p‖ := by
  have hb := Tp_norm_bound hu hp2 hp3 hχ h0
  set a := ‖Tp u χ p‖
  have ha : 0 ≤ a := norm_nonneg _
  have h1 : (5184 : ℝ)⁻¹ ≤ a ^ 3 := by
    rw [inv_le_iff_one_le_mul₀' (by norm_num)]; linarith
  calc (5184 : ℝ) ^ (-(1 / 3 : ℝ)) = ((5184 : ℝ)⁻¹) ^ (1 / 3 : ℝ) := by
        rw [Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num)]
    _ ≤ (a ^ 3) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
    _ = a := by
        rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast ha (by norm_num)]

/-- The eight rank-2 primes of route T. -/
theorem Tp_cube_int_eight (hp : p ∈ ({19, 37, 127, 163, 271, 379, 397, 433} : Finset ℕ))
    {χ : ℤ → ℤ → ℂ} (hχ : IsChi p (fun x ↦ χ x.1 x.2)) : ∃ n : ℤ, 5184 * Tp u χ p ^ 3 = n := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  have h2 : p % 2 = 1 := by rcases hp with h | h | h | h | h | h | h | h <;> subst h <;> norm_num
  have h3 : p % 3 ≠ 0 := by rcases hp with h | h | h | h | h | h | h | h <;> subst h <;> norm_num
  exact Tp_cube_int hu h2 h3 hχ

end TDLean.Audit.RVZGal

/-! Axioms. -/
#print axioms TDLean.Audit.RVZGal.Tp_cube_rat
#print axioms TDLean.Audit.RVZGal.Tp_cube_int
#print axioms TDLean.Audit.RVZGal.Tp_norm_ge
#print axioms TDLean.Audit.RVZGal.Tp_cube_int_eight
