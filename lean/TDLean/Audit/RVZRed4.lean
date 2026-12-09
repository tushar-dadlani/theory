/-
  TDLean.Audit.RVZRed4 -- **route T, (H) ⇒ (R) ⇒ (T), piece 4: ζ-addition and the main reduction**
  (Classical, Audit only).

  * `sq2_odd`: odd periodic functions on `(ℤ/N)²` sum to `0`;
  * `sum_chiE` (**(R) ⇒ (T)**): for `χ` even, periodic mod `p`, `0` at `0`, `Σ χ = 0`, and `3 ∤ p`,
    `Σ_{y mod p} χ(y) E₁*(1/3 + y/p) = -½ ℘'(1/3) Σ_y χ(y)/(℘(y/p) − ℘(1/3))`;
  * **`red_main`**: for a weight `λ` (`WeightH (p·3) λ`) with `conj λ(p + 3y) = χ(y)`:
    `Σ_{a,b<3p} (λ(a+bω)).re · Re E₁*((a+bω)/3p) = Re( 3ω/(ω̄ − ω) · ℘'(1/3) · Σ_{c,d<p} χ(c,d)/(℘((c+dω)/p) − ℘(1/3)) )`.
-/
import TDLean.Audit.RVZRed3

open ComplexConjugate Finset

noncomputable section

namespace RVZRed

open PeriodPair TDLean.Millennium.BSD.SX

set_option linter.unusedSectionVars false

/-! ## Linearity of `sq2` -/

theorem sq2_add {N : ℕ} (f g : ℤ → ℤ → ℂ) : sq2 N (fun a b => f a b + g a b) = sq2 N f + sq2 N g := by
  unfold sq2; simp only [Finset.sum_add_distrib]

theorem sq2_sub {N : ℕ} (f g : ℤ → ℤ → ℂ) : sq2 N (fun a b => f a b - g a b) = sq2 N f - sq2 N g := by
  unfold sq2; simp only [Finset.sum_sub_distrib]

theorem sq2_mul_left {N : ℕ} (k : ℂ) (f : ℤ → ℤ → ℂ) : sq2 N (fun a b => k * f a b) = k * sq2 N f := by
  unfold sq2; simp only [Finset.mul_sum]

theorem sq2_neg {N : ℕ} (f : ℤ → ℤ → ℂ) : sq2 N (fun a b => -f a b) = -sq2 N f := by
  unfold sq2; simp only [Finset.sum_neg_distrib]

/-- **Odd periodic functions sum to `0`.** -/
theorem sq2_odd {N : ℕ} (hN : 0 < N) (h : ℤ → ℤ → ℂ) (hper : Per2 N h)
    (hodd : ∀ a b, h (-a) (-b) = -h a b) : sq2 N h = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have key := sq2_lin n h hper (-1) 0 0 (-1) 0 0 (-1) 0 0 (-1) (by simp) (by simp) (by simp) (by simp)
  have e : sq2 (n + 1) (fun a b => h (-1 * a + 0 * b + 0) (0 * a + -1 * b + 0)) = -sq2 (n + 1) h := by
    rw [← sq2_neg]
    refine sq2_ext fun a b => ?_
    rw [show -1 * a + 0 * b + 0 = -a by ring, show 0 * a + -1 * b + 0 = -b by ring, hodd]
  rw [e] at key
  have : (2 : ℂ) * sq2 (n + 1) h = 0 := by linear_combination -key
  simpa using this

/-! ## (R) ⇒ (T): ζ-addition and oddness -/

/-- **The torsion form**: `Σ_y χ(y) E₁*(1/3 + y/p) = -½ ℘'(1/3) Σ_y χ(y)/(℘(y/p) − ℘(1/3))`. -/
theorem sum_chiE {p : ℕ} (hp0 : 0 < p) (hp3 : ¬ (3 : ℤ) ∣ p) (χ : ℤ → ℤ → ℂ) (hχper : Per2 p χ)
    (hχeven : ∀ c d, χ (-c) (-d) = χ c d) (hχ0 : ∀ c d, (p : ℤ) ∣ c → (p : ℤ) ∣ d → χ c d = 0)
    (hχsum : sq2 p χ = 0) :
    sq2 p (fun c d => χ c d * E1h (1 / 3 + zC c d / p)) =
      -(1 / 2) * hexPair.derivWeierstrassP (1 / 3) *
        sq2 p (fun c d => χ c d / (hexPair.weierstrassP (zC c d / p) - hexPair.weierstrassP (1 / 3))) := by
  have pt : ∀ c d : ℤ, χ c d * E1h (1 / 3 + zC c d / p) =
      (E1h (1 / 3) * χ c d + χ c d * E1h (zC c d / p)) +
      (hexPair.derivWeierstrassP (1 / 3) * (-(1 / 2)) * (χ c d / (hexPair.weierstrassP (zC c d / p) - hexPair.weierstrassP (1 / 3))) -
       (1 / 2) * (χ c d * hexPair.derivWeierstrassP (zC c d / p) / (hexPair.weierstrassP (1 / 3) - hexPair.weierstrassP (zC c d / p)))) :=
    fun c d => by
      by_cases hcd : (p : ℤ) ∣ c ∧ (p : ℤ) ∣ d
      · rw [hχ0 c d hcd.1 hcd.2]; ring
      · rw [E1h_third_add hp0 hp3 hcd]
        have hne := sub_ne_zero.2 (wp_third_ne hp0 hp3 hcd)
        generalize hexPair.weierstrassP (zC c d / p) = W at *
        generalize hexPair.weierstrassP (1 / 3) = W3 at *
        have hne' : W - W3 ≠ 0 := fun h => hne (by linear_combination -h)
        field_simp
        ring
  rw [sq2_ext pt, sq2_add, sq2_add, sq2_sub, sq2_mul_left, sq2_mul_left, sq2_mul_left, hχsum]
  have h1 : sq2 p (fun c d => χ c d * E1h (zC c d / p)) = 0 := by
    refine sq2_odd hp0 _ (fun c d => ?_) (fun c d => ?_)
    · rw [← hχper c d]
      by_cases h0 : χ c d = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [E1h_emod hp0 (fun h => h0 (hχ0 c d h.1 h.2))]
    · rw [hχeven, show zC (-c) (-d) / p = -(zC c d / p) by simp only [zC]; push_cast; ring, E1h_neg]
      ring
  have h2 : sq2 p (fun c d => χ c d * hexPair.derivWeierstrassP (zC c d / p) /
      (hexPair.weierstrassP (1 / 3) - hexPair.weierstrassP (zC c d / p))) = 0 := by
    refine sq2_odd hp0 _ (fun c d => ?_) (fun c d => ?_)
    · rw [← hχper c d, wp_emod hp0, dwp_emod hp0]
    · rw [hχeven, show zC (-c) (-d) / p = -(zC c d / p) by simp only [zC]; push_cast; ring,
        hexPair.weierstrassP_neg, hexPair.derivWeierstrassP_neg]
      ring
  rw [h1, h2]
  ring

/-! ## The main reduction -/

theorem re_sum_sq2 (N : ℕ) (f : ℤ → ℤ → ℂ) :
    (sq2 N f).re = ∑ a ∈ range N, ∑ b ∈ range N, (f a b).re := by
  unfold sq2; rw [Complex.re_sum]; simp only [Complex.re_sum]

/-- **(H) ⇒ (R) ⇒ (T) for an abstract weight.** -/
theorem red_main {p : ℕ} (hp : p % 3 = 1) {lam : ZW → ZW} (H : WeightH (p * 3) lam) (χ : ℤ → ℤ → ℂ)
    (hprim : ∀ c d : ℤ, conj (toCW (lam ⟨p + 3 * c, 3 * d⟩)) = χ c d)
    (hχper : Per2 p χ) (hχeven : ∀ c d, χ (-c) (-d) = χ c d)
    (hχ0 : ∀ c d, (p : ℤ) ∣ c → (p : ℤ) ∣ d → χ c d = 0) (hχsum : sq2 p χ = 0) :
    ∑ a ∈ range (p * 3), ∑ b ∈ range (p * 3),
        ((lam ⟨a, b⟩).re : ℝ) * (E1h (zC a b / ((p * 3 : ℕ) : ℂ))).re =
      (3 * omegaHex / (conj omegaHex - omegaHex) * hexPair.derivWeierstrassP (1 / 3) *
        sq2 p (fun c d => χ c d / (hexPair.weierstrassP (zC c d / p) - hexPair.weierstrassP (1 / 3)))).re := by
  have hp0 : 0 < p := by omega
  have hQ : 0 < p * 3 := by omega
  have h3 : (3 : ℤ) ∣ ((p * 3 : ℕ) : ℤ) := ⟨p, by push_cast; ring⟩
  have hp3 : ¬ (3 : ℤ) ∣ (p : ℤ) := fun ⟨k, hk⟩ => by omega
  set E : ℤ → ℤ → ℂ := fun a b => E1h (zC a b / ((p * 3 : ℕ) : ℂ)) with hE
  -- real part of a complex sum
  have hre : ∑ a ∈ range (p * 3), ∑ b ∈ range (p * 3), ((lam ⟨a, b⟩).re : ℝ) * (E a b).re =
      (sq2 (p * 3) (fun a b => ((lam ⟨a, b⟩).re : ℂ) * E a b)).re := by
    rw [re_sum_sq2]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp [Complex.mul_re]
  change ∑ a ∈ range (p * 3), ∑ b ∈ range (p * 3), ((lam ⟨a, b⟩).re : ℝ) * (E a b).re = _
  rw [hre]
  congr 1
  -- step A
  have hA : ∀ a b : ℤ, ((lam ⟨a, b⟩).re : ℂ) * E a b = (conj omegaHex * (toCW (lam ⟨a, b⟩) * E a b) -
      omegaHex * (conj (toCW (lam ⟨a, b⟩)) * E a b)) / (conj omegaHex - omegaHex) := fun a b => by
    have r := re_formula (lam ⟨a, b⟩)
    field_simp [conj_omega_sub_ne]
    linear_combination (E a b) * r
  rw [sq2_ext hA]
  have hdiv : ∀ (f : ℤ → ℤ → ℂ), sq2 (p * 3) (fun a b => f a b / (conj omegaHex - omegaHex)) =
      sq2 (p * 3) f / (conj omegaHex - omegaHex) := fun f => by
    unfold sq2; simp only [Finset.sum_div]
  rw [hdiv, sq2_sub, sq2_mul_left, sq2_mul_left, sum_vE' hQ h3 H, sum_cvE hQ h3 H]
  -- step C': the primary classes
  have hGper : Per2 (p * 3) (fun a b => conj (toCW (lam ⟨a, b⟩)) * E1h (zC a b / ((p * 3 : ℕ) : ℂ))) :=
    per_lamE hQ h3 H (fun z => conj (toCW z)) (by simp [toCW_zero])
  rw [sq2_prim p hp _ hGper]
  have hC : ∀ c d : ℤ, conj (toCW (lam ⟨p + 3 * c, 3 * d⟩)) * E1h (zC (p + 3 * c) (3 * d) / ((p * 3 : ℕ) : ℂ)) =
      χ c d * E1h (1 / 3 + zC c d / p) := fun c d => by
    rw [hprim, third_add_div hp0 hp3, Nat.mul_comm 3 p]
  rw [sq2_ext hC, sum_chiE hp0 hp3 χ hχper hχeven hχ0 hχsum]
  field_simp [conj_omega_sub_ne]
  ring

end RVZRed
