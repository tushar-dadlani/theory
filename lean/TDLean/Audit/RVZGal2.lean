/-
  TDLean.Audit.RVZGal2 -- **route T, T3: `σ(T³) = T³` for the torsion character sum, generically**
  (Classical, Audit only).

  Setting of `RVZGal1` (`F` a field of characteristic `0`, `p = 2m + 1`, `Q : ℤ × ℤ →+ E₁(F)` with kernel `pℤ²`
  and `Q(ωx) = [w] Q(x)`, `w² + w + 1 = 0`), plus `c : ℤ × ℤ → F` satisfying `IsChi p c`: `p`-periodic,
  multiplicative for the `ℤ[ω]` product, `1` on `ℤ` prime to `p`, `0` when `p ∣ N(x)`, a cube root of `1`
  otherwise.  For

    `Tgen p Q c = Σ_{x ∈ [0,p)² ∖ 0} c(x) / (X(Q x) − 12)`

  every ring automorphism `σ` of `F` has `σ(T) = c(ρ)²·T` (`ρ` from `gal_action`), hence
  `σ(T³) = T³` (`Tgen_cube_fixed`).
-/
import TDLean.Audit.RVZGal1

open Polynomial WeierstrassCurve

noncomputable section

set_option linter.unusedSectionVars false

namespace TDLean.Audit.RVZGal

variable {F : Type*} [Field F] [DecidableEq F] [CharZero F]

/-- Hypotheses on the character `c` (values in `F`). -/
structure IsChi (p : ℕ) (c : ℤ × ℤ → F) : Prop where
  per : ∀ x y : ℤ × ℤ, (p : ℤ) ∣ x.1 - y.1 → (p : ℤ) ∣ x.2 - y.2 → c x = c y
  mul : ∀ x y, c (omul x y) = c x * c y
  triv : ∀ t : ℤ, ¬ (p : ℤ) ∣ t → c (t, 0) = 1
  zero : ∀ x, (p : ℤ) ∣ onrm x → c x = 0
  cube : ∀ x, ¬ (p : ℤ) ∣ onrm x → c x ^ 3 = 1

/-- The torsion character sum `Σ_{x ≠ 0 mod p} c(x) / (X(Q x) − 12)`. -/
def Tgen (p : ℕ) (Q : ℤ × ℤ →+ Pt F) (c : ℤ × ℤ → F) : F :=
  ∑ x ∈ Sset p, c x / (xc (Q x) - 12)

variable {p : ℕ} {c : ℤ × ℤ → F} {w : F}

omit [DecidableEq F] in
lemma IsChi.vals (hc : IsChi p c) (hw : w ^ 2 + w + 1 = 0) (x : ℤ × ℤ) :
    c x = 0 ∨ c x = 1 ∨ c x = w ∨ c x = w ^ 2 := by
  by_cases h : (p : ℤ) ∣ onrm x
  · exact Or.inl (hc.zero x h)
  · have h3 := hc.cube x h
    have : (c x - 1) * ((c x - w) * (c x - w ^ 2)) = 0 := by
      linear_combination h3 + (c x - 1) * (w - 1 - c x) * hw
    rcases mul_eq_zero.1 this with h1 | h1
    · exact Or.inr (Or.inl (by linear_combination h1))
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inr (Or.inr (Or.inl (by linear_combination h2)))
    · exact Or.inr (Or.inr (Or.inr (by linear_combination h2)))

omit [DecidableEq F] in
lemma IsChi.sigma_fix (hc : IsChi p c) (hw : w ^ 2 + w + 1 = 0) (σ : F ≃+* F) (hσ : σ w = w)
    (x : ℤ × ℤ) : σ (c x) = c x := by
  rcases hc.vals hw x with h | h | h | h <;> rw [h] <;> simp [hσ]

omit [DecidableEq F] in
lemma IsChi.sigma_conj (hc : IsChi p c) (hw : w ^ 2 + w + 1 = 0) (σ : F ≃+* F) (hσ : σ w = w ^ 2)
    (x : ℤ × ℤ) : σ (c x) = c (oconj x) := by
  have hw3 := cube_of_w hw
  by_cases hd : (p : ℤ) ∣ onrm x
  · rw [hc.zero x hd, hc.zero _ (by rwa [onrm_oconj]), map_zero]
  · have h3 := hc.cube x hd
    have hn : c x * c (oconj x) = 1 := by
      rw [← hc.mul, omul_oconj, hc.triv _ hd]
    have hcc : c (oconj x) = c x ^ 2 := by
      linear_combination c x ^ 2 * hn - c (oconj x) * h3
    rw [hcc]
    rcases hc.vals hw x with h | h | h | h <;> rw [h]
    · simp
    · simp
    · rw [hσ]
    · rw [map_pow, hσ]

omit [DecidableEq F] [CharZero F] in
/-- Reindexing a finite sum along an injective self-map. -/
lemma sum_reindex {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α) (hf : ∀ x ∈ S, f x ∈ S)
    (hinj : Set.InjOn f S) (g : α → F) : ∑ x ∈ S, g (f x) = ∑ x ∈ S, g x := by
  have h1 : S.image f = S := Finset.eq_of_subset_of_card_le
    (by intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy; exact hf x hx)
    (by rw [Finset.card_image_of_injOn hinj])
  rw [← Finset.sum_image (fun x hx y hy h ↦ hinj hx hy h), h1]

variable (Q : ℤ × ℤ →+ Pt F)

/-- The core computation, for a "twist" `τ` (`τ = id` or `τ = conj`). -/
lemma Tgen_core (hker : ∀ x, Q x = 0 ↔ (p : ℤ) ∣ x.1 ∧ (p : ℤ) ∣ x.2) (hp : 0 < p)
    (hc : IsChi p c) (σ : F ≃+* F) (τ : ℤ × ℤ → ℤ × ℤ) (ρ : ℤ × ℤ)
    (hA : ∀ x, pmap (σ : F →+* F) (Q x) = Q (omul (τ x) ρ)) (hB : ∀ x, σ (c x) = c (τ x)) :
    σ (Tgen p Q c ^ 3) = Tgen p Q c ^ 3 := by
  set f : ℤ × ℤ → ℤ × ℤ := fun x ↦ red p (omul (τ x) ρ) with hfdef
  have hQf : ∀ x, Q (f x) = pmap (σ : F →+* F) (Q x) := by
    intro x; rw [hfdef, Q_red Q hker, hA]
  have hf : ∀ x ∈ Sset p, f x ∈ Sset p := by
    intro x hx
    apply red_mem_Sset Q hker hp
    rw [← hA]
    intro h0
    apply Q_ne_zero_of_mem Q hker hx
    apply pmap_injective (σ : F →+* F)
    rw [h0, map_zero]
  have hinj : Set.InjOn f (Sset p) := by
    intro x hx y hy hxy
    apply eq_of_Q_eq Q hker hx hy
    apply pmap_injective (σ : F →+* F)
    rw [← hQf, ← hQf, hxy]
  have hcf : ∀ x, c (f x) = c (τ x) * c ρ := by
    intro x
    rw [hfdef]
    simp only
    rw [hc.per (red p _) (omul (τ x) ρ) (dvd_sub_emod _ _) (dvd_sub_emod _ _), hc.mul]
  have hσT : σ (Tgen p Q c) = ∑ x ∈ Sset p, c (τ x) / (xc (Q (f x)) - 12) := by
    rw [Tgen, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_div₀, map_sub, hB, hQf, xc_pmap, map_ofNat]
    rfl
  have hT : Tgen p Q c = ∑ x ∈ Sset p, c (f x) / (xc (Q (f x)) - 12) :=
    (sum_reindex (Sset p) f hf hinj (fun y ↦ c y / (xc (Q y) - 12))).symm
  by_cases hρ : c ρ = 0
  · have : Tgen p Q c = 0 := by
      rw [hT]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [hcf, hρ, mul_zero, zero_div]
    rw [this]; simp
  · have hρ3 : c ρ ^ 3 = 1 := by
      apply hc.cube
      intro hd; exact hρ (hc.zero ρ hd)
    have key : σ (Tgen p Q c) = c ρ ^ 2 * Tgen p Q c := by
      rw [hσT, hT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hcf, mul_div_assoc']
      congr 1
      linear_combination (-(c (τ x))) * hρ3
    rw [map_pow, key, mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hρ3, one_pow,
      one_mul]

/-- **T3, generic form.** Every ring automorphism of `F` fixes `Tgen³`. -/
theorem Tgen_cube_fixed (m : ℕ) (hpm : p = 2 * m + 1)
    (hker : ∀ x, Q x = 0 ↔ (p : ℤ) ∣ x.1 ∧ (p : ℤ) ∣ x.2) (hw : w ^ 2 + w + 1 = 0)
    (hQω : ∀ x, Q (omulω x) = omegaPt w (Q x)) (hc : IsChi p c) (σ : F ≃+* F) :
    σ (Tgen p Q c ^ 3) = Tgen p Q c ^ 3 := by
  have hp : 0 < p := by omega
  obtain ⟨ρ, h | h⟩ := gal_action Q m hpm hker hw hQω σ
  · exact Tgen_core Q hker hp hc σ id ρ h.2 (hc.sigma_fix hw σ h.1)
  · exact Tgen_core Q hker hp hc σ oconj ρ h.2 (hc.sigma_conj hw σ h.1)

end TDLean.Audit.RVZGal

/-! Axioms. -/
#print axioms TDLean.Audit.RVZGal.Tgen_cube_fixed
