/-
  TDLean.Spectral.WalshSampling

  ORACLE: spectral-theory/WalshSampling.v

  WHAT IS PROVED. On `P3 = 𝔽₂³` with the Walsh–Hadamard transform `WH` of
  `WalshHadamard`, for the subgroup `H = {c2 = false}` (`|H| = 4`) and its annihilator
  `H⊥ = {c0 = c1 = false}` (`|H⊥| = 2`):
  * `WH_comb`: `WH 1_H = 4 · 1_{H⊥}`;
  * `poisson_summation`: `2 · ∑_{x ∈ H} f x = ∑_{y ∈ H⊥} WH f y` for every `f : P3 → ℤ`;
  * `bandlimited_reconstruction`: if `WH f` vanishes on `{c2 = true}`, then
    `f x = f (proj x)` (`proj` zeroes `c2`), so `f` is determined by its values on `H`.

  MATHLIB IDENTIFICATIONS. `sumH f = ∑ x ∈ H, f x` and `sumHperp g = ∑ y ∈ H⊥, g y` as
  `Finset.univ.filter` sums (`sumH_eq_finset`, `sumHperp_eq_finset`); `WH` is
  `WalshHadamard.hadamard *ᵥ ·` (`WalshHadamard.WH_eq_mulVec`).

  FINDINGS. All statements are true as stated. The hypothesis of
  `bandlimited_reconstruction` is also necessary (`bandlimited_iff`): `f` is
  `proj`-invariant iff `WH f` vanishes on `{c2 = true}`. Nothing here concerns ζ; the
  "bridge" to the theta functional equation / Perron formula in the Coq header is prose.

  AXIOMS: `[propext, Classical.choice, Quot.sound]` or fewer.
-/
import TDLean.Spectral.WalshHadamard

namespace TDLean.Spectral.WalshSampling

open TDLean.Spectral.WalshHadamard

/-- ORACLE: spectral-theory/WalshSampling.v : proj. -/
def proj (x : P3) : P3 := ⟨x.c0, x.c1, false⟩

/-- ORACLE: spectral-theory/WalshSampling.v : indH. -/
def indH : Signal := fun x => if x.c2 then 0 else 1

/-- ORACLE: spectral-theory/WalshSampling.v : indHperp. -/
def indHperp : Signal := fun y => if y.c0 || y.c1 then 0 else 1

/-- ORACLE: spectral-theory/WalshSampling.v : sumH. -/
def sumH (f : Signal) : ℤ := (allP.map fun x => indH x * f x).sum

/-- ORACLE: spectral-theory/WalshSampling.v : sumHperp. -/
def sumHperp (g : Signal) : ℤ := (allP.map fun y => indHperp y * g y).sum

theorem sumH_eq_finset (f : Signal) :
    sumH f = ∑ x ∈ Finset.univ.filter (fun x : P3 => x.c2 = false), f x := by
  rw [Finset.sum_filter, sumH, ← sum_univ_eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases h : x.c2 <;> simp [indH, h]

theorem sumHperp_eq_finset (g : Signal) :
    sumHperp g = ∑ y ∈ Finset.univ.filter (fun y : P3 => y.c0 = false ∧ y.c1 = false), g y := by
  rw [Finset.sum_filter, sumHperp, ← sum_univ_eq]
  refine Finset.sum_congr rfl fun y _ => ?_
  cases h0 : y.c0 <;> cases h1 : y.c1 <;> simp [indHperp, h0, h1]

/-- ORACLE: spectral-theory/WalshSampling.v : WH_comb. -/
theorem WH_comb (y : P3) : WH indH y = 4 * indHperp y := by
  rcases y with ⟨_ | _, _ | _, _ | _⟩ <;> decide

/-- ORACLE: spectral-theory/WalshSampling.v : poisson_summation. -/
theorem poisson_summation (f : Signal) : 2 * sumH f = sumHperp (WH f) := by
  simp [sumH, sumHperp, WH, indH, indHperp, allP, chi, dot, signb]; ring

/-- ORACLE: spectral-theory/WalshSampling.v : dot_proj. -/
theorem dot_proj (z x : P3) (hz : z.c2 = false) : dot z x = dot z (proj x) := by
  rcases z with ⟨z0, z1, z2⟩; cases hz; simp [dot, proj]

/-- ORACLE: spectral-theory/WalshSampling.v : chi_proj. -/
theorem chi_proj (z x : P3) (hz : z.c2 = false) : chi z x = chi z (proj x) := by
  rw [chi, dot_proj z x hz]; rfl

/-- ORACLE: spectral-theory/WalshSampling.v : WH_proj. -/
theorem WH_proj (g : Signal) (x : P3) (hbl : ∀ z, z.c2 = true → g z = 0) :
    WH g x = WH g (proj x) := by
  simp only [WH]
  congr 1
  refine List.map_congr_left fun z _ => ?_
  cases h : z.c2
  · rw [chi_proj z x h]
  · rw [hbl z h]; ring

/-- ORACLE: spectral-theory/WalshSampling.v : bandlimited_reconstruction. -/
theorem bandlimited_reconstruction (f : Signal) (hbl : ∀ y, y.c2 = true → WH f y = 0)
    (x : P3) : f x = f (proj x) := by
  have h8 : 8 * f x = 8 * f (proj x) := by
    rw [← WH_involution f x, WH_proj (WH f) x hbl, WH_involution f (proj x)]
  omega

/-- The band-limit is also necessary: `f ∘ proj = f` iff `WH f` vanishes on `{c2 = true}`. -/
theorem bandlimited_iff (f : Signal) :
    (∀ y, y.c2 = true → WH f y = 0) ↔ ∀ x, f x = f (proj x) := by
  refine ⟨bandlimited_reconstruction f, fun h y hy => ?_⟩
  rcases y with ⟨y0, y1, y2⟩
  cases hy
  have h1 := h ⟨false, false, true⟩
  have h2 := h ⟨false, true, true⟩
  have h3 := h ⟨true, false, true⟩
  have h4 := h ⟨true, true, true⟩
  simp only [proj] at h1 h2 h3 h4
  cases y0 <;> cases y1 <;> simp [WH, allP, chi, dot, signb] <;> omega

end TDLean.Spectral.WalshSampling
