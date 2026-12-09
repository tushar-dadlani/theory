import TDLean.Audit.RVZDivPolyHomog
import TDLean.Audit.RVZEdsBridge

/-!
# RVZ T4c, part 2: the `ξ`-model of `E₁` over `ℤ[∛3]` and the transformation of `preΨₙ`

Let `K` be a field and `s ∈ K` with `s³ = 3`; put `u = 2s²` (so `u² = 12s = 4·3^{4/3}`, `u³ = 72`).
The change of variables `X = 12 + u²ξ`, `Y = −36 + u³η` takes `E₁ : Y² = X³ − 432` to

  `Wm s : η² − η = ξ³ + s²ξ² + sξ`   (`a₁ = 0, a₂ = s², a₃ = −1, a₄ = s, a₆ = 0`),

with `(12, −36) ↦ (0, 0)`. Main results:

* `sigma_ψ`: under the substitution `σ`, `u·σ(ψₙ^{E₁}) = u^{n²}·ψₙ^{Wm}` (homogeneity of `normEDS`);
* `preΨ_comp_odd`: for odd `n`, `u·preΨₙ^{E₁}(12 + u²ξ) = u^{n²}·preΨₙ^{Wm}(ξ)` as polynomials in `ξ`
  (via the coordinate ring of `Wm s`, where `ψₙ ≡ C preΨₙ` for odd `n`).

The ring identities behind `σ(ψ₂)`, `Ψ₃`, `preΨ₄` and the Weierstrass polynomial were checked by exact
polynomial division by `s³ − 3` (`idA`–`idD`). Classical (Audit tier).
-/

open Polynomial WeierstrassCurve

open scoped Polynomial.Bivariate

namespace TDLean.Audit.RVZT4c

section Identities

variable {R : Type*} [CommRing R] (s x y : R) (hs : s ^ 3 = 3)
include hs

lemma idA : 2 * ((2 * s ^ 2) ^ 3 * y - 36) = (2 * s ^ 2) ^ 3 * (2 * y - 1) := by
  linear_combination ((8) * s ^ 3 + (24)) * hs

lemma idB : 3 * (12 + (2 * s ^ 2) ^ 2 * x) ^ 4 - 5184 * (12 + (2 * s ^ 2) ^ 2 * x) =
    (2 * s ^ 2) ^ 8 * (3 * x ^ 4 + 4 * s ^ 2 * x ^ 3 + 6 * s * x ^ 2 + 3 * x) := by
  linear_combination ((-1024) * s ^ 15 * x ^ 3 + (-1536) * s ^ 14 * x ^ 2 + (-768) * s ^ 13 * x + (-3072) * s ^ 12 * x ^ 3 + (-4608) * s ^ 11 * x ^ 2 + (-2304) * s ^ 10 * x + (-13824) * s ^ 8 * x ^ 2 + (-6912) * s ^ 7 * x + (-20736) * s ^ 4 * x) * hs

lemma idC : 2 * (12 + (2 * s ^ 2) ^ 2 * x) ^ 6 - 17280 * (12 + (2 * s ^ 2) ^ 2 * x) ^ 3 - 2985984 =
    (2 * s ^ 2) ^ 12 *
      (2 * x ^ 6 + 4 * s ^ 2 * x ^ 5 + 10 * s * x ^ 4 + 10 * x ^ 3 - 2 * s * x - 1) := by
  linear_combination ((-16384) * s ^ 23 * x ^ 5 + (-40960) * s ^ 22 * x ^ 4 + (8192) * s ^ 22 * x + (-40960) * s ^ 21 * x ^ 3 + (4096) * s ^ 21 + (-49152) * s ^ 20 * x ^ 5 + (-122880) * s ^ 19 * x ^ 4 + (24576) * s ^ 19 * x + (-122880) * s ^ 18 * x ^ 3 + (12288) * s ^ 18 + (-368640) * s ^ 16 * x ^ 4 + (73728) * s ^ 16 * x + (-368640) * s ^ 15 * x ^ 3 + (36864) * s ^ 15 + (221184) * s ^ 13 * x + (-1105920) * s ^ 12 * x ^ 3 + (110592) * s ^ 12 + (663552) * s ^ 10 * x + (331776) * s ^ 9 + (1990656) * s ^ 7 * x + (995328) * s ^ 6 + (5971968) * s ^ 4 * x + (2985984) * s ^ 3 + (8957952)) * hs

lemma idD : ((2 * s ^ 2) ^ 3 * y - 36) ^ 2 - (12 + (2 * s ^ 2) ^ 2 * x) ^ 3 + 432 =
    (2 * s ^ 2) ^ 6 * (y ^ 2 - y - x ^ 3 - s ^ 2 * x ^ 2 - s * x) := by
  linear_combination ((64) * s ^ 11 * x ^ 2 + (64) * s ^ 10 * x + (64) * s ^ 9 * y + (192) * s ^ 8 * x ^ 2 + (192) * s ^ 7 * x + (192) * s ^ 6 * y + (576) * s ^ 4 * x) * hs

end Identities

variable {K : Type*} [Field K] (s : K)

/-- `u = 2s²`. -/
noncomputable def uu : K := 2 * s ^ 2

/-- The `ξ`-model `η² − η = ξ³ + s²ξ² + sξ`. -/
def Wm : WeierstrassCurve K := ⟨0, s ^ 2, -1, s, 0⟩

/-- `E₁` over `K`. -/
noncomputable abbrev E1K (K : Type*) [Field K] : WeierstrassCurve K := RVZEdsBridge.E1.baseChange K

/-- `p(X) ↦ p(12 + u²X)`. -/
noncomputable def τ : K[X] →+* K[X] := compRingHom (C 12 + C (uu s ^ 2) * X)

/-- `p(X, Y) ↦ p(12 + u²X, u³Y − 36)`. -/
noncomputable def σ : K[X][Y] →+* K[X][Y] :=
  eval₂RingHom ((C : K[X] →+* K[X][Y]).comp (τ s)) (C (C (uu s ^ 3)) * Y - C (C 36))

lemma τ_apply (p : K[X]) : τ s p = p.comp (C 12 + C (uu s ^ 2) * X) := rfl

lemma eval_τ (p : K[X]) (ξ : K) : (τ s p).eval ξ = p.eval (12 + uu s ^ 2 * ξ) := by
  simp [τ_apply, eval_comp]

lemma σ_C (p : K[X]) : σ s (C p) = C (τ s p) := by
  simp [σ]

lemma σ_Y : σ s Y = C (C (uu s ^ 3)) * Y - C (C 36) := by
  simp [σ]

lemma σ_CC (a : K) : σ s (C (C a)) = C (C a) := by
  simp [σ, τ_apply]

variable [CharZero K] {s} (hs : s ^ 3 = 3)
include hs

omit hs in
lemma E1K_a' : (E1K K).a₁ = 0 ∧ (E1K K).a₂ = 0 ∧ (E1K K).a₃ = 0 ∧ (E1K K).a₄ = 0 ∧
    (E1K K).a₆ = -432 := by
  simp [RVZEdsBridge.E1]

lemma F_a : σ s (E1K K).ψ₂ = C (C (uu s)) ^ 3 * (Wm s).ψ₂ := by
  obtain ⟨h1, -, h3, -, -⟩ := E1K_a' (K := K)
  simp only [ψ₂, Affine.polynomialY, h1, h3, map_zero, zero_mul, zero_add, map_add, map_mul,
    σ_CC, σ_Y]
  simp only [Wm, uu, map_mul, map_pow, map_ofNat, map_zero, zero_mul, zero_add, map_neg, map_one]
  linear_combination idA (C (C s)) Y (by rw [← map_pow, ← map_pow, hs, map_ofNat, map_ofNat])

lemma F_b : τ s (E1K K).Ψ₃ = C (uu s) ^ 8 * (Wm s).Ψ₃ := by
  have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  apply Polynomial.funext
  intro ξ
  obtain ⟨h1, h2, h3, h4, h6⟩ := E1K_a' (K := K)
  rw [eval_τ, eval_mul, eval_pow, eval_C]
  simp only [Ψ₃, b₂, b₄, b₆, b₈, h1, h2, h3, h4, h6, Wm, eval_add, eval_mul, eval_pow, eval_C,
    eval_X, eval_ofNat, uu]
  linear_combination idB s ξ hs

lemma F_c : τ s (E1K K).preΨ₄ = C (uu s) ^ 12 * (Wm s).preΨ₄ := by
  have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  apply Polynomial.funext
  intro ξ
  obtain ⟨h1, h2, h3, h4, h6⟩ := E1K_a' (K := K)
  rw [eval_τ, eval_mul, eval_pow, eval_C]
  simp only [preΨ₄, b₂, b₄, b₆, b₈, h1, h2, h3, h4, h6, Wm, eval_add, eval_mul, eval_pow, eval_C,
    eval_X, eval_ofNat, uu]
  linear_combination idC s ξ hs

lemma F_d : σ s (E1K K).toAffine.polynomial = C (C (uu s)) ^ 6 * (Wm s).toAffine.polynomial := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := E1K_a' (K := K)
  simp only [Affine.polynomial, h1, h2, h3, h4, h6, map_zero, zero_mul, zero_add, add_zero,
    map_add, map_mul, map_sub, map_pow, σ_C, σ_Y, τ_apply, X_comp, C_comp, pow_comp, add_comp,
    mul_comp]
  try simp only [Wm, uu, map_mul, map_pow, map_ofNat, map_zero, zero_mul, zero_add, map_neg,
    map_one, map_add, map_sub]
  linear_combination idD (C (C s)) (C X) Y (by rw [← map_pow, ← map_pow, hs, map_ofNat, map_ofNat])

/-- **Transformation of `ψₙ`.** `u·σ(ψₙ^{E₁}) = u^{n²}·ψₙ^{Wm}`. -/
theorem sigma_ψ (n : ℤ) :
    C (C (uu s)) * σ s ((E1K K).ψ n) = C (C (uu s)) ^ (n.natAbs ^ 2) * (Wm s).ψ n := by
  have hb : σ s (C (E1K K).Ψ₃) = C (C (uu s)) ^ 8 * C (Wm s).Ψ₃ := by
    rw [σ_C, F_b hs, map_mul, map_pow]
  have hd : σ s (C (E1K K).preΨ₄) = C (C (uu s)) ^ 12 * C (Wm s).preΨ₄ := by
    rw [σ_C, F_c hs, map_mul, map_pow]
  simp only [WeierstrassCurve.ψ]
  rw [map_normEDS_hc, F_a hs, hb, hd, TDLean.Audit.RVZDivPolyHomog.normEDS_homog]

/-- `σ` descends to the coordinate rings. -/
lemma sigma_mk {p q : K[X][Y]}
    (h : Affine.CoordinateRing.mk (E1K K) p = Affine.CoordinateRing.mk (E1K K) q) :
    Affine.CoordinateRing.mk (Wm s) (σ s p) = Affine.CoordinateRing.mk (Wm s) (σ s q) := by
  rw [Affine.CoordinateRing.mk, AdjoinRoot.mk_eq_mk] at h ⊢
  obtain ⟨r, hr⟩ := h
  refine ⟨C (C (uu s)) ^ 6 * σ s r, ?_⟩
  rw [← map_sub, hr, map_mul, F_d hs]
  ring

omit hs in
lemma mk_C_odd (W : WeierstrassCurve K) (m : ℕ) :
    Affine.CoordinateRing.mk W (W.ψ ((2 * m + 1 : ℕ) : ℤ)) =
      Affine.CoordinateRing.mk W (C (W.preΨ ((2 * m + 1 : ℕ) : ℤ))) := by
  rw [Affine.CoordinateRing.mk_ψ, Ψ_ofNat, preΨ_ofNat, if_neg (Nat.not_even_two_mul_add_one m),
    mul_one]

omit hs in
lemma algebraMap_eq_mk (W : WeierstrassCurve K) (p : K[X]) :
    algebraMap K[X] W.toAffine.CoordinateRing p = Affine.CoordinateRing.mk W (C p) := rfl

/-- **Key lemma (polynomial form).** For odd `n`: `u·preΨₙ^{E₁}(12 + u²ξ) = u^{n²}·preΨₙ^{Wm}(ξ)`. -/
theorem preΨ_comp_odd (m : ℕ) :
    C (uu s) * τ s ((E1K K).preΨ ((2 * m + 1 : ℕ) : ℤ)) =
      C (uu s) ^ ((2 * m + 1) ^ 2) * (Wm s).preΨ ((2 * m + 1 : ℕ) : ℤ) := by
  apply WeierstrassCurve.Affine.CoordinateRing.algebraMap_poly_injective (W' := (Wm s).toAffine)
  rw [algebraMap_eq_mk, algebraMap_eq_mk]
  set n : ℤ := ((2 * m + 1 : ℕ) : ℤ) with hn
  have hN : n.natAbs ^ 2 = (2 * m + 1) ^ 2 := by rw [hn, Int.natAbs_natCast]
  calc Affine.CoordinateRing.mk (Wm s) (C (C (uu s) * τ s ((E1K K).preΨ n)))
      = Affine.CoordinateRing.mk (Wm s) (C (C (uu s))) *
          Affine.CoordinateRing.mk (Wm s) (σ s (C ((E1K K).preΨ n))) := by
        rw [σ_C, ← map_mul, map_mul C]
    _ = Affine.CoordinateRing.mk (Wm s) (C (C (uu s))) *
          Affine.CoordinateRing.mk (Wm s) (σ s ((E1K K).ψ n)) := by
        rw [sigma_mk hs (mk_C_odd _ m).symm]
    _ = Affine.CoordinateRing.mk (Wm s) (C (C (uu s)) ^ (n.natAbs ^ 2) * (Wm s).ψ n) := by
        rw [← map_mul, sigma_ψ hs]
    _ = Affine.CoordinateRing.mk (Wm s) (C (C (uu s)) ^ (n.natAbs ^ 2)) *
          Affine.CoordinateRing.mk (Wm s) (C ((Wm s).preΨ n)) := by
        rw [map_mul, mk_C_odd]
    _ = _ := by rw [← map_mul, hN, ← map_pow C, ← map_mul C]

/-- **Key lemma (evaluated).** -/
theorem preΨ_eval_odd (m : ℕ) (ξ : K) :
    uu s * ((E1K K).preΨ ((2 * m + 1 : ℕ) : ℤ)).eval (12 + uu s ^ 2 * ξ) =
      uu s ^ ((2 * m + 1) ^ 2) * ((Wm s).preΨ ((2 * m + 1 : ℕ) : ℤ)).eval ξ := by
  have h := congrArg (eval ξ) (preΨ_comp_odd hs m)
  simpa only [eval_mul, eval_C, eval_pow, eval_τ] using h

end TDLean.Audit.RVZT4c

/-! Axioms. -/
#print axioms TDLean.Audit.RVZT4c.preΨ_eval_odd
