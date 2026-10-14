/-
  TDLean.Spectral.SpectralPrism

  ORACLE: spectral-theory/SpectralPrism.v

  What is transcribed. `Vec3`, `Vec2` are records of naturals; `prism (a,b,c) = (a,b)`;
  `xb` is XOR on `{0,1}` (and `0` on any other input); seven named "Fano points" are the
  seven nonzero bit-vectors; `in_prism_kernel` / `on_critical_line` test the first two bits
  for `(0,0)` / `(1,1)`.

  All 28 Coq results are transcribed; every one is a finite check (`rfl`/`decide`) except
  `prism_linear` (definitional) and `v2_total` (case split).

  Mathlib identification. `prismLin : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2)`, the
  coordinate projection `LinearMap.funLeft _ _ Fin.castSucc`, with
    * `toVec2_prism`: `prism` is `prismLin` on bit-vectors, and `xb_eq_add`: `xb` is `+` in
      `ZMod 2` on bits (so `prism_linear` is `map_add`);
    * `prismLin_surjective` (the honest `prism_surjective`);
    * `prismLin_ker`: `ker prismLin = span {e₂}`, so the only nonzero kernel vector is
      `e₂ = F_in` (`prismLin_ker_nonzero`, the honest `kernel_is_F_in`);
    * `fiber_card_nonzero`, `fiber_card_zero`: every nonzero `w` has exactly 2 nonzero
      preimages, `0` has 1 — the "1 + 2 + 2 + 2 = 7" band count, for structural reasons
      (`|ker| = 2`).

  Findings. The file proves nothing about the Riemann hypothesis or any operator spectrum.
  "Critical line" is the label of the corner `(1,1)` of `𝔽₂²`; "the prism forces RH" is
  prose. `prism_self_adjoint` (`prism (Map ⊕ I_out) = ZERO`) is linearity applied to two
  vectors with equal image — a map `𝔽₂³ → 𝔽₂²` between different spaces has no adjoint
  to equal; the name is a misnomer. `xb` is not XOR outside `{0,1}` (`xb 2 0 = 0`);
  `prism_linear` holds anyway since it is definitional.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Module.Submodule.Ker

namespace TDLean.Spectral.SpectralPrism

structure Vec3 where
  b1 : ℕ
  b2 : ℕ
  b3 : ℕ
  deriving DecidableEq

structure Vec2 where
  s1 : ℕ
  s2 : ℕ
  deriving DecidableEq

def prism (v : Vec3) : Vec2 := ⟨v.b1, v.b2⟩

def xb : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | 1, 0 => 1
  | 0, 1 => 1
  | _, _ => 0

def v3_xor (u v : Vec3) : Vec3 := ⟨xb u.b1 v.b1, xb u.b2 v.b2, xb u.b3 v.b3⟩
def v2_xor (u v : Vec2) : Vec2 := ⟨xb u.s1 v.s1, xb u.s2 v.s2⟩

/-- ORACLE: spectral-theory/SpectralPrism.v : prism_linear. Definitional. -/
theorem prism_linear (u v : Vec3) : prism (v3_xor u v) = v2_xor (prism u) (prism v) := rfl

def ZERO : Vec2 := ⟨0, 0⟩
def REAL : Vec2 := ⟨1, 0⟩
def IMAG : Vec2 := ⟨0, 1⟩
def DIAG : Vec2 := ⟨1, 1⟩

/-- ORACLE: spectral-theory/SpectralPrism.v : v2_total. -/
theorem v2_total (v : Vec2) (h : (v.s1 = 0 ∨ v.s1 = 1) ∧ (v.s2 = 0 ∨ v.s2 = 1)) :
    v = ZERO ∨ v = REAL ∨ v = IMAG ∨ v = DIAG := by
  obtain ⟨s1, s2⟩ := v
  obtain ⟨h1 | h1, h2 | h2⟩ := h <;> simp_all [ZERO, REAL, IMAG, DIAG]

def FP1 : Vec3 := ⟨1, 0, 0⟩
def FP2 : Vec3 := ⟨0, 1, 0⟩
def FP3 : Vec3 := ⟨0, 0, 1⟩
def FP4 : Vec3 := ⟨1, 1, 1⟩
def FP5 : Vec3 := ⟨1, 1, 0⟩
def FP6 : Vec3 := ⟨0, 1, 1⟩
def FP7 : Vec3 := ⟨1, 0, 1⟩

/-- ORACLE: spectral-theory/SpectralPrism.v : spectrum_I_in. -/
theorem spectrum_I_in : prism FP1 = REAL := rfl
/-- ORACLE: spectral-theory/SpectralPrism.v : spectrum_N_in. -/
theorem spectrum_N_in : prism FP2 = IMAG := rfl
/-- ORACLE: spectral-theory/SpectralPrism.v : spectrum_F_in. -/
theorem spectrum_F_in : prism FP3 = ZERO := rfl
/-- ORACLE: spectral-theory/SpectralPrism.v : spectrum_Map. -/
theorem spectrum_Map : prism FP4 = DIAG := rfl
/-- ORACLE: spectral-theory/SpectralPrism.v : spectrum_I_out. -/
theorem spectrum_I_out : prism FP5 = DIAG := rfl
/-- ORACLE: spectral-theory/SpectralPrism.v : spectrum_N_out. -/
theorem spectrum_N_out : prism FP6 = IMAG := rfl
/-- ORACLE: spectral-theory/SpectralPrism.v : spectrum_F_out. -/
theorem spectrum_F_out : prism FP7 = REAL := rfl

/-- ORACLE: spectral-theory/SpectralPrism.v : zero_position_unique. Finite check. -/
theorem zero_position_unique :
    prism FP3 = ZERO ∧ prism FP1 ≠ ZERO ∧ prism FP2 ≠ ZERO ∧ prism FP4 ≠ ZERO ∧
      prism FP5 ≠ ZERO ∧ prism FP6 ≠ ZERO ∧ prism FP7 ≠ ZERO := by decide

/-- ORACLE: spectral-theory/SpectralPrism.v : critical_line_occupants. -/
theorem critical_line_occupants : prism FP4 = DIAG ∧ prism FP5 = DIAG := ⟨rfl, rfl⟩
/-- ORACLE: spectral-theory/SpectralPrism.v : N_self_conjugate. Two projections agree. -/
theorem N_self_conjugate : prism FP2 = IMAG ∧ prism FP6 = IMAG := ⟨rfl, rfl⟩
/-- ORACLE: spectral-theory/SpectralPrism.v : real_axis_pair. -/
theorem real_axis_pair : prism FP1 = REAL ∧ prism FP7 = REAL := ⟨rfl, rfl⟩

def band_ZERO : List Vec3 := [FP3]
def band_REAL : List Vec3 := [FP1, FP7]
def band_IMAG : List Vec3 := [FP2, FP6]
def band_DIAG : List Vec3 := [FP4, FP5]

/-- ORACLE: spectral-theory/SpectralPrism.v : band_sizes. List lengths of literal lists. -/
theorem band_sizes :
    band_ZERO.length = 1 ∧ band_REAL.length = 2 ∧ band_IMAG.length = 2 ∧
      band_DIAG.length = 2 := ⟨rfl, rfl, rfl, rfl⟩

/-- ORACLE: spectral-theory/SpectralPrism.v : band_total. -/
theorem band_total :
    band_ZERO.length + band_REAL.length + band_IMAG.length + band_DIAG.length = 7 := rfl

/-- ORACLE: spectral-theory/SpectralPrism.v : zero_band_correct. -/
theorem zero_band_correct : ∀ p ∈ band_ZERO, prism p = ZERO := by decide

/-- ORACLE: spectral-theory/SpectralPrism.v : diag_band_correct. -/
theorem diag_band_correct : ∀ p ∈ band_DIAG, prism p = DIAG := by decide

/-- ORACLE: spectral-theory/SpectralPrism.v : prism_surjective. (Onto the four bit-corners;
  the honest statement is `prismLin_surjective`.) -/
theorem prism_surjective :
    (∃ p, prism p = ZERO) ∧ (∃ p, prism p = REAL) ∧ (∃ p, prism p = IMAG) ∧
      (∃ p, prism p = DIAG) := ⟨⟨FP3, rfl⟩, ⟨FP1, rfl⟩, ⟨FP2, rfl⟩, ⟨FP4, rfl⟩⟩

def in_prism_kernel (p : Vec3) : Bool := p.b1 == 0 && p.b2 == 0

/-- ORACLE: spectral-theory/SpectralPrism.v : kernel_is_F_in. Finite check. -/
theorem kernel_is_F_in :
    in_prism_kernel FP3 = true ∧ in_prism_kernel FP1 = false ∧ in_prism_kernel FP2 = false ∧
      in_prism_kernel FP4 = false ∧ in_prism_kernel FP5 = false ∧
      in_prism_kernel FP6 = false ∧ in_prism_kernel FP7 = false := by decide

/-- The label "critical line": first two bits are `(1,1)`. -/
def on_critical_line (p : Vec3) : Bool := p.b1 == 1 && p.b2 == 1

/-- ORACLE: spectral-theory/SpectralPrism.v : map_on_critical_line. -/
theorem map_on_critical_line : on_critical_line FP4 = true := rfl
/-- ORACLE: spectral-theory/SpectralPrism.v : I_out_on_critical_line. -/
theorem I_out_on_critical_line : on_critical_line FP5 = true := rfl

/-- ORACLE: spectral-theory/SpectralPrism.v : non_critical_points. -/
theorem non_critical_points :
    on_critical_line FP1 = false ∧ on_critical_line FP2 = false ∧
      on_critical_line FP3 = false ∧ on_critical_line FP6 = false ∧
      on_critical_line FP7 = false := by decide

def critical_fano_points : List Vec3 :=
  [FP1, FP2, FP3, FP4, FP5, FP6, FP7].filter on_critical_line

/-- ORACLE: spectral-theory/SpectralPrism.v : critical_line_has_two. -/
theorem critical_line_has_two : critical_fano_points.length = 2 := by decide

/-- ORACLE: spectral-theory/SpectralPrism.v : map_xor_Iout_is_Fin. -/
theorem map_xor_Iout_is_Fin : v3_xor FP4 FP5 = FP3 := rfl
/-- ORACLE: spectral-theory/SpectralPrism.v : prism_identifies_map_Iout. -/
theorem prism_identifies_map_Iout : prism FP4 = prism FP5 := rfl
/-- ORACLE: spectral-theory/SpectralPrism.v : prism_drops_fin. -/
theorem prism_drops_fin : prism FP3 = ZERO := rfl

/-- ORACLE: spectral-theory/SpectralPrism.v : prism_self_adjoint.
  MISNOMER: this is `prism (FP4 ⊕ FP5) = 0`, linearity applied to two vectors with the same
  image; no adjoint is involved. -/
theorem prism_self_adjoint : prism (v3_xor FP4 FP5) = ZERO := rfl

/-- ORACLE: spectral-theory/SpectralPrism.v : spectral_prism_complete. Conjunction. -/
theorem spectral_prism_complete :
    (∀ u v : Vec3, prism (v3_xor u v) = v2_xor (prism u) (prism v)) ∧
    (prism FP1 = REAL ∧ prism FP2 = IMAG ∧ prism FP3 = ZERO ∧ prism FP4 = DIAG ∧
      prism FP5 = DIAG ∧ prism FP6 = IMAG ∧ prism FP7 = REAL) ∧
    (in_prism_kernel FP3 = true ∧ in_prism_kernel FP1 = false ∧
      in_prism_kernel FP2 = false ∧ in_prism_kernel FP4 = false ∧
      in_prism_kernel FP5 = false ∧ in_prism_kernel FP6 = false ∧
      in_prism_kernel FP7 = false) ∧
    (on_critical_line FP4 = true ∧ on_critical_line FP5 = true ∧
      on_critical_line FP1 = false ∧ on_critical_line FP2 = false ∧
      on_critical_line FP3 = false ∧ on_critical_line FP6 = false ∧
      on_critical_line FP7 = false) ∧
    v3_xor FP4 FP5 = FP3 ∧ prism FP4 = prism FP5 ∧
    (∃ p1 p2 p3 p4 : Vec3, prism p1 = ZERO ∧ prism p2 = REAL ∧ prism p3 = IMAG ∧
      prism p4 = DIAG) ∧
    band_ZERO.length + band_REAL.length + band_IMAG.length + band_DIAG.length = 7 :=
  ⟨prism_linear, by decide, kernel_is_F_in, by decide, rfl, rfl,
    ⟨FP3, FP1, FP2, FP4, rfl, rfl, rfl, rfl⟩, rfl⟩

/-! ### The prism as a linear map over `𝔽₂` -/

abbrev F2 := ZMod 2

/-- The prism as the `𝔽₂`-linear coordinate projection `𝔽₂³ → 𝔽₂²`. -/
def prismLin : (Fin 3 → F2) →ₗ[F2] (Fin 2 → F2) := LinearMap.funLeft F2 F2 Fin.castSucc

def toVec3 (v : Vec3) : Fin 3 → F2 := ![(v.b1 : F2), (v.b2 : F2), (v.b3 : F2)]
def toVec2 (v : Vec2) : Fin 2 → F2 := ![(v.s1 : F2), (v.s2 : F2)]

/-- `prism` is `prismLin` under the cast to `𝔽₂`. -/
theorem toVec2_prism (v : Vec3) : toVec2 (prism v) = prismLin (toVec3 v) := by
  funext i; fin_cases i <;> rfl

/-- On bits, `xb` is addition in `𝔽₂`. -/
theorem xb_eq_add (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    ((xb a b : ℕ) : F2) = (a : F2) + (b : F2) := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  all_goals decide

theorem prismLin_apply (v : Fin 3 → F2) : prismLin v = ![v 0, v 1] := by
  funext i; fin_cases i <;> rfl

theorem prismLin_surjective : Function.Surjective prismLin :=
  LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.castSucc_injective 2)

/-- `e₂ = F_in`. -/
def e2 : Fin 3 → F2 := ![0, 0, 1]

theorem toVec3_FP3 : toVec3 FP3 = e2 := by funext i; fin_cases i <;> rfl

theorem mem_ker_iff (v : Fin 3 → F2) : v ∈ LinearMap.ker prismLin ↔ v 0 = 0 ∧ v 1 = 0 := by
  rw [LinearMap.mem_ker, prismLin_apply]
  constructor
  · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simp [h0, h1]

/-- The kernel of the prism is the line spanned by `e₂ = F_in`. -/
theorem prismLin_ker : LinearMap.ker prismLin = Submodule.span F2 {e2} := by
  ext v
  rw [mem_ker_iff, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨v 2, ?_⟩
    funext i; fin_cases i <;> simp [e2, h0, h1]
  · rintro ⟨a, rfl⟩
    simp [e2]

/-- The only nonzero kernel vector is `e₂ = F_in`. -/
theorem prismLin_ker_nonzero (v : Fin 3 → F2) (hv : v ≠ 0) (hk : prismLin v = 0) : v = e2 := by
  revert v; decide

/-- Every nonzero target has exactly two nonzero preimages. -/
theorem fiber_card_nonzero (w : Fin 2 → F2) (hw : w ≠ 0) :
    (Finset.univ.filter fun v : Fin 3 → F2 => v ≠ 0 ∧ prismLin v = w).card = 2 := by
  revert w; decide

/-- `0` has exactly one nonzero preimage (`F_in`). -/
theorem fiber_card_zero :
    (Finset.univ.filter fun v : Fin 3 → F2 => v ≠ 0 ∧ prismLin v = 0).card = 1 := by
  decide

end TDLean.Spectral.SpectralPrism
