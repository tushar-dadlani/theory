/-
  TDLean.Spectral.CEisenstein

  ORACLE: spectral-theory/CEisenstein.v

  What is proved. On pairs `a + b ω` (`a b : ℤ`) with `emul` given by `ω² = -1 - ω`:
  the commutative-ring laws, `ω³ = 1`, `1 + ω + ω² = 0`; the norm `N = a² - ab + b²` is
  multiplicative (`enorm_mul`), `4N = (2a - b)² + 3b²`, `N ≥ 0`, `N = 0 ↔ z = 0`; the
  embedding `eimg (a + bω) = a + b·om` into `ℂ` (`om = exp (2πi/3)`, COmega) is additive and
  multiplicative, `conj om = om²`, `normSq om = 1`, and `N z = normSq (eimg z)`
  (`enorm_eq_Cnorm2`).

  Transcription. Coq's `C` is `ℂ`, `RtoC (IZR x)` is `((x : ℝ) : ℂ)`, `Cconj` is `conj`,
  `Cnorm2` is `Complex.normSq` (`ComplexField.Cnorm2_eq_normSq`). `Eis` is kept as a record.

  mathlib identification. `Eis` with `eadd`, `emul` is mathlib's quadratic algebra
  `QuadraticAlgebra ℤ (-1) (-1)` (`ω² = -1 + (-1)ω`):
  `toQA : Eis ≃+* QuadraticAlgebra ℤ (-1) (-1)`
  (`eom ↦ ω`), and `enorm` is `QuadraticAlgebra.norm` (`enorm_eq_norm`), so `enorm_mul` is
  `map_mul` of mathlib's norm. The embedding is a ring hom
  `eimgHom : QuadraticAlgebra ℤ (-1) (-1) →+* ℂ` with `eimgHom (toQA z) = eimg z`.

  Findings. All statements correct as stated. No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.COmega
import TDLean.Spectral.ComplexField
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Complex.Basic

namespace TDLean.Spectral.CEisenstein

open Complex ComplexConjugate TDLean.Spectral.COmega

/-- Transcription of the Coq record `Eis` (`a + b ω`). -/
@[ext] structure Eis where
  ea : ℤ
  eb : ℤ
  deriving DecidableEq

/-- `0`. -/
def ezero : Eis := ⟨0, 0⟩
/-- `1`. -/
def eone : Eis := ⟨1, 0⟩
/-- `ω`. -/
def eom : Eis := ⟨0, 1⟩

/-- Addition. -/
def eadd (z w : Eis) : Eis := ⟨z.ea + w.ea, z.eb + w.eb⟩
/-- Negation. -/
def eopp (z : Eis) : Eis := ⟨-z.ea, -z.eb⟩

/-- Multiplication, `(a + bω)(c + dω) = (ac - bd) + (ad + bc - bd)ω`. -/
def emul (z w : Eis) : Eis :=
  ⟨z.ea * w.ea - z.eb * w.eb, z.ea * w.eb + z.eb * w.ea - z.eb * w.eb⟩

/-- The norm `a² - ab + b²`. -/
def enorm (z : Eis) : ℤ := z.ea * z.ea - z.ea * z.eb + z.eb * z.eb

/-- ORACLE: spectral-theory/CEisenstein.v : Eis_eq. -/
theorem Eis_eq (a b c d : ℤ) (hac : a = c) (hbd : b = d) : Eis.mk a b = Eis.mk c d := by
  subst hac hbd; rfl

/-! ## A. ring laws -/

/-- ORACLE: spectral-theory/CEisenstein.v : eadd_comm. -/
theorem eadd_comm (z w : Eis) : eadd z w = eadd w z := by ext <;> simp [eadd] <;> ring

/-- ORACLE: spectral-theory/CEisenstein.v : eadd_assoc. -/
theorem eadd_assoc (x y z : Eis) : eadd (eadd x y) z = eadd x (eadd y z) := by
  ext <;> simp [eadd] <;> ring

/-- ORACLE: spectral-theory/CEisenstein.v : eadd_0. -/
theorem eadd_0 (z : Eis) : eadd ezero z = z := by ext <;> simp [eadd, ezero]

/-- ORACLE: spectral-theory/CEisenstein.v : eadd_opp. -/
theorem eadd_opp (z : Eis) : eadd z (eopp z) = ezero := by ext <;> simp [eadd, eopp, ezero]

/-- ORACLE: spectral-theory/CEisenstein.v : emul_comm. -/
theorem emul_comm (z w : Eis) : emul z w = emul w z := by ext <;> simp [emul] <;> ring

/-- ORACLE: spectral-theory/CEisenstein.v : emul_assoc. -/
theorem emul_assoc (x y z : Eis) : emul (emul x y) z = emul x (emul y z) := by
  ext <;> simp [emul] <;> ring

/-- ORACLE: spectral-theory/CEisenstein.v : emul_1. -/
theorem emul_1 (z : Eis) : emul eone z = z := by ext <;> simp [emul, eone]

/-- ORACLE: spectral-theory/CEisenstein.v : emul_distr. -/
theorem emul_distr (x y z : Eis) : emul x (eadd y z) = eadd (emul x y) (emul x z) := by
  ext <;> simp [emul, eadd] <;> ring

/-- ORACLE: spectral-theory/CEisenstein.v : eom_cube. -/
theorem eom_cube : emul eom (emul eom eom) = eone := by decide

/-- ORACLE: spectral-theory/CEisenstein.v : eom_one_plus. -/
theorem eom_one_plus : eadd eone (eadd eom (emul eom eom)) = ezero := by decide

/-! ## B. the norm -/

/-- ORACLE: spectral-theory/CEisenstein.v : enorm_mul. -/
theorem enorm_mul (z w : Eis) : enorm (emul z w) = enorm z * enorm w := by
  simp only [enorm, emul]; ring

/-- ORACLE: spectral-theory/CEisenstein.v : enorm_four. -/
theorem enorm_four (z : Eis) :
    4 * enorm z = (2 * z.ea - z.eb) * (2 * z.ea - z.eb) + 3 * (z.eb * z.eb) := by
  simp only [enorm]; ring

/-- ORACLE: spectral-theory/CEisenstein.v : enorm_nonneg. -/
theorem enorm_nonneg (z : Eis) : 0 ≤ enorm z := by
  have := enorm_four z; nlinarith [mul_self_nonneg (2 * z.ea - z.eb), mul_self_nonneg z.eb]

/-- ORACLE: spectral-theory/CEisenstein.v : enorm_zero. -/
theorem enorm_zero (z : Eis) : enorm z = 0 ↔ z = ezero := by
  constructor
  · intro h
    have h4 := enorm_four z
    rw [h] at h4
    have hb : z.eb = 0 := by nlinarith [mul_self_nonneg (2 * z.ea - z.eb), mul_self_nonneg z.eb]
    have ha : z.ea = 0 := by rw [hb] at h4; nlinarith
    ext <;> simp [ezero, ha, hb]
  · rintro rfl; rfl

/-! ## C. the embedding into `ℂ` -/

/-- ORACLE: spectral-theory/CEisenstein.v : RtoC_Zadd. -/
theorem RtoC_Zadd (x y : ℤ) :
    (((x + y : ℤ) : ℝ) : ℂ) = ((x : ℝ) : ℂ) + ((y : ℝ) : ℂ) := by
  push_cast; ring

/-- ORACLE: spectral-theory/CEisenstein.v : RtoC_Zsub. -/
theorem RtoC_Zsub (x y : ℤ) :
    (((x - y : ℤ) : ℝ) : ℂ) = ((x : ℝ) : ℂ) - ((y : ℝ) : ℂ) := by
  push_cast; ring

/-- ORACLE: spectral-theory/CEisenstein.v : RtoC_Zmul. -/
theorem RtoC_Zmul (x y : ℤ) :
    (((x * y : ℤ) : ℝ) : ℂ) = ((x : ℝ) : ℂ) * ((y : ℝ) : ℂ) := by
  push_cast; ring

/-- ORACLE: spectral-theory/CEisenstein.v : Cconj_RtoC. -/
theorem Cconj_RtoC (r : ℝ) : conj (r : ℂ) = r := conj_ofReal r

/-- ORACLE: spectral-theory/CEisenstein.v : RtoC_inj. -/
theorem RtoC_inj (x y : ℝ) (h : (x : ℂ) = y) : x = y := ofReal_injective h

/-- The embedding `a + bω ↦ a + b·om`. -/
noncomputable def eimg (z : Eis) : ℂ := ((z.ea : ℝ) : ℂ) + ((z.eb : ℝ) : ℂ) * om

/-- ORACLE: spectral-theory/CEisenstein.v : eimg_add. -/
theorem eimg_add (z w : Eis) : eimg (eadd z w) = eimg z + eimg w := by
  simp only [eimg, eadd]; push_cast; ring

/-- ORACLE: spectral-theory/CEisenstein.v : eimg_mul. -/
theorem eimg_mul (z w : Eis) : eimg (emul z w) = eimg z * eimg w := by
  simp only [eimg, emul]; push_cast
  linear_combination (-(z.eb : ℂ) * w.eb) * om_sq

/-- ORACLE: spectral-theory/CEisenstein.v : Cnorm2_om. -/
theorem Cnorm2_om : normSq om = 1 := by
  rw [normSq_eq_norm_sq, om_isPrimitiveRoot.norm'_eq_one (by norm_num), one_pow]

/-- ORACLE: spectral-theory/CEisenstein.v : Cconj_om. -/
theorem Cconj_om : conj om = om * om := by
  have h1 : om * conj om = 1 := by rw [mul_conj, Cnorm2_om, ofReal_one]
  linear_combination (om * om) * h1 - conj om * om_cube

/-- ORACLE: spectral-theory/CEisenstein.v : enorm_eq_Cnorm2. -/
theorem enorm_eq_Cnorm2 (z : Eis) : ((enorm z : ℤ) : ℝ) = normSq (eimg z) := by
  apply ofReal_injective
  rw [← mul_conj]
  have hc : conj (eimg z) = ((z.ea : ℝ) : ℂ) + om * om * ((z.eb : ℝ) : ℂ) := by
    simp only [eimg, map_add, map_mul, conj_ofReal, Cconj_om]; ring
  rw [hc]
  have := eisenstein_norm_om ((z.ea : ℝ) : ℂ) ((z.eb : ℝ) : ℂ)
  simp only [eimg]
  rw [show ((z.ea : ℝ) : ℂ) + ((z.eb : ℝ) : ℂ) * om
      = ((z.ea : ℝ) : ℂ) + om * ((z.eb : ℝ) : ℂ) by ring, this]
  simp only [enorm]; push_cast; ring

/-! ## mathlib: `Eis` is `QuadraticAlgebra ℤ (-1) (-1)` -/

instance : Add Eis := ⟨eadd⟩
instance : Mul Eis := ⟨emul⟩

/-- The Eisenstein integers as mathlib's quadratic algebra (`ω² = -1 - ω`). -/
abbrev EisQA := QuadraticAlgebra ℤ (-1) (-1)

/-- `Eis ≃+* QuadraticAlgebra ℤ (-1) (-1)`: `eadd`, `emul` are mathlib's ring operations. -/
def toQA : Eis ≃+* EisQA where
  toFun z := ⟨z.ea, z.eb⟩
  invFun q := ⟨q.re, q.im⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' z w := by
    change (⟨(emul z w).ea, (emul z w).eb⟩ : EisQA) = _
    ext
    · show z.ea * w.ea - z.eb * w.eb = z.ea * w.ea + -1 * z.eb * w.eb
      ring
    · show z.ea * w.eb + z.eb * w.ea - z.eb * w.eb = z.ea * w.eb + z.eb * w.ea + -1 * z.eb * w.eb
      ring
  map_add' z w := by
    change (⟨(eadd z w).ea, (eadd z w).eb⟩ : EisQA) = _
    ext <;> simp [eadd]

theorem toQA_emul (z w : Eis) : toQA (emul z w) = toQA z * toQA w := map_mul toQA z w

theorem toQA_eadd (z w : Eis) : toQA (eadd z w) = toQA z + toQA w := map_add toQA z w

theorem toQA_eom : toQA eom = QuadraticAlgebra.omega := rfl

theorem toQA_eone : toQA eone = 1 := rfl

/-- `enorm` is mathlib's `QuadraticAlgebra.norm`. -/
theorem enorm_eq_norm (z : Eis) : enorm z = QuadraticAlgebra.norm (toQA z) := by
  simp only [enorm, QuadraticAlgebra.norm_def, toQA]; simp; ring

/-- `enorm_mul` as `map_mul` of mathlib's norm. -/
theorem enorm_mul_via_mathlib (z w : Eis) : enorm (emul z w) = enorm z * enorm w := by
  rw [enorm_eq_norm, enorm_eq_norm, enorm_eq_norm, toQA_emul, map_mul]

/-- The embedding as a ring hom on mathlib's quadratic algebra. -/
noncomputable def eimgHom : EisQA →+* ℂ where
  toFun q := eimg (toQA.symm q)
  map_one' := by change eimg ⟨1, 0⟩ = 1; simp [eimg]
  map_zero' := by change eimg ⟨0, 0⟩ = 0; simp [eimg]
  map_mul' p q := by
    rw [← eimg_mul]; exact congrArg eimg (map_mul toQA.symm p q)
  map_add' p q := by
    rw [← eimg_add]; exact congrArg eimg (map_add toQA.symm p q)

theorem eimgHom_toQA (z : Eis) : eimgHom (toQA z) = eimg z := by
  simp [eimgHom]

end TDLean.Spectral.CEisenstein
