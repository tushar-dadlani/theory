/-
  TDLean.Spectral.ComplexField

  ORACLE: spectral-theory/ComplexField.v

  What the Rocq file proves. It defines `Record C := mkC { Re : R; Im : R }` with the
  componentwise operations `Cadd Copp Cminus Cmul Cconj RtoC Cnorm2 Cinv Cdiv` and proves
  every complex-field law as a theorem: the ring laws (`C_ring_theory`), the field laws
  (`C_field_theory`, `Cinv_l`), `i² = -1` (`Ci_sq`), `c = Re c + i·Im c` (`C_decompose`),
  `RtoC` is an injective ring map, conjugation is an involutive ring map with
  `c·conj c = Cnorm2 c ≥ 0`. A "layering" section generalises the product to
  `Cmulg d` (`e² = d`) and proves it is a commutative ring for every real `d`
  (`Cring_theory_g`), with the norm form nonvanishing off `0` when `d < 0`
  (`Cnorm2g_pos`).

  mathlib identification. `C` is transcribed verbatim (`structure C where Re Im : ℝ`) with
  the Coq operations as `def`s. The equivalence `equivComplex : C ≃ ℂ`, `⟨x, y⟩ ↦ ⟨x, y⟩`,
  transports mathlib's `Field ℂ` to `C`, and `toComplex : C ≃+* ℂ` is then a ring
  isomorphism. Bridge theorems (`toComplex_Cadd`, …, `toComplex_Cinv`, `toComplex_Cdiv`)
  show every Coq operation is the transported mathlib operation, and `Cadd_eq`, `Cmul_eq`,
  `Cinv_eq`, … show each Coq operation literally *is* the instance operation on `C`.

  Findings.
  * `Cinv` at `0`. Coq's `Cinv C0 = mkC (0 / 0) (-0 / 0)`. Since `Re C0 = Im C0 = 0`, this
    is `C0` whatever `/ 0` is (and Rocq's stdlib in any case proves `Rinv_0 : / 0 = 0`).
    So the Coq convention coincides with mathlib's `(0 : ℂ)⁻¹ = 0`: `toComplex_Cinv` holds
    for *every* `a`, with no side condition (`Cinv_C0`).
  * `Cmul` has the same component order as mathlib's `Complex.mul`, so `Cmul a b = a * b`
    is `rfl` for the transported instance; `Cinv` is not definitionally `⁻¹` (mathlib uses
    `conj z * (normSq z)⁻¹`) but is propositionally equal everywhere.
  * The Coq `ring_theory` / `field_theory` records are transcribed as the Lean structures
    `RingTheory` / `FieldTheory` (same nine resp. four fields) so the Coq statements can be
    restated literally.
  No `Admitted` in the Rocq file.
-/
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace TDLean.Spectral.ComplexField

/-! ## The carrier and the operations, transcribed -/

/-- ORACLE: spectral-theory/ComplexField.v : C. The record `mkC { Re; Im }`. -/
@[ext]
structure C where
  /-- real part -/
  Re : ℝ
  /-- imaginary part -/
  Im : ℝ

/-- ORACLE: spectral-theory/ComplexField.v : Cadd. -/
def Cadd (a b : C) : C := ⟨a.Re + b.Re, a.Im + b.Im⟩
/-- ORACLE: spectral-theory/ComplexField.v : Copp. -/
def Copp (a : C) : C := ⟨-a.Re, -a.Im⟩
/-- ORACLE: spectral-theory/ComplexField.v : Cminus. -/
def Cminus (a b : C) : C := ⟨a.Re - b.Re, a.Im - b.Im⟩
/-- ORACLE: spectral-theory/ComplexField.v : Cmul. -/
def Cmul (a b : C) : C := ⟨a.Re * b.Re - a.Im * b.Im, a.Re * b.Im + a.Im * b.Re⟩
/-- ORACLE: spectral-theory/ComplexField.v : C0. -/
def C0 : C := ⟨0, 0⟩
/-- ORACLE: spectral-theory/ComplexField.v : C1. -/
def C1 : C := ⟨1, 0⟩
/-- ORACLE: spectral-theory/ComplexField.v : Ci. -/
def Ci : C := ⟨0, 1⟩
/-- ORACLE: spectral-theory/ComplexField.v : Cconj. -/
def Cconj (a : C) : C := ⟨a.Re, -a.Im⟩
/-- ORACLE: spectral-theory/ComplexField.v : RtoC. -/
def RtoC (r : ℝ) : C := ⟨r, 0⟩
/-- ORACLE: spectral-theory/ComplexField.v : Cnorm2. -/
def Cnorm2 (a : C) : ℝ := a.Re * a.Re + a.Im * a.Im
/-- ORACLE: spectral-theory/ComplexField.v : Cinv. -/
noncomputable def Cinv (a : C) : C := ⟨a.Re / Cnorm2 a, -a.Im / Cnorm2 a⟩
/-- ORACLE: spectral-theory/ComplexField.v : Cdiv. -/
noncomputable def Cdiv (a b : C) : C := Cmul a (Cinv b)

/-- ORACLE: spectral-theory/ComplexField.v : Ceq. Extensionality. -/
theorem Ceq (a b : C) (h1 : a.Re = b.Re) (h2 : a.Im = b.Im) : a = b := C.ext h1 h2

/-! ## The Coq `ring_theory` / `field_theory` records, transcribed -/

/-- The Rocq `Ring_theory.ring_theory` record (equality as the setoid), field by field. -/
structure RingTheory {R : Type*} (r0 r1 : R) (radd rmul rsub : R → R → R) (ropp : R → R) :
    Prop where
  Radd_0_l : ∀ x, radd r0 x = x
  Radd_comm : ∀ x y, radd x y = radd y x
  Radd_assoc : ∀ x y z, radd x (radd y z) = radd (radd x y) z
  Rmul_1_l : ∀ x, rmul r1 x = x
  Rmul_comm : ∀ x y, rmul x y = rmul y x
  Rmul_assoc : ∀ x y z, rmul x (rmul y z) = rmul (rmul x y) z
  Rdistr_l : ∀ x y z, rmul (radd x y) z = radd (rmul x z) (rmul y z)
  Rsub_def : ∀ x y, rsub x y = radd x (ropp y)
  Ropp_def : ∀ x, radd x (ropp x) = r0

/-- The Rocq `Field_theory.field_theory` record, field by field. -/
structure FieldTheory {R : Type*} (r0 r1 : R) (radd rmul rsub : R → R → R) (ropp : R → R)
    (rdiv : R → R → R) (rinv : R → R) : Prop where
  F_R : RingTheory r0 r1 radd rmul rsub ropp
  F_1_neq_0 : r1 ≠ r0
  Fdiv_def : ∀ p q, rdiv p q = rmul p (rinv q)
  Finv_l : ∀ p, p ≠ r0 → rmul (rinv p) p = r1

/-! ## §1 The ring core (`e² = d`) -/

/-- ORACLE: spectral-theory/ComplexField.v : Cmulg. -/
def Cmulg (d : ℝ) (a b : C) : C := ⟨a.Re * b.Re + d * (a.Im * b.Im), a.Re * b.Im + a.Im * b.Re⟩

/-- ORACLE: spectral-theory/ComplexField.v : Cring_theory_g.
    `(C, Cadd, Cmulg d)` is a commutative ring for every real `d`. -/
theorem Cring_theory_g (d : ℝ) : RingTheory C0 C1 Cadd (Cmulg d) Cminus Copp where
  Radd_0_l x := by ext <;> simp [Cadd, C0]
  Radd_comm x y := by ext <;> simp [Cadd] <;> ring
  Radd_assoc x y z := by ext <;> simp [Cadd] <;> ring
  Rmul_1_l x := by ext <;> simp [Cmulg, C1]
  Rmul_comm x y := by ext <;> simp [Cmulg] <;> ring
  Rmul_assoc x y z := by ext <;> simp [Cmulg] <;> ring
  Rdistr_l x y z := by ext <;> simp [Cmulg, Cadd] <;> ring
  Rsub_def x y := by ext <;> simp [Cminus, Cadd, Copp] <;> ring
  Ropp_def x := by ext <;> simp [Cadd, Copp, C0]

/-- ORACLE: spectral-theory/ComplexField.v : Cmul_is_gen. -/
theorem Cmul_is_gen (a b : C) : Cmul a b = Cmulg (-1) a b := by
  ext <;> simp [Cmul, Cmulg]; ring

/-- ORACLE: spectral-theory/ComplexField.v : C_ring_theory. -/
theorem C_ring_theory : RingTheory C0 C1 Cadd Cmul Cminus Copp := by
  have h : Cmul = Cmulg (-1) := by funext a b; exact Cmul_is_gen a b
  rw [h]; exact Cring_theory_g (-1)

/-- ORACLE: spectral-theory/ComplexField.v : Cig_sq. -/
theorem Cig_sq (d : ℝ) : Cmulg d Ci Ci = RtoC d := by ext <;> simp [Cmulg, Ci, RtoC]

/-! ## §2 `i² = -1` -/

/-- ORACLE: spectral-theory/ComplexField.v : Ci_sq. -/
theorem Ci_sq : Cmul Ci Ci = Copp C1 := by ext <;> simp [Cmul, Ci, Copp, C1]

/-- ORACLE: spectral-theory/ComplexField.v : C_decompose. -/
theorem C_decompose (a : C) : a = Cadd (RtoC a.Re) (Cmul Ci (RtoC a.Im)) := by
  ext <;> simp [Cadd, RtoC, Cmul, Ci]

/-! ## §3 The field cap -/

/-- ORACLE: spectral-theory/ComplexField.v : Cnorm2g. -/
def Cnorm2g (d : ℝ) (a : C) : ℝ := a.Re * a.Re - d * (a.Im * a.Im)

/-- ORACLE: spectral-theory/ComplexField.v : Cnorm2_is_gen. -/
theorem Cnorm2_is_gen (a : C) : Cnorm2 a = Cnorm2g (-1) a := by
  simp [Cnorm2, Cnorm2g]

/-- ORACLE: spectral-theory/ComplexField.v : Cnorm2g_pos. -/
theorem Cnorm2g_pos (d : ℝ) (a : C) (hd : d < 0) (ha : a ≠ C0) : Cnorm2g d a ≠ 0 := by
  intro h
  unfold Cnorm2g at h
  have h1 : 0 ≤ a.Re * a.Re := mul_self_nonneg _
  have h2 : 0 ≤ a.Im * a.Im := mul_self_nonneg _
  have hI : a.Im * a.Im = 0 := by nlinarith
  have hR : a.Re * a.Re = 0 := by nlinarith
  exact ha (Ceq _ _ (by simpa [C0] using hR) (by simpa [C0] using hI))

/-- ORACLE: spectral-theory/ComplexField.v : C1_neq_C0. -/
theorem C1_neq_C0 : C1 ≠ C0 := by
  intro h; have := congrArg C.Re h; simp [C1, C0] at this

/-- ORACLE: spectral-theory/ComplexField.v : Cnorm2_neq_0. -/
theorem Cnorm2_neq_0 (a : C) (ha : a ≠ C0) : a.Re * a.Re + a.Im * a.Im ≠ 0 := by
  have := Cnorm2g_pos (-1) a (by norm_num) ha
  simpa [Cnorm2g] using this

/-- ORACLE: spectral-theory/ComplexField.v : Cinv_l. -/
theorem Cinv_l (a : C) (ha : a ≠ C0) : Cmul (Cinv a) a = C1 := by
  have hd : a.Re ^ 2 + a.Im ^ 2 ≠ 0 := by simpa [sq] using Cnorm2_neq_0 a ha
  ext <;> simp only [Cmul, Cinv, Cnorm2, C1, ← sq] <;> field_simp <;> ring

/-- ORACLE: spectral-theory/ComplexField.v : C_field_theory. -/
theorem C_field_theory : FieldTheory C0 C1 Cadd Cmul Cminus Copp Cdiv Cinv where
  F_R := C_ring_theory
  F_1_neq_0 := C1_neq_C0
  Fdiv_def _ _ := rfl
  Finv_l := Cinv_l

/-! ## §4 The real subfield and conjugation -/

/-- ORACLE: spectral-theory/ComplexField.v : RtoC_add. -/
theorem RtoC_add (r s : ℝ) : RtoC (r + s) = Cadd (RtoC r) (RtoC s) := by
  ext <;> simp [RtoC, Cadd]

/-- ORACLE: spectral-theory/ComplexField.v : RtoC_mul. -/
theorem RtoC_mul (r s : ℝ) : RtoC (r * s) = Cmul (RtoC r) (RtoC s) := by
  ext <;> simp [RtoC, Cmul]

/-- ORACLE: spectral-theory/ComplexField.v : RtoC_inj. -/
theorem RtoC_inj (r s : ℝ) (h : RtoC r = RtoC s) : r = s := congrArg C.Re h

/-- ORACLE: spectral-theory/ComplexField.v : Cconj_involutive. -/
theorem Cconj_involutive (a : C) : Cconj (Cconj a) = a := by ext <;> simp [Cconj]

/-- ORACLE: spectral-theory/ComplexField.v : Cconj_add. -/
theorem Cconj_add (a b : C) : Cconj (Cadd a b) = Cadd (Cconj a) (Cconj b) := by
  ext <;> simp [Cconj, Cadd]; ring

/-- ORACLE: spectral-theory/ComplexField.v : Cconj_mul. -/
theorem Cconj_mul (a b : C) : Cconj (Cmul a b) = Cmul (Cconj a) (Cconj b) := by
  ext <;> simp [Cconj, Cmul]; ring

/-- ORACLE: spectral-theory/ComplexField.v : Cmul_conj. -/
theorem Cmul_conj (a : C) : Cmul a (Cconj a) = RtoC (Cnorm2 a) := by
  ext <;> simp [Cmul, Cconj, RtoC, Cnorm2]; ring

/-- ORACLE: spectral-theory/ComplexField.v : Cnorm2_nonneg. -/
theorem Cnorm2_nonneg (a : C) : 0 ≤ Cnorm2 a := by
  unfold Cnorm2; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- ORACLE: spectral-theory/ComplexField.v : complex_field_axioms. -/
theorem complex_field_axioms :
    (∀ a b c, Cadd a (Cadd b c) = Cadd (Cadd a b) c)
    ∧ (∀ a b, Cadd a b = Cadd b a)
    ∧ (∀ a, Cadd C0 a = a)
    ∧ (∀ a, Cadd a (Copp a) = C0)
    ∧ (∀ a b c, Cmul a (Cmul b c) = Cmul (Cmul a b) c)
    ∧ (∀ a b, Cmul a b = Cmul b a)
    ∧ (∀ a, Cmul C1 a = a)
    ∧ (∀ a b c, Cmul (Cadd a b) c = Cadd (Cmul a c) (Cmul b c))
    ∧ (∀ a, a ≠ C0 → Cmul (Cinv a) a = C1)
    ∧ C1 ≠ C0
    ∧ Cmul Ci Ci = Copp C1
    ∧ (∀ a, a = Cadd (RtoC a.Re) (Cmul Ci (RtoC a.Im)))
    ∧ (∀ r s, RtoC (r + s) = Cadd (RtoC r) (RtoC s))
    ∧ (∀ r s, RtoC (r * s) = Cmul (RtoC r) (RtoC s))
    ∧ (∀ r s, RtoC r = RtoC s → r = s)
    ∧ (∀ a, Cconj (Cconj a) = a)
    ∧ (∀ a b, Cconj (Cadd a b) = Cadd (Cconj a) (Cconj b))
    ∧ (∀ a b, Cconj (Cmul a b) = Cmul (Cconj a) (Cconj b))
    ∧ (∀ a, Cmul a (Cconj a) = RtoC (Cnorm2 a))
    ∧ (∀ a, 0 ≤ Cnorm2 a) :=
  ⟨C_ring_theory.Radd_assoc, C_ring_theory.Radd_comm, C_ring_theory.Radd_0_l,
    C_ring_theory.Ropp_def, C_ring_theory.Rmul_assoc, C_ring_theory.Rmul_comm,
    C_ring_theory.Rmul_1_l, C_ring_theory.Rdistr_l, Cinv_l, C1_neq_C0, Ci_sq, C_decompose,
    RtoC_add, RtoC_mul, RtoC_inj, Cconj_involutive, Cconj_add, Cconj_mul, Cmul_conj,
    Cnorm2_nonneg⟩

/-- ORACLE: spectral-theory/ComplexField.v : ring_core_generalization. -/
theorem ring_core_generalization :
    (∀ d, RingTheory C0 C1 Cadd (Cmulg d) Cminus Copp)
    ∧ (∀ d, Cmulg d Ci Ci = RtoC d)
    ∧ (∀ a b, Cmul a b = Cmulg (-1) a b)
    ∧ Cmul Ci Ci = Copp C1
    ∧ (∀ d a, d < 0 → a ≠ C0 → Cnorm2g d a ≠ 0) :=
  ⟨Cring_theory_g, Cig_sq, Cmul_is_gen, Ci_sq, Cnorm2g_pos⟩

/-! ## The bridge to mathlib's `ℂ` -/

/-- The identity-on-components equivalence `C ≃ ℂ`. -/
def equivComplex : C ≃ ℂ where
  toFun z := ⟨z.Re, z.Im⟩
  invFun w := ⟨w.re, w.im⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `C` carries mathlib's field structure, transported along `equivComplex`. -/
noncomputable instance : Field C := equivComplex.field

/-- The ring isomorphism `C ≃+* ℂ` (for the transported structure). -/
noncomputable def toComplex : C ≃+* ℂ :=
  { equivComplex with
    map_add' := fun x y => by
      change equivComplex (equivComplex.symm (equivComplex x + equivComplex y)) = _
      simp
    map_mul' := fun x y => by
      change equivComplex (equivComplex.symm (equivComplex x * equivComplex y)) = _
      simp }

@[simp] theorem toComplex_re (z : C) : (toComplex z).re = z.Re := rfl
@[simp] theorem toComplex_im (z : C) : (toComplex z).im = z.Im := rfl
theorem toComplex_apply (z : C) : toComplex z = ⟨z.Re, z.Im⟩ := rfl
@[simp] theorem toComplex_symm_Re (w : ℂ) : (toComplex.symm w).Re = w.re := rfl
@[simp] theorem toComplex_symm_Im (w : ℂ) : (toComplex.symm w).Im = w.im := rfl

/-- Bridge: `Cadd` is `+` in `ℂ`. -/
@[simp] theorem toComplex_Cadd (a b : C) : toComplex (Cadd a b) = toComplex a + toComplex b :=
  Complex.ext (by simp [Cadd]) (by simp [Cadd])
/-- Bridge: `Copp` is negation in `ℂ`. -/
@[simp] theorem toComplex_Copp (a : C) : toComplex (Copp a) = -toComplex a :=
  Complex.ext (by simp [Copp]) (by simp [Copp])
/-- Bridge: `Cminus` is subtraction in `ℂ`. -/
@[simp] theorem toComplex_Cminus (a b : C) :
    toComplex (Cminus a b) = toComplex a - toComplex b :=
  Complex.ext (by simp [Cminus]) (by simp [Cminus])
/-- Bridge: `Cmul` is multiplication in `ℂ`. -/
@[simp] theorem toComplex_Cmul (a b : C) : toComplex (Cmul a b) = toComplex a * toComplex b :=
  Complex.ext (by simp [Cmul]) (by simp [Cmul])
/-- Bridge: `C0 ↦ 0`. -/
@[simp] theorem toComplex_C0 : toComplex C0 = 0 := Complex.ext (by simp [C0]) (by simp [C0])
/-- Bridge: `C1 ↦ 1`. -/
@[simp] theorem toComplex_C1 : toComplex C1 = 1 := Complex.ext (by simp [C1]) (by simp [C1])
/-- Bridge: `Ci ↦ I`. -/
@[simp] theorem toComplex_Ci : toComplex Ci = Complex.I :=
  Complex.ext (by simp [Ci]) (by simp [Ci])
/-- Bridge: `Cconj` is `starRingEnd ℂ`. -/
@[simp] theorem toComplex_Cconj (a : C) :
    toComplex (Cconj a) = (starRingEnd ℂ) (toComplex a) :=
  Complex.ext (by simp [Cconj]) (by simp [Cconj])
/-- Bridge: `RtoC` is the coercion `ℝ → ℂ`. -/
@[simp] theorem toComplex_RtoC (r : ℝ) : toComplex (RtoC r) = (r : ℂ) :=
  Complex.ext (by simp [RtoC]) (by simp [RtoC])
/-- Bridge: `Cnorm2` is `Complex.normSq`. -/
theorem Cnorm2_eq_normSq (a : C) : Cnorm2 a = Complex.normSq (toComplex a) := by
  simp [Cnorm2, Complex.normSq_apply]
/-- Bridge: `Cinv` is `⁻¹` in `ℂ`, for every `a` (including `a = C0`; see `Cinv_C0`). -/
@[simp] theorem toComplex_Cinv (a : C) : toComplex (Cinv a) = (toComplex a)⁻¹ := by
  apply Complex.ext
  · simp [Cinv, Complex.inv_re, Cnorm2_eq_normSq]
  · simp [Cinv, Complex.inv_im, Cnorm2_eq_normSq]
/-- Bridge: `Cdiv` is `/` in `ℂ`, for every `a b`. -/
@[simp] theorem toComplex_Cdiv (a b : C) : toComplex (Cdiv a b) = toComplex a / toComplex b := by
  simp [Cdiv, div_eq_mul_inv]

/-- The Coq convention at `0` agrees with mathlib's: `Cinv C0 = C0`. -/
theorem Cinv_C0 : Cinv C0 = C0 := by ext <;> simp [Cinv, C0, Cnorm2]

/-! The Coq operations *are* the (transported) instance operations on `C`. -/

theorem Cadd_eq (a b : C) : Cadd a b = a + b :=
  toComplex.injective (by rw [toComplex_Cadd, map_add])
theorem Cmul_eq (a b : C) : Cmul a b = a * b :=
  toComplex.injective (by rw [toComplex_Cmul, map_mul])
theorem Copp_eq (a : C) : Copp a = -a :=
  toComplex.injective (by rw [toComplex_Copp, map_neg])
theorem Cminus_eq (a b : C) : Cminus a b = a - b :=
  toComplex.injective (by rw [toComplex_Cminus, map_sub])
theorem C0_eq : C0 = 0 := toComplex.injective (by rw [toComplex_C0, map_zero])
theorem C1_eq : C1 = 1 := toComplex.injective (by rw [toComplex_C1, map_one])
theorem Cinv_eq (a : C) : Cinv a = a⁻¹ :=
  toComplex.injective (by rw [toComplex_Cinv, map_inv₀])
theorem Cdiv_eq (a b : C) : Cdiv a b = a / b :=
  toComplex.injective (by rw [toComplex_Cdiv, map_div₀])

end TDLean.Spectral.ComplexField
