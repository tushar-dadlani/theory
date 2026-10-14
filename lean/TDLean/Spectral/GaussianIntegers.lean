/-
  TDLean.Spectral.GaussianIntegers

  ORACLE: spectral-theory/GaussianIntegers.v

  WHAT IS PROVED. The Rocq file works with pairs `ZI = ℤ × ℤ` (record `mkZI zRe zIm`) and a
  parametric product `ZImulg d` with `i² = d`, i.e. the ring `ℤ[e]/(e² = d)`, together with the
  norm form `ZInorm d a = Re² − d·Im²`. Every result is transcribed with its Rocq name:
  the commutative-ring laws of `(ZI0, ZI1, ZIadd, ZImulg d, ZIsub, ZIopp)` for every `d`
  (Rocq's `ring_theory` record is transcribed field-by-field as `RingTheory`), `i² = d`, the
  multiplicativity of the norm, `a · conj a = N_d(a)`, the ring embedding `ℤ ↪ ZI`,
  conjugation, `ZInorm (-1) ≥ 0`, units of norm 1 and the list `{1, −1, i, −i}`, and the
  master conjunction `gaussian_integers`.

  IDENTIFICATIONS WITH MATHLIB.
  * `ZI` with product `ZImulg d` IS mathlib's `ℤ√d` (`Zsqrtd d`): `toZsqrtd d : ZI ≃ ℤ√d`
    carries `ZIadd`, `ZImulg d`, `ZIopp`, `ZIsub`, `ZI0`, `ZI1`, `ZIi`, `ZIconj`, `ZtoZI` to
    `+`, `*`, `-`, `-`, `0`, `1`, `Zsqrtd.sqrtd`, `star`, `Int.cast`, and `ZInorm d` to
    `Zsqrtd.norm` (`toZsqrtd_*`). Transporting the structure along this equivalence gives the
    type synonym `ZIg d` a `CommRing` whose operations are definitionally the Rocq ones up to
    the stated equations (`ZIg.mul_eq`, `ZIg.add_eq`), and a bundled ring isomorphism
    `ZIg.ringEquiv d : ZIg d ≃+* ℤ√d`.
  * `d = -1`: `ZI ≃ GaussianInt` (`toGaussianInt`), `ZImul ↦ *`, `ZInorm (-1) ↦ Zsqrtd.norm`.
  * Units: `IsUnit (toGaussianInt a) ↔ ZInorm (-1) a = 1` (`isUnit_toGaussianInt_iff`, via
    `Zsqrtd.norm_eq_one_iff'`).

  FINDINGS. All statements are true and correctly stated; nothing vacuous. `unit_norm` only
  shows the *left* factor of `a * b = 1` has norm 1 (the right one by commutativity), and
  `norm1_unit` gives the converse, so together they characterise units — recorded in mathlib
  terms as `isUnit_toGaussianInt_iff`.
-/
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace TDLean.Spectral.GaussianIntegers

/-! ## Carrier and operations -/

/-- ORACLE: spectral-theory/GaussianIntegers.v : ZI. A pair of integers. -/
@[ext]
structure ZI where
  zRe : ℤ
  zIm : ℤ
  deriving DecidableEq, Repr

def ZIadd (a b : ZI) : ZI := ⟨a.zRe + b.zRe, a.zIm + b.zIm⟩
def ZIopp (a : ZI) : ZI := ⟨-a.zRe, -a.zIm⟩
def ZIsub (a b : ZI) : ZI := ⟨a.zRe - b.zRe, a.zIm - b.zIm⟩
def ZI0 : ZI := ⟨0, 0⟩
def ZI1 : ZI := ⟨1, 0⟩
def ZIi : ZI := ⟨0, 1⟩
def ZIconj (a : ZI) : ZI := ⟨a.zRe, -a.zIm⟩
def ZtoZI (n : ℤ) : ZI := ⟨n, 0⟩

/-- The parametric product: `e² = d`. -/
def ZImulg (d : ℤ) (a b : ZI) : ZI :=
  ⟨a.zRe * b.zRe + d * (a.zIm * b.zIm), a.zRe * b.zIm + a.zIm * b.zRe⟩

/-- The Gaussian product, the `d = -1` instance. -/
def ZImul (a b : ZI) : ZI := ZImulg (-1) a b

/-- The norm form `N_d(a) = Re² − d·Im²`. -/
def ZInorm (d : ℤ) (a : ZI) : ℤ := a.zRe * a.zRe - d * (a.zIm * a.zIm)

/-- ORACLE: spectral-theory/GaussianIntegers.v : ZIeq. -/
theorem ZIeq (a b : ZI) (h1 : a.zRe = b.zRe) (h2 : a.zIm = b.zIm) : a = b := ZI.ext h1 h2

/-- Field-by-field transcription of Rocq's `ring_theory` record (commutative ring laws with
subtraction and negation). -/
structure RingTheory {R : Type*} (rO rI : R) (radd rmul rsub : R → R → R) (ropp : R → R) :
    Prop where
  Radd_0_l : ∀ x, radd rO x = x
  Radd_comm : ∀ x y, radd x y = radd y x
  Radd_assoc : ∀ x y z, radd x (radd y z) = radd (radd x y) z
  Rmul_1_l : ∀ x, rmul rI x = x
  Rmul_comm : ∀ x y, rmul x y = rmul y x
  Rmul_assoc : ∀ x y z, rmul x (rmul y z) = rmul (rmul x y) z
  Rdistr_l : ∀ x y z, rmul (radd x y) z = radd (rmul x z) (rmul y z)
  Rsub_def : ∀ x y, rsub x y = radd x (ropp y)
  Ropp_def : ∀ x, radd x (ropp x) = rO

/-! ## §1 The ring core -/

/-- ORACLE: spectral-theory/GaussianIntegers.v : ZIring_theory_g.
`ℤ[e]/(e² = d)` satisfies the commutative-ring laws for every `d`. -/
theorem ZIring_theory_g (d : ℤ) : RingTheory ZI0 ZI1 ZIadd (ZImulg d) ZIsub ZIopp where
  Radd_0_l x := by ext <;> simp [ZIadd, ZI0]
  Radd_comm x y := by ext <;> simp [ZIadd] <;> ring
  Radd_assoc x y z := by ext <;> simp [ZIadd] <;> ring
  Rmul_1_l x := by ext <;> simp [ZImulg, ZI1]
  Rmul_comm x y := by ext <;> simp [ZImulg] <;> ring
  Rmul_assoc x y z := by ext <;> simp [ZImulg] <;> ring
  Rdistr_l x y z := by ext <;> simp [ZImulg, ZIadd] <;> ring
  Rsub_def x y := by ext <;> simp [ZIsub, ZIadd, ZIopp] <;> ring
  Ropp_def x := by ext <;> simp [ZIadd, ZIopp, ZI0]

/-- ORACLE: spectral-theory/GaussianIntegers.v : ZImul_is_gen. -/
theorem ZImul_is_gen (a b : ZI) : ZImul a b = ZImulg (-1) a b := rfl

/-- ORACLE: spectral-theory/GaussianIntegers.v : ZI_ring_theory. -/
theorem ZI_ring_theory : RingTheory ZI0 ZI1 ZIadd ZImul ZIsub ZIopp := ZIring_theory_g (-1)

/-- ORACLE: spectral-theory/GaussianIntegers.v : ZIi_sq_g. -/
theorem ZIi_sq_g (d : ℤ) : ZImulg d ZIi ZIi = ZtoZI d := by
  ext <;> simp [ZImulg, ZIi, ZtoZI]

/-- ORACLE: spectral-theory/GaussianIntegers.v : ZIi_sq. -/
theorem ZIi_sq : ZImul ZIi ZIi = ZIopp ZI1 := by
  ext <;> simp [ZImul, ZImulg, ZIi, ZIopp, ZI1]

/-! ## §2 The norm -/

/-- ORACLE: spectral-theory/GaussianIntegers.v : ZInorm_mul. -/
theorem ZInorm_mul (d : ℤ) (a b : ZI) :
    ZInorm d (ZImulg d a b) = ZInorm d a * ZInorm d b := by
  simp only [ZInorm, ZImulg]; ring

/-- ORACLE: spectral-theory/GaussianIntegers.v : ZImulg_conj. -/
theorem ZImulg_conj (d : ℤ) (a : ZI) : ZImulg d a (ZIconj a) = ZtoZI (ZInorm d a) := by
  ext <;> simp [ZImulg, ZIconj, ZtoZI, ZInorm] <;> ring

/-- ORACLE: spectral-theory/GaussianIntegers.v : ZInorm_ZtoZI. -/
theorem ZInorm_ZtoZI (d n : ℤ) : ZInorm d (ZtoZI n) = n * n := by simp [ZInorm, ZtoZI]

/-- ORACLE: spectral-theory/GaussianIntegers.v : ZInorm_1. -/
theorem ZInorm_1 (d : ℤ) : ZInorm d ZI1 = 1 := by simp [ZInorm, ZI1]

/-- ORACLE: spectral-theory/GaussianIntegers.v : ZInorm_neg1. -/
theorem ZInorm_neg1 (a : ZI) : ZInorm (-1) a = a.zRe * a.zRe + a.zIm * a.zIm := by
  simp only [ZInorm]; ring

/-- ORACLE: spectral-theory/GaussianIntegers.v : ZInorm_nonneg. -/
theorem ZInorm_nonneg (a : ZI) : 0 ≤ ZInorm (-1) a := by
  rw [ZInorm_neg1]; nlinarith [mul_self_nonneg a.zRe, mul_self_nonneg a.zIm]

/-! ## §3 `ℤ ↪ ZI` and conjugation -/

/-- ORACLE: spectral-theory/GaussianIntegers.v : ZtoZI_add. -/
theorem ZtoZI_add (m n : ℤ) : ZtoZI (m + n) = ZIadd (ZtoZI m) (ZtoZI n) := by
  ext <;> simp [ZtoZI, ZIadd]

/-- ORACLE: spectral-theory/GaussianIntegers.v : ZtoZI_mul. -/
theorem ZtoZI_mul (m n : ℤ) : ZtoZI (m * n) = ZImul (ZtoZI m) (ZtoZI n) := by
  ext <;> simp [ZtoZI, ZImul, ZImulg]

/-- ORACLE: spectral-theory/GaussianIntegers.v : ZtoZI_inj. -/
theorem ZtoZI_inj (m n : ℤ) (h : ZtoZI m = ZtoZI n) : m = n := congrArg ZI.zRe h

/-- ORACLE: spectral-theory/GaussianIntegers.v : ZIconj_involutive. -/
theorem ZIconj_involutive (a : ZI) : ZIconj (ZIconj a) = a := by ext <;> simp [ZIconj]

/-- ORACLE: spectral-theory/GaussianIntegers.v : ZIconj_add. -/
theorem ZIconj_add (a b : ZI) : ZIconj (ZIadd a b) = ZIadd (ZIconj a) (ZIconj b) := by
  ext <;> simp [ZIconj, ZIadd]; ring

/-- ORACLE: spectral-theory/GaussianIntegers.v : ZIconj_mul. -/
theorem ZIconj_mul (a b : ZI) : ZIconj (ZImul a b) = ZImul (ZIconj a) (ZIconj b) := by
  ext <;> simp [ZIconj, ZImul, ZImulg]; ring

/-! ## §4 Units -/

/-- ORACLE: spectral-theory/GaussianIntegers.v : unit_norm. -/
theorem unit_norm (a b : ZI) (h : ZImul a b = ZI1) : ZInorm (-1) a = 1 := by
  have hp : ZInorm (-1) a * ZInorm (-1) b = 1 := by
    rw [← ZInorm_mul, ← ZImul_is_gen, h, ZInorm_1]
  have ha := ZInorm_nonneg a
  have hb := ZInorm_nonneg b
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hp with h1 | h1 <;> omega

/-- ORACLE: spectral-theory/GaussianIntegers.v : gaussian_units. -/
theorem gaussian_units (a : ZI) (hN : ZInorm (-1) a = 1) :
    a = ZI1 ∨ a = ZIopp ZI1 ∨ a = ZIi ∨ a = ZIopp ZIi := by
  rw [ZInorm_neg1] at hN
  obtain ⟨x, y⟩ := a
  simp only at hN
  have hx1 : x ≤ 1 := by nlinarith [mul_self_nonneg y, mul_self_nonneg (x - 1)]
  have hx2 : -1 ≤ x := by nlinarith [mul_self_nonneg y, mul_self_nonneg (x + 1)]
  have hy1 : y ≤ 1 := by nlinarith [mul_self_nonneg x, mul_self_nonneg (y - 1)]
  have hy2 : -1 ≤ y := by nlinarith [mul_self_nonneg x, mul_self_nonneg (y + 1)]
  interval_cases x <;> interval_cases y <;> simp_all [ZI1, ZIopp, ZIi]

/-- ORACLE: spectral-theory/GaussianIntegers.v : norm1_unit. -/
theorem norm1_unit (a : ZI) (hN : ZInorm (-1) a = 1) : ZImul a (ZIconj a) = ZI1 := by
  rw [ZImul_is_gen, ZImulg_conj, hN]; rfl

/-- ORACLE: spectral-theory/GaussianIntegers.v : gaussian_integers. The master conjunction. -/
theorem gaussian_integers :
    (∀ d, RingTheory ZI0 ZI1 ZIadd (ZImulg d) ZIsub ZIopp)
    ∧ (∀ d, ZImulg d ZIi ZIi = ZtoZI d)
    ∧ ZImul ZIi ZIi = ZIopp ZI1
    ∧ (∀ d a b, ZInorm d (ZImulg d a b) = ZInorm d a * ZInorm d b)
    ∧ (∀ d a, ZImulg d a (ZIconj a) = ZtoZI (ZInorm d a))
    ∧ (∀ m n, ZtoZI (m + n) = ZIadd (ZtoZI m) (ZtoZI n))
    ∧ (∀ m n, ZtoZI (m * n) = ZImul (ZtoZI m) (ZtoZI n))
    ∧ (∀ m n, ZtoZI m = ZtoZI n → m = n)
    ∧ (∀ a b, ZImul a b = ZI1 → ZInorm (-1) a = 1)
    ∧ (∀ a, ZInorm (-1) a = 1 → a = ZI1 ∨ a = ZIopp ZI1 ∨ a = ZIi ∨ a = ZIopp ZIi) :=
  ⟨ZIring_theory_g, ZIi_sq_g, ZIi_sq, ZInorm_mul, ZImulg_conj, ZtoZI_add, ZtoZI_mul,
    ZtoZI_inj, unit_norm, gaussian_units⟩

/-! ## Identification with mathlib's `ℤ√d` and `GaussianInt` -/

/-- `ZI ≃ ℤ√d`, coordinatewise. -/
def toZsqrtd (d : ℤ) : ZI ≃ ℤ√d where
  toFun a := ⟨a.zRe, a.zIm⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem toZsqrtd_re (d : ℤ) (a : ZI) : (toZsqrtd d a).re = a.zRe := rfl
@[simp] theorem toZsqrtd_im (d : ℤ) (a : ZI) : (toZsqrtd d a).im = a.zIm := rfl

theorem toZsqrtd_add (d : ℤ) (a b : ZI) :
    toZsqrtd d (ZIadd a b) = toZsqrtd d a + toZsqrtd d b := by
  ext <;> simp [ZIadd]

/-- The Rocq product `ZImulg d` is mathlib's multiplication on `ℤ√d`. -/
theorem toZsqrtd_mul (d : ℤ) (a b : ZI) :
    toZsqrtd d (ZImulg d a b) = toZsqrtd d a * toZsqrtd d b := by
  ext <;> simp [ZImulg]; ring

theorem toZsqrtd_opp (d : ℤ) (a : ZI) : toZsqrtd d (ZIopp a) = -toZsqrtd d a := by
  ext <;> simp [ZIopp]

theorem toZsqrtd_sub (d : ℤ) (a b : ZI) :
    toZsqrtd d (ZIsub a b) = toZsqrtd d a - toZsqrtd d b := by
  ext <;> simp [ZIsub]

theorem toZsqrtd_zero (d : ℤ) : toZsqrtd d ZI0 = 0 := by ext <;> simp [ZI0]
theorem toZsqrtd_one (d : ℤ) : toZsqrtd d ZI1 = 1 := by ext <;> simp [ZI1]
theorem toZsqrtd_i (d : ℤ) : toZsqrtd d ZIi = Zsqrtd.sqrtd := by ext <;> simp [ZIi]
theorem toZsqrtd_conj (d : ℤ) (a : ZI) : toZsqrtd d (ZIconj a) = star (toZsqrtd d a) := by
  ext <;> simp [ZIconj]
theorem toZsqrtd_ZtoZI (d n : ℤ) : toZsqrtd d (ZtoZI n) = (n : ℤ√d) := by
  ext <;> simp [ZtoZI]

/-- The Rocq norm is `Zsqrtd.norm`. -/
theorem toZsqrtd_norm (d : ℤ) (a : ZI) : (toZsqrtd d a).norm = ZInorm d a := by
  simp [Zsqrtd.norm_def, ZInorm]; ring

/-- Type synonym: `ZI` with the `d`-product, carrying the transported ring structure. -/
def ZIg (_d : ℤ) : Type := ZI

instance (d : ℤ) : CommRing (ZIg d) := (toZsqrtd d).commRing

/-- The ring structure on `ZIg d` has the Rocq product. -/
theorem ZIg.mul_eq (d : ℤ) (a b : ZIg d) : a * b = (ZImulg d a b : ZI) :=
  (toZsqrtd d).injective (by
    rw [toZsqrtd_mul]; exact (toZsqrtd d).apply_symm_apply _)

/-- The ring structure on `ZIg d` has the Rocq sum. -/
theorem ZIg.add_eq (d : ℤ) (a b : ZIg d) : a + b = (ZIadd a b : ZI) :=
  (toZsqrtd d).injective (by
    rw [toZsqrtd_add]; exact (toZsqrtd d).apply_symm_apply _)

/-- The bundled ring isomorphism `ℤ[e]/(e² = d) ≃+* ℤ√d`. -/
def ZIg.ringEquiv (d : ℤ) : ZIg d ≃+* ℤ√d := (toZsqrtd d).ringEquiv

theorem ZIg.ringEquiv_apply (d : ℤ) (a : ZIg d) :
    ZIg.ringEquiv d a = toZsqrtd d a := rfl

/-- `d = -1`: `ZI ≃ GaussianInt`. -/
def toGaussianInt : ZI ≃ GaussianInt := toZsqrtd (-1)

theorem toGaussianInt_mul (a b : ZI) :
    toGaussianInt (ZImul a b) = toGaussianInt a * toGaussianInt b := toZsqrtd_mul _ a b

theorem toGaussianInt_norm (a : ZI) : (toGaussianInt a).norm = ZInorm (-1) a :=
  toZsqrtd_norm _ a

/-- Units of `ℤ[i]` are exactly the Rocq norm-1 elements. -/
theorem isUnit_toGaussianInt_iff (a : ZI) : IsUnit (toGaussianInt a) ↔ ZInorm (-1) a = 1 := by
  rw [← toGaussianInt_norm, Zsqrtd.norm_eq_one_iff' (by norm_num)]

end TDLean.Spectral.GaussianIntegers
