/-
  TDLean.Spectral.KroneckerSelfAdjoint

  ORACLE: spectral-theory/KroneckerSelfAdjoint.v

  WHAT THE ROCQ FILE PROVES. Three concrete `ℕ`-valued `2×2` records `mat_I = [1 0;0 1]`,
  `mat_N = [0 1;1 0]`, `mat_F = [1 0;0 0]` are equal to their transposes; the block-record
  Kronecker product of two transpose-symmetric `2×2` records is transpose-symmetric
  (`kronecker_self_adjoint`), so `dirac_operator := kronecker mat_N mat_I` is
  (`dirac_is_self_adjoint`). The rest is about two finite enumerations unrelated to the
  matrices: `Phase = {PosI, NegN}` with a sign-multiplication table `kronecker_eigenvalue`,
  and `Sym3 = {I_s, N_s, F_s}` with `sym_op`. 13 results; all transcribed and proved.

  mathlib identifications.
  * `toMatrix : Mat2 ≃ Matrix (Fin 2) (Fin 2) ℕ`, `toMatrix4 : Mat4 ≃ Matrix (Fin 2 × Fin 2)
    (Fin 2 × Fin 2) ℕ`; `toMatrix4_kronecker : toMatrix4 (kronecker A B) = toMatrix A ⊗ₖ
    toMatrix B` (`Matrix.kronecker`); both `mat_transpose`, `mat4_transpose` are
    `Matrix.transpose`.
  * `mat_self_adjoint M ↔ (toMatrix M).IsSymm ↔ ((toMatrix M).map (↑) : Matrix _ _ ℂ)
    .IsHermitian` (`mat_self_adjoint_iff_isSymm`, `mat_self_adjoint_iff_isHermitian`), and
    likewise `mat4_self_adjoint_iff_isSymm`. The general fact behind the master lemma is
    `isHermitian_kronecker` (from `Matrix.conjTranspose_kronecker`).
  * `phaseMulEquiv : Phase ≃* ℤˣ` (`kronecker_eigenvalue` is multiplication of signs);
    `sym3MulEquiv : Sym3 ≃* SignType` (`I_s, N_s, F_s ↦ 1, −1, 0`), the same identification
    as `INFMonoid.v` in `LEDGER.md` §3.1.

  FINDINGS. Every Rocq result is true, but most do not say what their names/comments claim.
  * `Phase`, `eigenvalue_N`, `eigenvalue_I`, `kronecker_eigenvalue` are never connected to
    the matrices; no eigenvalue of any matrix is computed in the Rocq file. The honest version
    is proved here: `kronecker_mulVec_eigen` (`(A ⊗ₖ B)(v ⊗ w) = λμ (v ⊗ w)`), the
    eigenvectors `[1,1]`, `[1,−1]` of `N`, and the products for `N ⊗ I`.
  * **The "Hilbert–Pólya operator" `dirac_operator = N ⊗ I` is an involution**
    (`dirac_sq`), so its only eigenvalues are `±1` (`dirac_eigenvalue`), both attained
    (`dirac_has_eigenvalue_one`, `dirac_has_eigenvalue_neg_one`). A `4×4` matrix with spectrum
    `{±1}` cannot have the (infinitely many, non-real) nontrivial zeta zeros as eigenvalues;
    nothing in the file mentions ζ beyond comments.
  * `N_tensor_I_critical` is a tautology: its conclusion `x = NegN ∨ x = PosI` holds for every
    `x : Phase` (`phase_cases`).
  * `zeta_zeros_are_N_phase` is literally `P → P` (`is_zeta_zero` *is* the conclusion). The
    honest content of `is_zeta_zero l` is "an odd number of `NegN` in `l`"
    (`is_zeta_zero_iff_odd`); it has nothing to do with ζ.
  * `N_phase_is_critical_line` proves `NegN·NegN = PosI`; the hypothesis `ph = NegN` is
    unnecessary since every phase squares to `PosI` (`phase_sq`). Nothing about `1/2`.
  * `kronecker_is_sym_op` restates the definition of `sym_op` case by case (no Kronecker
    product occurs); `sym_op_self_adjoint` is commutativity of `SignType` multiplication, not
    self-adjointness.
  * `KRONECKER_IS_HILBERT_POLYA_OPERATOR` is the conjunction of the above.

  Axioms: `sym3MulEquiv` needs only `propext`; everything routed through `Matrix` (including
  `kronecker_self_adjoint` and the master conjunction) reports the standard three. The Rocq
  file is over `nat`/finite types and closed under the global context — strictly stronger.
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Sign.Basic
import Mathlib.Algebra.Group.Units.Basic

namespace TDLean.Spectral.KroneckerSelfAdjoint

open Matrix
open scoped Kronecker

/-! ### Part 1–2: the axis matrices -/

/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : Mat2. -/
structure Mat2 : Type where
  m11 : ℕ
  m12 : ℕ
  m21 : ℕ
  m22 : ℕ
  deriving DecidableEq

/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : mat_I. -/
def mat_I : Mat2 := ⟨1, 0, 0, 1⟩
/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : mat_N. -/
def mat_N : Mat2 := ⟨0, 1, 1, 0⟩
/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : mat_F. -/
def mat_F : Mat2 := ⟨1, 0, 0, 0⟩

/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : mat_transpose. -/
def mat_transpose (M : Mat2) : Mat2 := ⟨M.m11, M.m21, M.m12, M.m22⟩

/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : mat_self_adjoint. -/
def mat_self_adjoint (M : Mat2) : Prop := mat_transpose M = M

/-- ORACLE: spectral-theory/KroneckerSelfAdjoint.v : I_self_adjoint. -/
theorem I_self_adjoint : mat_self_adjoint mat_I := rfl
/-- ORACLE: spectral-theory/KroneckerSelfAdjoint.v : N_self_adjoint. -/
theorem N_self_adjoint : mat_self_adjoint mat_N := rfl
/-- ORACLE: spectral-theory/KroneckerSelfAdjoint.v : F_self_adjoint. -/
theorem F_self_adjoint : mat_self_adjoint mat_F := rfl

/-! ### Identification with `Matrix (Fin 2) (Fin 2) ℕ` -/

/-- `Mat2` is `Matrix (Fin 2) (Fin 2) ℕ`. -/
def toMatrix : Mat2 ≃ Matrix (Fin 2) (Fin 2) ℕ where
  toFun M := !![M.m11, M.m12; M.m21, M.m22]
  invFun A := ⟨A 0 0, A 0 1, A 1 0, A 1 1⟩
  left_inv _ := rfl
  right_inv A := by ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem toMatrix_transpose (M : Mat2) : toMatrix (mat_transpose M) = (toMatrix M)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem mat_self_adjoint_iff (M : Mat2) : mat_self_adjoint M ↔ M.m12 = M.m21 := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [mat_self_adjoint, mat_transpose, Mat2.mk.injEq]
  constructor
  · rintro ⟨-, h, -⟩; exact h.symm
  · intro h; simp [h]

/-- `mat_self_adjoint` is `Matrix.IsSymm`. -/
theorem mat_self_adjoint_iff_isSymm (M : Mat2) : mat_self_adjoint M ↔ (toMatrix M).IsSymm := by
  rw [Matrix.IsSymm, ← toMatrix_transpose, toMatrix.injective.eq_iff]; rfl

/-- `mat_self_adjoint` is `Matrix.IsHermitian` of the complexification. -/
theorem mat_self_adjoint_iff_isHermitian (M : Mat2) :
    mat_self_adjoint M ↔ ((toMatrix M).map (Nat.cast : ℕ → ℂ)).IsHermitian := by
  rw [mat_self_adjoint_iff, Matrix.IsHermitian, ← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, conjTranspose_apply, map_apply, toMatrix, Equiv.coe_fn_mk,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    Complex.star_def, Complex.conj_natCast, Nat.cast_inj]
  constructor
  · intro h; simp [h]
  · intro h; exact h.2.1

/-! ### Part 3: the Kronecker product -/

/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : mat_scale. -/
def mat_scale (k : ℕ) (M : Mat2) : Mat2 := ⟨k * M.m11, k * M.m12, k * M.m21, k * M.m22⟩

/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : Mat4. -/
structure Mat4 : Type where
  block11 : Mat2
  block12 : Mat2
  block21 : Mat2
  block22 : Mat2

/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : kronecker. -/
def kronecker (A B : Mat2) : Mat4 :=
  ⟨mat_scale A.m11 B, mat_scale A.m12 B, mat_scale A.m21 B, mat_scale A.m22 B⟩

/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : mat4_transpose. -/
def mat4_transpose (M : Mat4) : Mat4 :=
  ⟨mat_transpose M.block11, mat_transpose M.block21, mat_transpose M.block12,
    mat_transpose M.block22⟩

/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : mat4_self_adjoint. -/
def mat4_self_adjoint (M : Mat4) : Prop := mat4_transpose M = M

/-- The `(i,j)` block of a `Mat4`. -/
def Mat4.blk (M : Mat4) (i j : Fin 2) : Mat2 :=
  ![![M.block11, M.block12], ![M.block21, M.block22]] i j

/-- `Mat4` is `Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℕ`, rows/columns indexed by
(block, entry). -/
def toMatrix4 : Mat4 ≃ Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℕ where
  toFun M := Matrix.of fun p q => toMatrix (M.blk p.1 q.1) p.2 q.2
  invFun X :=
    ⟨toMatrix.symm (Matrix.of fun k l => X (0, k) (0, l)),
     toMatrix.symm (Matrix.of fun k l => X (0, k) (1, l)),
     toMatrix.symm (Matrix.of fun k l => X (1, k) (0, l)),
     toMatrix.symm (Matrix.of fun k l => X (1, k) (1, l))⟩
  left_inv _ := rfl
  right_inv X := by
    ext ⟨i, k⟩ ⟨j, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl

/-- The Rocq block Kronecker product is `Matrix.kronecker`. -/
theorem toMatrix4_kronecker (A B : Mat2) :
    toMatrix4 (kronecker A B) = toMatrix A ⊗ₖ toMatrix B := by
  ext ⟨i, k⟩ ⟨j, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl

theorem toMatrix4_transpose (M : Mat4) : toMatrix4 (mat4_transpose M) = (toMatrix4 M)ᵀ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl

/-- `mat4_self_adjoint` is `Matrix.IsSymm`. -/
theorem mat4_self_adjoint_iff_isSymm (M : Mat4) :
    mat4_self_adjoint M ↔ (toMatrix4 M).IsSymm := by
  rw [Matrix.IsSymm, ← toMatrix4_transpose, toMatrix4.injective.eq_iff]; rfl

/-! ### Part 4: the master lemma -/

/-- ORACLE: spectral-theory/KroneckerSelfAdjoint.v : scale_transpose. -/
theorem scale_transpose (k : ℕ) (M : Mat2) :
    mat_transpose (mat_scale k M) = mat_scale k (mat_transpose M) := rfl

/-- The Kronecker product of Hermitian matrices is Hermitian (general mathlib form). -/
theorem isHermitian_kronecker {R m n : Type*} [CommRing R] [StarRing R]
    {A : Matrix m m R} {B : Matrix n n R} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_kronecker, hA.eq, hB.eq]

/-- ORACLE: spectral-theory/KroneckerSelfAdjoint.v : kronecker_self_adjoint.
Proved through the identification: `(A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ` (`Matrix.kroneckerMap_transpose`). -/
theorem kronecker_self_adjoint (A B : Mat2) (HA : mat_self_adjoint A)
    (HB : mat_self_adjoint B) : mat4_self_adjoint (kronecker A B) := by
  rw [mat_self_adjoint_iff_isSymm] at HA HB
  rw [mat4_self_adjoint_iff_isSymm, toMatrix4_kronecker, Matrix.IsSymm,
    ← kroneckerMap_transpose, HA.eq, HB.eq]

/-! ### Part 5: phases -/

/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : Phase. -/
inductive Phase : Type
  | PosI
  | NegN
  deriving DecidableEq

open Phase

/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : eigenvalue_N.
(The identity function; it computes no eigenvalue.) -/
def eigenvalue_N (ph : Phase) : Phase :=
  match ph with
  | PosI => PosI
  | NegN => NegN

/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : eigenvalue_I. -/
def eigenvalue_I (_ : Phase) : Phase := PosI

/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : kronecker_eigenvalue. -/
def kronecker_eigenvalue : Phase → Phase → Phase
  | PosI, PosI => PosI
  | PosI, NegN => NegN
  | NegN, PosI => NegN
  | NegN, NegN => PosI

instance : Mul Phase := ⟨kronecker_eigenvalue⟩

theorem phase_mul_def (a b : Phase) : a * b = kronecker_eigenvalue a b := rfl

/-- `Phase` with `kronecker_eigenvalue` is the sign group `ℤˣ`. -/
def phaseMulEquiv : Phase ≃* ℤˣ where
  toFun | PosI => 1 | NegN => -1
  invFun u := if u = 1 then PosI else NegN
  left_inv a := by cases a <;> decide
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  map_mul' a b := by cases a <;> cases b <;> decide

/-- ORACLE: spectral-theory/KroneckerSelfAdjoint.v : kronecker_NN_is_I. -/
theorem kronecker_NN_is_I : kronecker_eigenvalue NegN NegN = PosI := rfl

/-- Every phase is `NegN` or `PosI`. -/
theorem phase_cases (x : Phase) : x = NegN ∨ x = PosI := by cases x <;> simp

/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : is_critical_eigenvalue. -/
def is_critical_eigenvalue (ph : Phase) : Prop := ph = NegN

/-- ORACLE: spectral-theory/KroneckerSelfAdjoint.v : N_tensor_I_critical.
**Tautological**: it is an instance of `phase_cases`, true of every phase. -/
theorem N_tensor_I_critical (phB : Phase) :
    kronecker_eigenvalue NegN phB = NegN ∨ kronecker_eigenvalue NegN phB = PosI :=
  phase_cases _

/-! ### Part 5 (honest version): actual eigenvalues of Kronecker products -/

/-- **Eigenvalues multiply under `⊗ₖ`:** if `A v = λ v` and `B w = μ w` then
`(A ⊗ₖ B)(v ⊗ w) = λμ (v ⊗ w)`. Absent from the Rocq file (claimed only in a comment). -/
theorem kronecker_mulVec_eigen {R m n : Type*} [CommRing R] [Fintype m] [Fintype n]
    (A : Matrix m m R) (B : Matrix n n R) (v : m → R) (w : n → R) (lam mu : R)
    (hA : A *ᵥ v = lam • v) (hB : B *ᵥ w = mu • w) :
    (A ⊗ₖ B) *ᵥ (fun p => v p.1 * w p.2) = (lam * mu) • fun p => v p.1 * w p.2 := by
  funext ⟨i, k⟩
  have h1 := congrFun hA i
  have h2 := congrFun hB k
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1 h2
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Pi.smul_apply,
    smul_eq_mul]
  calc ∑ x, ∑ y, A i x * B k y * (v x * w y)
      = (∑ x, A i x * v x) * (∑ y, B k y * w y) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        ring
    _ = lam * mu * (v i * w k) := by rw [h1, h2]; ring

/-- `N` and `I` over `ℝ`. -/
noncomputable def NR : Matrix (Fin 2) (Fin 2) ℝ := (toMatrix mat_N).map (Nat.cast : ℕ → ℝ)

theorem NR_eq : NR = !![0, 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [NR, toMatrix, mat_N]

theorem IR_eq : (toMatrix mat_I).map (Nat.cast : ℕ → ℝ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toMatrix, mat_I]

/-- `[1,1]` is a `+1` eigenvector of `N`. -/
theorem NR_eigen_pos : NR *ᵥ ![1, 1] = (1 : ℝ) • ![1, 1] := by
  rw [NR_eq]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- `[1,−1]` is a `−1` eigenvector of `N`. -/
theorem NR_eigen_neg : NR *ᵥ ![1, -1] = (-1 : ℝ) • ![1, -1] := by
  rw [NR_eq]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-! ### Part 6–7: the "zeta" phase -/

/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : prime_operator_phase. -/
def prime_operator_phase (is_ramified : Bool) : Phase := if is_ramified then NegN else PosI

/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : euler_product_phase. -/
def euler_product_phase (prime_phases : List Phase) : Phase :=
  prime_phases.foldl (fun acc ph => kronecker_eigenvalue acc ph) PosI

/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : is_zeta_zero. -/
def is_zeta_zero (phases : List Phase) : Prop := euler_product_phase phases = NegN

theorem phaseMulEquiv_foldl (l : List Phase) (acc : Phase) :
    phaseMulEquiv (l.foldl (fun acc ph => kronecker_eigenvalue acc ph) acc)
      = phaseMulEquiv acc * (-1) ^ l.count NegN := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, ← phase_mul_def, map_mul, List.count_cons]
    have hP : phaseMulEquiv PosI = 1 := rfl
    have hN : phaseMulEquiv NegN = -1 := rfl
    cases a
    · rw [hP, mul_one]; rfl
    · rw [hN, show (NegN == NegN) = true from rfl, if_pos rfl, pow_succ, mul_assoc,
        (Commute.neg_one_left _).eq]

/-- The honest content of `is_zeta_zero`: an odd number of `NegN` entries. -/
theorem is_zeta_zero_iff_odd (l : List Phase) : is_zeta_zero l ↔ Odd (l.count NegN) := by
  have h := phaseMulEquiv_foldl l PosI
  have hP : phaseMulEquiv PosI = 1 := rfl
  have hN : phaseMulEquiv NegN = -1 := rfl
  rw [hP, one_mul] at h
  rw [is_zeta_zero, euler_product_phase, ← phaseMulEquiv.injective.eq_iff, h, hN]
  rcases Nat.even_or_odd (l.count NegN) with he | ho
  · rw [he.neg_one_pow]
    simp only [Nat.not_odd_iff_even.mpr he, iff_false]
    decide
  · rw [ho.neg_one_pow]; simp [ho]

/-- ORACLE: spectral-theory/KroneckerSelfAdjoint.v : zeta_zeros_are_N_phase.
**Literally `P → P`**: `is_zeta_zero` is defined as the conclusion. See
`is_zeta_zero_iff_odd` for what the predicate actually says (nothing about ζ). -/
theorem zeta_zeros_are_N_phase (phases : List Phase) (H : is_zeta_zero phases) :
    euler_product_phase phases = NegN := H

/-- Every phase squares to `PosI`. -/
theorem phase_sq (ph : Phase) : kronecker_eigenvalue ph ph = PosI := by cases ph <;> rfl

/-- ORACLE: spectral-theory/KroneckerSelfAdjoint.v : N_phase_is_critical_line.
Only says `NegN·NegN = PosI`; the hypothesis is unnecessary (`phase_sq`), and nothing about
`1/2` or the critical line is involved. -/
theorem N_phase_is_critical_line (ph : Phase) (_ : ph = NegN) :
    kronecker_eigenvalue ph ph = PosI := phase_sq ph

/-! ### Part 8: the "Dirac operator" -/

/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : mat_add. -/
def mat_add (A B : Mat2) : Mat2 :=
  ⟨A.m11 + B.m11, A.m12 + B.m12, A.m21 + B.m21, A.m22 + B.m22⟩

/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : dirac_operator. -/
def dirac_operator : Mat4 := kronecker mat_N mat_I

/-- ORACLE: spectral-theory/KroneckerSelfAdjoint.v : dirac_is_self_adjoint. -/
theorem dirac_is_self_adjoint : mat4_self_adjoint dirac_operator :=
  kronecker_self_adjoint _ _ N_self_adjoint I_self_adjoint

/-- The Dirac operator over `ℝ`: `N ⊗ₖ 1`. -/
noncomputable def diracR : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (toMatrix4 dirac_operator).map (Nat.cast : ℕ → ℝ)

theorem diracR_eq : diracR = NR ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [← IR_eq, diracR, dirac_operator, toMatrix4_kronecker, NR]
  ext p q; simp

/-- The Dirac operator is Hermitian over `ℝ` (bundled form of `dirac_is_self_adjoint`). -/
theorem diracR_isHermitian : diracR.IsHermitian := by
  rw [diracR_eq]
  refine isHermitian_kronecker ?_ (Matrix.isHermitian_one)
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, NR_eq]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- **The "Hilbert–Pólya operator" is an involution.** -/
theorem dirac_sq : diracR * diracR = 1 := by
  have hN : NR * NR = 1 := by
    rw [NR_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  rw [diracR_eq, ← mul_kronecker_mul, hN, Matrix.mul_one, one_kronecker_one]

/-- **Its only eigenvalues are `±1`.** So it cannot carry the zeta zeros as eigenvalues. -/
theorem dirac_eigenvalue (v : Fin 2 × Fin 2 → ℝ) (c : ℝ) (hv : v ≠ 0)
    (h : diracR *ᵥ v = c • v) : c = 1 ∨ c = -1 := by
  have h2 : v = (c * c) • v := by
    calc v = (diracR * diracR) *ᵥ v := by rw [dirac_sq, one_mulVec]
      _ = (c * c) • v := by
        rw [← mulVec_mulVec, h, mulVec_smul, h, smul_smul]
  have hc : c * c = 1 := by
    by_contra hne
    apply hv
    have : (1 - c * c) • v = 0 := by rw [sub_smul, one_smul, ← h2, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
  have : (c - 1) * (c + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp this with h' | h'
  · left; linarith
  · right; linarith

/-- `+1` is an eigenvalue of the Dirac operator (eigenvector `[1,1] ⊗ e₀`). -/
theorem dirac_has_eigenvalue_one :
    diracR *ᵥ (fun p => ![(1 : ℝ), 1] p.1 * (Pi.single 0 1 : Fin 2 → ℝ) p.2)
      = (1 * 1 : ℝ) • (fun p => ![(1 : ℝ), 1] p.1 * (Pi.single 0 1 : Fin 2 → ℝ) p.2) := by
  rw [diracR_eq]
  exact kronecker_mulVec_eigen _ _ _ _ _ _ NR_eigen_pos (by rw [one_mulVec, one_smul])

/-- `−1` is an eigenvalue of the Dirac operator (eigenvector `[1,−1] ⊗ e₀`). -/
theorem dirac_has_eigenvalue_neg_one :
    diracR *ᵥ (fun p => ![(1 : ℝ), -1] p.1 * (Pi.single 0 1 : Fin 2 → ℝ) p.2)
      = (-1 * 1 : ℝ) • (fun p => ![(1 : ℝ), -1] p.1 * (Pi.single 0 1 : Fin 2 → ℝ) p.2) := by
  rw [diracR_eq]
  exact kronecker_mulVec_eigen _ _ _ _ _ _ NR_eigen_neg (by rw [one_mulVec, one_smul])

/-! ### Part 9: `Sym3` -/

/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : Sym3. -/
inductive Sym3 : Type
  | I_s
  | N_s
  | F_s
  deriving DecidableEq

open Sym3

/-- ORACLE (definition): spectral-theory/KroneckerSelfAdjoint.v : sym_op. -/
def sym_op : Sym3 → Sym3 → Sym3
  | I_s, x => x
  | x, I_s => x
  | N_s, N_s => I_s
  | F_s, _ => F_s
  | _, F_s => F_s

/-- ORACLE: spectral-theory/KroneckerSelfAdjoint.v : kronecker_is_sym_op.
A case-by-case restatement of the definition of `sym_op`; no Kronecker product occurs. -/
theorem kronecker_is_sym_op (a b : Sym3) :
    sym_op a b =
      match a, b with
      | I_s, x => x
      | x, I_s => x
      | N_s, N_s => I_s
      | F_s, _ => F_s
      | _, F_s => F_s := by
  cases a <;> cases b <;> rfl

/-- ORACLE: spectral-theory/KroneckerSelfAdjoint.v : sym_op_self_adjoint.
This is **commutativity** of `sym_op` (= of `SignType` multiplication, via `sym3MulEquiv`),
not self-adjointness of any operator. -/
theorem sym_op_self_adjoint (a b : Sym3) : sym_op a b = sym_op b a := by
  cases a <;> cases b <;> rfl

instance : Mul Sym3 := ⟨sym_op⟩

/-- `(Sym3, sym_op)` is `(SignType, *)`: `I_s, N_s, F_s ↦ 1, −1, 0`. -/
def sym3MulEquiv : Sym3 ≃* SignType where
  toFun | I_s => 1 | N_s => -1 | F_s => 0
  invFun | SignType.pos => I_s | SignType.neg => N_s | SignType.zero => F_s
  left_inv a := by cases a <;> rfl
  right_inv s := by cases s <;> rfl
  map_mul' a b := by cases a <;> cases b <;> rfl

/-- ORACLE: spectral-theory/KroneckerSelfAdjoint.v : KRONECKER_IS_HILBERT_POLYA_OPERATOR.
The conjunction of the results above. Despite the name, it contains no statement about ζ;
the operator it concerns has spectrum `{±1}` (`dirac_eigenvalue`). -/
theorem KRONECKER_IS_HILBERT_POLYA_OPERATOR :
    mat_self_adjoint mat_N ∧ mat_self_adjoint mat_I ∧ mat_self_adjoint mat_F ∧
    mat4_self_adjoint (kronecker mat_N mat_I) ∧ mat4_self_adjoint (kronecker mat_N mat_N) ∧
    kronecker_eigenvalue NegN NegN = PosI ∧ kronecker_eigenvalue NegN PosI = NegN ∧
    (∀ ph, ph = NegN → kronecker_eigenvalue ph ph = PosI) ∧
    (∀ a b : Sym3, sym_op a b = sym_op b a) :=
  ⟨N_self_adjoint, I_self_adjoint, F_self_adjoint, dirac_is_self_adjoint,
    kronecker_self_adjoint _ _ N_self_adjoint N_self_adjoint, rfl, rfl,
    N_phase_is_critical_line, sym_op_self_adjoint⟩

end TDLean.Spectral.KroneckerSelfAdjoint
