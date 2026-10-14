/-
  TDLean.Spectral.WalshHadamardHilbertQ

  ORACLE: spectral-theory/WalshHadamardHilbertQ.v

  WHAT IS ACTUALLY PROVED. On `ℚ`-valued signals over the 4-point square `Sq = 𝔽₂²`, with the
  standard inner product `⟨f, g⟩ = ∑ f g`, the 4×4 Walsh–Hadamard transform `WHq` and the
  reflection `Rop f = f(DS ⊕ ·)`: `⟨·,·⟩` is positive definite; `WHq` is self-adjoint, satisfies
  Parseval `⟨WHq f, WHq g⟩ = 4⟨f, g⟩` and `WHq² = 4`; `Uq = ½ WHq` is an isometric involution;
  `Rop` is a self-adjoint involution, so its `+1` and `−1` eigenvectors are orthogonal.

  TRANSCRIPTION. Coq's `Qeq` (`==`) becomes `=` on mathlib's `ℚ` (a quotient-free normalised
  structure, so the two agree). The Coq file's point is that it avoids the classical Reals
  axioms; in Lean, `ℚ` is constructive too, but `ring`/`nlinarith` over the ordered field ℚ
  route through `Classical.choice` (LEDGER.md §2), so the axiom-freeness does NOT transfer.

  MATHLIB IDENTIFICATIONS (bundled).
  * `innerQ f g = f ⬝ᵥ g` (`innerQ_eq_dotProduct`).
  * `hadamardQ : Matrix Sq Sq ℚ` with `WHq f = hadamardQ *ᵥ f`; `hadamardQ.IsHermitian`
    (ℚ has trivial star) and `hadamardQ * hadamardQ = 4 • 1`.
  * `½ hadamardQ ∈ Matrix.orthogonalGroup Sq ℚ` (`Uq_mem_orthogonalGroup`) -- the bundled
    content of `Uq_isometry` + `Uq_involution`.
  * `Rop` is the permutation matrix of `xorS DS` and is also `IsHermitian`
    (`ropMatrix_isHermitian`).

  FINDINGS. All statements correct. `eigenspaces_orthogonal` is the general fact "eigenvectors
  of a self-adjoint operator for distinct eigenvalues are orthogonal", specialised to `±1`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]` for most results (see above).
-/
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Orthogonal
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Star
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace TDLean.Spectral.WalshHadamardHilbertQ

/-! ## Section 0: the square and the signal space -/

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : Sq. -/
@[ext] structure Sq where
  s0 : Bool
  s1 : Bool
  deriving DecidableEq, Repr

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : xorS. -/
def xorS (a b : Sq) : Sq := ⟨xor a.s0 b.s0, xor a.s1 b.s1⟩

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : ZS. -/
def ZS : Sq := ⟨false, false⟩
/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : RS. -/
def RS : Sq := ⟨false, true⟩
/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : IS. -/
def IS : Sq := ⟨true, false⟩
/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : DS. -/
def DS : Sq := ⟨true, true⟩

instance : Fintype Sq :=
  ⟨⟨[ZS, RS, IS, DS], by decide⟩, fun x => by rcases x with ⟨_ | _, _ | _⟩ <;> decide⟩

theorem sum_univ_eq {M : Type*} [AddCommMonoid M] (F : Sq → M) :
    ∑ x, F x = F ZS + (F RS + (F IS + (F DS + 0))) := rfl

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : dotS. -/
def dotS (a y : Sq) : Bool := xor (a.s0 && y.s0) (a.s1 && y.s1)

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : chr. -/
def chr (a y : Sq) : ℚ := if dotS a y then -1 else 1

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : Sig. -/
abbrev Sig := Sq → ℚ

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : innerQ. -/
def innerQ (f g : Sig) : ℚ := f ZS * g ZS + f RS * g RS + f IS * g IS + f DS * g DS

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : WHq. -/
def WHq (f : Sig) : Sig := fun y =>
  chr ZS y * f ZS + chr RS y * f RS + chr IS y * f IS + chr DS y * f DS

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : Uq. -/
def Uq (f : Sig) : Sig := fun y => (1 / 2 : ℚ) * WHq f y

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : Rop. -/
def Rop (f : Sig) : Sig := fun c => f (xorS DS c)

/-! ## Section 1: the inner product -/

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : innerQ_pos. -/
theorem innerQ_pos (f : Sig) : 0 ≤ innerQ f f := by
  unfold innerQ
  have a := mul_self_nonneg (f ZS); have b := mul_self_nonneg (f RS)
  have c := mul_self_nonneg (f IS); have d := mul_self_nonneg (f DS)
  linarith

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : innerQ_definite. -/
theorem innerQ_definite (f : Sig) (h : innerQ f f = 0) :
    f ZS = 0 ∧ f RS = 0 ∧ f IS = 0 ∧ f DS = 0 := by
  unfold innerQ at h
  have a := mul_self_nonneg (f ZS); have b := mul_self_nonneg (f RS)
  have c := mul_self_nonneg (f IS); have d := mul_self_nonneg (f DS)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply mul_self_eq_zero.mp <;> linarith

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : innerQ_congr. (With Leibniz `=` this
  is `congrArg`; it is kept for the record.) -/
theorem innerQ_congr (f f' g g' : Sig) (hf : ∀ c, f c = f' c) (hg : ∀ c, g c = g' c) :
    innerQ f g = innerQ f' g' := by
  rw [funext hf, funext hg]

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : innerQ_neg_r. -/
theorem innerQ_neg_r (f g : Sig) : innerQ f (fun c => -g c) = -innerQ f g := by
  unfold innerQ; ring

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : innerQ_scale2. -/
theorem innerQ_scale2 (a b : ℚ) (f g : Sig) :
    innerQ (fun c => a * f c) (fun c => b * g c) = a * b * innerQ f g := by
  unfold innerQ; ring

/-! ## Section 2: `WHq` -/

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : WHq_self_adjoint. -/
theorem WHq_self_adjoint (f g : Sig) : innerQ (WHq f) g = innerQ f (WHq g) := by
  simp [innerQ, WHq, chr, dotS, ZS, RS, IS, DS]; ring

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : WHq_parseval. -/
theorem WHq_parseval (f g : Sig) : innerQ (WHq f) (WHq g) = 4 * innerQ f g := by
  simp [innerQ, WHq, chr, dotS, ZS, RS, IS, DS]; ring

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : WHq_involution. -/
theorem WHq_involution (f : Sig) (y : Sq) : WHq (WHq f) y = 4 * f y := by
  rcases y with ⟨_ | _, _ | _⟩ <;> simp [WHq, chr, dotS, ZS, RS, IS, DS] <;> ring

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : WHq_scale. -/
theorem WHq_scale (a : ℚ) (f : Sig) (y : Sq) : WHq (fun x => a * f x) y = a * WHq f y := by
  simp only [WHq]; ring

/-! ## Section 3: the unitary `Uq` -/

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : Uq_involution. -/
theorem Uq_involution (f : Sig) (y : Sq) : Uq (Uq f) y = f y := by
  change (1 / 2 : ℚ) * WHq (fun x => (1 / 2 : ℚ) * WHq f x) y = f y
  rw [WHq_scale, WHq_involution]; ring

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : Uq_isometry. -/
theorem Uq_isometry (f g : Sig) : innerQ (Uq f) (Uq g) = innerQ f g := by
  change innerQ (fun c => (1 / 2 : ℚ) * WHq f c) (fun c => (1 / 2 : ℚ) * WHq g c) = _
  rw [innerQ_scale2, WHq_parseval]; ring

/-! ## Section 4: the reflection `Rop` -/

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : Rop_self_adjoint. -/
theorem Rop_self_adjoint (f g : Sig) : innerQ (Rop f) g = innerQ f (Rop g) := by
  simp [innerQ, Rop, xorS, ZS, RS, IS, DS]; ring

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : Rop_involution. -/
theorem Rop_involution (f : Sig) (c : Sq) : Rop (Rop f) c = f c := by
  rcases c with ⟨_ | _, _ | _⟩ <;> rfl

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : eigenspaces_orthogonal. -/
theorem eigenspaces_orthogonal (f g : Sig) (hf : ∀ c, Rop f c = f c)
    (hg : ∀ c, Rop g c = -g c) : innerQ f g = 0 := by
  have K : innerQ f g = -innerQ f g := by
    calc innerQ f g = innerQ (Rop f) g := innerQ_congr _ _ _ _ (fun c => (hf c).symm) (fun _ => rfl)
      _ = innerQ f (Rop g) := Rop_self_adjoint f g
      _ = innerQ f (fun c => -g c) := innerQ_congr _ _ _ _ (fun _ => rfl) hg
      _ = -innerQ f g := innerQ_neg_r f g
  linarith

/-! ## Master theorem -/

/-- ORACLE: spectral-theory/WalshHadamardHilbertQ.v : walsh_hadamard_hilbert_Q. -/
theorem walsh_hadamard_hilbert_Q :
    (∀ f, 0 ≤ innerQ f f) ∧
    (∀ f, innerQ f f = 0 → f ZS = 0 ∧ f RS = 0 ∧ f IS = 0 ∧ f DS = 0) ∧
    (∀ f g, innerQ (WHq f) g = innerQ f (WHq g)) ∧
    (∀ f g, innerQ (WHq f) (WHq g) = 4 * innerQ f g) ∧
    (∀ f g, innerQ (Uq f) (Uq g) = innerQ f g) ∧
    (∀ f y, Uq (Uq f) y = f y) ∧
    (∀ f g, innerQ (Rop f) g = innerQ f (Rop g)) ∧
    (∀ f c, Rop (Rop f) c = f c) ∧
    (∀ f g, (∀ c, Rop f c = f c) → (∀ c, Rop g c = -g c) → innerQ f g = 0) :=
  ⟨innerQ_pos, innerQ_definite, WHq_self_adjoint, WHq_parseval, Uq_isometry, Uq_involution,
    Rop_self_adjoint, Rop_involution, eigenspaces_orthogonal⟩

/-! ## Identification with mathlib matrices -/

open Matrix

theorem innerQ_eq_dotProduct (f g : Sig) : innerQ f g = f ⬝ᵥ g := by
  simp only [innerQ, dotProduct, sum_univ_eq]; ring

/-- The 4×4 Hadamard matrix over `ℚ`. -/
def hadamardQ : Matrix Sq Sq ℚ := Matrix.of chr

theorem WHq_eq_mulVec (f : Sig) : WHq f = hadamardQ *ᵥ f := by
  funext y
  rcases y with ⟨_ | _, _ | _⟩ <;>
    simp [WHq, mulVec, dotProduct, sum_univ_eq, hadamardQ, chr, dotS, ZS, RS, IS, DS] <;> ring

theorem hadamardQ_isHermitian : hadamardQ.IsHermitian := by
  ext i j
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
    simp [hadamardQ, chr, dotS]

theorem hadamardQ_isSymm : hadamardQ.IsSymm := by
  ext i j
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
    simp [hadamardQ, chr, dotS]

theorem hadamardQ_mul_self : hadamardQ * hadamardQ = (4 : ℚ) • (1 : Matrix Sq Sq ℚ) := by
  ext i j
  have := WHq_involution (fun x => if x = j then 1 else 0) i
  rw [WHq_eq_mulVec, WHq_eq_mulVec, mulVec_mulVec] at this
  simp only [mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at this
  rw [this, show ((4 : ℚ) • (1 : Matrix Sq Sq ℚ)) i j = 4 * (1 : Matrix Sq Sq ℚ) i j from
    Matrix.smul_apply _ _ _ _, Matrix.one_apply]
  split <;> simp

/-- `Uq = ½ H` is an orthogonal matrix (bundles `Uq_isometry` and `Uq_involution`). -/
theorem Uq_mem_orthogonalGroup : ((1 / 2 : ℚ) • hadamardQ) ∈ Matrix.orthogonalGroup Sq ℚ := by
  rw [Matrix.mem_orthogonalGroup_iff, transpose_smul, hadamardQ_isSymm.eq, smul_mul_smul_comm,
    hadamardQ_mul_self, smul_smul]
  norm_num

/-- The permutation matrix of `Rop`. -/
def ropMatrix : Matrix Sq Sq ℚ := Matrix.of fun c d => if d = xorS DS c then 1 else 0

theorem Rop_eq_mulVec (f : Sig) : Rop f = ropMatrix *ᵥ f := by
  funext c
  rcases c with ⟨_ | _, _ | _⟩ <;> simp [Rop, mulVec, dotProduct, ropMatrix, xorS, DS]

theorem ropMatrix_isHermitian : ropMatrix.IsHermitian := by
  ext i j
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
    simp [ropMatrix, xorS, DS]

end TDLean.Spectral.WalshHadamardHilbertQ
