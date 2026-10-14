/-
  TDLean.Spectral.WalshHadamard

  ORACLE: spectral-theory/WalshHadamard.v

  WHAT IS ACTUALLY PROVED. On the group `P3 = 𝔽₂³` (three Booleans under componentwise xor),
  with characters `χ(a, y) = (−1)^{⟨a,y⟩}` and the Walsh–Hadamard transform
  `WH f y = ∑ₓ χ(x, y) f(x)` on `ℤ`-valued signals: `χ` is symmetric and multiplicative in its
  first argument; `WH ∘ WH = 8 · id`; the shift theorem `WH(f(a ⊕ ·)) = χ(a, ·) · WH f`; the
  xor-convolution theorem `WH(f ⋆ g) = WH f · WH g`; and the special case `a = (1,1,1)`
  ("apex"), whose multiplier is `±1`. Plus three computed spectra.

  MATHLIB IDENTIFICATIONS (the bundled objects).
  * `hadamard : Matrix P3 P3 ℤ`, `hadamard i j = χ(i, j)`; `WH f = hadamard *ᵥ f`
    (`WH_eq_mulVec`), so `WH` is the linear map `WHlin = Matrix.mulVecLin hadamard`.
  * `hadamard.IsSymm` and `hadamard * hadamard = 8 • 1` (`hadamard_mul_self`, i.e. `H Hᵀ = 8 I`,
    the orthogonality of the Sylvester–Hadamard matrix).
  * Sylvester's construction: `hadamard` is the reindexed triple Kronecker power
    `H₂ ⊗ₖ H₂ ⊗ₖ H₂` (`hadamard_eq_kronecker`), along `P3 ≃ (Bool × Bool) × Bool`.

  FINDINGS. All statements correct as stated. The Coq proofs are 8- or 64-way case splits
  (`WH_involution`, `WH_shift`, `WH_conv` each case-split all points); the Lean proofs are the
  same finite computation. `apex_involutive_spectrum` is `χ² = 1`, true for every character.
  `delta0` is a convoluted Boolean expression whose value is `1` exactly at `0`
  (`delta0_eq`).

  AXIOMS: the master theorem and `hadamard_eq_kronecker` report `[propext, Quot.sound]` (no
  `Classical.choice`); `hadamard_mul_self` reports `[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

namespace TDLean.Spectral.WalshHadamard

/-! ## Section 1: the group `𝔽₂³` -/

/-- ORACLE: spectral-theory/WalshHadamard.v : P3. -/
@[ext] structure P3 where
  c0 : Bool
  c1 : Bool
  c2 : Bool
  deriving DecidableEq, Repr

/-- ORACLE: spectral-theory/WalshHadamard.v : xor3. -/
def xor3 (a b : P3) : P3 := ⟨xor a.c0 b.c0, xor a.c1 b.c1, xor a.c2 b.c2⟩

/-- ORACLE: spectral-theory/WalshHadamard.v : zero3. -/
def zero3 : P3 := ⟨false, false, false⟩

/-- ORACLE: spectral-theory/WalshHadamard.v : allP. -/
def allP : List P3 :=
  [⟨false, false, false⟩, ⟨false, false, true⟩, ⟨false, true, false⟩, ⟨false, true, true⟩,
    ⟨true, false, false⟩, ⟨true, false, true⟩, ⟨true, true, false⟩, ⟨true, true, true⟩]

theorem allP_nodup : allP.Nodup := by decide

theorem mem_allP (x : P3) : x ∈ allP := by
  rcases x with ⟨_ | _, _ | _, _ | _⟩ <;> decide

instance : Fintype P3 := ⟨⟨allP, allP_nodup⟩, mem_allP⟩

/-- Sums over `P3` are the Coq `fold_right Z.add 0 (map _ allP)`. -/
theorem sum_univ_eq {M : Type*} [AddCommMonoid M] (F : P3 → M) :
    ∑ x, F x = (allP.map F).sum := rfl

/-! ## Section 2: characters -/

/-- ORACLE: spectral-theory/WalshHadamard.v : dot. -/
def dot (a y : P3) : Bool := xor (xor (a.c0 && y.c0) (a.c1 && y.c1)) (a.c2 && y.c2)

/-- ORACLE: spectral-theory/WalshHadamard.v : signb. -/
def signb (b : Bool) : ℤ := if b then -1 else 1

/-- ORACLE: spectral-theory/WalshHadamard.v : chi. -/
def chi (a y : P3) : ℤ := signb (dot a y)

/-! ## Section 3: the transform -/

/-- ORACLE: spectral-theory/WalshHadamard.v : Signal. -/
abbrev Signal := P3 → ℤ

/-- ORACLE: spectral-theory/WalshHadamard.v : WH. -/
def WH (f : Signal) : Signal := fun y => (allP.map fun x => chi x y * f x).sum

/-- ORACLE: spectral-theory/WalshHadamard.v : translate. -/
def translate (a : P3) (f : Signal) : Signal := fun x => f (xor3 a x)

/-- ORACLE: spectral-theory/WalshHadamard.v : conv. -/
def conv (f g : Signal) : Signal := fun z => (allP.map fun x => f x * g (xor3 x z)).sum

/-! ## Section 4: character algebra -/

/-- ORACLE: spectral-theory/WalshHadamard.v : signb_xorb. -/
theorem signb_xorb (p q : Bool) : signb (xor p q) = signb p * signb q := by
  cases p <;> cases q <;> rfl

/-- ORACLE: spectral-theory/WalshHadamard.v : dot_sym. -/
theorem dot_sym (a y : P3) : dot a y = dot y a := by
  simp [dot, Bool.and_comm]

/-- ORACLE: spectral-theory/WalshHadamard.v : chi_sym. -/
theorem chi_sym (a y : P3) : chi a y = chi y a := by rw [chi, dot_sym]; rfl

/-- ORACLE: spectral-theory/WalshHadamard.v : dot_xor_l. -/
theorem dot_xor_l (a b y : P3) : dot (xor3 a b) y = xor (dot a y) (dot b y) := by
  rcases a with ⟨_ | _, _ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _, _ | _⟩ <;>
    rcases y with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

/-- ORACLE: spectral-theory/WalshHadamard.v : chi_xor_l. -/
theorem chi_xor_l (a b y : P3) : chi (xor3 a b) y = chi a y * chi b y := by
  rw [chi, dot_xor_l, signb_xorb]; rfl

/-! ## Section 5: main theorems -/

/-- ORACLE: spectral-theory/WalshHadamard.v : WH_symmetric. (Restates `chi_sym`.) -/
theorem WH_symmetric (x y : P3) : chi x y = chi y x := chi_sym x y

/-- ORACLE: spectral-theory/WalshHadamard.v : WH_involution. `H² = 8 I`. -/
theorem WH_involution (f : Signal) (y : P3) : WH (WH f) y = 8 * f y := by
  rcases y with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [WH, allP, chi, dot, signb] <;> ring

/-- ORACLE: spectral-theory/WalshHadamard.v : WH_shift. -/
theorem WH_shift (a : P3) (f : Signal) (y : P3) : WH (translate a f) y = chi a y * WH f y := by
  rcases a with ⟨_ | _, _ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [WH, translate, allP, chi, dot, signb, xor3] <;> ring

/-- ORACLE: spectral-theory/WalshHadamard.v : WH_conv. -/
theorem WH_conv (f g : Signal) (y : P3) : WH (conv f g) y = WH f y * WH g y := by
  rcases y with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [WH, conv, allP, chi, dot, signb, xor3] <;> ring

/-! ## Section 6: the apex reflection -/

/-- ORACLE: spectral-theory/WalshHadamard.v : DIAG. -/
def DIAG : P3 := ⟨true, true, true⟩

/-- ORACLE: spectral-theory/WalshHadamard.v : apex. -/
def apex (f : Signal) : Signal := translate DIAG f

/-- ORACLE: spectral-theory/WalshHadamard.v : apex_is_sign_flip. (`WH_shift` at `DIAG`.) -/
theorem apex_is_sign_flip (f : Signal) (y : P3) : WH (apex f) y = chi DIAG y * WH f y :=
  WH_shift DIAG f y

/-- ORACLE: spectral-theory/WalshHadamard.v : apex_eigenvalue_pm1. -/
theorem apex_eigenvalue_pm1 (y : P3) : chi DIAG y = 1 ∨ chi DIAG y = -1 := by
  unfold chi signb; split <;> simp

/-- ORACLE: spectral-theory/WalshHadamard.v : apex_involutive_spectrum. -/
theorem apex_involutive_spectrum (y : P3) : chi DIAG y * chi DIAG y = 1 := by
  rcases apex_eigenvalue_pm1 y with h | h <;> rw [h] <;> rfl

/-! ## Section 7: concrete spectra -/

/-- ORACLE: spectral-theory/WalshHadamard.v : delta0. -/
def delta0 : Signal := fun x =>
  if x.c0 && (x.c1 || x.c2) then 0 else if x.c0 || (x.c1 || x.c2) then 0 else 1

theorem delta0_eq (x : P3) : delta0 x = if x = zero3 then 1 else 0 := by
  rcases x with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

/-- ORACLE: spectral-theory/WalshHadamard.v : delta0_at_zero. -/
theorem delta0_at_zero : delta0 zero3 = 1 := rfl

/-- ORACLE: spectral-theory/WalshHadamard.v : WH_delta0_flat. -/
theorem WH_delta0_flat : allP.map (WH delta0) = [1, 1, 1, 1, 1, 1, 1, 1] := by decide

/-- ORACLE: spectral-theory/WalshHadamard.v : flat. -/
def flat : Signal := fun _ => 1

/-- ORACLE: spectral-theory/WalshHadamard.v : WH_flat_spike. -/
theorem WH_flat_spike : allP.map (WH flat) = [8, 0, 0, 0, 0, 0, 0, 0] := by decide

/-! ## Master theorem -/

/-- ORACLE: spectral-theory/WalshHadamard.v : walsh_hadamard_is_a_fourier_transform. -/
theorem walsh_hadamard_is_a_fourier_transform :
    (∀ x y, chi x y = chi y x) ∧
    (∀ f y, WH (WH f) y = 8 * f y) ∧
    (∀ a f y, WH (translate a f) y = chi a y * WH f y) ∧
    (∀ f g y, WH (conv f g) y = WH f y * WH g y) ∧
    (∀ f y, WH (apex f) y = chi DIAG y * WH f y) ∧
    (∀ y, chi DIAG y = 1 ∨ chi DIAG y = -1) :=
  ⟨chi_sym, WH_involution, WH_shift, WH_conv, apex_is_sign_flip, apex_eigenvalue_pm1⟩

/-! ## Identification with mathlib matrices -/

open Matrix

/-- The `8 × 8` Sylvester–Hadamard matrix. -/
def hadamard : Matrix P3 P3 ℤ := Matrix.of chi

theorem hadamard_isSymm : hadamard.IsSymm := by
  ext i j; exact chi_sym j i

/-- `WH` is multiplication by the Hadamard matrix. -/
theorem WH_eq_mulVec (f : Signal) : WH f = hadamard *ᵥ f := by
  funext y
  simp only [WH, mulVec, dotProduct, hadamard, of_apply, sum_univ_eq, chi_sym y]

/-- `WH` as a bundled `ℤ`-linear map. -/
def WHlin : Signal →ₗ[ℤ] Signal := Matrix.mulVecLin hadamard

theorem WHlin_apply (f : Signal) : WHlin f = WH f := (WH_eq_mulVec f).symm

/-- `H · H = 8 I` (with `H = Hᵀ`, this is the orthogonality `H Hᵀ = 8 I`). -/
theorem hadamard_mul_self : hadamard * hadamard = (8 : ℤ) • (1 : Matrix P3 P3 ℤ) := by
  ext i j
  have := WH_involution (fun x => if x = j then 1 else 0) i
  rw [WH_eq_mulVec, WH_eq_mulVec, mulVec_mulVec] at this
  simp only [mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at this
  rw [this, show ((8 : ℤ) • (1 : Matrix P3 P3 ℤ)) i j = 8 * (1 : Matrix P3 P3 ℤ) i j from
    Matrix.smul_apply _ _ _ _, Matrix.one_apply]
  split <;> simp

theorem hadamard_mul_transpose : hadamard * hadamardᵀ = (8 : ℤ) • (1 : Matrix P3 P3 ℤ) := by
  rw [hadamard_isSymm.eq, hadamard_mul_self]

/-- The `2 × 2` Hadamard matrix `[[1, 1], [1, -1]]`, indexed by `Bool`. -/
def H2 : Matrix Bool Bool ℤ := Matrix.of fun a b => if a && b then -1 else 1

/-- `P3 ≃ (Bool × Bool) × Bool`. -/
def P3equiv : P3 ≃ (Bool × Bool) × Bool where
  toFun x := ((x.c0, x.c1), x.c2)
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Sylvester's construction: `hadamard = H₂ ⊗ H₂ ⊗ H₂` (reindexed). -/
theorem hadamard_eq_kronecker :
    hadamard = Matrix.reindex P3equiv.symm P3equiv.symm
      (Matrix.kronecker (Matrix.kronecker H2 H2) H2) := by
  ext i j
  rcases i with ⟨_ | _, _ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

end TDLean.Spectral.WalshHadamard
