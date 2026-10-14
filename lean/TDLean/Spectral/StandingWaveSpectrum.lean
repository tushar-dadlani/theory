/-
  TDLean.Spectral.StandingWaveSpectrum

  ORACLE: spectral-theory/StandingWaveSpectrum.v

  WHAT IS PROVED. On the square `Q = 𝔽₂²` (two Booleans, componentwise xor), with characters
  `χ(a, y) = (−1)^{⟨a,y⟩}` and `WHq f y = ∑ₓ χ(x, y) f(x)` on `ℤ`-valued signals:
  the signal `amp c = fwd(c) − inf(c)`, read off `StandingWave`'s eight constants, is
  `(−1, 0, 0, 1)` on `(ZERO, REAL, IMAG, DIAG)`; translating by `DIAG` negates it; `WHq` is
  extensional, commutes with negation and satisfies the shift theorem; therefore `WHq amp`
  vanishes wherever `χ(DIAG, ·) = 1`, and it is `(0, −2, −2, 0)`.

  MATHLIB IDENTIFICATIONS. `WHq f = hadamardQ *ᵥ f` (`WHq_eq_mulVec`) with `hadamardQ` the
  reindexed Kronecker square `H₂ ⊗ₖ H₂` of `WalshHadamard.H2` (`hadamardQ_eq_kronecker`), and
  `hadamardQ * hadamardQ = 4 • 1` (`hadamardQ_mul_self`, from `WHq_involution`). Sums over
  `allQ` are `Finset.univ` sums (`sum_univ_eq`).

  FINDINGS. All statements are true as stated. `amp_values`, `amp_spectrum`,
  `spectrum_nodes_zero`, `spectrum_antinodes_carry_amplitude` are finite computations on
  the eight hard-coded constants of `StandingWave` (which `StandingWave.fwd_counts_derived`
  derives from the prism). `spectrum_vanishes_on_nodes` is the general fact that an
  odd function under translation by `a` has transform vanishing where `χ(a, ·) = 1`
  (`spectrum_vanishes_of_antisym`, proved for every signal).

  AXIOMS: the finite results report at most `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.StandingWave
import TDLean.Spectral.WalshHadamard

namespace TDLean.Spectral.StandingWaveSpectrum

open TDLean.Spectral.StandingWave

/-! ## Section 1: the square `𝔽₂²` -/

/-- ORACLE: spectral-theory/StandingWaveSpectrum.v : Q. -/
@[ext] structure Q where
  q0 : Bool
  q1 : Bool
  deriving DecidableEq, Repr

/-- ORACLE: spectral-theory/StandingWaveSpectrum.v : xorq. -/
def xorq (a b : Q) : Q := ⟨xor a.q0 b.q0, xor a.q1 b.q1⟩

/-- ORACLE: spectral-theory/StandingWaveSpectrum.v : allQ. -/
def allQ : List Q := [⟨false, false⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨true, true⟩]

theorem allQ_nodup : allQ.Nodup := by decide

theorem mem_allQ (x : Q) : x ∈ allQ := by rcases x with ⟨_ | _, _ | _⟩ <;> decide

instance : Fintype Q := ⟨⟨allQ, allQ_nodup⟩, mem_allQ⟩

theorem sum_univ_eq {M : Type*} [AddCommMonoid M] (F : Q → M) :
    ∑ x, F x = (allQ.map F).sum := rfl

def ZERO : Q := ⟨false, false⟩
def REAL : Q := ⟨false, true⟩
def IMAG : Q := ⟨true, false⟩
def DIAG : Q := ⟨true, true⟩

/-! ## Section 2: the transform -/

/-- ORACLE: spectral-theory/StandingWaveSpectrum.v : dotq. -/
def dotq (a y : Q) : Bool := xor (a.q0 && y.q0) (a.q1 && y.q1)

/-- ORACLE: spectral-theory/StandingWaveSpectrum.v : chiq. -/
def chiq (a y : Q) : ℤ := if dotq a y then -1 else 1

/-- ORACLE: spectral-theory/StandingWaveSpectrum.v : Sig. -/
abbrev Sig := Q → ℤ

/-- ORACLE: spectral-theory/StandingWaveSpectrum.v : WHq. -/
def WHq (f : Sig) : Sig := fun y => (allQ.map fun x => chiq x y * f x).sum

/-! ## Section 3: the amplitude -/

/-- ORACLE: spectral-theory/StandingWaveSpectrum.v : amp. -/
def amp (c : Q) : ℤ :=
  match c.q0, c.q1 with
  | false, false => (fwd_ZERO : ℤ) - inf_ZERO
  | false, true => (fwd_REAL : ℤ) - inf_REAL
  | true, false => (fwd_IMAG : ℤ) - inf_IMAG
  | true, true => (fwd_DIAG : ℤ) - inf_DIAG

/-- ORACLE: spectral-theory/StandingWaveSpectrum.v : amp_values. -/
theorem amp_values : amp ZERO = -1 ∧ amp REAL = 0 ∧ amp IMAG = 0 ∧ amp DIAG = 1 := by
  decide

/-- ORACLE: spectral-theory/StandingWaveSpectrum.v : amp_magnitudes_match_standingwave. -/
theorem amp_magnitudes_match_standingwave :
    |amp ZERO| = (amp_magnitude_ZERO : ℤ) ∧ |amp DIAG| = (amp_magnitude_DIAG : ℤ) := by
  decide

/-! ## Section 4: the apex reflection -/

/-- ORACLE: spectral-theory/StandingWaveSpectrum.v : apex. -/
def apex (f : Sig) : Sig := fun c => f (xorq DIAG c)

/-- ORACLE: spectral-theory/StandingWaveSpectrum.v : amp_apex_antisym. -/
theorem amp_apex_antisym (c : Q) : apex amp c = -amp c := by
  rcases c with ⟨_ | _, _ | _⟩ <;> decide

/-! ## Section 5: transform lemmas -/

/-- ORACLE: spectral-theory/StandingWaveSpectrum.v : WHq_ext. -/
theorem WHq_ext (f g : Sig) (y : Q) (h : ∀ x, f x = g x) : WHq f y = WHq g y := by
  simp only [WHq, h]

/-- ORACLE: spectral-theory/StandingWaveSpectrum.v : WHq_neg. -/
theorem WHq_neg (f : Sig) (y : Q) : WHq (fun x => -f x) y = -WHq f y := by
  rcases y with ⟨_ | _, _ | _⟩ <;> simp [WHq, allQ, chiq, dotq] <;> ring

/-- ORACLE: spectral-theory/StandingWaveSpectrum.v : WHq_shift. -/
theorem WHq_shift (a : Q) (f : Sig) (y : Q) :
    WHq (fun x => f (xorq a x)) y = chiq a y * WHq f y := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;>
    simp [WHq, allQ, chiq, dotq, xorq] <;> ring

/-- Inversion: `WHq ∘ WHq = 4 · id`. -/
theorem WHq_involution (f : Sig) (y : Q) : WHq (WHq f) y = 4 * f y := by
  rcases y with ⟨_ | _, _ | _⟩ <;> simp [WHq, allQ, chiq, dotq] <;> ring

/-! ## Section 6: the spectrum -/

/-- ORACLE: spectral-theory/StandingWaveSpectrum.v : chiq_DIAG_nodes. -/
theorem chiq_DIAG_nodes :
    chiq DIAG ZERO = 1 ∧ chiq DIAG DIAG = 1 ∧ chiq DIAG REAL = -1 ∧ chiq DIAG IMAG = -1 := by
  decide

/-- For every signal `f` odd under translation by `a`, `WHq f` vanishes where `χ(a,·) = 1`. -/
theorem spectrum_vanishes_of_antisym (a : Q) (f : Sig) (hf : ∀ c, f (xorq a c) = -f c)
    (y : Q) (hy : chiq a y = 1) : WHq f y = 0 := by
  have hs := WHq_shift a f y
  rw [WHq_ext _ (fun x => -f x) y hf, WHq_neg, hy, one_mul] at hs
  omega

/-- ORACLE: spectral-theory/StandingWaveSpectrum.v : spectrum_vanishes_on_nodes. -/
theorem spectrum_vanishes_on_nodes (y : Q) (h : chiq DIAG y = 1) : WHq amp y = 0 :=
  spectrum_vanishes_of_antisym DIAG amp amp_apex_antisym y h

/-- ORACLE: spectral-theory/StandingWaveSpectrum.v : amp_spectrum. -/
theorem amp_spectrum : allQ.map (WHq amp) = [0, -2, -2, 0] := by decide

/-- ORACLE: spectral-theory/StandingWaveSpectrum.v : spectrum_nodes_zero. -/
theorem spectrum_nodes_zero : WHq amp ZERO = 0 ∧ WHq amp DIAG = 0 := by decide

/-- ORACLE: spectral-theory/StandingWaveSpectrum.v : spectrum_antinodes_carry_amplitude. -/
theorem spectrum_antinodes_carry_amplitude : WHq amp REAL = -2 ∧ WHq amp IMAG = -2 := by
  decide

/-- ORACLE: spectral-theory/StandingWaveSpectrum.v : standing_wave_spectrum. -/
theorem standing_wave_spectrum :
    (amp ZERO = -1 ∧ amp REAL = 0 ∧ amp IMAG = 0 ∧ amp DIAG = 1) ∧
    (∀ c, apex amp c = -amp c) ∧
    (∀ y, chiq DIAG y = 1 → WHq amp y = 0) ∧
    allQ.map (WHq amp) = [0, -2, -2, 0] :=
  ⟨amp_values, amp_apex_antisym, spectrum_vanishes_on_nodes, amp_spectrum⟩

/-! ## Identification with mathlib matrices -/

open Matrix

/-- The `4 × 4` Sylvester–Hadamard matrix. -/
def hadamardQ : Matrix Q Q ℤ := Matrix.of chiq

theorem chiq_sym (a y : Q) : chiq a y = chiq y a := by
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> rfl

theorem WHq_eq_mulVec (f : Sig) : WHq f = hadamardQ *ᵥ f := by
  funext y
  simp only [WHq, mulVec, dotProduct, hadamardQ, of_apply, sum_univ_eq, chiq_sym y]

/-- `Q ≃ Bool × Bool`. -/
def Qequiv : Q ≃ Bool × Bool where
  toFun x := (x.q0, x.q1)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Sylvester: `hadamardQ = H₂ ⊗ₖ H₂` (reindexed along `Q ≃ Bool × Bool`). -/
theorem hadamardQ_eq_kronecker :
    hadamardQ = Matrix.reindex Qequiv.symm Qequiv.symm
      (Matrix.kronecker WalshHadamard.H2 WalshHadamard.H2) := by
  ext i j
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;> rfl

theorem hadamardQ_mul_self : hadamardQ * hadamardQ = (4 : ℤ) • (1 : Matrix Q Q ℤ) := by
  ext i j
  have := WHq_involution (fun x => if x = j then 1 else 0) i
  rw [WHq_eq_mulVec, WHq_eq_mulVec, mulVec_mulVec] at this
  simp only [mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at this
  rw [this, show ((4 : ℤ) • (1 : Matrix Q Q ℤ)) i j = 4 * (1 : Matrix Q Q ℤ) i j from
    Matrix.smul_apply _ _ _ _, Matrix.one_apply]
  split <;> simp

end TDLean.Spectral.StandingWaveSpectrum
