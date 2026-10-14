/-
  TDLean.Spectral.LandauerQ

  ORACLE: spectral-theory/LandauerQ.v

  What the Rocq file proves (over `Q`). On signals `f : Sq → ℚ` of the 4-point square, with
  the lazy bit-flip step `heatstep f x = ½ f x + ¼ (f (x ⊕ e0) + f (x ⊕ e1))` and
  `heat_dissipated g = ⟨g, g⟩ - ⟨heatstep g, heatstep g⟩` (loss of the squared ℓ² norm in
  one step): the antisymmetric part `antiQ f` of `InvolutionQ` is an eigenvector of
  `heatstep` with eigenvalue `½` (`stepQ_residue`), hence
  `heat_dissipated (antiQ f) = ¾ ⟨antiQ f, antiQ f⟩` (`residue_dissipation`), which is `≥ 0`,
  `> 0` when `antiQ f ≠ 0` (`landauer`), and `= 0` iff `Rop f = f`
  (`free_iff_no_residue`); plus `flip_relation` and the conjunction
  `no_involution_is_free_thermo`. All 7 results are ported (`Qeq` is `=` on `ℚ`).

  "Heat" is the drop of `∑ g(c)²` under one averaging step of a 4-state random walk; no
  physical temperature, entropy or Boltzmann constant enters. `landauer` is the statement
  `¾‖r‖² > 0` for `r ≠ 0`.

  mathlib identifications. `heatstep f = heatMatrix *ᵥ f` with `heatMatrix` Hermitian
  (`heatstep_eq_mulVec`, `heatMatrix_isHermitian`), and the Walsh transform `WHq`
  diagonalises it with eigenvalues `1, ½, ½, 0` on `ZS, RS, IS, DS`
  (`WHq_heatstep`). `innerQ` is `⬝ᵥ` (`WalshHadamardHilbertQ.innerQ_eq_dotProduct`).

  Findings. All true as stated. The general formula (`heat_dissipated_eq`):
  `heat_dissipated f = 3/16 (F_IS² + F_RS²) + ¼ F_DS²` with `F = WHq f`, so every signal
  dissipates (`heat_dissipated_nonneg`) and dissipation is zero exactly for constant signals
  (`heat_dissipated_eq_zero_iff`). In particular a signal fixed by `Rop` (no residue) can
  still dissipate (`fixed_signal_dissipates`): "zero cost exactly when there is nothing to
  erase" holds for the residue `antiQ f`, not for `f`. Axioms: Rocq's file is closed; the
  Lean results report at most `[propext, Classical.choice, Quot.sound]` (LEDGER §2).
-/
import TDLean.Spectral.InvolutionQ

namespace TDLean.Spectral.LandauerQ

open TDLean.Spectral.WalshHadamardHilbertQ TDLean.Spectral.InvolutionQ Matrix

/-- ORACLE: spectral-theory/LandauerQ.v : e0. The flip of the first bit. -/
def e0 : Sq := ⟨true, false⟩

/-- ORACLE: spectral-theory/LandauerQ.v : e1. The flip of the second bit. -/
def e1 : Sq := ⟨false, true⟩

/-- ORACLE: spectral-theory/LandauerQ.v : heatstep. The lazy bit-flip diffusion. -/
def heatstep (f : Sig) : Sig :=
  fun x => (1 / 2 : ℚ) * f x + (1 / 4 : ℚ) * (f (xorS x e0) + f (xorS x e1))

/-- ORACLE: spectral-theory/LandauerQ.v : heat_dissipated. Loss of ℓ² energy in one step. -/
def heat_dissipated (g : Sig) : ℚ := innerQ g g - innerQ (heatstep g) (heatstep g)

/-- ORACLE: spectral-theory/LandauerQ.v : flip_relation. -/
theorem flip_relation (x : Sq) : xorS x e1 = xorS DS (xorS x e0) := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rfl

/-- ORACLE: spectral-theory/LandauerQ.v : stepQ_residue.
The residue is an eigenvector of `heatstep` for the eigenvalue `½`. -/
theorem stepQ_residue (f : Sig) (x : Sq) : heatstep (antiQ f) x = (1 / 2 : ℚ) * antiQ f x := by
  have H : antiQ f (xorS x e1) = -antiQ f (xorS x e0) := by
    rw [flip_relation]; exact anti_neg f (xorS x e0)
  simp only [heatstep, H]; ring

/-- ORACLE: spectral-theory/LandauerQ.v : residue_dissipation. -/
theorem residue_dissipation (f : Sig) :
    heat_dissipated (antiQ f) = (3 / 4 : ℚ) * innerQ (antiQ f) (antiQ f) := by
  have Hs : innerQ (heatstep (antiQ f)) (heatstep (antiQ f))
      = (1 / 4 : ℚ) * innerQ (antiQ f) (antiQ f) := by
    rw [innerQ_congr _ (fun c => (1 / 2 : ℚ) * antiQ f c) _ (fun c => (1 / 2 : ℚ) * antiQ f c)
      (stepQ_residue f) (stepQ_residue f), innerQ_scale2]
    ring
  rw [heat_dissipated, Hs]; ring

/-- ORACLE: spectral-theory/LandauerQ.v : dissipation_nonneg. -/
theorem dissipation_nonneg (f : Sig) : 0 ≤ heat_dissipated (antiQ f) := by
  rw [residue_dissipation]; have := innerQ_pos (antiQ f); positivity

/-- ORACLE: spectral-theory/LandauerQ.v : landauer.
A nonzero residue has strictly positive dissipation (`¾‖r‖² > 0`). -/
theorem landauer (f : Sig) (h : ∃ c, antiQ f c ≠ 0) : 0 < heat_dissipated (antiQ f) := by
  obtain ⟨c, hc⟩ := h
  rw [residue_dissipation]
  have hpos : 0 < innerQ (antiQ f) (antiQ f) := by
    rcases (innerQ_pos (antiQ f)).lt_or_eq with H | H
    · exact H
    · obtain ⟨Z0, Zr, Zi, Zd⟩ := innerQ_definite (antiQ f) H.symm
      exact absurd (by rcases c with ⟨_ | _, _ | _⟩ <;> assumption) hc
  positivity

/-- ORACLE: spectral-theory/LandauerQ.v : free_iff_no_residue. -/
theorem free_iff_no_residue (f : Sig) :
    heat_dissipated (antiQ f) = 0 ↔ ∀ c, Rop f c = f c := by
  rw [residue_dissipation, ← anti_zero_iff_fixed]
  constructor
  · intro H
    obtain ⟨Z0, Zr, Zi, Zd⟩ := innerQ_definite (antiQ f) (by linarith)
    intro c; rcases c with ⟨_ | _, _ | _⟩ <;> assumption
  · intro H; simp [innerQ, H]

/-- ORACLE: spectral-theory/LandauerQ.v : no_involution_is_free_thermo. -/
theorem no_involution_is_free_thermo :
    (∀ f, heat_dissipated (antiQ f) = (3 / 4 : ℚ) * innerQ (antiQ f) (antiQ f))
    ∧ (∀ f, 0 ≤ heat_dissipated (antiQ f))
    ∧ (∀ f, (∃ c, antiQ f c ≠ 0) → 0 < heat_dissipated (antiQ f))
    ∧ (∀ f, heat_dissipated (antiQ f) = 0 ↔ ∀ c, Rop f c = f c) :=
  ⟨residue_dissipation, dissipation_nonneg, landauer, free_iff_no_residue⟩

/-! ## mathlib: `heatstep` is a Hermitian matrix, diagonal in the Walsh basis -/

/-- The matrix of `heatstep`. -/
def heatMatrix : Matrix Sq Sq ℚ := Matrix.of fun x y =>
  (if y = x then 1 / 2 else 0) + (if y = xorS x e0 then 1 / 4 else 0)
    + (if y = xorS x e1 then 1 / 4 else 0)

theorem heatstep_eq_mulVec (f : Sig) : heatstep f = heatMatrix *ᵥ f := by
  funext x
  rcases x with ⟨_ | _, _ | _⟩ <;>
    simp [heatstep, mulVec, dotProduct, heatMatrix, sum_univ_eq, xorS, e0, e1, ZS, RS, IS,
      DS] <;> ring

theorem heatMatrix_isHermitian : heatMatrix.IsHermitian := by
  ext i j
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
    simp [heatMatrix, xorS, e0, e1]

/-- The eigenvalue of `heatstep` on the Walsh character `y`. -/
def heatEigen (y : Sq) : ℚ := 1 / 2 + 1 / 4 * (chr e0 y + chr e1 y)

theorem heatEigen_values :
    heatEigen ZS = 1 ∧ heatEigen RS = 1 / 2 ∧ heatEigen IS = 1 / 2 ∧ heatEigen DS = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [heatEigen, chr, dotS, e0, e1, ZS, RS, IS, DS]

/-- `WHq` diagonalises `heatstep`. -/
theorem WHq_heatstep (f : Sig) (y : Sq) : WHq (heatstep f) y = heatEigen y * WHq f y := by
  rcases y with ⟨_ | _, _ | _⟩ <;>
    simp [WHq, heatstep, heatEigen, chr, dotS, xorS, e0, e1, ZS, RS, IS, DS] <;> ring

/-! ## The honest general statement -/

/-- Dissipation of an arbitrary signal, in Walsh coefficients `F = WHq f`. -/
theorem heat_dissipated_eq (f : Sig) :
    heat_dissipated f = 3 / 16 * (WHq f IS ^ 2 + WHq f RS ^ 2) + 1 / 4 * WHq f DS ^ 2 := by
  simp [heat_dissipated, innerQ, heatstep, WHq, chr, dotS, xorS, e0, e1, ZS, RS, IS, DS]
  ring

theorem heat_dissipated_nonneg (f : Sig) : 0 ≤ heat_dissipated f := by
  rw [heat_dissipated_eq]; positivity

/-- Dissipation vanishes exactly on constant signals. -/
theorem heat_dissipated_eq_zero_iff (f : Sig) :
    heat_dissipated f = 0 ↔ ∀ c, f c = f ZS := by
  rw [heat_dissipated_eq]
  constructor
  · intro h
    have a := sq_nonneg (WHq f IS); have b := sq_nonneg (WHq f RS)
    have d := sq_nonneg (WHq f DS)
    have hI : WHq f IS = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
    have hR : WHq f RS = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
    have hD : WHq f DS = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)
    simp [WHq, chr, dotS, ZS, RS, IS, DS] at hI hR hD
    intro c; rcases c with ⟨_ | _, _ | _⟩ <;> simp only [ZS] <;> linarith
  · intro h
    have h1 := h RS; have h2 := h IS; have h3 := h DS
    simp only [WHq, chr, dotS, ZS, RS, IS, DS] at *
    simp [h1, h2, h3]

/-- A signal fixed by `Rop` (zero residue) that still dissipates: the converse direction of
"zero cost exactly when there is nothing to erase" is about `antiQ f`, not `f`. -/
theorem fixed_signal_dissipates :
    ∃ f : Sig, (∀ c, Rop f c = f c) ∧ 0 < heat_dissipated f := by
  refine ⟨fun c => if c = ZS ∨ c = DS then 1 else 0, ?_, ?_⟩
  · intro c; rcases c with ⟨_ | _, _ | _⟩ <;> simp [Rop, xorS, ZS, DS]
  · rw [heat_dissipated_eq]; norm_num [WHq, chr, dotS, ZS, RS, IS, DS]

end TDLean.Spectral.LandauerQ
