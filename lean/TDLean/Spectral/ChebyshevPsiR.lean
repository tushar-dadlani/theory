/-
  TDLean.Spectral.ChebyshevPsiR

  ORACLE: spectral-theory/ChebyshevPsiR.v

  WHAT IS PROVED. All eleven Rocq results. The natural floor `floorN x = Z.to_nat (Int_part x)`
  (`Int_part_nonneg`, `INR_floorN`, `floorN_spec`: `⌊x⌋ ≤ x < ⌊x⌋ + 1` for `x ≥ 0`); the
  real-argument Chebyshev function `psiR x = psi (floorN x)` with `psiR ≥ 0`
  (`psiR_nonneg`), `psiR = psi N` on `[N, N+1)` (`psiR_step`), monotone on `[0, ∞)`
  (`psiR_mono`), `psiR 0 = 0` (`psiR_0`), and the linear bound `psiR x ≤ x · Kup` with
  `Kup = 2 log 2 + 2 > 0` (`Kup_pos`, `psiR_upper`).

  MATHLIB / REPOSITORY IDENTIFICATIONS. Rocq's `Int_part x` (`up x - 1`) is `⌊x⌋`
  (`Int.floor`), and `floorN x` is mathlib's `⌊x⌋₊` (`floorN_eq_natFloor`, every real `x`).
  `psiR` is the repository's `TDLean.PNT.psi` on the nose, for every real `x`
  (`psiR_eq_PNT_psi`, via `ChebyshevBound.PNT_psi_floor` / `Chebyshev.psi_eq_PNT_psi`).
  So `psiR_upper` is `ChebyshevBound.PNT_psi_le_Kup`.

  FINDINGS. All true as stated. `psiR_nonneg` holds for every `x` (as in Rocq: for `x < 0`,
  `floorN x = 0`); `psiR_mono` also holds without `0 ≤ x` (`psiR_monotone`), since
  `⌊·⌋₊` is monotone on all of `ℝ`. Axioms: the standard three.
-/
import TDLean.Spectral.ChebyshevBound
import Mathlib.Algebra.Order.Floor.Semiring

namespace TDLean.Spectral.ChebyshevPsiR

open TDLean.Spectral.Chebyshev TDLean.Spectral.ChebyshevBound

/-- Rocq's `Int_part x` (`up x - 1`), i.e. the integer floor `⌊x⌋`. -/
noncomputable def Int_part (x : ℝ) : ℤ := ⌊x⌋

/-- ORACLE: spectral-theory/ChebyshevPsiR.v : floorN. `Z.to_nat (Int_part x)`. -/
noncomputable def floorN (x : ℝ) : ℕ := (Int_part x).toNat

/-- Bridge: `floorN = ⌊·⌋₊` (mathlib's `Nat.floor`), for every real `x`. -/
theorem floorN_eq_natFloor (x : ℝ) : floorN x = ⌊x⌋₊ := by
  rw [floorN, Int_part, Int.floor_toNat]

/-- ORACLE: spectral-theory/ChebyshevPsiR.v : Int_part_nonneg. -/
theorem Int_part_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Int_part x := Int.floor_nonneg.2 hx

/-- ORACLE: spectral-theory/ChebyshevPsiR.v : INR_floorN. -/
theorem INR_floorN (x : ℝ) (hx : 0 ≤ x) : (floorN x : ℝ) = (Int_part x : ℝ) := by
  rw [floorN_eq_natFloor, Int_part, ← Int.natCast_floor_eq_floor hx]; rfl

/-- ORACLE: spectral-theory/ChebyshevPsiR.v : floorN_spec. -/
theorem floorN_spec (x : ℝ) (hx : 0 ≤ x) : (floorN x : ℝ) ≤ x ∧ x < (floorN x : ℝ) + 1 := by
  rw [floorN_eq_natFloor]; exact ⟨Nat.floor_le hx, Nat.lt_floor_add_one x⟩

/-- ORACLE: spectral-theory/ChebyshevPsiR.v : psiR. `psi (floorN x)`. -/
noncomputable def psiR (x : ℝ) : ℝ := psi (floorN x)

/-- Bridge: `psiR` is the repository's `TDLean.PNT.psi`, for every real `x`. -/
theorem psiR_eq_PNT_psi (x : ℝ) : psiR x = TDLean.PNT.psi x := by
  rw [psiR, floorN_eq_natFloor, PNT_psi_floor]

/-- ORACLE: spectral-theory/ChebyshevPsiR.v : psiR_nonneg. -/
theorem psiR_nonneg (x : ℝ) : 0 ≤ psiR x := by
  rw [psiR_eq_PNT_psi]; exact TDLean.PNT.psi_nonneg x

/-- ORACLE: spectral-theory/ChebyshevPsiR.v : psiR_step. -/
theorem psiR_step (N : ℕ) (x : ℝ) (h : (N : ℝ) ≤ x ∧ x < ((N + 1 : ℕ) : ℝ)) :
    psiR x = psi N := by
  rw [psiR, floorN_eq_natFloor,
    (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg N) h.1)).2 ⟨h.1, by exact_mod_cast h.2⟩]

/-- `psiR` is monotone on all of `ℝ` (Rocq assumes `0 ≤ x`). -/
theorem psiR_monotone : Monotone psiR := fun x y hxy => by
  simp only [psiR, floorN_eq_natFloor]; exact psi_mono _ _ (Nat.floor_le_floor hxy)

/-- ORACLE: spectral-theory/ChebyshevPsiR.v : psiR_mono. -/
theorem psiR_mono (x y : ℝ) (_hx : 0 ≤ x) (hxy : x ≤ y) : psiR x ≤ psiR y :=
  psiR_monotone hxy

/-- ORACLE: spectral-theory/ChebyshevPsiR.v : Kup_pos. -/
theorem Kup_pos : 0 < Kup := by
  unfold Kup; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

/-- ORACLE: spectral-theory/ChebyshevPsiR.v : psiR_upper. -/
theorem psiR_upper (x : ℝ) (hx : 0 ≤ x) : psiR x ≤ x * Kup := by
  rw [psiR_eq_PNT_psi, mul_comm]; exact PNT_psi_le_Kup x hx

/-- ORACLE: spectral-theory/ChebyshevPsiR.v : psiR_0. -/
theorem psiR_0 : psiR 0 = 0 := by
  rw [psiR, floorN_eq_natFloor, Nat.floor_zero, psi_0]

end TDLean.Spectral.ChebyshevPsiR
