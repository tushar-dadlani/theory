/-
  TDLean.Millennium.BSD41ZeroCx7 -- **the inversion `w ↦ 1/(2w)` of the right half-plane** and the statement
  of the Fricke rule for `R`, choice-free.

  `ivZ41 j w = ½ · (1/w)` at the point clamped to `Re ≥ 1/(j+1)` (total, apart from `0`); in `z = iw` this is
  the Fricke involution `z ↦ −1/(2z)`. **`FrickeZ41 a hc Φ`**: `R(1/(2w)) + R(w) = Φ` for every `w` in the right
  half-plane (any clamps valid at the two points).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41ZeroCx6
import TDLean.Constructive.CxZetaPole
import TDLean.Constructive.CxZetaNear

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

theorem re_le_normZ41 (z : Cx) : R.Le z.re (norm z) := R.le_trans (R.le_abs_self' _) (abs_re_le z)

/-- The clamped point is apart from `0`, with rate `j`. -/
def apZ41 (j : Nat) (v : Cx) : Apart0 (clZ41 j v) := ⟨j, R.le_trans (clZ41_re j v) (re_le_normZ41 _)⟩

/-- **`1/(2w)`** at the point clamped to `Re ≥ 1/(j+1)`. -/
def ivZ41 (j : Nat) (v : Cx) : Cx := ofR (R.ofQ (invSucc 1)) * inv (clZ41 j v) (apZ41 j v)

theorem ivZ41_respects (j : Nat) {v v' : Cx} (h : Eqv v v') : Eqv (ivZ41 j v) (ivZ41 j v') :=
  mul_respects (eqv_refl _) (inv_respects (clZ41_respects j h) _ _)

/-- Independence of the clamp. -/
theorem ivZ41_indep {j j' : Nat} {v : Cx} (h : DZ41 j v) (h' : DZ41 j' v) : Eqv (ivZ41 j v) (ivZ41 j' v) :=
  mul_respects (eqv_refl _) (inv_respects (eqv_trans (clZ41_fix h) (eqv_symm (clZ41_fix h'))) _ _)

/-- **The Fricke rule for `R` with constant `Φ`**: `R(1/(2w)) + R(w) = Φ` on the right half-plane. -/
def FrickeZ41 (a : Nat → Int) {B : Nat} (hc : CBd a B) (Φ : Cx) : Prop :=
  ∀ (w : Cx) (j k : Nat), DZ41 j w → DZ41 k (ivZ41 j w) → Eqv (RZ41 a hc k (ivZ41 j w) + RZ41 a hc j w) Φ

end TDLean.Millennium.BSD.MCx
