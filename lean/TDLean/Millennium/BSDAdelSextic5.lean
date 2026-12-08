import TDLean.Millennium.BSDAdelSextic4
import TDLean.Millennium.BSDAdelTwo4

/-!
# Adelic-lite layer over `ℤ[ω]`, F2 part V: both local halves instantiated, choice-free

With the local datum at `2` (`loc2`, `BSDAdelTwo4`):

* `loc2i hD h0 : Loc2 D` for `e₂(D) ≠ 0` (there `loc2` carries `λ₂ = lam2 D`; for `e₂(D) = 0` the
  character `lam2 D` is the principal character mod 2, `λ_D` is imprimitive, and the class is handled by
  the `λ̃_E` route, `thetaFE_X`, for `D = 16E`);
* **`thetaFE_Dfull`**: for every `D ≠ 0` with `e₂(D) ≠ 0`, sixth-power free at the tame primes, the
  theta transformation of `2aₙ(y² = x³ + D)` with `Q = 2^{e₂(D)} 3^{e₃(D)} tcond|D|`, root number
  `ε = s₃(D) λ₂(f₃ t) λ₃(2^{e₂} t) λ_T(f₃) = ±1`, `t = tcond|D|` (`s₂ = 1`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-- **The place-2 half from `loc2`** (`e₂(D) ≠ 0`). -/
def loc2i {D : ℤ} (hD : D ≠ 0) (h0 : e2 D ≠ 0) : Loc2 D where
  B2 := loc2 D hD
  e2 := e2 D
  s2 := s2 D
  lam2e := loc2_lam hD h0
  q2 := loc2_q D hD
  κ2 := loc2_κ D hD
  W2 := loc2_W D hD
  s2u := (s2_UZ D).1
  s2n := (s2_UZ D).2

/-- **The theta functional equation of `y² = x³ + D`, both local halves instantiated** (`e₂(D) ≠ 0`). -/
theorem thetaFE_Dfull {D : ℤ} (hD : D ≠ 0) (h0 : e2 D ≠ 0) (hsf : SF6 D.natAbs) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (ε : ZW) = s3 D * lam2 D (f3 D * tW D) * lam3 D (((2 ^ e2 D : ℕ) : ZW) * tW D) * lamTm D (f3 D) ∧
      ∀ sc : ScaleE,
      (k3 D = false → R.Eqv sc.ℓ (R.lnat (2 * (2 ^ e2 D * (3 ^ e3 D * tcond D.natAbs)) - 1) + delC)) →
      (k3 D = true → R.Eqv sc.ℓ (R.lnat (2 * (2 ^ e2 D * (3 ^ e3 D * tcond D.natAbs)) - 1) + delK)) →
      ThetaFEPE sc ε (SX.thetaS D) (SXT.tS_bd hD) := by
  obtain ⟨ε, hε, hεu, F⟩ := thetaFE_D hD hsf (loc2i hD h0)
  refine ⟨ε, hε, ?_, F⟩
  rw [hεu]
  show s2 D * s3 D * _ * lam3 D ((loc2 D hD).f * tW D) * _ = _
  rw [loc2_f, loc2_q, show s2 D = 1 from rfl, _root_.one_mul]

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.thetaFE_Dfull' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.thetaFE_Dfull
