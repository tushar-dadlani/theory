import TDLean.Constructive.EllGoodModel

set_option linter.style.longLine false

/-!
# PairCong consolidation L1.1: the good coordinate `u = X² − iX = (1 − D x₀²)/4`

`docs/paircong_consolidation.md` §0.2, §2 (F1–F5 of `cons_formulas.py`), as ring identities in any
commutative ring with `i² = −1` (every division cleared; `2` cancellable where a division by `2` or
`1 + i` is undone). `D = 1 + 2i`, `D̄ = 1 − 2i`, `Dn(u) = 1 − (1−i)u`.

* `xD_sq` (F1): `(2iX + 1)² = 1 − 4u`, so `D t = x_D²` gives `D t = 1 − 4u`.
* `w_u`, `y_u` (F2): route C's `w(t+1) = (1+i)(t−1)` ⟹ `w·Dn = −(2u + i)`; `w = 1 + (1+i)y` ⟹
  `y·Dn = −(u + 1)`; `dn_res_u`: `Dn ≡ 1 (mod 1+i)`.
* `mul1i_u` (F3): `x'·(2ix) = x² − 1` (route C's `[1+i]`, `EllMulAlg.em1i`) and `4u = 1 − Dx²`,
  `4u' = 1 − Dx'²` ⟹ `u'(1 − 4u) = u(u − 1 + i)`; **`frob_res`**: then `u' − u² ∈ (1+i)·(…)`, the
  `hσT` input of `HeckeC3Frob.frob_of_sq`.
* `conj_u` (F5): `4ū = 1 − D̄ t̄`, `4v = 1 − D t̄` ⟹ `D ū = i + D̄ v` (`c(u) = (i + D̄u)/D`).
* `n1_u` (F5, the `u`-form of N1): `D z = i + D̄ u`, `W·Dn(u) = −(2u+i)`, `W'·(1 − (1+i)z) = −(2z − i)`
  ⟹ `(2+i)·Dn(u)·(W' + iW) = 0`, i.e. `w^c(c u) = −i w(u)` once `2 + i` and `Dn` cancel.
-/

namespace TDLean.Millennium.HeckeC3GoodU

open TDLean.Constructive.EllGoodModel (Dt can1i)

variable {R : Type} [CommRing R] {i : R} (hi : i * i = -1)

/-- `u = X² − iX` -/
def uX (i X : R) : R := X ^ 2 - i * X

/-- `Dn(u) = 1 − (1−i)u` -/
def Dnu (i u : R) : R := 1 - (1 - i) * u

include hi in
/-- **F1**: `x_D² = 1 − 4u` -/
theorem xD_sq (X : R) : (2 * i * X + 1) ^ 2 = 1 - 4 * uX i X := by
  unfold uX; linear_combination (4 * X ^ 2) * hi

include hi in
theorem t_u {t X : R} (ht : Dt i * t = (2 * i * X + 1) ^ 2) : Dt i * t = 1 - 4 * uX i X := by
  rw [ht, xD_sq hi]

include hi in
/-- **F2**: `w·Dn(u) = −(2u + i)` -/
theorem w_u (hcan : ∀ z : R, 2 * z = 0 → z = 0) {t u w : R} (ht : Dt i * t = 1 - 4 * u)
    (hw : w * (t + 1) = (1 + i) * (t - 1)) : w * Dnu i u = -(2 * u + i) := by
  have h : 2 * ((1 + i) * (w * Dnu i u + (2 * u + i))) = 0 := by
    unfold Dnu Dt at *
    linear_combination (1 + 2 * i) * hw + (-w + (1 + i)) * ht + (2 * u * w) * hi
  have h2 := can1i hi hcan (hcan _ h)
  linear_combination h2

/-- **F2**: `w = 1 + (1+i)y` ⟹ `y·Dn(u) = −(u + 1)` -/
theorem y_u (hcan : ∀ z : R, 2 * z = 0 → z = 0) (hi : i * i = -1) {u w y : R}
    (hW : w * Dnu i u = -(2 * u + i)) (hy : w = 1 + (1 + i) * y) : y * Dnu i u = -(u + 1) := by
  have h : (1 + i) * (y * Dnu i u + (u + 1)) = 0 := by
    unfold Dnu at *
    linear_combination (-(1 - (1 - i) * u)) * hy + hW
  linear_combination can1i hi hcan h

include hi in
/-- `Dn(u) ≡ 1 (mod 1+i)` -/
theorem dn_res_u (u : R) : Dnu i u = 1 + (1 + i) * (i * u) := by
  unfold Dnu; linear_combination (-u) * hi

include hi in
/-- **F3**: `[1+i]` on `u`: `u'(1 − 4u) = u(u − 1 + i)` -/
theorem mul1i_u (hcan : ∀ z : R, 2 * z = 0 → z = 0) {x x' u u' : R} (hx : x' * (2 * i * x) = x * x - 1)
    (hu : 4 * u = 1 - Dt i * x ^ 2) (hu' : 4 * u' = 1 - Dt i * x' ^ 2) :
    u' * (1 - 4 * u) = u * (u - 1 + i) := by
  have h16 : 2 * (2 * (2 * (2 * (u' * (1 - 4 * u) - u * (u - 1 + i))))) = 0 := by
    unfold Dt at *
    linear_combination 4 * (1 - 4 * u) * hu'
      + (-4 * u - 4 * i + 4 * (1 + 2 * i) * x' ^ 2 - 1 + (1 + 2 * i) * x ^ 2) * hu
      + (1 + 2 * i) ^ 2 * (x' * (2 * i * x) + x * x - 1) * hx
      + (4 - 16 * i * x ^ 2 * x' ^ 2 - 16 * i ^ 2 * x ^ 2 * x' ^ 2 - 4 * x ^ 2 * x' ^ 2) * hi
  have h0 := hcan _ (hcan _ (hcan _ (hcan _ h16)))
  linear_combination h0

include hi in
/-- **Frobenius residue**: `u'(1 − 4u) = u(u − 1 + i)` ⟹ `u' − u² = (1+i)(iu + 2(1−i)uu')` -/
theorem frob_res {u u' : R} (h : u' * (1 - 4 * u) = u * (u - 1 + i)) :
    u' - u * u = (1 + i) * (i * u + 2 * (1 - i) * u * u') := by
  linear_combination h + (-u + 2 * u * u') * hi

/-- **F5**: complex conjugation on `u`: `D ū = i + D̄ v` -/
theorem conj_u {tb ub v : R} (hub : 4 * ub = 1 - (1 - 2 * i) * tb) (hv : 4 * v = 1 - Dt i * tb)
    (hcan : ∀ z : R, 2 * z = 0 → z = 0) : Dt i * ub = i + (1 - 2 * i) * v := by
  have h : 2 * (2 * (Dt i * ub - i - (1 - 2 * i) * v)) = 0 := by
    unfold Dt at *
    linear_combination (1 + 2 * i) * hub - (1 - 2 * i) * hv
  linear_combination hcan _ (hcan _ h)

include hi in
/-- **F5, N1 in `u`**: `w^c(c u)` and `−i w(u)` agree up to the factor `(2+i)·Dn(u)` -/
theorem n1_u {u z W W' : R} (hz : Dt i * z = i + (1 - 2 * i) * u) (hW : W * Dnu i u = -(2 * u + i))
    (hW' : W' * (1 - (1 + i) * z) = -(2 * z - i)) : (2 + i) * Dnu i u * (W' + i * W) = 0 := by
  unfold Dnu Dt at *
  linear_combination (1 + 2 * i) * hW' + ((1 + i) * W' - 2) * hz + (i * (2 + i)) * hW
    + (W' - W' * u - i - 2 * u) * hi

end TDLean.Millennium.HeckeC3GoodU

/-! ## Axiom guards -/
open TDLean.Millennium.HeckeC3GoodU

/-- info: 'TDLean.Millennium.HeckeC3GoodU.xD_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xD_sq

/-- info: 'TDLean.Millennium.HeckeC3GoodU.w_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms w_u

/-- info: 'TDLean.Millennium.HeckeC3GoodU.y_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms y_u

/-- info: 'TDLean.Millennium.HeckeC3GoodU.dn_res_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dn_res_u

/-- info: 'TDLean.Millennium.HeckeC3GoodU.mul1i_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mul1i_u

/-- info: 'TDLean.Millennium.HeckeC3GoodU.frob_res' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frob_res

/-- info: 'TDLean.Millennium.HeckeC3GoodU.conj_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conj_u

/-- info: 'TDLean.Millennium.HeckeC3GoodU.n1_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms n1_u
