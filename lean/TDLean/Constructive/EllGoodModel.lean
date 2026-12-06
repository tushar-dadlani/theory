import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

set_option linter.style.longLine false

/-!
# Route C+ (unramified half, U1): the good model of the quartic twist `y² = x³ − (1+2i)x` at `1+i`

`docs/placeat2_scoping.md` §3.2 (G1, G2) and §7, as ring identities in any commutative ring `R` with
`i² = −1` (no `1/2`, no `1/(1+i)`: every division is cleared and stated multiplicatively).
Write `D = 1 + 2i`.

* **Good model** (`weier_good`): with `x = 2iX + 1`, `y = (1+i)³Y + 2iX + (1+3i)`
  (`(u, r, s, t) = (1+i, 1, 1, 1+3i)`),
  `y² − (x³ − Dx) = (1+i)⁶ · (Y² + a₁XY + a₃Y − (X³ + a₂X² + a₄X + a₆))`,
  `(a₁, a₂, a₃, a₄, a₆) = (1−i, −i, 1−2i, 2i, 1+i)`. So, `1+i` being cancellable, `(x, y)` is on
  `E_D` iff `(X, Y)` is on the good model (`on_good_of`, `on_twist_of`).
* **Discriminant** (`disc_good`): `Δ(a) = −D³`, and `D³ (1−2i)³ = 125` (`disc_unit`): a unit at `1+i`.
* **Reduction** (`red_good`): the good model is `Y² + Y − X³ − X² ≡ 0 (mod 1+i)`, i.e.
  `Ȳ : Y² + Y = X³ + X²` over `F₂` (supersingular, `#Ȳ(F₂) = 5`).
* **Twist** (`twist_eq`): `δ⁴ = D` ⟹ `(δ³y)² − ((δ²x)³ − D·δ²x) = δ⁶(y² − (x³ − x))`: route C's curve
  `y² = x³ − x` maps to `E_D` by `x ↦ δ²x`; on `t = x²` this is `t ↦ D t`, with `D ∈ ℤ[i]`
  (so no ramified extension is needed for the `x²`-level statements).
* **Orbit coordinate** (`tp1`, `tm1`, `w_dn`, `y_dn`): for `D t = (2iX + 1)²` (`t = x_E²`,
  `2iX + 1 = x_D`) and route C's `w(t + 1) = (1+i)(t − 1)`:
  `D(t+1) = 2(1+i)·Dn`, `D(t−1) = 2N`, `w·Dn = N`, and with `w = 1 + (1+i)y`,
  `y·Dn = −(X² − iX + 1)`; here `Dn = 1 + (1+i)X − (1−i)X²`, `N = −2X² + 2iX − i`.
* **Residues** (`dn_res`, `y_res`, `w_res`, `iX_res`, `x_res`): `Dn ≡ 1`, `y·Dn ≡ X² + X + 1`,
  `w ≡ 1 (mod 1+i)` (Lemma A residue form, G1: valid at every place where `X` is integral), the reduction
  of `[i]` is `X ↦ X + 1` and fixes `X² + X + 1`; `δ²x = 1 + 2(iX)`, i.e. `x ≡ δ⁻² (mod 2)`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Constructive.EllGoodModel

variable {R : Type} [CommRing R] {i : R} (hi : i * i = -1)

/-- `D = 1 + 2i` -/
def Dt (i : R) : R := 1 + 2 * i

/-- the good model's equation, `Y² + a₁XY + a₃Y − (X³ + a₂X² + a₄X + a₆)` -/
def Wg (i X Y : R) : R :=
  Y ^ 2 + (1 - i) * X * Y + (1 - 2 * i) * Y - (X ^ 3 + (-i) * X ^ 2 + (2 * i) * X + (1 + i))

include hi

/-- **The good model** (G1): the coordinate change `(u, r, s, t) = (1+i, 1, 1, 1+3i)`. -/
theorem weier_good (X Y : R) :
    ((1 + i) ^ 3 * Y + 2 * i * X + (1 + 3 * i)) ^ 2 - ((2 * i * X + 1) ^ 3 - Dt i * (2 * i * X + 1))
      = (1 + i) ^ 6 * Wg i X Y := by
  unfold Dt Wg
  linear_combination ((2 : R) + (15 : R) * i + (28 : R) * i ^ 2 + (20 : R) * i ^ 3 + (7 : R) * i ^ 4 + (1 : R) * i ^ 5 + (1 : R) * Y + (8 : R) * Y * i + (20 : R) * Y * i ^ 2 + (22 : R) * Y * i ^ 3 + (11 : R) * Y * i ^ 4 + (2 : R) * Y * i ^ 5 + (2 : R) * X * i + (28 : R) * X * i ^ 2 + (28 : R) * X * i ^ 3 + (12 : R) * X * i ^ 4 + (2 : R) * X * i ^ 5 + (-1 : R) * X * Y + (-1 : R) * X * Y * i + (4 : R) * X * Y * i ^ 2 + (8 : R) * X * Y * i ^ 3 + (5 : R) * X * Y * i ^ 4 + (1 : R) * X * Y * i ^ 5 + (-1 : R) * X ^ 2 * i + (-14 : R) * X ^ 2 * i ^ 2 + (-14 : R) * X ^ 2 * i ^ 3 + (-6 : R) * X ^ 2 * i ^ 4 + (-1 : R) * X ^ 2 * i ^ 5 + (1 : R) * X ^ 3 + (6 : R) * X ^ 3 * i + (14 : R) * X ^ 3 * i ^ 2 + (6 : R) * X ^ 3 * i ^ 3 + (1 : R) * X ^ 3 * i ^ 4) * hi

/-- `(1+i)` is cancellable when `2` is. -/
theorem can1i (hcan : ∀ z : R, 2 * z = 0 → z = 0) {z : R} (h : (1 + i) * z = 0) : z = 0 :=
  hcan z (by linear_combination (1 - i) * h + z * hi)

/-- points of the good model give points of `E_D`. -/
theorem on_twist_of {X Y : R} (h : Wg i X Y = 0) :
    ((1 + i) ^ 3 * Y + 2 * i * X + (1 + 3 * i)) ^ 2 = (2 * i * X + 1) ^ 3 - Dt i * (2 * i * X + 1) := by
  have e := weier_good hi X Y
  rw [h, mul_zero] at e
  linear_combination e

/-- points of `E_D` give points of the good model (`2` cancellable). -/
theorem on_good_of (hcan : ∀ z : R, 2 * z = 0 → z = 0) {X Y : R}
    (h : ((1 + i) ^ 3 * Y + 2 * i * X + (1 + 3 * i)) ^ 2 = (2 * i * X + 1) ^ 3 - Dt i * (2 * i * X + 1)) :
    Wg i X Y = 0 := by
  have e := weier_good hi X Y
  have h6 : (1 + i) * ((1 + i) * ((1 + i) * ((1 + i) * ((1 + i) * ((1 + i) * Wg i X Y))))) = 0 := by
    linear_combination -e + h
  exact can1i hi hcan (can1i hi hcan (can1i hi hcan (can1i hi hcan (can1i hi hcan (can1i hi hcan h6)))))

/-- the discriminant of `Y² + a₁XY + a₃Y = X³ + a₂X² + a₄X + a₆` -/
def discW (a1 a2 a3 a4 a6 : R) : R :=
  -(a1 ^ 2 + 4 * a2) ^ 2 * (a1 ^ 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ^ 2 - a4 ^ 2)
    - 8 * (2 * a4 + a1 * a3) ^ 3 - 27 * (a3 ^ 2 + 4 * a6) ^ 2
    + 9 * (a1 ^ 2 + 4 * a2) * (2 * a4 + a1 * a3) * (a3 ^ 2 + 4 * a6)

/-- **Discriminant** of the good model: `Δ = −D³`. -/
theorem disc_good : discW (1 - i) (-i) (1 - 2 * i) (2 * i) (1 + i) = -(Dt i) ^ 3 := by
  unfold discW Dt
  linear_combination ((-638 : R) + (-223 : R) * i + (-736 : R) * i ^ 2 + (-213 : R) * i ^ 3 + (-77 : R) * i ^ 4 + (7 : R) * i ^ 5) * hi

/-- `D³·(1 − 2i)³ = 125`: the discriminant is a unit away from `5`. -/
theorem disc_unit : (-(Dt i) ^ 3) * (-(1 - 2 * i) ^ 3) = 125 := by
  unfold Dt
  linear_combination ((-124 : R) + (112 : R) * i ^ 2 + (-64 : R) * i ^ 4) * hi

/-- **Reduction** mod `1+i`: `Wg = (Y² + Y − X³ − X²) + (1+i)·E`, i.e. `Ȳ : Y² + Y = X³ + X²`. -/
theorem red_good (X Y : R) :
    Wg i X Y = (Y ^ 2 + Y - X ^ 3 - X ^ 2) + (1 + i) * (-1 + (-1 - i) * Y + (-1 - i) * X + (-i) * X * Y + X ^ 2) := by
  unfold Wg
  linear_combination ((1 : R) * Y + (1 : R) * X + (1 : R) * X * Y) * hi

omit hi in
/-- **Twist**: `δ⁴ = D` maps `y² = x³ − x` to `E_D`. -/
theorem twist_eq {δ : R} (hδ : δ ^ 4 = Dt i) (x y : R) :
    (δ ^ 3 * y) ^ 2 - ((δ ^ 2 * x) ^ 3 - Dt i * (δ ^ 2 * x)) = δ ^ 6 * (y ^ 2 - (x ^ 3 - x)) := by
  rw [← hδ]; ring

omit hi in
/-- on `t = x²` the twist is `t ↦ D t` -/
theorem twist_sq {δ : R} (hδ : δ ^ 4 = Dt i) (x : R) : (δ ^ 2 * x) ^ 2 = Dt i * x ^ 2 := by
  rw [← hδ]; ring

/-- `Dn = 1 + (1+i)X − (1−i)X²` -/
def Dn (i X : R) : R := 1 + (1 + i) * X - (1 - i) * X ^ 2

/-- `N = −2X² + 2iX − i` -/
def Nw (i X : R) : R := -2 * X ^ 2 + 2 * i * X - i

/-- `D(t + 1) = 2(1+i)·Dn` -/
theorem tp1 {t X : R} (ht : Dt i * t = (2 * i * X + 1) ^ 2) : Dt i * (t + 1) = 2 * (1 + i) * Dn i X := by
  unfold Dn
  have : Dt i = 1 + 2 * i := rfl
  rw [mul_add, ht, mul_one, this]
  linear_combination ((-2 : R) * X + (2 : R) * X ^ 2) * hi

/-- `D(t − 1) = 2N` (Lemma A: `v(t − 1) = v(2)` where `X` is integral) -/
theorem tm1 {t X : R} (ht : Dt i * t = (2 * i * X + 1) ^ 2) : Dt i * (t - 1) = 2 * Nw i X := by
  unfold Nw
  have : Dt i = 1 + 2 * i := rfl
  rw [mul_sub, ht, mul_one, this]
  linear_combination ((4 : R) * X ^ 2) * hi

/-- **Route C's orbit unit in good-model terms**: `w(t+1) = (1+i)(t−1)` ⟹ `w·Dn = N`. -/
theorem w_dn (hcan : ∀ z : R, 2 * z = 0 → z = 0) {t X w : R} (ht : Dt i * t = (2 * i * X + 1) ^ 2)
    (hw : w * (t + 1) = (1 + i) * (t - 1)) : w * Dn i X = Nw i X := by
  have h1 := tp1 hi ht
  have h2 := tm1 hi ht
  have h0 : 2 * ((1 + i) * (w * Dn i X - Nw i X)) = 0 := by
    linear_combination Dt i * hw - w * h1 + (1 + i) * h2
  exact sub_eq_zero.mp (can1i hi hcan (hcan _ h0))

/-- **The orbit coordinate** (G2): `w = 1 + (1+i)y` ⟹ `y·Dn = −(X² − iX + 1)`. -/
theorem y_dn (hcan : ∀ z : R, 2 * z = 0 → z = 0) {X w y : R} (h : w * Dn i X = Nw i X)
    (hw : w = 1 + (1 + i) * y) : y * Dn i X = -(X ^ 2 - i * X + 1) := by
  have h0 : (1 + i) * (y * Dn i X + (X ^ 2 - i * X + 1)) = 0 := by
    unfold Dn Nw at *
    rw [hw] at h
    linear_combination h + ((-1 : R) * X) * hi
  exact eq_neg_of_add_eq_zero_left (can1i hi hcan h0)

/-- `Dn ≡ 1 (mod 1+i)` -/
theorem dn_res (X : R) : Dn i X = 1 + (1 + i) * (X + i * X ^ 2) := by
  unfold Dn; linear_combination ((-1 : R) * X ^ 2) * hi

/-- `y·Dn ≡ X² + X + 1 (mod 1+i)` -/
theorem y_res (X : R) :
    -(X ^ 2 - i * X + 1) = (X ^ 2 + X + 1) + (1 + i) * ((i - 1) * X ^ 2 + i * X + (i - 1)) := by
  linear_combination ((-1 : R) + (-1 : R) * X + (-1 : R) * X ^ 2) * hi

/-- **Lemma A, residue form** (G1, review G1): `w·Dn = N` ⟹ `w ≡ 1 (mod 1+i)`, explicitly
`w = 1 + (1+i)(−1 + (1−i)(iX − X²) − (X + iX²)w)` — no square root, no radicality needed. -/
theorem w_res {X w : R} (h : w * Dn i X = Nw i X) :
    w = 1 + (1 + i) * (-1 + (1 - i) * (i * X - X ^ 2) - (X + i * X ^ 2) * w) := by
  unfold Dn Nw at h
  linear_combination h + ((1 : R) * X * i + (-1 : R) * X ^ 2 + (1 : R) * X ^ 2 * w) * hi

/-- the reduction of `[i]`: `X ↦ −X + i` (`x ↦ −x` on `E_D`) is `X ↦ X + 1` mod `1+i`, and fixes
`X² + X + 1`. -/
theorem iX_res (X : R) : 2 * i * (-X + i) + 1 = -(2 * i * X + 1) ∧
    (-X + i) ^ 2 + (-X + i) + 1 = (X ^ 2 + X + 1) + (1 + i) * (-2 * X + i) := by
  constructor
  · linear_combination (2 : R) * hi
  · ring

omit hi in
/-- `x ≡ δ⁻² (mod 2)`: `δ²x = 2iX + 1 = 1 + 2(iX)`. -/
theorem x_res {δ x X : R} (h : δ ^ 2 * x = 2 * i * X + 1) : δ ^ 2 * x = 1 + 2 * (i * X) := by
  rw [h]; ring

end TDLean.Constructive.EllGoodModel

/-! ## Axiom guards -/
open TDLean.Constructive.EllGoodModel

/-- info: 'TDLean.Constructive.EllGoodModel.weier_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weier_good

/-- info: 'TDLean.Constructive.EllGoodModel.on_good_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms on_good_of

/-- info: 'TDLean.Constructive.EllGoodModel.disc_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms disc_good

/-- info: 'TDLean.Constructive.EllGoodModel.red_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms red_good

/-- info: 'TDLean.Constructive.EllGoodModel.y_dn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms y_dn

/-- info: 'TDLean.Constructive.EllGoodModel.w_res' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms w_res
