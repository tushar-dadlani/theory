import TDLean.Millennium.BSDAdelThree3

/-!
# Adelic-lite layer over `ℤ[ω]`, place 3, IV: the local datum at `3` for every `D ≠ 0`, choice-free

**`loc3 D hD : BoxD`** is a box datum at the ramified place `3` whose character is exactly the place-3
component `lam3 D` of `lamD_regroup` (`loc3_lam`), and likewise **`loc3X E hE`** for `lam3X E`
(`lamX_regroup`, the class `D = 16E`, `E` odd; only `E ≠ 0` is needed here).

The class of `D` is `(c, b) = (k3c D, k3v D)`:

* `b = v₃(D) mod 3`,
* `c = e₉(4D') mod 3`, `D' = |D|/3^{v₃(D)}` (for `lam3X E`: `c = e₉(E') mod 3`, `k3cX`), where
  `e₉(±1) = 0`, `e₉(±2) = 1`, `e₉(±4) = 2` (`BSDSLocal.e9`).

The local data (`BSDAdelThree3`):

| `(c, b)` | `D` (for `lam3 D`)            | `e3` | `κ`   | `f`             | `s3` (`W = s3 · f̄`) |
|----------|-------------------------------|------|-------|-----------------|---------------------|
| `(0, 0)` | `v₃ ≡ 0 (3)`, `D' ≡ ±2 (9)`   | `1`  | `1`   | `3`             | `+1`                |
| `(1, 0)` | `v₃ ≡ 0 (3)`, `D' ≡ ±4 (9)`   | `1`  | `1`   | `3`             | `−1`                |
| `(2, 0)` | `v₃ ≡ 0 (3)`, `D' ≡ ±1 (9)`   | `1`  | `√−3` | `−√−3`          | `−1`                |
| `(c, 1)` | `v₃ ≡ 1 (3)`                  | `2`  | `1`   | `9`             | `−1`                |
| `(c, 2)` | `v₃ ≡ 2 (3)`                  | `2`  | `1`   | `9`             | `+1`                |

(`e₉(4D') = e₉(D') + 2`, so `c = 0 ⟺ D' ≡ ±2`, `c = 1 ⟺ D' ≡ ±4`, `c = 2 ⟺ D' ≡ ±1 (mod 9)`.)
In every class `W` has the shape `unit · f̄` with `s3 = ±1`; `κ = √−3` exactly in the class `(2, 0)`
(conductor exponent 1 at `√−3`), `q = 3, κ = 1` is exponent 2, `q = 9` is exponent 4.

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

/-! ## 1. Changing the character of a box datum along a pointwise equality -/

/-- The same box datum with `λ` replaced by a pointwise equal `λ'`. -/
def BoxD.relam (B : BoxD) (lam' : ZW → ZW) (h : ∀ z, B.lam z = lam' z) : BoxD where
  q := B.q
  κ := B.κ
  f := B.f
  lam := lam'
  W := B.W
  hq := B.hq
  hκf := B.hκf
  cong z z' hz := by rw [← h, ← h]; exact B.cong z z' hz
  mul z w := by rw [← h, ← h, ← h]; exact B.mul z w
  one := by rw [← h]; exact B.one
  unit z := by rw [← h]; exact B.unit z
  onK g := by
    have e : lam' = B.lam := funext fun z => (h z).symm
    rw [e]; exact B.onK g
  offK g hg := by
    have e : lam' = B.lam := funext fun z => (h z).symm
    rw [e]; exact B.offK g hg

theorem k3c_lt (D : ℤ) : k3c D < 3 := Nat.mod_lt _ (by decide)
theorem k3cX_lt (E : ℤ) : k3cX E < 3 := Nat.mod_lt _ (by decide)
theorem k3v_lt (D : ℤ) : k3v D < 3 := Nat.mod_lt _ (by decide)

/-! ## 2. `lam3 D` -/

/-- **`κ ≠ 1` at `3`** (i.e. `κ = √−3`): exactly the class `v₃(D) ≡ 0 (3)`, `D' ≡ ±1 (9)`. -/
def k3 (D : ℤ) : Bool := k3cb (k3c D) (k3v D)

/-- **The box exponent**: `q₃ = 3^{e3 D}`. -/
def e3 (D : ℤ) : ℕ := e3c (k3v D)

/-- `κ₃ ∈ {1, √−3}`. -/
def kap3 (D : ℤ) : ZW := kapC (k3c D) (k3v D)

/-- `f₃ = q₃/κ₃`: `3^{e3}` or `−√−3`. -/
def f3 (D : ℤ) : ZW := f3C (k3c D) (k3v D)

/-- **The local root-number sign** `W₃ = s3 · f̄₃`. -/
def s3 (D : ℤ) : ZW := s3C (k3c D) (k3v D)

/-- **The local datum at `3`** for `lam3 D`. -/
def loc3 (D : ℤ) (hD : D ≠ 0) : BoxD :=
  (boxC (k3c D) (k3v D)).relam (lam3 D) fun z => by
    rw [(boxC_spec (k3c_lt D) (k3v_lt D)).1, lam3_eq hD]

theorem loc3_lam (D : ℤ) (hD : D ≠ 0) : (loc3 D hD).lam = lam3 D := rfl

theorem loc3_q (D : ℤ) (hD : D ≠ 0) : (loc3 D hD).q = 3 ^ e3 D :=
  (boxC_spec (k3c_lt D) (k3v_lt D)).2.1

theorem loc3_κ' (D : ℤ) (hD : D ≠ 0) : (loc3 D hD).κ = kap3 D :=
  (boxC_spec (k3c_lt D) (k3v_lt D)).2.2.1

theorem loc3_κk (D : ℤ) (hD : D ≠ 0) : (loc3 D hD).κ = if k3 D then kapW else 1 :=
  loc3_κ' D hD

theorem loc3_κ (D : ℤ) (hD : D ≠ 0) : (loc3 D hD).κ = 1 ∨ (loc3 D hD).κ = kapW := by
  rw [loc3_κk]
  cases k3 D
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem loc3_f (D : ℤ) (hD : D ≠ 0) : (loc3 D hD).f = f3 D :=
  (boxC_spec (k3c_lt D) (k3v_lt D)).2.2.2.1

theorem f3_eq (D : ℤ) : f3 D = if k3 D then -kapW else ((3 ^ e3 D : ℕ) : ZW) := rfl

theorem s3_UZ (D : ℤ) : UZ (s3 D) ∧ s3 D ≠ 0 := s3C_UZ _ _

theorem loc3_W (D : ℤ) (hD : D ≠ 0) : (loc3 D hD).W = s3 D * cjW (loc3 D hD).f := by
  rw [loc3_f]; exact (boxC_spec (k3c_lt D) (k3v_lt D)).2.2.2.2

/-! ## 3. `lam3X E` -/

def k3X (E : ℤ) : Bool := k3cb (k3cX E) (k3v E)
def e3X (E : ℤ) : ℕ := e3c (k3v E)
def kap3X (E : ℤ) : ZW := kapC (k3cX E) (k3v E)
def f3X (E : ℤ) : ZW := f3C (k3cX E) (k3v E)
def s3X (E : ℤ) : ZW := s3C (k3cX E) (k3v E)

/-- **The local datum at `3`** for `lam3X E`. -/
def loc3X (E : ℤ) (hE : E ≠ 0) : BoxD :=
  (boxC (k3cX E) (k3v E)).relam (lam3X E) fun z => by
    rw [(boxC_spec (k3cX_lt E) (k3v_lt E)).1, lam3X_eq hE]

theorem loc3X_lam (E : ℤ) (hE : E ≠ 0) : (loc3X E hE).lam = lam3X E := rfl

theorem loc3X_q (E : ℤ) (hE : E ≠ 0) : (loc3X E hE).q = 3 ^ e3X E :=
  (boxC_spec (k3cX_lt E) (k3v_lt E)).2.1

theorem loc3X_κk (E : ℤ) (hE : E ≠ 0) : (loc3X E hE).κ = if k3X E then kapW else 1 :=
  (boxC_spec (k3cX_lt E) (k3v_lt E)).2.2.1

theorem loc3X_κ (E : ℤ) (hE : E ≠ 0) : (loc3X E hE).κ = 1 ∨ (loc3X E hE).κ = kapW := by
  rw [loc3X_κk]
  cases k3X E
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem loc3X_f (E : ℤ) (hE : E ≠ 0) : (loc3X E hE).f = f3X E :=
  (boxC_spec (k3cX_lt E) (k3v_lt E)).2.2.2.1

theorem f3X_eq (E : ℤ) : f3X E = if k3X E then -kapW else ((3 ^ e3X E : ℕ) : ZW) := rfl

theorem s3X_UZ (E : ℤ) : UZ (s3X E) ∧ s3X E ≠ 0 := s3C_UZ _ _

theorem loc3X_W (E : ℤ) (hE : E ≠ 0) : (loc3X E hE).W = s3X E * cjW (loc3X E hE).f := by
  rw [loc3X_f]; exact (boxC_spec (k3cX_lt E) (k3v_lt E)).2.2.2.2

/-! ## 4. Explicit forms of the class invariants -/

theorem e3_eq (D : ℤ) : e3 D = if k3v D = 0 then 1 else 2 := rfl

theorem k3_eq (D : ℤ) : k3 D = (k3v D == 0 && k3c D == 2) := rfl

theorem s3_eq (D : ℤ) :
    s3 D = if k3v D = 0 then (if k3c D = 0 then 1 else -1) else if k3v D = 1 then -1 else 1 := rfl

/-- Acceptance: the cube sums `x³ + y³ = p` (`D = −432p²`, `v₃ = 3`, `D' = 16p²`, `4D' ≡ p² (9)`):
`κ₃ = √−3` iff `p ≡ ±2 (mod 9)` (`N₃ = 9`), else `q₃ = 3`, `κ₃ = 1` (`N₃ = 27`). -/
example : k3 (-432 * 5 ^ 2) = false ∧ e3 (-432 * 5 ^ 2) = 1 ∧ s3 (-432 * 5 ^ 2) = -1 := by decide +kernel
example : k3 (-432 * 2 ^ 2) = true ∧ e3 (-432 * 2 ^ 2) = 1 ∧ s3 (-432 * 2 ^ 2) = -1 := by decide +kernel
example : k3 (-432 * 11 ^ 2) = true ∧ k3 (-432 * 7 ^ 2) = true ∧ k3 (-432 * 13 ^ 2) = false := by decide +kernel
/-- `x³ + y³ = 3`: `D = −432·9`, `v₃ = 5`: `q₃ = 9` (`N₃ = 243`). -/
example : e3 (-432 * 3 ^ 2) = 2 ∧ k3 (-432 * 3 ^ 2) = false := by decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.loc3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.loc3

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.loc3_W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.loc3_W

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.loc3_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.loc3_q

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.loc3_κ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.loc3_κ

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.loc3_f' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.loc3_f

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.s3_UZ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.s3_UZ

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.loc3X' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.loc3X

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.loc3X_W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.loc3X_W

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.loc3X_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.loc3X_q

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.loc3X_κ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.loc3X_κ

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.loc3X_f' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.loc3X_f

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.s3X_UZ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.s3X_UZ
