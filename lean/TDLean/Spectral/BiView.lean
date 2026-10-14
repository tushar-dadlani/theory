/-
  TDLean.Spectral.BiView

  ORACLE: spectral-theory/BiView.v

  What is proved. `alpha : ℤ → ℚ` is the cast and `gamma : ℚ → ℤ` is the floor; they form a
  Galois connection `z ≤ ⌊q⌋ ↔ (z : ℚ) ≤ q`, both are monotone, `gamma ∘ alpha = id` and
  `alpha (gamma q) ≤ q`. The reflections `Lref q = 1 - q` (on ℚ) and `Gref n z = n - z` (on ℤ)
  are involutions fixed exactly at `1/2` and at `2z = n`, and for `0 < n` the density
  `dens n z = z / n` intertwines them: `dens n (Gref n z) = Lref (dens n z)`.

  mathlib identifications.
  * `galoisConnection : GaloisConnection alpha gamma` is `Int.gc_coe_floor`; with the retract
    it is a bundled `GaloisCoinsertion alpha gamma` (`galoisCoinsertion`).
  * `Lref = Equiv.subLeft 1`, `Gref n = Equiv.subLeft (n : ℤ)`, both `Function.Involutive`.
  * `inject_Z_sub` is `Int.cast_sub`; `dens n` is the additive map `densHom n : ℤ →+ ℚ`.

  Findings.
  * The "local–global (adelic) duality" of the header is, mathematically, the floor
    adjunction `ℤ ⇄ ℚ` of any `FloorRing`; no prime, valuation or completion occurs. That is
    exactly what is proved, and it is correct.
  * `shared_reflection` genuinely needs `0 < n`: at `n = 0`, `dens 0 _ = 0` (division by zero
    is `0` in both Coq's `Q` and Lean's `ℚ`), so the identity reads `0 = 1`. Proved as
    `shared_reflection_false_at_zero`.
  * Coq's `==` on `Q` is setoid equality; here it is `=` on `ℚ`.
  No `Admitted`. All 17 Coq results have counterparts below.
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Logic.Equiv.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace TDLean.Spectral.BiView

/-- Global → local: the cast `ℤ → ℚ` (`inject_Z`). -/
abbrev alpha (z : ℤ) : ℚ := z

/-- Local → global: the floor (`Qfloor`). -/
abbrev gamma (q : ℚ) : ℤ := ⌊q⌋

/-- ORACLE: spectral-theory/BiView.v : galois_connection. -/
theorem galois_connection (z : ℤ) (q : ℚ) : z ≤ gamma q ↔ alpha z ≤ q := Int.le_floor

/-- The bundled Galois connection; it is mathlib's `Int.gc_coe_floor`. -/
theorem galoisConnection : GaloisConnection alpha gamma := Int.gc_coe_floor

/-- ORACLE: spectral-theory/BiView.v : alpha_monotone. -/
theorem alpha_monotone {z z' : ℤ} (h : z ≤ z') : alpha z ≤ alpha z' := by
  unfold alpha; exact_mod_cast h

/-- ORACLE: spectral-theory/BiView.v : gamma_monotone. -/
theorem gamma_monotone {q q' : ℚ} (h : q ≤ q') : gamma q ≤ gamma q' := Int.floor_mono h

/-- ORACLE: spectral-theory/BiView.v : gamma_alpha. -/
theorem gamma_alpha (z : ℤ) : gamma (alpha z) = z := Int.floor_intCast z

/-- ORACLE: spectral-theory/BiView.v : alpha_gamma_le. -/
theorem alpha_gamma_le (q : ℚ) : alpha (gamma q) ≤ q := Int.floor_le q

/-- The connection with its retract `gamma ∘ alpha = id`, bundled. -/
def galoisCoinsertion : GaloisCoinsertion alpha gamma :=
  galoisConnection.toGaloisCoinsertion fun z => (gamma_alpha z).le

/-- The local reflection, fixed at `1/2`. -/
def Lref (q : ℚ) : ℚ := 1 - q

/-- The global reflection, fixed at `n/2`. -/
def Gref (n : ℕ) (z : ℤ) : ℤ := (n : ℤ) - z

/-- ORACLE: spectral-theory/BiView.v : Lref_involutive. -/
theorem Lref_involutive (q : ℚ) : Lref (Lref q) = q := by unfold Lref; ring

/-- ORACLE: spectral-theory/BiView.v : Gref_involutive. -/
theorem Gref_involutive (n : ℕ) (z : ℤ) : Gref n (Gref n z) = z := by unfold Gref; ring

theorem Lref_eq_subLeft : Lref = Equiv.subLeft (1 : ℚ) := rfl
theorem Gref_eq_subLeft (n : ℕ) : Gref n = Equiv.subLeft (n : ℤ) := rfl
theorem involutive_Lref : Function.Involutive Lref := Lref_involutive
theorem involutive_Gref (n : ℕ) : Function.Involutive (Gref n) := Gref_involutive n

/-- ORACLE: spectral-theory/BiView.v : Lref_fixed. -/
theorem Lref_fixed (q : ℚ) : Lref q = q ↔ q = 1 / 2 := by
  unfold Lref; constructor <;> intro h <;> linarith

/-- ORACLE: spectral-theory/BiView.v : Gref_fixed. -/
theorem Gref_fixed (n : ℕ) (z : ℤ) : Gref n z = z ↔ 2 * z = (n : ℤ) := by
  unfold Gref; omega

/-- ORACLE: spectral-theory/BiView.v : inject_Z_sub. -/
theorem inject_Z_sub (a b : ℤ) : ((a - b : ℤ) : ℚ) = (a : ℚ) - b := Int.cast_sub a b

/-- `n` as a rational (`Nq`). -/
def Nq (n : ℕ) : ℚ := ((n : ℤ) : ℚ)

/-- ORACLE: spectral-theory/BiView.v : Nq_pos. -/
theorem Nq_pos {n : ℕ} (hn : 0 < n) : 0 < Nq n := by unfold Nq; exact_mod_cast hn

/-- ORACLE: spectral-theory/BiView.v : Nq_neq0. -/
theorem Nq_neq0 {n : ℕ} (hn : 0 < n) : Nq n ≠ 0 := (Nq_pos hn).ne'

/-- The local density of a global valuation: `z / n`. -/
def dens (n : ℕ) (z : ℤ) : ℚ := (z : ℚ) / Nq n

/-- `dens n` is additive: a bundled `ℤ →+ ℚ`. -/
def densHom (n : ℕ) : ℤ →+ ℚ where
  toFun := dens n
  map_zero' := by simp [dens]
  map_add' a b := by simp [dens, add_div]

/-- ORACLE: spectral-theory/BiView.v : shared_reflection. -/
theorem shared_reflection {n : ℕ} (hn : 0 < n) (z : ℤ) :
    dens n (Gref n z) = Lref (dens n z) := by
  have h := Nq_neq0 hn
  unfold dens Gref Lref
  rw [inject_Z_sub]
  unfold Nq at *
  field_simp

/-- The hypothesis `0 < n` of `shared_reflection` is necessary. -/
theorem shared_reflection_false_at_zero : dens 0 (Gref 0 0) ≠ Lref (dens 0 0) := by
  simp [dens, Gref, Lref, Nq]

/-- ORACLE: spectral-theory/BiView.v : dens2_one_half. -/
theorem dens2_one_half : dens 2 1 = 1 / 2 := by norm_num [dens, Nq]

/-- ORACLE: spectral-theory/BiView.v : gamma_half. -/
theorem gamma_half : gamma (1 / 2) = 0 := by
  unfold gamma; rw [Int.floor_eq_iff]; norm_num

/-- ORACLE: spectral-theory/BiView.v : shared2. -/
theorem shared2 : dens 2 (Gref 2 0) = Lref (dens 2 0) := shared_reflection (by norm_num) 0

/-- ORACLE: spectral-theory/BiView.v : biview_galois. -/
theorem biview_galois :
    (∀ z q, z ≤ gamma q ↔ alpha z ≤ q)
    ∧ (∀ z z', z ≤ z' → alpha z ≤ alpha z')
    ∧ (∀ q q', q ≤ q' → gamma q ≤ gamma q')
    ∧ (∀ z, gamma (alpha z) = z)
    ∧ (∀ n : ℕ, 0 < n → ∀ z, dens n (Gref n z) = Lref (dens n z))
    ∧ (∀ q, Lref (Lref q) = q)
    ∧ (∀ n z, Gref n (Gref n z) = z) :=
  ⟨galois_connection, fun _ _ => alpha_monotone, fun _ _ => gamma_monotone, gamma_alpha,
    fun _ hn => shared_reflection hn, Lref_involutive, Gref_involutive⟩

end TDLean.Spectral.BiView
