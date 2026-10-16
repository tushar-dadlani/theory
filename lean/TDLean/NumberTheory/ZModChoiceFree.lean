/-
  TDLean.NumberTheory.ZModChoiceFree -- choice-free proofs of three mathlib `ZMod`/`ModEq` facts.

  LEDGER §2 (tier B): `ZMod.natCast_eq_natCast_iff'`, `ZMod.natCast_eq_zero_iff` and
  `Nat.modEq_and_modEq_iff_modEq_mul` are true statements whose mathlib proofs use
  `Classical.choice`; through them, otherwise constructive headlines inherit it. The same
  statements are proved here without it, from `ZMod.val_natCast`, `ZMod.val_injective`,
  `Nat.Coprime.mul_dvd_of_dvd_of_dvd` and core `Nat` lemmas (all choice-free). The statements are
  mathlib's verbatim, so callers switch by changing the name only.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import TDLean.Core.ListDecide

namespace TDLean.NumberTheory.ZModChoiceFree

/-- `ZMod.natCast_eq_natCast_iff'`, choice-free. -/
theorem natCast_eq_natCast_iff' (a b c : ℕ) : (a : ZMod c) = (b : ZMod c) ↔ a % c = b % c := by
  cases c with
  | zero =>
    change ((a : ℤ) = (b : ℤ)) ↔ a % 0 = b % 0
    rw [Nat.mod_zero, Nat.mod_zero]
    exact ⟨Int.ofNat.inj, fun h => h ▸ rfl⟩
  | succ n =>
    constructor
    · intro h
      have := congrArg ZMod.val h
      rwa [ZMod.val_natCast, ZMod.val_natCast] at this
    · intro h
      apply ZMod.val_injective
      rw [ZMod.val_natCast, ZMod.val_natCast, h]

/-- `ZMod.natCast_eq_zero_iff`, choice-free. -/
theorem natCast_eq_zero_iff (a b : ℕ) : (a : ZMod b) = 0 ↔ b ∣ a := by
  rw [← Nat.cast_zero, natCast_eq_natCast_iff', Nat.zero_mod]
  exact ⟨Nat.dvd_of_mod_eq_zero, Nat.mod_eq_zero_of_dvd⟩

/-- `a ≡ b [MOD k] ↔ k ∣ b − a` for `a ≤ b` (mathlib's `Nat.modEq_iff_dvd'` uses choice). -/
theorem modEq_iff_dvd_sub {a b k : ℕ} (hab : a ≤ b) : a ≡ b [MOD k] ↔ k ∣ b - a := by
  constructor
  · intro h
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.symm)
  · intro ⟨t, ht⟩
    have hb : b = a + k * t := by omega
    change a % k = b % k
    rw [hb, Nat.add_mul_mod_self_left]

theorem modEq_and_modEq_iff_modEq_mul_of_le {a b m n : ℕ} (hmn : m.Coprime n) (hab : a ≤ b) :
    a ≡ b [MOD m] ∧ a ≡ b [MOD n] ↔ a ≡ b [MOD m * n] := by
  rw [modEq_iff_dvd_sub hab, modEq_iff_dvd_sub hab, modEq_iff_dvd_sub hab]
  exact ⟨fun ⟨h₁, h₂⟩ => hmn.mul_dvd_of_dvd_of_dvd h₁ h₂,
    fun h => ⟨Nat.dvd_trans (Nat.dvd_mul_right m n) h, Nat.dvd_trans (Nat.dvd_mul_left n m) h⟩⟩

/-- `Nat.modEq_and_modEq_iff_modEq_mul`, choice-free. -/
theorem modEq_and_modEq_iff_modEq_mul {a b m n : ℕ} (hmn : m.Coprime n) :
    a ≡ b [MOD m] ∧ a ≡ b [MOD n] ↔ a ≡ b [MOD m * n] := by
  cases Nat.decLe a b with
  | isTrue h => exact modEq_and_modEq_iff_modEq_mul_of_le hmn h
  | isFalse h =>
    have h' := modEq_and_modEq_iff_modEq_mul_of_le (a := b) (b := a) hmn (by omega)
    exact ⟨fun ⟨h₁, h₂⟩ => (h'.1 ⟨h₁.symm, h₂.symm⟩).symm,
      fun h₃ => let ⟨h₁, h₂⟩ := h'.2 h₃.symm; ⟨h₁.symm, h₂.symm⟩⟩

/-- `ZMod (n + 1)` is `Fin (n + 1)`: enumerate it by `List.finRange`, so that `decide` over it
  can avoid mathlib's `ZMod.fintype` (which uses choice). -/
instance (n : ℕ) : TDLean.Core.ListDecide.Enum (ZMod (n + 1)) :=
  inferInstanceAs (TDLean.Core.ListDecide.Enum (Fin (n + 1)))

/-- `Multiplicative α` is `α`. -/
instance {α : Type} [TDLean.Core.ListDecide.Enum α] :
    TDLean.Core.ListDecide.Enum (Multiplicative α) :=
  inferInstanceAs (TDLean.Core.ListDecide.Enum α)

/-- `ZMod.isUnit_iff_coprime`, choice-free. -/
theorem isUnit_iff_coprime (m n : ℕ) : IsUnit (m : ZMod n) ↔ m.Coprime n := by
  constructor
  · intro ⟨u, hu⟩
    cases n with
    | zero =>
      -- `ZMod 0 = ℤ`: `m · v = 1` in `ℤ` gives `m · |v| = 1` in `ℕ`, so `m = 1`
      -- (mathlib's `Int.isUnit_iff` uses choice)
      have h0 : (m : ZMod 0) * ((u⁻¹ : (ZMod 0)ˣ) : ZMod 0) = 1 := by
        rw [← hu]; exact Units.mul_inv u
      have h1 : (m : ℤ) * (show ℤ from ((u⁻¹ : (ZMod 0)ˣ) : ZMod 0)) = 1 := h0
      have h2 := congrArg Int.natAbs h1
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_one] at h2
      have hm : m = 1 := Nat.eq_one_of_mul_eq_one_right h2
      rw [hm]; rfl
    | succ k =>
      have h1 : ((m * (u⁻¹ : (ZMod (k + 1))ˣ).val.val : ℕ) : ZMod (k + 1)) =
          ((1 : ℕ) : ZMod (k + 1)) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← hu, Nat.cast_one, Units.mul_inv]
      rw [natCast_eq_natCast_iff'] at h1
      -- `gcd m (k+1)` divides `m · v` and `k + 1`, hence `(m · v) % (k+1) = 1 % (k+1)`
      have hg : Nat.gcd m (k + 1) ∣ 1 % (k + 1) := by
        rw [← h1]
        exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).2
          (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left _ _) _)
      cases k with
      | zero => exact Nat.coprime_one_right m
      | succ j =>
        rw [Nat.mod_eq_of_lt (by omega)] at hg
        exact Nat.dvd_one.1 hg
  · intro h
    exact ⟨ZMod.unitOfCoprime m h, ZMod.coe_unitOfCoprime m h⟩

end TDLean.NumberTheory.ZModChoiceFree
