import TDLean.Packages.CoqCover1
import TDLean.NumberTheory.QRatBridge

/-!
# Step 5 (A3 rationals): Packages

`GHS.Depth`, `GHS.tower` and `GHS.Triple` over `TDLean.Core.QRat`, with the counterpart of
`CoqCover1.triple_depths` (within `[propext, Quot.sound]`) and its bridge back to `ℚ`.
`GHS.zone_partition` is re-proved over `ℚ` without choice (core `Rat.not_le` and the decidable
order), same statement.
-/

namespace TDLean.Packages.ConstructiveQ

open TDLean.Core TDLean.NumberTheory.QRatBridge

/-- `GHS.Depth` over `QRat`. -/
abbrev DepthQ := {q : QRat // 0 < q ∧ q ≤ 1}

theorem natCast_add_two (n : ℕ) : (n : QRat) + 2 = ((n + 2 : ℕ) : QRat) := by
  rw [QRat.natCast_add]; rfl

theorem towerQ_pos (n : ℕ) : (0 : QRat) < 1 / ((n : QRat) + 2) := by
  rw [natCast_add_two]
  exact QRat.div_pos (by decide) (QRat.natCast_lt.2 (Nat.succ_pos _))

theorem towerQ_le_one (n : ℕ) : 1 / ((n : QRat) + 2) ≤ 1 := by
  rw [natCast_add_two]
  refine QRat.le_of_lt ((QRat.div_lt_one (QRat.natCast_lt.2 (Nat.succ_pos _))).2 ?_)
  exact (QRat.natCast_lt (m := 1)).2 (by omega)

/-- `GHS.tower` over `QRat`: `1/(n+2)`. -/
def towerQ (n : ℕ) : DepthQ := ⟨1 / ((n : QRat) + 2), towerQ_pos n, towerQ_le_one n⟩

/-- `GHS.Triple` over `QRat`. -/
structure TripleQ where
  effect : DepthQ
  observer : DepthQ
  cause : DepthQ
  effect_above : observer.1 ≤ effect.1
  cause_eq : cause.1 = observer.1

theorem triple_depths_constructive :
    (0 : QRat) < 1 ∧ (1 : QRat) ≤ 1 ∧ (0 : QRat) < 1 / 3 ∧ (1 / 3 : QRat) ≤ 1 ∧
    (∀ n : ℕ, 0 < (towerQ n).1 ∧ (towerQ n).1 ≤ 1) ∧
    (∀ t : TripleQ, t.observer.1 ≤ t.effect.1) :=
  ⟨by decide, QRat.le_refl _, by decide, by decide, fun n => (towerQ n).2,
    fun t => t.effect_above⟩

/-- Same statement as `GHS.zone_partition`, choice-free. -/
theorem zone_partition_constructive (t : TDLean.Packages.GHS.Triple)
    (d : TDLean.Packages.GHS.Depth) :
    (t.observer.1 ≤ d.1 ∨ d.1 < t.observer.1) ∧ ¬ (t.observer.1 ≤ d.1 ∧ d.1 < t.observer.1) :=
  ⟨if h : t.observer.1 ≤ d.1 then Or.inl h else Or.inr (Rat.not_le.1 h),
    fun ⟨h1, h2⟩ => Rat.not_le.2 h2 h1⟩

/-! ## Bridges -/

/-- A classical triple as a `QRat` triple. -/
def ofTriple (t : TDLean.Packages.GHS.Triple) : TripleQ where
  effect := ⟨ofRat t.effect.1, by simpa using ofRat_lt.2 t.effect.2.1,
    by simpa using ofRat_le.2 t.effect.2.2⟩
  observer := ⟨ofRat t.observer.1, by simpa using ofRat_lt.2 t.observer.2.1,
    by simpa using ofRat_le.2 t.observer.2.2⟩
  cause := ⟨ofRat t.cause.1, by simpa using ofRat_lt.2 t.cause.2.1,
    by simpa using ofRat_le.2 t.cause.2.2⟩
  effect_above := ofRat_le.2 t.effect_above
  cause_eq := congrArg ofRat t.cause_eq

theorem tower_ofQ (n : ℕ) : (TDLean.Packages.GHS.tower n).1 = toRat (towerQ n).1 := by
  simp [TDLean.Packages.GHS.tower, towerQ]

theorem triple_depths_of_constructive :
    (0 : ℚ) < 1 ∧ (1 : ℚ) ≤ 1 ∧ (0 : ℚ) < 1 / 3 ∧ (1 / 3 : ℚ) ≤ 1 ∧
    (∀ n : ℕ, 0 < (TDLean.Packages.GHS.tower n).1 ∧ (TDLean.Packages.GHS.tower n).1 ≤ 1) ∧
    (∀ t : TDLean.Packages.GHS.Triple, t.observer.1 ≤ t.effect.1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := triple_depths_constructive
  refine ⟨?_, ?_, ?_, ?_, fun n => ?_, fun t => ?_⟩
  · qrat_transfer h1
  · qrat_transfer h2
  · qrat_transfer h3
  · qrat_transfer h4
  · rw [tower_ofQ]
    exact ⟨by simpa using toRat_lt.2 (h5 n).1, by simpa using toRat_le.2 (h5 n).2⟩
  · exact ofRat_le.1 (h6 (ofTriple t))

end TDLean.Packages.ConstructiveQ
