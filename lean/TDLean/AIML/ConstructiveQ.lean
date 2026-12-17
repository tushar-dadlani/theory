import TDLean.AIML.Memory
import TDLean.AIML.CoqCover2
import TDLean.NumberTheory.QRatBridge

/-!
# Step 5 (A3 rationals): AIML

Counterparts over `TDLean.Core.QRat` of `CoqCover2.AgentPipeline.agent_pipeline_literals`
(`decide`), `Memory.generators_bounded` (`QRat` `max`), `Learning.grid_closed_under_update_false`
and `Learning.grid_update_fine` (`OnGridQ`), and `Learning.observer_approaches_vanishing`
(`QRat.exists_nat_one_div_lt`). Each is within `[propext, Quot.sound]`; each
`…_of_constructive` recovers the original through `TDLean.NumberTheory.QRatBridge`.
-/

set_option linter.unnecessarySimpa false

namespace TDLean.AIML.ConstructiveQ

open TDLean.Core TDLean.NumberTheory.QRatBridge

/-! ## `agent_pipeline.v` -/

theorem agent_pipeline_literals_constructive :
    (1 / 128 : QRat) ≤ 900000 / 1000000 ∧ (1 / 3 : QRat) ≤ 1 ∧
      (1 / 128 : QRat) ≤ 400000 / 1000000 ∧ (0 : QRat) ≤ 700000 / 1000000 := by
  decide

theorem agent_pipeline_literals_of_constructive :
    (1 / 128 : ℚ) ≤ 900000 / 1000000 ∧ (1 / 3 : ℚ) ≤ 1 ∧ (1 / 128 : ℚ) ≤ 400000 / 1000000 ∧
      (0 : ℚ) ≤ 700000 / 1000000 := by
  have h := agent_pipeline_literals_constructive; qrat_transfer h

/-! ## `MemoryTriple.v` -/

theorem generators_bounded_constructive {Op V : Type _} (bound : Op → V → QRat) (op : Op)
    (v : V) :
    (∃ B : QRat, 0 ≤ B ∧ bound op v ≤ B) ∧ (∃ B : QRat, 0 < B ∧ bound op v ≤ B) :=
  ⟨⟨max 0 (bound op v), QRat.le_max_left _ _, QRat.le_max_right _ _⟩,
    ⟨max 1 (bound op v), QRat.lt_of_lt_of_le (by decide) (QRat.le_max_left _ _),
      QRat.le_max_right _ _⟩⟩

theorem generators_bounded_of_constructive {Op V : Type _} (bound : Op → V → ℚ) (op : Op)
    (v : V) :
    (∃ B : ℚ, 0 ≤ B ∧ bound op v ≤ B) ∧ (∃ B : ℚ, 0 < B ∧ bound op v ≤ B) := by
  obtain ⟨⟨B, h1, h2⟩, ⟨B', h1', h2'⟩⟩ :=
    generators_bounded_constructive (fun o w => ofRat (bound o w)) op v
  exact ⟨⟨toRat B, by simpa using toRat_le.2 h1, by simpa using toRat_le.2 h2⟩,
    ⟨toRat B', by simpa using toRat_lt.2 h1', by simpa using toRat_le.2 h2'⟩⟩

/-! ## `gradient_descent_loss0.v` -/

/-- `OnGrid` over `QRat`: `w ∈ ℤ / 10^d`. -/
def OnGridQ (w : QRat) (d : ℕ) : Prop := ∃ k : ℤ, w = QRat.ofInt k / 10 ^ d

theorem grid_closed_under_update_false_constructive :
    ¬ ∀ (w₀ lr g : QRat) (d k : ℕ), OnGridQ w₀ d → OnGridQ lr d → OnGridQ g d →
      OnGridQ (w₀ - lr * k * g) d := fun h => by
  obtain ⟨m, hm⟩ := h 0 (1 / 10) (1 / 10) 1 1 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩
  rw [QRat.eq_div_iff (QRat.pow_ne_zero (by decide) 1)] at hm
  have e : ((0 : QRat) - 1 / 10 * ((1 : ℕ) : QRat) * (1 / 10)) * 10 ^ 1 = -1 / 10 := by decide
  rw [e] at hm
  have := congrArg QRat.den hm
  rw [QRat.ofInt_den] at this
  exact absurd this (by decide)

theorem ofInt_pow_ten (d : ℕ) : QRat.ofInt ((10 : ℤ) ^ d) = (10 : QRat) ^ d := by
  rw [QRat.ofInt_pow]; rfl

theorem grid_update_fine_constructive {w₀ lr g : QRat} {d : ℕ} (k : ℕ) (h₀ : OnGridQ w₀ d)
    (h₁ : OnGridQ lr d) (h₂ : OnGridQ g d) : OnGridQ (w₀ - lr * k * g) (2 * d) := by
  obtain ⟨a, rfl⟩ := h₀; obtain ⟨b, rfl⟩ := h₁; obtain ⟨c, rfl⟩ := h₂
  refine ⟨a * 10 ^ d - b * k * c, ?_⟩
  have hT : (10 : QRat) ^ d ≠ 0 := QRat.pow_ne_zero (by decide) d
  have h2d : (10 : QRat) ^ (2 * d) = 10 ^ d * 10 ^ d := by
    rw [Nat.two_mul, QRat.pow_add]
  rw [h2d, QRat.ofInt_sub, QRat.ofInt_mul, QRat.ofInt_mul, QRat.ofInt_mul, ofInt_pow_ten,
    show QRat.ofInt (k : ℤ) = (k : QRat) from rfl]
  simp only [QRat.div_def, QRat.mul_inv]
  have hu : (10 : QRat) ^ d * ((10 : QRat) ^ d)⁻¹ = 1 := QRat.mul_inv_cancel hT
  generalize (10 : QRat) ^ d = T at hu ⊢
  generalize T⁻¹ = u at hu ⊢
  have e : (QRat.ofInt a * T - QRat.ofInt b * (k : QRat) * QRat.ofInt c) * (u * u) =
      QRat.ofInt a * (T * u) * u - QRat.ofInt b * (k : QRat) * QRat.ofInt c * (u * u) := by
    qring
  rw [e, hu]
  qring

theorem onGrid_ofQ (w : ℚ) (d : ℕ) :
    TDLean.AIML.Learning.OnGrid w d ↔ OnGridQ (ofRat w) d := by
  constructor
  · rintro ⟨k, h⟩
    exact ⟨k, toRat_injective (by rw [toRat_ofRat, h]; simp)⟩
  · rintro ⟨k, h⟩
    refine ⟨k, ?_⟩
    have := congrArg toRat h
    simpa using this

theorem grid_closed_under_update_false_of_constructive :
    ¬ ∀ (w₀ lr g : ℚ) (d k : ℕ), TDLean.AIML.Learning.OnGrid w₀ d →
      TDLean.AIML.Learning.OnGrid lr d → TDLean.AIML.Learning.OnGrid g d →
      TDLean.AIML.Learning.OnGrid (w₀ - lr * k * g) d := fun h =>
  grid_closed_under_update_false_constructive fun w₀ lr g d k h₀ h₁ h₂ => by
    have := h (toRat w₀) (toRat lr) (toRat g) d k (by simpa [onGrid_ofQ] using h₀)
      (by simpa [onGrid_ofQ] using h₁) (by simpa [onGrid_ofQ] using h₂)
    rw [onGrid_ofQ] at this
    simpa using this

theorem grid_update_fine_of_constructive {w₀ lr g : ℚ} {d : ℕ} (k : ℕ)
    (h₀ : TDLean.AIML.Learning.OnGrid w₀ d) (h₁ : TDLean.AIML.Learning.OnGrid lr d)
    (h₂ : TDLean.AIML.Learning.OnGrid g d) :
    TDLean.AIML.Learning.OnGrid (w₀ - lr * k * g) (2 * d) := by
  rw [onGrid_ofQ] at h₀ h₁ h₂ ⊢
  have := grid_update_fine_constructive k h₀ h₁ h₂
  simpa using this

/-! ## `topos_learn.v` -/

theorem observer_approaches_vanishing_constructive {ε : QRat} (hε : 0 < ε) :
    ∃ n : ℕ, 1 / ((n : QRat) + 1) < ε :=
  QRat.exists_nat_one_div_lt hε

theorem observer_approaches_vanishing_of_constructive {ε : ℚ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 / ((n : ℚ) + 1) < ε := by
  obtain ⟨n, h⟩ := observer_approaches_vanishing_constructive (ε := ofRat ε)
    (by simpa using ofRat_lt.2 hε)
  exact ⟨n, by simpa using toRat_lt.2 h⟩

end TDLean.AIML.ConstructiveQ
