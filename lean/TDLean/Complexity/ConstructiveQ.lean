import TDLean.Complexity.CoqCover3
import TDLean.NumberTheory.QRatBridge

/-!
# Step 5 (A3 rationals): Complexity

`CoqCover3`'s `PNPBoundary.v` port (`Depth`, `discPoint`, `gaugeCirc`, `InEffectZone`,
`PEqualsNP`) over `TDLean.Core.QRat`. The counterparts of `disc_always_effect`,
`pnpBoundary_P_equals_NP` and `pnpBoundary_all` are within `[propext, Quot.sound]` (the
`TowerConstruction` conjuncts were already axiom-free). The bridges carry `InEffectZone` across
`ofRat`; `pnpBoundary_*_of_constructive` re-run the original proofs with
`disc_always_effect_of_constructive` in place of `disc_always_effect`.
-/

namespace TDLean.Complexity.ConstructiveQ

open TDLean.Core TDLean.NumberTheory.QRatBridge
open TDLean.Complexity.CoqCover3

/-- `Depth` over `QRat`. -/
abbrev DepthQ := {q : QRat // 0 < q ∧ q ≤ 1}

def discPointQ : DepthQ := ⟨1, by decide, QRat.le_refl _⟩
def gaugeCircQ : DepthQ := ⟨1 / 3, by decide, by decide⟩
def InEffectZoneQ (d obs : DepthQ) : Prop := obs.1 ≤ d.1

/-- `PEqualsNP` over `QRat`. -/
def PEqualsNPQ : Prop :=
  ∃ obs : DepthQ, ∀ c : Computation, c.cls = .InNP → InEffectZoneQ discPointQ obs

theorem disc_always_effect_constructive (obs : DepthQ) : InEffectZoneQ discPointQ obs := obs.2.2

theorem pnpBoundary_P_equals_NP_constructive : PEqualsNPQ :=
  ⟨discPointQ, fun _ _ => disc_always_effect_constructive _⟩

open TDLean.Spectral.EigenSystem (FormalSystem tower tower_limit)

theorem pnpBoundary_all_constructive :
    (∀ (obs : DepthQ) (c : Computation), c.cls = .InP → InEffectZoneQ discPointQ obs) ∧
    (∀ obs, InEffectZoneQ discPointQ obs) ∧
    (∀ (c : Computation) obs, c.cls = .InNP → c.hasCert = true → InEffectZoneQ discPointQ obs) ∧
    (∃ (c : Computation) (_ : DepthQ), c.cls = .InNP ∧ c.hasCert = false ∧ ¬ c.hasCert = true) ∧
    (PEqualsNPQ → ∃ obs : DepthQ, ∀ c : Computation, c.cls = .InNP →
      InEffectZoneQ discPointQ obs) ∧
    InEffectZoneQ discPointQ gaugeCircQ ∧
    (∀ s, (verifyComputation s).cls = .InP) ∧
    (∀ (_ : SpectralInstance) obs, InEffectZoneQ discPointQ obs) ∧
    ¬ IsVerifiable ⟨.InNP, false⟩ ∧ IsVerifiable ⟨.InNP, true⟩ ∧
    (∀ obs, InEffectZoneQ discPointQ obs ∧ ¬ IsVerifiable ⟨.InNP, false⟩) ∧
    (∀ (F0 : FormalSystem) p, (tower F0 0).kernel p → (tower F0 1).domain p) ∧
    (∀ (F0 : FormalSystem) p, (tower F0 0).kernel p →
      (tower F0 1).domain p ∧ (tower_limit F0).domain p) ∧
    (∀ (F0 : FormalSystem) n p, (tower F0 n).kernel p → (tower F0 (n + 1)).domain p) ∧
    (∀ (F0 : FormalSystem) p, ¬ (tower_limit F0).kernel p) := by
  refine ⟨fun obs _ _ => disc_always_effect_constructive obs, disc_always_effect_constructive,
    fun _ obs _ _ => disc_always_effect_constructive obs,
    ⟨⟨.InNP, false⟩, gaugeCircQ, rfl, rfl, by decide⟩,
    fun h => h, disc_always_effect_constructive _, fun _ => rfl,
    fun _ obs => disc_always_effect_constructive obs,
    fun h => Bool.false_ne_true h, rfl,
    fun obs => ⟨disc_always_effect_constructive obs, fun h => Bool.false_ne_true h⟩,
    fun F0 p h => TDLean.Spectral.TowerConstruction.vanishing_unit F0 0 p h,
    fun F0 p h => ⟨TDLean.Spectral.TowerConstruction.vanishing_unit F0 0 p h,
      TDLean.Spectral.TowerConstruction.limit_subsumes F0 1 p
        (TDLean.Spectral.TowerConstruction.vanishing_unit F0 0 p h)⟩,
    TDLean.Spectral.TowerConstruction.vanishing_unit,
    TDLean.Spectral.TowerConstruction.limit_is_fixed_point⟩

/-! ## Bridges -/

/-- A classical depth as a `QRat` depth. -/
def ofDepth (d : Depth) : DepthQ :=
  ⟨ofRat d.1, by simpa using ofRat_lt.2 d.2.1, by simpa using ofRat_le.2 d.2.2⟩

theorem inEffectZone_ofQ (d obs : Depth) :
    InEffectZone d obs ↔ InEffectZoneQ (ofDepth d) (ofDepth obs) := ofRat_le.symm

theorem ofDepth_discPoint : ofDepth discPoint = discPointQ :=
  Subtype.ext (by simp [ofDepth, discPoint, discPointQ])

theorem disc_always_effect_of_constructive (obs : Depth) : InEffectZone discPoint obs := by
  rw [inEffectZone_ofQ, ofDepth_discPoint]; exact disc_always_effect_constructive _

theorem pnpBoundary_P_equals_NP_of_constructive : PEqualsNP :=
  ⟨discPoint, fun _ _ => disc_always_effect_of_constructive _⟩

theorem pnpBoundary_all_of_constructive :
    (∀ (obs : Depth) (c : Computation), c.cls = .InP → InEffectZone discPoint obs) ∧
    (∀ obs, InEffectZone discPoint obs) ∧
    (∀ (c : Computation) obs, c.cls = .InNP → c.hasCert = true → InEffectZone discPoint obs) ∧
    (∃ (c : Computation) (_ : Depth), c.cls = .InNP ∧ c.hasCert = false ∧ ¬ c.hasCert = true) ∧
    (PEqualsNP → ∃ obs : Depth, ∀ c : Computation, c.cls = .InNP → InEffectZone discPoint obs) ∧
    InEffectZone discPoint gaugeCirc ∧
    (∀ s, (verifyComputation s).cls = .InP) ∧
    (∀ (_ : SpectralInstance) obs, InEffectZone discPoint obs) ∧
    ¬ IsVerifiable ⟨.InNP, false⟩ ∧ IsVerifiable ⟨.InNP, true⟩ ∧
    (∀ obs, InEffectZone discPoint obs ∧ ¬ IsVerifiable ⟨.InNP, false⟩) ∧
    (∀ (F0 : FormalSystem) p, (tower F0 0).kernel p → (tower F0 1).domain p) ∧
    (∀ (F0 : FormalSystem) p, (tower F0 0).kernel p →
      (tower F0 1).domain p ∧ (tower_limit F0).domain p) ∧
    (∀ (F0 : FormalSystem) n p, (tower F0 n).kernel p → (tower F0 (n + 1)).domain p) ∧
    (∀ (F0 : FormalSystem) p, ¬ (tower_limit F0).kernel p) := by
  obtain ⟨-, -, -, -, -, -, h7, -, h9, h10, -, h12, h13, h14, h15⟩ := pnpBoundary_all_constructive
  exact ⟨fun obs _ _ => disc_always_effect_of_constructive obs, disc_always_effect_of_constructive,
    fun _ obs _ _ => disc_always_effect_of_constructive obs,
    ⟨⟨.InNP, false⟩, gaugeCirc, rfl, rfl, by decide⟩,
    fun h => h, disc_always_effect_of_constructive _, h7,
    fun _ obs => disc_always_effect_of_constructive obs, h9, h10,
    fun obs => ⟨disc_always_effect_of_constructive obs, h9⟩, h12, h13, h14, h15⟩

end TDLean.Complexity.ConstructiveQ
