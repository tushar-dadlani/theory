import TDLean.Audit.BSDHyp
import TDLean.Millennium.BSDRankBridge
import TDLean.Audit.BridgeBSDpRank

/-!
# Elliptic curves over `ℚ` with complex multiplication; BSD restricted to them (classical)

An elliptic curve over `ℚ` has CM (over `ℚ̄`) iff its `j`-invariant is one of the 13 values
attached to the 13 imaginary quadratic orders of class number one (`D = −3, −4, −7, −8, −11, −12,
−16, −19, −27, −28, −43, −67, −163`). We take that list as the definition:

* `cmJ13`: `0, 1728, −3375, 8000, −32768, 54000, 287496, −884736, −12288000, 16581375, −884736000,
  −147197952000, −262537412640768000`;
* **`IsCMoverQ E`** `:= E.j ∈ cmJ13`, with mathlib's `WeierstrassCurve.j` (needs `[E.IsElliptic]`);
* `BirchSwinnertonDyerCM`: the Clay rank statement for CM curves only; `BSD_imp_CM`;
* `ContinuationHypCM`, `BSDRankHypCM` and `BSD_CM_iff_hyps` (the split of `BSDHyp` restricted to
  CM curves).

Sanity: `y² = x³ − x` (`E32_j`) and every `y² = x³ − p²x`, `p ≠ 0` (`Ep_j`) have `j = 1728`, so are
CM (by `ℤ[i]`); the curve 11a1 (`W11` over `ℚ`) has `j = −122023936/161051` (`E11_j`) and is not CM
(`E11_not_CM`).
-/

namespace TDLean.Audit.BSDCM

open TDLean.Millennium.BSD TDLean.Audit.BSDHyp WeierstrassCurve
open TDLean.Audit.BridgeBSDpRank (Ep)

/-- The 13 `j`-invariants of elliptic curves over `ℚ` with complex multiplication. -/
def cmJ13 : List ℚ :=
  [0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375, -884736000,
    -147197952000, -262537412640768000]

theorem cmJ13_length : cmJ13.length = 13 := rfl

theorem cmJ13_nodup : cmJ13.Nodup := by
  simp only [cmJ13, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
  norm_num

/-- `E` has complex multiplication (over `ℚ̄`): its `j`-invariant is one of the 13 CM values. -/
def IsCMoverQ (E : WeierstrassCurve ℚ) [E.IsElliptic] : Prop := E.j ∈ cmJ13

/-- **BSD (rank part) for elliptic curves over `ℚ` with complex multiplication.** -/
def BirchSwinnertonDyerCM : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], IsCMoverQ E →
    ∃ W : WeierstrassCurve ℤ, IsMinimalModel W E ∧ BSDAt W E

/-- The continuation hypothesis for every CM curve over `ℚ`. -/
def ContinuationHypCM : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], IsCMoverQ E → ContinuationHyp E

/-- The rank hypothesis for every CM curve over `ℚ`. -/
def BSDRankHypCM : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], IsCMoverQ E → BSDRankHyp E

theorem BSD_imp_CM : BirchSwinnertonDyer → BirchSwinnertonDyerCM :=
  fun h E hE _ => h E hE

/-- **BSD for CM curves is exactly the two CM hypotheses.** -/
theorem BSD_CM_iff_hyps : BirchSwinnertonDyerCM ↔ ContinuationHypCM ∧ BSDRankHypCM := by
  constructor
  · intro h
    exact ⟨fun E _ hE => ((bsdAt_iff_hyps E).1 (h E hE)).1,
      fun E _ hE => ((bsdAt_iff_hyps E).1 (h E hE)).2⟩
  · rintro ⟨hC, hR⟩ E _ hE
    exact (bsdAt_iff_hyps E).2 ⟨hC E hE, hR E hE⟩

/-! ## Sanity -/

theorem j_eq (E : WeierstrassCurve ℚ) [E.IsElliptic] : E.j = E.c₄ ^ 3 / E.Δ := by
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ', div_eq_inv_mul]

theorem E32_Δ : E32.Δ = 64 := by
  simp only [Δ, b₂, b₄, b₆, b₈, E32]
  norm_num

/-- `y² = x³ − x` is an elliptic curve (`Δ = 64`). -/
instance E32_isElliptic : E32.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by rw [E32_Δ]; norm_num)⟩

theorem E32_j : E32.j = 1728 := by
  rw [j_eq, E32_Δ]
  simp only [c₄, b₂, b₄, E32]
  norm_num

theorem E32_CM : IsCMoverQ E32 := by
  rw [IsCMoverQ, E32_j]; simp [cmJ13]

theorem Ep_disc (p : ℕ) : (Ep p).Δ = 64 * (p : ℚ) ^ 6 := by
  simp only [Δ, b₂, b₄, b₆, b₈, Ep]
  ring

/-- `y² = x³ − p²x` is an elliptic curve for `p ≠ 0` (`Δ = 64p⁶`). -/
theorem Ep_isElliptic {p : ℕ} (hp : p ≠ 0) : (Ep p).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by
    rw [Ep_disc]
    have : (p : ℚ) ≠ 0 := by exact_mod_cast hp
    positivity)⟩

theorem Ep_j {p : ℕ} (hp : p ≠ 0) : haveI := Ep_isElliptic hp; (Ep p).j = 1728 := by
  haveI := Ep_isElliptic hp
  have hq : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  rw [j_eq, Ep_disc]
  simp only [c₄, b₂, b₄, Ep]
  field_simp
  ring

theorem Ep_CM {p : ℕ} (hp : p ≠ 0) : haveI := Ep_isElliptic hp; IsCMoverQ (Ep p) := by
  haveI := Ep_isElliptic hp
  rw [IsCMoverQ, Ep_j hp]; simp [cmJ13]

/-- 11a1 over `ℚ`. -/
noncomputable abbrev E11 : WeierstrassCurve ℚ := W11.baseChange ℚ

theorem E11_disc : E11.Δ = -161051 := by
  rw [map_Δ, disc11]; simp

instance E11_isElliptic : E11.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by rw [E11_disc]; norm_num)⟩

theorem E11_j : E11.j = -122023936 / 161051 := by
  rw [j_eq, E11_disc, map_c₄]
  have : W11.c₄ = 496 := by decide
  rw [this]
  norm_num

theorem E11_not_CM : ¬ IsCMoverQ E11 := by
  rw [IsCMoverQ, E11_j]
  simp only [cmJ13, List.mem_cons, List.not_mem_nil, or_false]
  norm_num

end TDLean.Audit.BSDCM

/-- info: 'TDLean.Audit.BSDCM.BSD_CM_iff_hyps' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDCM.BSD_CM_iff_hyps

/-- info: 'TDLean.Audit.BSDCM.BSD_imp_CM' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDCM.BSD_imp_CM

/-- info: 'TDLean.Audit.BSDCM.Ep_CM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDCM.Ep_CM

/-- info: 'TDLean.Audit.BSDCM.E11_not_CM' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BSDCM.E11_not_CM
