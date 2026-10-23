/-
  TDLean.Constructive.CxZFCore -- **W295: the zero-free region, conditional on the precision**.

  For a zero `ρ = β + iγ` of `ζ` with `|γ − T₁| ≤ 1/2`, `|2γ − T₂| ≤ 1/2` (`T₁, T₂ ≥ 6`) and `σ = 1 + 1/(M+1)`
  with `2B ≤ M + 1`: **`σ − β ≥ 4/K`**, `K = 3(M + 1 + C₀) + 4c₁ + c₂` (`Cx.zf_core`), from
  * 3–4–1 for `−ζ′/ζ` at `σ`, `σ + iγ`, `σ + 2iγ` (`Cx.lam_341`),
  * the pole bound at `σ` (`Cx.lam_pole`), Landau at the zero (`Cx.point_zero`) and away from zeros
    (`Cx.point_free`),
  * the rational bound (`Cx.landau_341`).
  With `M + 1 ≥ 2·(K − 3(M+1))` this is `β ≤ 1 − c/M` (the parameter choice is `Cx.zf_log`, next wave).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFPointFree

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `K = 3(M + 1 + C₀) + 4c₁ + c₂`. -/
abbrev KZ (z1 T1 z2 T2 Mm : Nat) : Q :=
  3 * (mq (Mm + 1) + mq (2 * (etaB 0 2 + etaDB 0 2))) + 4 * c1M z1 T1 + c2M z2 T2

/-- **The core of the zero-free region**: `σ − β ≥ 4/K`. -/
theorem zf_core (z1 T1 z2 T2 Mm KK1 KK2 : Nat) (hT1 : 6 ≤ T1) (hT2 : 6 ≤ T2) (hMm : 1 ≤ Mm)
    (hB : 2 * etaB 0 2 ≤ Mm + 1) {ρ : Cx} (hρZ : Zone T1 ρ)
    (hγ1 : R.Le (R.abs (ρ.im + -R.ofQ (mq T1))) (R.ofQ (invSucc 1)))
    (hγ2 : R.Le (R.abs ((ρ.im + ρ.im) + -R.ofQ (mq T2))) (R.ofQ (invSucc 1)))
    (hzero : Eqv (ofR (R.ofQ 1) + (ρ + -ofR (R.ofQ 1)) * eta 1 (T1 + 6) ρ hρZ.hs hρZ.hS) (ofR (R.ofQ 0)))
    (hX1 : Q.Lt (mq 4 * ((eM z1 T1 + eM z1 T1) * (eM z1 T1 + eM z1 T1))) (ℓx Mm * ℓx Mm))
    (hK1 : Q.Le (mq (KK1 + 1) * (eM z1 T1 + eM z1 T1)) (mq 1))
    (hC1 : Q.Le (mq 2 * ((εd KK1 + qbM z1 T1 Mm * (eM z1 T1 + eM z1 T1)) * (εd KK1 + qbM z1 T1 Mm * (eM z1 T1 + eM z1 T1))))
      ((gMz Mm * 1) * (gMz Mm * 1)))
    (hX2 : Q.Lt (mq 4 * (eM z2 T2 * eM z2 T2)) (ℓx Mm * ℓx Mm))
    (hK2 : Q.Le (mq (KK2 + 1) * eM z2 T2) (mq 1))
    (hC2 : Q.Le (mq 2 * ((εd KK2 + qbF z2 T2 Mm * eM z2 T2) * (εd KK2 + qbF z2 T2 Mm * eM z2 T2)))
      ((gMz Mm * 1) * (gMz Mm * 1)))
    (hg : 0 < (gMz Mm).num) (heg : 0 < (gMz Mm * 1).num) (hK : 0 < (KZ z1 T1 z2 T2 Mm).num) :
    R.Le (R.ofQ (Q.inv (KZ z1 T1 z2 T2 Mm) hK * 4)) (σM Mm + -ρ.re) := by
  obtain ⟨w, hw, hd, h1⟩ := point_zero z1 T1 Mm KK1 hT1 hMm hρZ hγ1 hzero hX1 hK1 hg heg hC1
  have h2 := point_free z2 T2 Mm KK2 hT2 hMm hγ2 hX2 hK2 hg heg hC2
  have h0 := lam_pole hB
  have h341 := lam_341 (j := Mm) (σ := σM Mm) (R.le_refl _) ρ.im
  exact landau_341 h341 (R.le_trans h0 (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (Mm + 1) + mq (2 * (etaB 0 2 + etaDB 0 2))))
    (e2 := .const (mq (Mm + 1) + mq (2 * (etaB 0 2 + etaDB 0 2)))) fun _ => Q.eqv_refl _))) h1 h2 hw hd hK

end Cx

end TDLean.Constructive
