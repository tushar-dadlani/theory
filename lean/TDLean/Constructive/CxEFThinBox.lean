/-
  TDLean.Constructive.CxEFThinBox -- **W356: EF11o, the residue formula on any box with `HLine` edges, global clamp**.

  `Cx.zeta_box_k` for a single box `[x₁, 9/8] × [y₁, y₂]` not tied to the stack: `y₁, y₂` `HLine`s with a common
  constant `c`, heights in `[T − ¼, T + 2 + ¼]`, inside the global clamp square; the integrand `F·G′/G` with the global
  clamp of index `m ≥ 2 kgT + 2` (`Cx.HZt`):
  * **`Cx.zeta_box_g`**: `‖∮ HZt − 2πi Σ_{model roots in the box} F‖ ≤ 4·B·(2/(E+1))·(perimeter)`.
  This is the thin box between the top line of the stack and the Landau line.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFTopLine

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option maxHeartbeats 4000000 in
/-- **The residue formula on one box with `HLine` edges, global clamp.** -/
theorem zeta_box_g {X T c W m : Nat} {y1 y2 : Q} (hy : Q.Lt y1 y2) (hX1 : 1 ≤ X) (hXL : 4 * zXT (T + 3) + 3 ≤ X)
    (hT : 2 ≤ T) (hL1 : HLine y1 c) (hL2 : HLine y2 c) (hZy : Q.Le (mq (2 * 2)) y1)
    (hy1 : Q.Le (mq T + -invSucc 3) y1) (hy2 : Q.Le y2 (mq (T + 2) + invSucc 3))
    (hW1 : 1 ≤ W) (hWy1 : Q.Le (-mq W + invSucc 1) y1) (hWy2 : Q.Le y2 (mq W + -invSucc 1))
    (hm : 2 * kgT X T c + 2 ≤ m) {r0 : Rct} {F F' : Cx → Cx} (H : HoloR r0 F F') {M : Nat} (hM1 : 1 ≤ M)
    (sub : ∀ z, (boxT X y1 y2 hy).In z → r0.In z) (hM : (boxT X y1 y2 hy).Bd M) (E : Nat) {ω : Nat → Nat}
    (hH : UCS (boxT X y1 y2 hy).In (HZt X W m F) ω) :
    R.Le (norm (rint (HZt X W m F) (boxT X y1 y2 hy) hH hM +
        -(c2pi * fSum F (((rootsT (zE X T c E) T).map (rqa (nEf X T c E M))).filter
          (inB (boxT X y1 y2 hy) (4 * m0E X T c + 3))))))
      (R.ofQ 4 * ((R.ofQ (mq H.B) * R.ofQ (invSucc E + invSucc E)) *
        (R.ofQ (Q.abs ((boxT X y1 y2 hy).x2 - (boxT X y1 y2 hy).x1)) +
          R.ofQ (Q.abs ((boxT X y1 y2 hy).y2 - (boxT X y1 y2 hy).y1))))) := by
  obtain ⟨HGk⟩ := holoGT_r (r := boxT X y1 y2 hy) mq2_nonneg (boxT_edom X T)
    (fun z hz => fatT_box (μ := 0) (invSucc_nonneg _) hy1 hy2 (fat_of_near hz (self_near (Q.le_refl 0)))) hM
    (m := 2 * mT X + 1)
    (fun z hz s hs => boxT_edom _ _ s (fatT_box (mu_q _) hy1 hy2
      (fat_of_near hz (R.le_trans hs (R.ofQ_le (mar_q (mT X)))))))
  obtain ⟨ωk, hHk⟩ := ucs_FwF H sub HGk (2 * kgT X T c + 2)
  have bz := box_zeta_E (X := X) (T := T) (c := c) H hM1 hy sub hM hX1 hXL hT hL1 hL2 hZy hy1 hy2 E hHk
  have onb := GT_onBdT (X := X) (T := T) (c := c) (hy := hy) hX1 hXL hL1 hL2 hZy hy1 hy2
  have agree : ∀ x, (boxT X y1 y2 hy).In x →
      R.Le (R.ofQ (invSucc (kgT X T c))) (norm (GT mq2_nonneg (boxT_edom X T) x)) →
      Eqv (HZt X W m F x) (F x * wF (GT mq2_nonneg (boxT_edom X T)) (GTD mq2_nonneg (boxT_edom X T))
        (2 * kgT X T c + 2) x) := by
    intro x hx hlow
    have hxk := fatT_box (μ := 0) (invSucc_nonneg _) hy1 hy2 (fat_of_near hx (self_near (Q.le_refl 0)))
    have hxg : Box (x0G X W) (mq 0) (mq W) x :=
      fatB0 hW1 (hy := hy) (μ := 0) (invSucc_nonneg _) hWy1 hWy2 (fat_of_near hx (self_near (Q.le_refl 0)))
    have e := GT_agree mq2_nonneg (boxT_edom X T) (ofInt_nonneg W) (boxG_edom X W 0) hxk hxg
    exact mul_respects (eqv_refl _) (eqv_symm (wF_agree e.1 e.2 hlow (Nat.le_refl _) hm))
  have econg := rint_congr_bd (r := boxT X y1 y2 hy) hH hHk hM hM
    (fun y t hyy => by
      rcases hyy with h | h <;> rw [h]
      · exact agree _ (hp_in (boxT X y1 y2 hy) (Q.le_refl _) (Q.le_of_lt hy) t) (onb t).1
      · exact agree _ (hp_in (boxT X y1 y2 hy) (Q.le_of_lt hy) (Q.le_refl _) t) (onb t).2.1)
    (fun x t hxx => by
      rcases hxx with h | h <;> rw [h]
      · exact agree _ (vp_in (boxT X y1 y2 hy) (Q.le_refl _) (Q.le_of_lt (qlt_X X)) t) (onb t).2.2.1
      · exact agree _ (vp_in (boxT X y1 y2 hy) (Q.le_of_lt (qlt_X X)) (Q.le_refl _) t) (onb t).2.2.2)
  exact R.le_trans (R.le_of_eqv (norm_respects (add_respects econg (eqv_refl _)))) bz

end Cx

end TDLean.Constructive
