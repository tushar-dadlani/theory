/-
  TDLean.Constructive.CxGamMom -- **the first moment of the `Γ`-factor vanishes on the right half** (W619, Turing's bound
  TB5, part 6).

  Three nested rectangles: `r_C` inside the `Γ`-domain `GD j S`, `r_B` whose discs of radius `4/(m+1)` stay in `r_C`,
  and `r` whose discs of radius `4/(m'+1)` stay in `r_B`. When `r` lies in `1/4 ≤ Re w ≤ K`, `Im w ≥ 2` (the right half
  of a rectangle centred on the critical line, above height 2):
  * `|G| ≥ 1/(gfLowC S K + 1)` on all of `r` (`Cx.gf_low_r`, from `Cx.GmT_low`), in particular on its boundary
    (`Cx.gf_bdlow`);
  * **`∮_{∂r} (w − c₀) G′/G dw = 0`** (`Cx.gmom_zero`, `Cx.wind1_zero` for the package `Cx.gfHolo`): `G` has no zeros
    in `r`;
  * hence, by Littlewood's lemma in first-moment form (`Cx.wind1_re`), **the four side integrals of `G` cancel**:
    `0 = −∫ log|G(t+iy₁)| + ∫ log|G(t+iy₂)| − (y₁ − b) Im ∫ G′/G(t+iy₁) + (y₂ − b) Im ∫ G′/G(t+iy₂)
         − ∫ (t − b) Re(G′/G)(x₂+it) + ∫ (t − b) Re(G′/G)(x₁+it)` (`Cx.wind1_re_G`).
  With `ξ = G · ζ(2w)` on the right half, the `G`-part of the folded first moment of `ξ` (`Cx.wind1_re_xi_half`) is thus
  traded for the critical-line side `x₁ = 1/4`, where `Im log G` is `θ`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGFLow
import TDLean.Constructive.CxSideVRe
import TDLean.Constructive.CxMomentZero

namespace TDLean.Constructive

open Q

namespace Cx

section
variable {j S K : Nat} {rC rB r : Rct} (hC : ∀ w, rC.In w → GD j S w) {m m' : Nat}
  (hsubB : ∀ z, rB.In z → ∀ w, DB z m w → rC.In w) (hsubR : ∀ z, r.In z → ∀ w, DB z m' w → rB.In w)

include hsubB hsubR in
/-- The discs around `r` stay in `r_C`. -/
theorem rsub_C : ∀ z, r.In z → ∀ w, DB z m' w → rC.In w := fun z hz w hw => rB_sub_rC hsubB (hsubR z hz w hw)

variable (hx1 : Q.Le (invSucc 3) r.x1) (hx2 : Q.Le r.x2 (mq K)) (hy1 : Q.Le (mq 2) r.y1)

include hsubB hsubR hx1 hx2 hy1 in
/-- **`|G| ≥ 1/(gfLowC S K + 1)` on `r`.** -/
theorem gf_low_r (z : Cx) (hz : r.In z) : R.Le (R.ofQ (invSucc (gfLowC S K))) (norm (GmT hC z)) :=
  GmT_low hC (rB_sub_rC hsubB (rB_sub_rC hsubR hz)) (R.le_trans (R.ofQ_le hx1) hz.1.1)
    (R.le_trans hz.1.2 (R.ofQ_le hx2)) (R.le_trans (R.ofQ_le hy1) hz.2.1)

include hsubB hsubR hx1 hx2 hy1 in
/-- `|G| ≥ 1/(gfLowC S K + 1)` on the boundary of `r`. -/
theorem gf_bdlow : BdLowF r (GmT hC) (gfLowC S K) := fun t =>
  ⟨gf_low_r hC hsubB hsubR hx1 hx2 hy1 _ (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t),
   gf_low_r hC hsubB hsubR hx1 hx2 hy1 _ (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t),
   gf_low_r hC hsubB hsubR hx1 hx2 hy1 _ (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t),
   gf_low_r hC hsubB hsubR hx1 hx2 hy1 _ (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t)⟩

include hsubB hsubR hx1 hx2 hy1 in
/-- **The first moment of `G` on `r` vanishes**: `∮_{∂r} (w − c₀) G′/G dw = 0`. -/
theorem gmom_zero {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (c0 : Cx) {Bc : Nat}
    (hc : R.Le (norm c0) (R.ofQ (mq Bc))) :
    Eqv (wind1 (gfHolo hC (rsub_C hsubB hsubR)) (mK (gfLowC S K)) hM c0 hc) (ofR (R.ofQ 0)) :=
  wind1_zero (gfHolo hC hsubB) hsubR (gf_low_r hC hsubB hsubR hx1 hx2 hy1) hM hM1 (gfHolo hC (rsub_C hsubB hsubR)) c0 hc

include hsubB hsubR hx1 hx2 hy1 in
/-- **The four side integrals of `G` cancel** (Littlewood's lemma for the zero-free `G` on the right half). -/
theorem wind1_re_G {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {a b : Q} {Ba Bb Bc : Nat}
    (ha0 : Q.Le (Q.abs a) (mq Ba)) (hb0 : Q.Le (Q.abs b) (mq Bb)) (hc : R.Le (norm (ctr a b)) (R.ofQ (mq Bc)))
    {ωB ωT ωR ωL ωIB ωIT : Nat → Nat}
    (hUB : R.UCOn (sideUs (GmT hC) r r.y1 (gfLowC S K)) M ωB) (hUT : R.UCOn (sideUs (GmT hC) r r.y2 (gfLowC S K)) M ωT)
    (hWR : R.UCOn (fun t => (t + -R.ofQ b) *
      (wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (vp r.x2 r.y1 r.y2 t)).re) M ωR)
    (hWL : R.UCOn (fun t => (t + -R.ofQ b) *
      (wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (vp r.x1 r.y1 r.y2 t)).re) M ωL)
    (hIB : UCI (fun t => wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (hp r.y1 r.x1 r.x2 t)) M ωIB)
    (hIT : UCI (fun t => wF (GmT hC) (GmTD hC) (mK (gfLowC S K)) (hp r.y2 r.x1 r.x2 t)) M ωIT) :
    R.Eqv (R.ofQ 0)
      (-R.integral hUB hM.x1 hM.x2 + R.integral hUT hM.x1 hM.x2 +
        -((R.ofQ r.y1 + -R.ofQ b) * (intI _ hIB hM.x1 hM.x2).im) + (R.ofQ r.y2 + -R.ofQ b) * (intI _ hIT hM.x1 hM.x2).im +
        -R.integral hWR hM.y1 hM.y2 + R.integral hWL hM.y1 hM.y2) :=
  R.eqv_trans (R.eqv_symm (gmom_zero hC hsubB hsubR hx1 hx2 hy1 hM hM1 (ctr a b) hc).1)
    (wind1_re (gfHolo hC (rsub_C hsubB hsubR)) (gf_bdlow hC hsubB hsubR hx1 hx2 hy1) hM ha0 hb0 hc hUB hUT hWR hWL hIB hIT)

end

end Cx

end TDLean.Constructive
