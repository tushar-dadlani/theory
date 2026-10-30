/-
  TDLean.Constructive.CxMomentZero -- **the weighted winding integral of a zero-free function vanishes** (W602, Turing's
  bound TB1c, second brick).

  For `G` holomorphic on a rectangle `rB` (`HoloR rB G G'`), a rectangle `r` whose `4/(m+1)`-neighbourhood lies in `rB`, and
  a **uniform** lower bound `|G| ≥ 1/(K+1)` on all of `r` (not only on `∂r`):
  * `(z − c₀) G'/G` has the derivative `G'/G + (z − c₀)(G''/G − G'²/G²)` on `r` (`Cx.mom_hasDeriv`: `Cx.subc0_hasDerivOnD`,
    `Cx.invD`, `Cx.mulD`, with `G''` and its bound from `CxDeriv2`), and equals the total integrand `wF1` there (`kern0_inv`);
  * hence, by Cauchy's theorem for rectangles (`Cx.rect_cauchy`), **`∮_{∂r} (z − c₀) G'/G = 0`** (`Cx.wind1_zero`).
  With `Cx.wind1_iter` this reduces the exact first moment `∮ (z − c₀) F'/F = 2πi Σ (zᵢ − c₀)` to a uniform lower bound for
  the quotient by the listed zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDeriv2
import TDLean.Constructive.CxWindMoment
import TDLean.Constructive.CxPsiHolo
import TDLean.Constructive.CxRectCauchy

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem subc0_alg (z h c : Cx) : Eqv ((z + h) + -c + -(z + -c) + -(ofR (R.ofQ 1) * h)) (ofR (R.ofQ 0)) :=
  CE.eqv [z, h, c]
    (e1 := .add (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.add (.var 0) (.neg (.var 2)))))
      (.neg (.mul (.const 1) (.var 1))))
    (e2 := .const 0) (fun v => by cering) (fun v => by cering)

/-- `(z − c)' = 1`. -/
theorem subc0_hasDerivOnD (D : Cx → Prop) (c : Cx) :
    HasDerivOnD D (fun z _ => z + -c) (fun _ _ => ofR (R.ofQ 1)) (fun _ => 0) :=
  fun k z h _ _ _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (subc0_alg z h c)))
    (R.ofQ_mul_nonneg (invSucc_nonneg k) (norm_nonneg _))

/-- `HoloR` restricts to a sub-rectangle. -/
def HoloR.restrict {rB r : Rct} {G G' : Cx → Cx} (hB : HoloR rB G G') (sub : ∀ z, r.In z → rB.In z) : HoloR r G G' :=
  ⟨hB.ωd, hB.ωF, hB.ωF', hB.B, hB.B',
    fun k z h hz hzh hh => hB.der k z h (sub z hz) (sub _ hzh) hh,
    fun k a b ha hb h => hB.uF k a b (sub a ha) (sub b hb) h,
    fun k a b ha hb h => hB.uF' k a b (sub a ha) (sub b hb) h,
    fun z hz => hB.bF z (sub z hz), fun z hz => hB.bF' z (sub z hz), hB.eF, hB.eF'⟩

/-- `1/G` on `r`. -/
abbrev iG {G : Cx → Cx} {r : Rct} {K : Nat} (hlow : ∀ z, r.In z → R.Le (R.ofQ (invSucc K)) (norm (G z))) (z : Cx) (hz : r.In z) :
    Cx := inv (G z) ⟨K, hlow z hz⟩

/-- The kernel index matching the lower bound `1/(K+1)`. -/
abbrev mK (K : Nat) : Nat := 2 * (2 * K + 1) + 1 + 1

section
variable {rB : Rct} {G G' : Cx → Cx} (hB : HoloR rB G G') {m : Nat} {r : Rct}
  (hsub : ∀ z, r.In z → ∀ w, DB z m w → rB.In w) {K : Nat} (hlow : ∀ z, r.In z → R.Le (R.ofQ (invSucc K)) (norm (G z)))

include hsub in
theorem in_rB (z : Cx) (hz : r.In z) : rB.In z :=
  hsub z hz z (R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _)))
    (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 4) (invSucc_nonneg m))))

include hB hsub hlow

/-- **The derivative of `(z − c₀) G'/G` on `r`.** -/
theorem mom_hasDeriv {M : Nat} (hM : r.Bd M) (c0 : Cx) {Bc : Nat} (hc : R.Le (norm c0) (R.ofQ (mq Bc))) :
    ∃ (D : (z : Cx) → r.In z → Cx) (ω : Nat → Nat),
      HasDerivOnD r.In (fun z hz => (z + -c0) * (G' z * iG hlow z hz)) D ω := by
  have hG : HasDerivOnD r.In (fun z _ => G z) (fun z _ => G' z) hB.ωd :=
    fun k z h hz hzh hh => hB.der k z h (in_rB hsub z hz) (in_rB hsub _ hzh) hh
  have hI := invD (K := K) hG (fun z hz => hB.bF' z (in_rB hsub z hz)) hlow
  have h2 := deriv2_rect hB hsub
  have hP := mulD (BF := hB.B') (BF' := B2r hB.B m) (BG := 2 * (K + 1)) (BG' := hB.B' * (2 * (K + 1) * (2 * (K + 1)))) h2 hI (fun z hz => hB.bF' z (in_rB hsub z hz)) (fun z hz => G2r_bd hB hsub z hz)
    (fun z hz => norm_inv_le _ _)
    (fun z hz => bd_neg (nmul_mq (hB.bF' z (in_rB hsub z hz)) (nmul_mq (norm_inv_le _ ⟨K, hlow z hz⟩) (norm_inv_le _ ⟨K, hlow z hz⟩))))
  have hL := mulD (BF := M + M + Bc) (BF' := 1) (BG := hB.B' * (2 * (K + 1)))
    (BG' := B2r hB.B m * (2 * (K + 1)) + hB.B' * (hB.B' * (2 * (K + 1) * (2 * (K + 1))))) (subc0_hasDerivOnD r.In c0) hP (fun z hz => lin0_bd hM hc hz) (fun _ _ => one_le_mq1)
    (fun z hz => nmul_mq (hB.bF' z (in_rB hsub z hz)) (norm_inv_le _ ⟨K, hlow z hz⟩))
    (fun z hz => bd_add (nmul_mq (G2r_bd hB hsub z hz) (norm_inv_le _ ⟨K, hlow z hz⟩))
      (nmul_mq (hB.bF' z (in_rB hsub z hz))
        (bd_neg (nmul_mq (hB.bF' z (in_rB hsub z hz)) (nmul_mq (norm_inv_le _ ⟨K, hlow z hz⟩) (norm_inv_le _ ⟨K, hlow z hz⟩))))))
  exact ⟨_, _, hL⟩

omit hB hsub in
/-- On `r` the total integrand `wF1` is `(z − c₀) G'/G`. -/
theorem wF1_eq_mom (c0 : Cx) (z : Cx) (hz : r.In z) :
    Eqv ((z + -c0) * (G' z * iG hlow z hz)) (wF1 G G' (mK K) c0 z) :=
  mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm (kern0_inv (Nat.le_refl _) (hlow z hz))))

/-- **`∮_{∂r} (z − c₀) G'/G = 0`** for `G` bounded below on all of `r`. -/
theorem wind1_zero {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (hG : HoloR r G G') (c0 : Cx) {Bc : Nat}
    (hc : R.Le (norm c0) (R.ofQ (mq Bc))) :
    Eqv (wind1 hG (mK K) hM c0 hc) (ofR (R.ofQ 0)) := by
  obtain ⟨D, ω, hD⟩ := mom_hasDeriv hB hsub hlow hM c0 hc
  have hD' : HasDerivOnD r.In (fun z _ => wF1 G G' (mK K) c0 z) D ω :=
    hasDerivOnD_congr hD (fun z hz => wF1_eq_mom hlow c0 z hz)
  have hFe : ∀ {a b : Cx}, Eqv a b → Eqv (wF1 G G' (mK K) c0 a) (wF1 G G' (mK K) c0 b) := fun e =>
    mul_respects (add_respects e (eqv_refl _)) (mul_respects (hG.eF' e) (kern_respects 0 0 _ (hG.eF e)))
  have hU := (ucs_wF1 hG (mK K) hM c0 hc).2
  have hC := rect_cauchy hFe hU hD' hM1 r (fun z hz => hz) hM
  exact eqv_trans (rint_congr _ _ hM hM (fun _ _ => eqv_refl _)) hC

end

end Cx

end TDLean.Constructive
