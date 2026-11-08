/-
  TDLean.PureReal.CMomentZero308 -- **H202: the first moment of a function without zeros vanishes, with no axioms at
  all** (the parts of `TDLean.Constructive.CxMomentZero` the height-308 chain uses). For `G` holomorphic on `rB` with
  the discs around `r` inside `rB` and `|G| ≥ 1/(K+1)` on all of `r`, the weighted integrand `(z − c₀) G′/G` has a
  derivative on `r` (`C.mom_hasDeriv`, from `C.deriv2_rect`, `C.invD` and `C.mulD`), equals `wF1` there
  (`C.wF1_eq_mom`), and Cauchy's theorem gives **`∮_{∂r} (z − c₀) G′/G = 0`** (`C.wind1_zero`).

  Guards: `TDLean/Audit/PureRealWave242.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CWindMoment308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def subc0_algL : CE := .add (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.add (.var 0) (.neg (.var 2)))))
  (.neg (.mul (.ofQ 1) (.var 1)))

theorem subc0_alg (z h c : C) : Eqv ((z + h) + -c + -(z + -c) + -(ofR (R.ofQ 1) * h)) (ofR (R.ofQ 0)) := by
  have e : Eqv (subc0_algL.toC [z, h, c]) ((CE.ofQ 0).toC [z, h, c]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- `(z − c)' = 1`. -/
theorem subc0_hasDerivOnD (D : C → Prop) (c : C) :
    HasDerivOnD D (fun z _ => z + -c) (fun _ _ => ofR (R.ofQ 1)) (fun _ => 0) :=
  fun k z h _ _ _ => R.le_trans (R.le_of_eqv (n1_zero_eqv (subc0_alg z h c)))
    (R.ofQ_mul_nonneg (Q.invSucc_nonneg k) (n1_nonneg _))

/-- `1/G` on `r`. -/
abbrev iG {G : C → C} {r : Rct} {K : Nat} (hlow : ∀ z, r.In z → R.Le (R.ofQ (invSucc K)) (n1 (G z))) (z : C) (hz : r.In z) :
    C := invA (G z) ⟨K, hlow z hz⟩

/-- The kernel index matching the lower bound `1/(K+1)`. -/
abbrev mK (K : Nat) : Nat := 2 * (2 * K + 1) + 1 + 1

section
variable {rB : Rct} {G G' : C → C} (hB : HoloR rB G G') {m : Nat} {r : Rct}
  (hsub : ∀ z, r.In z → ∀ w, DB z m w → rB.In w) {K : Nat} (hlow : ∀ z, r.In z → R.Le (R.ofQ (invSucc K)) (n1 (G z)))

include hsub in
theorem in_rB (z : C) (hz : r.In z) : rB.In z :=
  hsub z hz z (R.le_trans (R.le_of_eqv (n1_zero_eqv (sub_self_zero _)))
    (R.ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg 4) (Q.invSucc_nonneg m))))

include hB hsub hlow

/-- **The derivative of `(z − c₀) G'/G` on `r`.** -/
theorem mom_hasDeriv {M : Nat} (hM : r.Bd M) (c0 : C) {Bc : Nat} (hc : R.Le (n1 c0) (R.ofQ (qn Bc))) :
    ∃ (D : (z : C) → r.In z → C) (ω : Nat → Nat),
      HasDerivOnD r.In (fun z hz => (z + -c0) * (G' z * iG hlow z hz)) D ω := by
  have hG : HasDerivOnD r.In (fun z _ => G z) (fun z _ => G' z) hB.ωd :=
    fun k z h hz hzh hh => hB.der k z h (in_rB hsub z hz) (in_rB hsub _ hzh) hh
  have hI := invD (K := K) hG (fun z hz => hB.bF' z (in_rB hsub z hz)) hlow
  have h2 := deriv2_rect hB hsub
  have hP := mulD (BF := hB.B') (BF' := B2r hB.B m) (BG := 2 * (K + 1)) (BG' := hB.B' * (2 * (K + 1) * (2 * (K + 1)))) h2 hI
    (fun z hz => hB.bF' z (in_rB hsub z hz)) (fun z hz => G2r_bd hB hsub z hz)
    (fun z hz => n1_invA_le _ ⟨K, hlow z hz⟩)
    (fun z hz => bd_neg (nmul_mq (hB.bF' z (in_rB hsub z hz)) (nmul_mq (n1_invA_le _ ⟨K, hlow z hz⟩) (n1_invA_le _ ⟨K, hlow z hz⟩))))
  have hL := mulD (BF := M + M + Bc) (BF' := 1) (BG := hB.B' * (2 * (K + 1)))
    (BG' := B2r hB.B m * (2 * (K + 1)) + hB.B' * (hB.B' * (2 * (K + 1) * (2 * (K + 1))))) (subc0_hasDerivOnD r.In c0) hP
    (fun z hz => lin0_bd hM hc hz) (fun _ _ => one_le_mq1)
    (fun z hz => nmul_mq (hB.bF' z (in_rB hsub z hz)) (n1_invA_le _ ⟨K, hlow z hz⟩))
    (fun z hz => bd_add (nmul_mq (G2r_bd hB hsub z hz) (n1_invA_le _ ⟨K, hlow z hz⟩))
      (nmul_mq (hB.bF' z (in_rB hsub z hz))
        (bd_neg (nmul_mq (hB.bF' z (in_rB hsub z hz)) (nmul_mq (n1_invA_le _ ⟨K, hlow z hz⟩) (n1_invA_le _ ⟨K, hlow z hz⟩))))))
  exact ⟨_, _, hL⟩

omit hB hsub in
/-- On `r` the total integrand `wF1` is `(z − c₀) G'/G`. -/
theorem wF1_eq_mom (c0 : C) (z : C) (hz : r.In z) :
    Eqv ((z + -c0) * (G' z * iG hlow z hz)) (wF1 G G' (mK K) c0 z) :=
  mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm (kern0_inv (Nat.le_refl _) (hlow z hz))))

/-- **`∮_{∂r} (z − c₀) G'/G = 0`** for `G` bounded below on all of `r`. -/
theorem wind1_zero {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (hG : HoloR r G G') (c0 : C) {Bc : Nat}
    (hc : R.Le (n1 c0) (R.ofQ (qn Bc))) :
    Eqv (wind1 hG (mK K) hM c0 hc) (ofR (R.ofQ 0)) := by
  obtain ⟨D, ω, hD⟩ := mom_hasDeriv hB hsub hlow hM c0 hc
  have hD' : HasDerivOnD r.In (fun z _ => wF1 G G' (mK K) c0 z) D ω :=
    hasDerivOnD_congr hD (fun z hz => wF1_eq_mom hlow c0 z hz)
  have hFe : ∀ {a b : C}, Eqv a b → Eqv (wF1 G G' (mK K) c0 a) (wF1 G G' (mK K) c0 b) := fun e =>
    mul_respects (add_respects e (eqv_refl _)) (mul_respects (hG.eF' e) (kern_respects 0 0 _ (hG.eF e)))
  have hU := (ucs_wF1 hG (mK K) hM c0 hc).2
  have hC := rect_cauchy hFe hU hD' hM1 r (fun z hz => hz) hM
  exact eqv_trans (rint_congr _ _ hM hM (fun _ _ => eqv_refl _)) hC

end

end C

end TDLean.PureReal
