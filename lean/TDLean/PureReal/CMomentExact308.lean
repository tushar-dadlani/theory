/-
  TDLean.PureReal.CMomentExact308 -- **H203: the first moment of `n` peeled zeros, with no axioms at all** (the parts of
  `TDLean.Constructive.CxMomentExact` the height-308 chain uses). Peeling `n` apart zeros one by one
  (`C.wind1_div`, `C.wind_div`) gives at once `∮ F'/F = 2πi n + ∮ G'/G` and
  `∮ (z − c₀) F'/F = 2πi Σ_{i<n} (zᵢ − c₀) + ∮ (z − c₀) G'/G` for the same quotient `G` (`C.wind1_iter2`); the
  weighted integral does not depend on the kernel index (`C.wind1_mod`).

  Guards: `TDLean/Audit/PureRealWave243.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CMomentZero308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def c2pi_succL : CE := .add (.mul (.var 0) (.var 1)) (.add (.mul (.var 0) (.var 2)) (.var 3))
def c2pi_succR : CE := .add (.mul (.var 0) (.add (.var 1) (.var 2))) (.var 3)

theorem c2pi_succ_alg (n : Nat) (W : C) :
    Eqv (c2pi + (c2pi * ofR (R.ofQ (qn n)) + W)) (c2pi * ofR (R.ofQ (qn (n + 1))) + W) := by
  have h1 : Eqv (c2pi + (c2pi * ofR (R.ofQ (qn n)) + W)) (c2pi * ofR (R.ofQ (qn 1)) + (c2pi * ofR (R.ofQ (qn n)) + W)) :=
    add_respects c2pi_one (eqv_refl _)
  have h2 : Eqv (c2pi_succL.toC [c2pi, ofR (R.ofQ (qn 1)), ofR (R.ofQ (qn n)), W])
      (c2pi_succR.toC [c2pi, ofR (R.ofQ (qn 1)), ofR (R.ofQ (qn n)), W]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact eqv_trans h1 (eqv_trans h2 (add_respects (mul_respects (eqv_refl _) (ofR_mq_add 1 n)) (eqv_refl _)))

/-- **The iteration with the winding numbers.** -/
theorem wind1_iter2 {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (n1 (z + -ctr x0 y0)) (R.ofQ (qn (K + 1) * invSucc 3))) {A : Nat}
    (c0 : C) {Bc : Nat} (hc : R.Le (n1 c0) (R.ofQ (qn Bc))) :
    ∀ (n : Nat) {F F' : C → C} (hF : HoloR r F F') (_hB : HoloR (bigSq x0 y0 (4 * pw32 n K - 1)) F F')
      (zs : Nat → ZPt r M) (_h0s : ∀ i, i < n → Eqv (F (zs i).z) (ofR (R.ofQ 0)))
      (_hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (n1 ((zs i).z + -(zs j).z)))
      {c : Nat} (hlow : BdLowF r F c),
      ∃ (G G' : C → C) (hG : HoloR r G G') (_hGB : HoloR (bigSq x0 y0 (4 * pw32 0 K - 1)) G G') (cG : Nat)
        (_lG : BdLowF r G cG),
        Eqv (windI hF (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (qn n)) + windI hG (2 * (2 * cG + 1) + 1 + 1) hM) ∧
        Eqv (wind1 hF (2 * (2 * c + 1) + 1 + 1) hM c0 hc)
          (c2pi * sumZ c0 zs n + wind1 hG (2 * (2 * cG + 1) + 1 + 1) hM c0 hc)
  | 0, F, F', hF, hB, _, _, _, c, hlow =>
    ⟨F, F', hF, hB, c, hlow, zero_sum_alg _, zero_sum_alg _⟩
  | n + 1, F, F', hF, hB, zs, h0s, hap, c, hlow => by
    have hin' := hin_lift hin (n + 1)
    have hsub' := hsub_sq x0 y0 (n + 1) K
    have h00 := h0s 0 (Nat.succ_pos n)
    have e1 := wind1_div hF hB hin' hsub' hM hM1 (zs 0).hz h00 (zs 0).hpx (zs 0).hpy (zs 0).hx1 (zs 0).hx2 (zs 0).hy1 (zs 0).hy2
      (zs 0).hδ (zs 0).hdc hlow c0 hc
    have ew := wind_div hF hB hin' hsub' hM hM1 (zs 0).hz h00 (zs 0).hpx (zs 0).hpy (zs 0).hx1 (zs 0).hx2 (zs 0).hy1 (zs 0).hy2
      (zs 0).hδ (zs 0).hdc hlow
    have hG := Gq_holo hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) (hin_sq x0 y0 n K)
    have h0s' : ∀ i, i < n → Eqv (Gq hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) (zs (i + 1)).z) (ofR (R.ofQ 0)) :=
      fun i hi => zero_of_mul_apart ⟨A, hap (i + 1) 0 (Nat.succ_lt_succ hi) (Nat.succ_pos n) (fun e => Nat.noConfusion e)⟩
        (eqv_trans (eqv_symm (Gq_eq hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) h00 (hin' _ (zs (i + 1)).hz)))
          (h0s (i + 1) (Nat.succ_lt_succ hi)))
    have hap' : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (n1 ((zs (i + 1)).z + -(zs (j + 1)).z)) :=
      fun i j hi hj hij => hap (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (fun e => hij (Nat.succ.inj e))
    have hlow' := Gq_low hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) hin' hM (zs 0).hz h00 hM1 hlow
    obtain ⟨G, G', hG2, hGB, cG, lG, hw, hw1⟩ := wind1_iter2 hM hM1 hin c0 hc n
      (Gq_holo hB (ctr x0 y0) (Lv (n + 1) K) hsub' (hin' _ (zs 0).hz) hin') hG (fun i => zs (i + 1)) h0s' hap' hlow'
    refine ⟨G, G', hG2, hGB, cG, lG, ?_, ?_⟩
    · exact eqv_trans ew (eqv_trans (add_respects (eqv_refl _) hw) (c2pi_succ_alg n _))
    · exact eqv_trans e1 (eqv_trans (add_respects (eqv_refl _) hw1) (sum_split_alg _ _ _))

/-- The weighted integral does not depend on the kernel index. -/
theorem wind1_mod {r : Rct} {F F' : C → C} (h : HoloR r F F') {c E1 E2 M : Nat} (h1 : 2 * (2 * c + 1) + 1 ≤ E1)
    (h2 : 2 * (2 * c + 1) + 1 ≤ E2) (hM : r.Bd M) (hlow : BdLowF r F c) (c0 : C) {Bc : Nat}
    (hc : R.Le (n1 c0) (R.ofQ (qn Bc))) :
    Eqv (wind1 h (E1 + 1) hM c0 hc) (wind1 h (E2 + 1) hM c0 hc) :=
  have pt : ∀ z, R.Le (R.ofQ (invSucc c)) (n1 (F z)) → Eqv (wF1 F F' (E1 + 1) c0 z) (wF1 F F' (E2 + 1) c0 z) := fun z hz =>
    mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_trans (kern0_inv h1 hz) (eqv_symm (kern0_inv h2 hz))))
  rint_congr_bd (ucs_wF1 h (E1 + 1) hM c0 hc).2 (ucs_wF1 h (E2 + 1) hM c0 hc).2 hM hM
    (fun y t hy => by
      rcases hy with rfl | rfl
      · exact pt _ (hlow t).1
      · exact pt _ (hlow t).2.1)
    (fun x t hx => by
      rcases hx with rfl | rfl
      · exact pt _ (hlow t).2.2.1
      · exact pt _ (hlow t).2.2.2)

end C

end TDLean.PureReal
