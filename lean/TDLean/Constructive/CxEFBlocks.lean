/-
  TDLean.Constructive.CxEFBlocks -- **W325: EF9a, rectangular building blocks for the boundary of the explicit formula**.

  The remainder of `Cx.psi1_explicit` is a sum of integrals over pieces of rectangle boundaries. Instead of one
  supremum over the whole left rectangle, the boundary is cut into the sides of the boxes it is built from, and each
  side is bounded by that box's own supremum:
  * `Cx.vstack_bd`: a vertical side of a tall rectangle `[x₁, x₂] × [y₀, y_{N+1}]` built from boxes
    `[x₁, x₂] × [y_k, y_{k+1}]` has `‖∫‖ ≤ Σ_k sup_k × length_k`, with `sup_k` a bound on the `k`-th box's piece of
    that side only;
  * `Cx.wF_bd`: the clamped `G′/G` is at most `‖G′‖·2(k+1)` wherever `|G| ≥ 1/(k+1)` and the clamp index is
    `≥ 2k+2` (the clamp is then inactive), the per-box replacement for the global bound through the clamp index.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFJoin3

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The clamped `G′/G` where the clamp is inactive**: `‖G′/G‖ ≤ ‖G′‖·2(k+1)`. -/
theorem wF_bd {G G' : Cx → Cx} {m kg B : Nat} {x : Cx} (hlow : R.Le (R.ofQ (invSucc kg)) (norm (G x)))
    (hm : 2 * kg + 2 ≤ m) (hB : R.Le (norm (G' x)) (R.ofQ (mq B))) :
    R.Le (norm (wF G G' m x)) (R.ofQ (mq (B * (2 * (kg + 1))))) := by
  let a1 : Apart0 (G x + -ctr 0 0) := ⟨kg, R.le_trans hlow (R.le_of_eqv (norm_respects (eqv_symm (wsub0 _))))⟩
  have k1 := kern_eq_inv (dsq_of_far (invSucc_nonneg kg) hlow (hmG_mono hm)) a1
  exact bd_mul hB (R.le_of_eqv_of_le (norm_respects k1) (inv_bdK a1 rfl))

section
variable {x1 x2 : Q} (hx : Q.Lt x1 x2) {y : Nat → Q} (hy : ∀ k, Q.Lt (y k) (y (k + 1)))

/-- **A vertical side of a stacked rectangle**, bounded box by box. -/
theorem vstack_bd {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {Ntop : Nat} {ω : Nat → Nat}
    (hF : UCS (rtall hx hy Ntop).In F ω) {x : Q} (h1 : Q.Le x1 x) (h2 : Q.Le x x2) {M : Nat}
    (hyM : ∀ k, k ≤ Ntop + 1 → Q.Le (Q.abs (y k)) (mq M)) (C : Nat → R) (hC : ∀ k, R.Le (R.ofQ 0) (C k))
    (hb : ∀ k, k ≤ Ntop → ∀ t, R.Le (norm (F (vp x (y k) (y (k + 1)) t))) (C k)) :
    ∀ N (hN : N ≤ Ntop), R.Le (norm (intI (fun t => F (vp x (y 0) (y (N + 1)) t) * cI)
        (vp_uci (r := rtall hx hy N) (UCS.mono (fun z h => tall_in_tall hx hy hN h) hF) h1 h2 M)
        (hyM 0 (Nat.zero_le _)) (hyM (N + 1) (Nat.succ_le_succ hN))))
      (rsumK (fun k => pieceB (C k) (y k) (y (k + 1))) (N + 1))
  | 0, hN => by
    refine R.le_of_le_of_eqv (intI_bound_R _ _ _ (hC 0) fun t _ => R.le_trans (norm_mul_cI _) (hb 0 hN t)) ?_
    exact RE.eqv [pieceB (C 0) (y 0) (y (0 + 1))] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qrpr
  | N + 1, hN => by
    have hge : ∀ s t : R, R.Eqv s t → Eqv (F (vp x (y 0) (y (N + 1 + 1)) s) * cI) (F (vp x (y 0) (y (N + 1 + 1)) t) * cI) :=
      fun s t h => mul_respects (hFe (vp_resp _ _ _ h)) (eqv_refl _)
    have ug := vp_uci (r := rtall hx hy (N + 1)) (UCS.mono (fun z h => tall_in_tall hx hy hN h) hF) h1 h2 M
    have ugN := vp_uci (r := rtall hx hy N) (UCS.mono (fun z h => tall_in_tall hx hy (Nat.le_of_succ_le hN) h) hF)
      h1 h2 M
    have uk := vp_uci (r := rbox hx hy (N + 1)) (UCS.mono (fun z h => box_in_tall hx hy hN h) hF) h1 h2 M
    have a0 := hyM 0 (Nat.zero_le _)
    have a1 := hyM (N + 1) (Nat.le_succ_of_le hN)
    have a2 := hyM (N + 1 + 1) (Nat.succ_le_succ hN)
    have h01 : Q.Le (y 0) (y (N + 1)) := Q.le_of_lt (rtall_lt hy N)
    have h12 : Q.Le (y (N + 1)) (y (N + 1 + 1)) := Q.le_of_lt (hy (N + 1))
    have sp := intI_split ug hge a0 a1 a2 (rtall_lt hy N) (hy (N + 1))
    have c1 := intI_congr_on ug ugN a0 a1 a0 a1 h01 fun q hq1 hq2 =>
      mul_respects (hFe (vp_clampq hq1 (Q.le_trans hq2 h12) hq1 hq2)) (eqv_refl _)
    have c2 := intI_congr_on ug uk a1 a2 a1 a2 h12 fun q hq1 hq2 =>
      mul_respects (hFe (vp_clampq (Q.le_trans h01 hq1) hq2 hq1 hq2)) (eqv_refl _)
    have ih := vstack_bd hFe hF h1 h2 hyM C hC hb N (Nat.le_of_succ_le hN)
    have last := intI_bound_R uk a1 a2 (hC (N + 1)) fun t _ => R.le_trans (norm_mul_cI _) (hb (N + 1) hN t)
    exact R.le_of_eqv_of_le (norm_respects (eqv_trans sp (add_respects c1 c2)))
      (R.le_trans (norm_add_le _ _) (R.add_le_add ih last))

end

end Cx

end TDLean.Constructive
