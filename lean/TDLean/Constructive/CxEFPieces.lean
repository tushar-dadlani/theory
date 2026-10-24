/-
  TDLean.Constructive.CxEFPieces -- **W358: EF11q, the explicit-formula integrand on the pieces of the new contour**.

  * `Cx.hlf_pt`: where `|G| ≥ 1/(k+1)` and `2k + 2 ≤ m` (the clamp inactive), `‖g‖ ≤ B_g`, `‖1/(s−1)‖ ≤ B_k` and
    `2‖G′/G‖ ≤ L`: `‖g·(1/(s−1) − G′/G)‖ ≤ B_g B_k + B_g L`;
  * `Cx.gmB`: the decay bound of `g` (`Cx.gm_decay`) as an expression in `X, c, D`;
  * **`Cx.top_pt`, `Cx.left_pt`, `Cx.right_pt`**: the integrand on the Landau line (`Cx.top_line_full`), on the left
    edge (`Cx.left_edge_logd`) and on the right side `Re s = 9/8` (`Cx.right_logd`), the clamp inactive by `Cx.GT_low`
    from `Cx.edge_hz_s`, `Cx.edge_left_s`, `Cx.zC_right`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFLeftResL

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem le_two_mul {x : R} (h0 : R.Le (R.ofQ 0) x) : R.Le x (R.ofQ 2 * x) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrpr))
    (R.le_trans (R.add_le_add (R.le_refl _) h0) (R.le_of_eqv (RE.eqv [x] (e1 := .add (.var 0) (.var 0))
      (e2 := .mul (.const 2) (.var 0)) fun v => by qrpr)))

/-- **The integrand where the clamp is inactive.** -/
theorem hlf_pt {N X W m kg : Nat} {z : Cx} {Bg Bk L : R} (hBg0 : R.Le (R.ofQ 0) Bg)
    (hgm : R.Le (norm (gm N (gmI X) z)) Bg) (hk : R.Le (norm (kern 1 0 (8 + 1) z)) Bk)
    (hlow : R.Le (R.ofQ (invSucc kg)) (norm (GT (ofInt_nonneg W) (boxG_edom X W 0) z))) (hm : 2 * kg + 2 ≤ m)
    (hL : ∀ a : Apart0 (GT (ofInt_nonneg W) (boxG_edom X W 0) z),
      R.Le (R.ofQ 2 * norm (GTD (ofInt_nonneg W) (boxG_edom X W 0) z * inv _ a)) L) :
    R.Le (norm (HLf N X W m z)) (Bg * Bk + Bg * L) := by
  let a1 : Apart0 (GT (ofInt_nonneg W) (boxG_edom X W 0) z + -ctr 0 0) :=
    ⟨kg, R.le_trans hlow (R.le_of_eqv (norm_respects (eqv_symm (wsub0 _))))⟩
  let a0 : Apart0 (GT (ofInt_nonneg W) (boxG_edom X W 0) z) := ⟨kg, hlow⟩
  have k1 := kern_eq_inv (dsq_of_far (invSucc_nonneg kg) hlow (hmG_mono hm)) a1
  have hw : Eqv (wF (GT (ofInt_nonneg W) (boxG_edom X W 0)) (GTD (ofInt_nonneg W) (boxG_edom X W 0)) m z)
      (GTD (ofInt_nonneg W) (boxG_edom X W 0) z * inv _ a0) :=
    mul_respects (eqv_refl _) (eqv_trans k1 (inv_resp (wsub0 _) a1 a0))
  have hwL := R.le_of_eqv_of_le (norm_respects hw) (R.le_trans (le_two_mul (norm_nonneg _)) (hL a0))
  exact R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_mul_le _ _) (rmul_le2 hgm hk hBg0 (norm_nonneg _)))
    (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (rmul_le2 hgm hwL hBg0 (norm_nonneg _)))))

theorem qinv_mq (D : Nat) (hD : 1 ≤ D) : Q.Eqv (Q.inv (mq D) (mq_pos D hD)) (invSucc (D - 1)) := by
  unfold Q.inv Q.Eqv mq ofInt invSucc; simp only [Int.toNat_natCast]; push_cast; omega

/-- The decay bound of `g` at `Re s ≤ c`, `|Im s| ≥ D`. -/
abbrev gmB (N : Nat) (c : Q) (D : Nat) : R :=
  R.ofQ (mq (N + 1)) * (R.ofQ (mq 2) * R.exp (R.ofQ c * R.lnat N)) *
    (R.ofQ (mq 2 * invSucc (D - 1)) * R.ofQ (mq 2 * invSucc (D - 1)))

theorem gmB_nonneg (N : Nat) (c : Q) (D : Nat) : R.Le (R.ofQ 0) (gmB N c D) :=
  R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)))
    (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))
      (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))))

theorem gm_decayB (N X : Nat) {D : Nat} (hD : 1 ≤ D) {c : Q} {s : Cx} (hre : R.Le s.re (R.ofQ c))
    (him : R.Le (R.ofQ (mq D)) (R.abs s.im)) : R.Le (norm (gm N (gmI X) s)) (gmB N c D) := by
  have h := gm_decay N (2 * (2 * X + 1) + 1) hD hre him
  have e : R.Eqv (R.ofQ (mq 2 * Q.inv (mq D) (mq_pos D hD))) (R.ofQ (mq 2 * invSucc (D - 1))) :=
    R.ofQ_eqv (Q.mul_respects (Q.eqv_refl _) (qinv_mq D hD))
  exact R.le_trans h (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.mul_respects e e)))

theorem kern1_bdB {D : Nat} (hD : 1 ≤ D) {s : Cx} (him : R.Le (R.ofQ (mq D)) (R.abs s.im)) :
    R.Le (norm (kern 1 0 (8 + 1) s)) (R.ofQ (mq 2 * invSucc (D - 1))) :=
  R.le_trans (kern_bd_farM (px := 1) (E' := 8) hD (abs_im0 him))
    (R.le_of_eqv (R.ofQ_eqv (Q.mul_respects (Q.eqv_refl _) (qinv_mq D hD))))

/-- The bound of `L = Σ Λ(n) n^{−s}` at `Re s ≥ 9/8`. -/
abbrev LamB7 : Nat := 2 * (8 * 7 + 8) * (2 * 7 + 1 + 2) + 2

theorem sc_zhalf {z : Cx} (hre : R.Eqv z.re (R.ofQ σc)) : ZHalf 7 z :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 7))) (e2 := .const σc)
    fun v => by simp only [RE.ev]; unfold σc invSucc; decide)) (R.le_of_eqv (R.eqv_symm hre))

theorem pdom_of_im2 {z : Cx} (him : R.Le (R.ofQ (mq 2)) (R.abs z.im)) : PDom 0 z :=
  one_le_of_two (R.le_trans him (norm_sub_real_ge z (R.ofQ 1)))

/-- **The integrand on the right side `Re s = 9/8`** at height `|t| ≥ D`. -/
theorem right_pt {N X W m D : Nat} (hD : 2 ≤ D) {z : Cx} (hB : Box (x0G X W) (mq 0) (mq W) z)
    (hre : R.Eqv z.re (R.ofQ σc)) (him : R.Le (R.ofQ (mq D)) (R.abs z.im))
    (hm : 2 * (zK 7 * zK 7 + 2 * zK 7) + 2 ≤ m) :
    R.Le (norm (HLf N X W m z)) (gmB N σc D * R.ofQ (mq 2 * invSucc (D - 1)) +
      gmB N σc D * (R.ofQ 2 * (R.ofQ (mq (2 * (0 + 1))) + R.ofQ (mq LamB7)))) := by
  have hy2 : R.Le (R.ofQ (mq 2)) (R.abs z.im) := R.le_trans (mq_cast_le hD) him
  have h0 := sc_zhalf hre
  have hlow := GT_low (ofInt_nonneg W) (boxG_edom X W 0) hB hy2 (K := zK 7) (fun hs hS a => zC_right h0 hs hS a)
  have hP := pdom_of_im2 hy2
  refine hlf_pt (gmB_nonneg _ _ _) (gm_decayB N X (by omega) (R.le_of_eqv hre) him) (kern1_bdB (by omega) him) hlow hm
    (fun a => R.mul_le_mul_ofQ (by unfold Q.Le; decide) (R.le_trans (right_logd (ofInt_nonneg W) (boxG_edom X W 0) hB h0 hP a)
      (R.add_le_add (inv_bdK (K := 0) _ rfl) (R.le_refl _))))

/-- The left-edge `G′/G` bound of `Cx.left_edge_logd`. -/
abbrev LEB (S1 N0 a T : Nat) : R :=
  R.ofQ 2 * R.ofQ (mq (2 * (0 + 1))) + (norm (ofR (R.ofQ 1) * ofR R.lpi) + PsiB (S1 + 1) N0 +
    (norm (ofR (R.ofQ 1) * ofR R.lpi) + PsiB (S1 + 2) N0 + R.ofQ 2 * ZnB a T))

/-- **The integrand on the left edge `Re s = 1/(X+1)`**, `D ≤ Im s ≤ T`. -/
theorem left_pt {N X W m D T S1 N0 a : Nat} (S0 : Nat) (hS0 : 2 ≤ S0) (hD : 4 ≤ D) (hN : Z0 + 1 ≤ N0)
    (hX1 : 2 * a + 3 ≤ X) (hX2 : 4 * zXT T + 3 ≤ X) (hSN : S1 + 2 ≤ 2 ^ a - 1)
    (hNK : (4 * Kb1 (S1 + 2) + 1) ^ (1 + 1) ≤ 2 ^ a - 1 + 1) {z : Cx} (hB : Box (x0G X W) (mq 0) (mq W) z)
    (hre : R.Eqv z.re (R.ofQ (invSucc X))) (him : R.Le (R.ofQ (mq D)) z.im) (himT : R.Le z.im (R.ofQ (mq T)))
    (hzS : R.Le (norm z) (R.ofQ (mq S1))) (hzT : R.Le (norm z) (R.ofQ (mq (T + 1))))
    (hm : 2 * (RCs X S0 (8 * zXT T + 11) * RCs X S0 (8 * zXT T + 11) + 2 * RCs X S0 (8 * zXT T + 11)) + 2 ≤ m) :
    R.Le (norm (HLf N X W m z)) (gmB N (invSucc X) D * R.ofQ (mq 2 * invSucc (D - 1)) +
      gmB N (invSucc X) D * LEB S1 N0 a T) := by
  have him0 : R.Le (R.ofQ 0) z.im := R.le_trans (R.ofQ_le (ofInt_nonneg _)) him
  have hab : R.Eqv (R.abs z.im) z.im := R.abs_of_nonneg him0
  have himA : R.Le (R.ofQ (mq D)) (R.abs z.im) := R.le_trans him (R.le_of_eqv (R.eqv_symm hab))
  have hy2 : R.Le (R.ofQ (mq 2)) (R.abs z.im) := R.le_trans (mq_cast_le (by omega)) himA
  have hX : 1 ≤ X := by omega
  have hlow := GT_low (ofInt_nonneg W) (boxG_edom X W 0) hB hy2 (K := RCs X S0 (8 * zXT T + 11))
    (fun hs hS a => edge_left_s (x1 := invSucc X) (j := X) (S := T + 1) (T' := T) S0 hS0 (Nat.le_refl _) (Q.le_refl _)
      (invSucc_anti hX) (invSucc_anti hX2) (by omega) hre (R.le_trans (mq_cast_le hD) him) himT hzT hs hS a)
  refine hlf_pt (gmB_nonneg _ _ _) (gm_decayB N X (by omega) (R.le_of_eqv hre) himA) (kern1_bdB (by omega) himA) hlow hm
    (fun aG => left_edge_logd (ofInt_nonneg W) (boxG_edom X W 0) hN hX1 hX2 hSN hNK hB hre
      (R.le_trans (mq_cast_le hD) himA) (R.le_trans (R.le_of_eqv hab) himT) hzS hzT aG)

/-- **The integrand on the Landau line** `Im s = Y`, `1/(X+1) ≤ Re s ≤ 9/8`. -/
theorem top_pt {N X W m D c S : Nat} (S0 : Nat) (hS0 : 2 ≤ S0) (hD : 2 ≤ D) {Y : Q} (hLY : HLine Y c)
    (hY4 : Q.Le (mq (2 * 2)) Y) (hYD : Q.Le (mq D) Y) {z : Cx} (hB : Box (x0G X W) (mq 0) (mq W) z)
    (him : R.Eqv z.im (R.ofQ Y)) (hre1 : R.Le (R.ofQ (invSucc X)) z.re) (hre2 : R.Le z.re (R.ofQ σc))
    (hzS : R.Le (norm z) (R.ofQ (mq S))) {TB : R}
    (hTB : ∀ aG : Apart0 (GT (ofInt_nonneg W) (boxG_edom X W 0) z),
      R.Le (R.ofQ 2 * norm (GTD (ofInt_nonneg W) (boxG_edom X W 0) z * inv _ aG)) TB)
    (hm : 2 * (RCs X S0 c * RCs X S0 c + 2 * RCs X S0 c) + 2 ≤ m) :
    R.Le (norm (HLf N X W m z)) (gmB N σc D * R.ofQ (mq 2 * invSucc (D - 1)) + gmB N σc D * TB) := by
  have hYp : R.Le (R.ofQ 0) z.im := R.le_trans (R.ofQ_le (Q.le_trans (ofInt_nonneg _) hY4)) (R.le_of_eqv (R.eqv_symm him))
  have himA : R.Le (R.ofQ (mq D)) (R.abs z.im) :=
    R.le_trans (R.ofQ_le hYD) (R.le_trans (R.le_of_eqv (R.eqv_symm him)) (R.le_abs_self' _))
  have hy2 : R.Le (R.ofQ (mq 2)) (R.abs z.im) := R.le_trans (mq_cast_le hD) himA
  have hlow := GT_low (ofInt_nonneg W) (boxG_edom X W 0) hB hy2 (K := RCs X S0 c)
    (fun hs hS a => edge_hz_s (j := X) S0 hS0 hLY hY4 him hre1 (R.le_trans hre2 (R.ofQ_le (by unfold σc s17 Q.Le; decide)))
      hzS hs hS a)
  exact hlf_pt (gmB_nonneg _ _ _) (gm_decayB N X (by omega) hre2 himA) (kern1_bdB (by omega) himA) hlow hm hTB

end Cx

end TDLean.Constructive
