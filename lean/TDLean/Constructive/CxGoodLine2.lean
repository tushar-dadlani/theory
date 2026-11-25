/-
  TDLean.Constructive.CxGoodLine2 -- **W1375: a good line for the model of any holomorphic function** (move 21,
  explicit formula, step E6b: good heights, generic).

  UNCONDITIONAL. `Cx.holo_pt` (W438) with the pigeonhole line of `Cx.poly_line2` (W335) in place of the pointwise
  `Cx.poly_pt`: for a monic model `p` of `G` on `‖v‖ ≤ 4` (`‖G − κp‖ ≤ 1/(E+1)`, `‖G‖ ≤ X`, `‖G(0)‖ ≥ 1/(z+1)`) and
  the budget of `Cx.holo_pt` with gap `1/(4S+4)`:
  * **`Cx.holo_line2`**: `∃ i ≤ B` such that on the line `Im x = y₀ + i/(S+1)` (window `‖x‖ ≤ 9/10`):
    `‖κ p(x)‖ ≥ 2/(E+1)`, **Landau's bound** `‖Σ_{roots} 1/(x − a)‖ ≤ B·2(4S+4) + 4(L₀+2)·10² + tail`, and every
    root of `p` is separated from `x` (`(2(4S+3)+9)²|x − a|² ≥ 1`).
  The ζ-free form of `Cx.zeta_below2`: the model half of a good height, for any function with a monic model (in
  particular the models of `Cx.hm_mod`, W440). The transfer to `F′/F` (`Cx.logd_line_bd`) is next.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGoodLine1
import TDLean.Constructive.CxPolyLine2

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option maxHeartbeats 1000000 in
theorem holo_line2 {Gv : Cx → Cx} {p : List Cx} {n : Nat} (hlen : p.length = n + 1)
    (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1))) {Kη z X Ee B m K w L0 : Nat} (S : Nat) (y0 : Q)
    (htay : ∀ v, R.Le (norm v) (R.ofQ (mq 4)) →
      R.Le (norm (Gv v + -(ofR (R.ofQ (invSucc Kη)) * peval p v))) (R.ofQ (invSucc Ee)))
    (hX : ∀ v, R.Le (norm v) (R.ofQ (mq 4)) → R.Le (norm (Gv v)) (R.ofQ (mq X)))
    (hg0 : R.Le (R.ofQ (invSucc z)) (norm (Gv (ofR (R.ofQ 0)))))
    (hE : 2 * (2 * z + 2) ≤ Ee + 1)
    (hBn : 8 * (2 * z + 2) * (2 * z + 2) * ((X + 1) * (X + 1)) * 3 ^ (B + 1) + 1 ≤ 4 ^ (B + 1))
    (hM : n + 1 ≤ 2 ^ m) (hKw : K + 1 = 7 * w) (hw : 3 * (n * (4 * eB (9 + 1))) ≤ 2 ^ w) (hK : 2 * K < 2 ^ m)
    (hlamN : 16 * ((2 * z + 2) * (2 * z + 2)) * ((X + 1) * (X + 1)) * 1200 ^ B * 4 ^ m ≤ 49 ^ B * 4 ^ L0)
    (hdomN : 4 * 3 ^ B * (8 * (2 * z + 2) * (2 * z + 2)) * (((4 * S + 3 + 1)) ^ B * ((4 * S + 3 + 1)) ^ B) * 32 *
      (E1 ^ (40 * (L0 + 2)) * E1 ^ (40 * (L0 + 2))) ≤ (Ee + 1) * (Ee + 1)) :
    ∃ i, i ≤ B ∧ ∀ x : Cx, R.Eqv x.im (R.ofQ (y0 + mq i * invSucc S)) → R.Le (norm x) (R.ofQ q910 * R.ofQ 1) →
      R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) →
      R.Le (R.ofQ (mq 2 * invSucc Ee)) (norm (ofR (R.ofQ (invSucc Kη)) * peval p x)) ∧
      R.Le (R.ofQ 1 * norm (wsumL (pfactor n p hlen hlead).1 (2 * (4 * S + 3) + 9) x))
        (R.ofQ 1 * R.ofQ (mq (B * (2 * (4 * S + 3 + 1)))) +
          ((R.ofQ (mq 4) * (R.ofQ (mq L0) + R.ofQ 2)) * (R.ofQ (mq (9 + 1)) * R.ofQ (mq (9 + 1))) +
            R.ofQ 1 * (R.ofQ (mq n) * (R.ofQ (mq (2 * (0 + 1))) * (R.pw (R.ofQ q910) K * R.ofQ (mq (2 * (9 + 1)))))))) ∧
      ∀ zr, zr ∈ (pfactor n p hlen hlead).1 →
        R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq ((2 * (4 * S + 3) + 9) * (2 * (4 * S + 3) + 9))) * dsq 0 0 (x + -zr)) := by
  -- the samples
  have hMb : ∀ jj, jj < 2 ^ m → R.Le (normSq (peval p (ofR (R.ofQ (mq 2)) * pow (ωm m) jj)))
      (R.ofQ (mq ((Kη + 1) * (X + 1) * ((Kη + 1) * (X + 1))))) := fun jj _ => by
    have hu := norm_ωpt_le m (R.ofQ_le (ofInt_nonneg 2)) jj
    have hu4 : R.Le (norm (ofR (R.ofQ (mq 2)) * pow (ωm m) jj)) (R.ofQ (mq 4)) := R.le_trans hu (R.le_of_eqv mq22)
    have h1 := le_add_sub (show R.Le (norm (Gv _ + -(ofR (R.ofQ (invSucc Kη)) * peval p _))) _ from htay _ hu4)
    have h2 : R.Le (norm (ofR (R.ofQ (invSucc Kη)) * peval p (ofR (R.ofQ (mq 2)) * pow (ωm m) jj))) (R.ofQ (mq (X + 1))) :=
      R.le_trans h1 (R.le_trans (R.add_le_add (hX _ hu4) (R.ofQ_le (invSucc_le_one _))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq X)) (.const 1)) (e2 := .const (mq (X + 1))) fun v => by simp only [RE.ev]; qeq)))
    exact R.le_trans (eta_up h2) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.mul (.const (mq (Kη + 1))) (.const (mq (X + 1))))
      (.mul (.const (mq (Kη + 1))) (.const (mq (X + 1))))) (e2 := .const (mq ((Kη + 1) * (X + 1) * ((Kη + 1) * (X + 1)))))
      fun v => by simp only [RE.ev]; qeq))
  -- the centre
  have hu0 : R.Le (norm (ofR (R.ofQ 0))) (R.ofQ (mq 4)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_refl _))) (R.ofQ_le (ofInt_nonneg _))
  have hge := hge_ok z hE
  have hm0 : R.Le (R.ofQ (m0c z Kη)) (normSq (peval p (ofR (R.ofQ 0)))) := by
    have hc : R.Le (R.ofQ (invSucc (2 * z + 1))) (norm (Gv (ofR (R.ofQ 0)))) :=
      R.le_trans (R.ofQ_le (invSucc_anti (by omega))) hg0
    have h1 := R.le_trans (R.add_le_add hc (R.le_refl _)) (sub_le_norm (R.le_of_eqv_of_le (nsub_comm _ _) (htay _ hu0)))
    exact R.le_trans (hm0r_ok z (Kη := Kη) hE) (eta_low (R.sub_nonneg hge) h1)
  obtain ⟨i, hi, H⟩ := poly_line2 (S := S) (N2 := 4 * S + 3) (y0 := y0) (mw := 2 * (4 * S + 3) + 9) (kd := 4 * S + 3) (m := m) (K := K) (nθ := 9) (mq_ := 9) (k := 0) (N := 15) (B := B) (τ := τc) (R1 := mq 2) (ρn := ρc)
    (Rs := 1) (q := q910) (θ := q910) (c := cfc) (m0 := m0c z Kη) (lam0 := R.ofQ (mq L0))
    hlen hlead hM (by unfold mq ofInt; decide) (by unfold ρc; decide)
    (R.ofQ_le (by unfold ρc Q.Le mq ofInt; decide))
    (by unfold ρc; simp only [add_num, mul_num, neg_num, neg_den, mq, ofInt]; decide)
    (R.ofQ_le (by unfold ρc Q.Le; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, mq, ofInt]; decide))
    (cle (a := 1) (b := ρc * ρc) (fun _ => rfl) (fun _ => rfl) (by unfold ρc Q.Le; decide))
    (cle (a := τc + invSucc 15) (b := ρc * ρc) (fun _ => rfl) (fun _ => rfl) (by unfold τc ρc Q.Le; decide))
    (cle (a := cfc) (b := τc + -invSucc 15) (fun _ => rfl) (fun _ => rfl) (by unfold τc cfc Q.Le; decide))
    (by unfold Q.Le; decide)
    (cle (a := 1 * 1) (b := mq 2 * mq 2) (fun _ => rfl) (fun _ => rfl) (by unfold Q.Le mq ofInt; decide))
    (by unfold cfc; decide) (by unfold q910; decide)
    (R.ofQ_le (by unfold cfc Q.Le invSucc; decide))
    (m0c_pos _ _)
    (R.ofQ_le (ofInt_nonneg _)) hMb hm0
    (hB_okG z hBn)
    (by unfold q910 Q.Le; decide)
    (cle (a := q910 + invSucc 9) (b := 1) (fun _ => rfl) (fun _ => rfl) (by unfold q910 Q.Le; decide))
    (heps_ok hKw hw)
    hK
    (by unfold q910 Q.Le; decide)
    (cle (a := q910 + invSucc 9) (b := 1) (fun _ => rfl) (fun _ => rfl) (by unfold q910 Q.Le; decide))
    (cle (a := mq 2 * (1 * 1)) (b := q910 * q910 * cfc) (fun _ => rfl) (fun _ => rfl) (by unfold q910 cfc Q.Le; decide))
    (R.ofQ_le (ofInt_nonneg _))
    (hlam_okG z hlamN)
    (R.le_trans (R.ofQ_le (invSucc_nonneg _)) (R.le_of_eqv (R.eqv_symm (dgap S))))
    (R.le_of_eqv_of_le (R.mul_respects (dgap S) (dgap S))
      (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one _)) (R.ofQ_le (invSucc_nonneg _)))
        (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc (4 * S + 3))))
          (e2 := .const (invSucc (4 * S + 3))) fun v => by simp only [RE.ev]; qeq)) (R.ofQ_le (invSucc_le_one _)))))
    (by omega) (R.le_of_eqv (R.eqv_symm (dgap S))) (by unfold q910 Q.Le; decide) (hmwc_ok _)
  refine ⟨i, hi, fun x hxim hx hxs => ?_⟩
  obtain ⟨hl0, hland, hsep⟩ := H x hxim hx hxs
  have hl := R.le_of_eqv_of_le (R.mul_respects (R.pw_respects (R.mul_respects (R.eqv_symm (dgap S)) (R.eqv_symm (dgap S))) B) (R.eqv_refl _)) hl0
  refine ⟨?_, hland, hsep⟩
  have hdom := hdom_okF (4 * S + 3) z (Kη := Kη) (B := B) (Ee := Ee) (L0 := L0) hdomN
  have hρq : R.Eqv (R.pw (R.ofQ ρc * R.ofQ ρc) B) (R.ofQ (TDLean.Constructive.qpw (ρc * ρc) B)) :=
    R.eqv_trans (R.pw_respects (ofQ_mulE _ _) B) (pw_ofQc _ _)
  have hη0 : R.Le (R.ofQ 0) (R.ofQ (invSucc Kη) * R.ofQ (invSucc Kη)) := R.mul_self_nonneg _
  have hpw : R.Eqv (R.pw (R.ofQ (invSucc ((4 * S + 3 + 1) - 1))) B * R.pw (R.ofQ (invSucc ((4 * S + 3 + 1) - 1))) B)
      (R.pw (R.ofQ (invSucc (4 * S + 3)) * R.ofQ (invSucc (4 * S + 3))) B) := R.eqv_symm (R.pw_mul _ _ B)
  have h2e : R.Le (R.ofQ (TDLean.Constructive.qpw (ρc * ρc) B) * (R.ofQ (mq 2 * invSucc Ee) * R.ofQ (mq 2 * invSucc Ee)))
      (R.ofQ (TDLean.Constructive.qpw (ρc * ρc) B) * normSq (ofR (R.ofQ (invSucc Kη)) * peval p x)) := by
    refine R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans hdom (R.le_trans ?_ (R.le_trans
      (R.mul_le_mul_left' hη0 hl) (R.le_of_eqv ?_))))
    · exact R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.mul_respects hpw (R.eqv_refl _)))
    · refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects hρq (R.eqv_refl _))) (R.eqv_trans ?_
        (R.mul_respects (R.eqv_refl _) (R.eqv_symm (ns_eta _ _))))
      exact RE.eqv [R.ofQ (invSucc Kη) * R.ofQ (invSucc Kη), normSq (peval p x)]
        (e1 := .mul (.var 0) (.mul (.const (TDLean.Constructive.qpw (ρc * ρc) B)) (.var 1)))
        (e2 := .mul (.const (TDLean.Constructive.qpw (ρc * ρc) B)) (.mul (.var 0) (.var 1))) fun v => by qringc
  have hpos : 0 < (mq 2 * invSucc Ee).num := qmul_pos (by show (0 : Int) < 2; decide) (by show (0 : Int) < 1; decide)
  have hρp : 0 < (ρc * ρc).num := by unfold ρc; decide
  exact R.ge_of_sq_ge_q hpos (norm_nonneg _) (R.le_trans (cancel_qmul (qpw_posN hρp B) h2e) (normSq_le_norm_sq _))

end Cx

end TDLean.Constructive
