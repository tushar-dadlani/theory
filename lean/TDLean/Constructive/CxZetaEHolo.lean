/-
  TDLean.Constructive.CxZetaEHolo -- **W674: `(s − 1)ζ_E(s)` is holomorphic left of the critical strip** (practical
  Turing constants, part 23: the functional-equation route for `K₁`, step 2).

  On a box where the Euler–Maclaurin continuation is defined (`‖s‖ ≤ S`, `|s − 1| ≥ 1/(k+1)`, `Re s ≥ −3 + 1/(j+1)`):
  * `Cx.EzE_approx`: `‖(s−1)ζ_E(s) − E_M(s)‖ ≤ 2(S+1)/(k'+1)` for `M = dμ(emK, j, k') + 1`, uniformly;
  * `Cx.zEtot`: `(s−1)ζ_E` made total by clamping into the box;
  * **`Cx.zE_cif`**, **`Cx.zE_holo`**: it satisfies the Cauchy formula on the discs of the box (`Cx.cif_limit`), so it is
    differentiable there (`Cx.cif_holo`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeier
import TDLean.Constructive.CxClamp
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The region of the Euler–Maclaurin continuation. -/
abbrev ER (S k j : Nat) (s : Cx) : Prop :=
  R.Le (norm s) (R.ofQ (mq S)) ∧ R.Le (R.ofQ (invSucc k)) (norm (s + -ofR (R.ofQ 1))) ∧
    R.Le (R.ofQ 1 + R.ofQ (invSucc j)) (s.re + R.ofQ (mq 4))

/-- **`(s − 1)ζ_E(s)`** on the region. -/
def EzE (N0 S k j : Nat) (hN : S + 2 ≤ N0 + 2) (s : Cx) (hs : ER S k j s) : Cx :=
  (s + -ofR (R.ofQ 1)) * zetaE N0 s ⟨k, hs.2.1⟩ (emtail_dbound hs.1 hs.2.1 hN hs.2.2)

theorem zEapx_alg (u Z P I H Q Dl Es : Cx) : Eqv (u * (Z + P * I + H + Q + Dl) + -(u * (Z + H + Q + Es) + P)) (u * (Dl + -Es) + (u * I * P + -P)) :=
  ⟨RE.eqv [(u).re, (u).im, (Z).re, (Z).im, (P).re, (P).im, (I).re, (I).im, (H).re, (H).im, (Q).re, (Q).im, (Dl).re, (Dl).im, (Es).re, (Es).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.add (.add (.add (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.var 8)) (.var 10)) (.var 12))) (.neg (.mul (.var 1) (.add (.add (.add (.add (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.var 9)) (.var 11)) (.var 13))))) (.neg (.add (.add (.mul (.var 0) (.add (.add (.add (.var 2) (.var 8)) (.var 10)) (.var 14))) (.neg (.mul (.var 1) (.add (.add (.add (.var 3) (.var 9)) (.var 11)) (.var 15))))) (.var 4)))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.var 12) (.neg (.var 14)))) (.neg (.mul (.var 1) (.add (.var 13) (.neg (.var 15)))))) (.add (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 5)))) (.neg (.var 4)))))
      fun v => by qr2,
   RE.eqv [(u).re, (u).im, (Z).re, (Z).im, (P).re, (P).im, (I).re, (I).im, (H).re, (H).im, (Q).re, (Q).im, (Dl).re, (Dl).im, (Es).re, (Es).im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.add (.add (.add (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.var 9)) (.var 11)) (.var 13))) (.mul (.var 1) (.add (.add (.add (.add (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.var 8)) (.var 10)) (.var 12)))) (.neg (.add (.add (.mul (.var 0) (.add (.add (.add (.var 3) (.var 9)) (.var 11)) (.var 15))) (.mul (.var 1) (.add (.add (.add (.var 2) (.var 8)) (.var 10)) (.var 14)))) (.var 5)))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.var 13) (.neg (.var 15)))) (.mul (.var 1) (.add (.var 12) (.neg (.var 14))))) (.add (.add (.mul (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))) (.var 4))) (.neg (.var 5)))))
      fun v => by qr2⟩

/-- **The approximation**: `‖(s−1)ζ_E(s) − E_M(s)‖ ≤ (S+1)·2/(k'+1)`, `M = dμ(emK S k, j, k') + 1`. -/
theorem EzE_approx {N0 S k j : Nat} (hN : S + 2 ≤ N0 + 2) {s : Cx} (hs : ER S k j s) (k' : Nat) :
    R.Le (norm (EzE N0 S k j hN s hs + -EMf N0 (dμ (emK S k) j k' + 1) s))
      (R.ofQ (mq (S + 1) * (invSucc k' + invSucc k'))) := by
  have hD := emtail_dbound hs.1 hs.2.1 hN hs.2.2
  have dl := dLim_spec hD k' (dμ (emK S k) j k') (Nat.le_refl _)
  have ee := dsum_esum (fun m => emterm s (N0 + 1 + m)) (dμ (emK S k) j k')
  have hu : R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (mq (S + 1))) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hs.1 (R.le_of_eqv_of_le (norm_neg _)
      (norm_q_le1 (by unfold Q.Le Q.abs mq ofInt; decide)))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq S)) (.const (mq 1))) (e2 := .const (mq (S + 1))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring)))
  have hmi := mul_inv (s + -ofR (R.ofQ 1)) ⟨k, hs.2.1⟩
  unfold EzE zetaE EMf
  refine R.le_of_eqv_of_le (norm_respects (zEapx_alg _ _ _ _ _ _ _ _)) ?_
  have h0 : Eqv ((s + -ofR (R.ofQ 1)) * inv (s + -ofR (R.ofQ 1)) ⟨k, hs.2.1⟩ * npow (s + -ofR (R.ofQ 1)) (N0 + 1) +
      -npow (s + -ofR (R.ofQ 1)) (N0 + 1)) (ofR (R.ofQ 0)) :=
    eqv_trans (add_respects (eqv_trans (mul_respects hmi (eqv_refl _)) (one_mul_eqv' _)) (eqv_refl _))
      (sub_self_zero _)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) h0) (eqv_symm (add_zero' _)))) ?_
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hu ?_ (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
    (R.le_of_eqv (ofQ_mulE _ _)))
  have e2 : Eqv (dLim (fun m => emterm s (N0 + 1 + m)) hD + -emSum N0 (dμ (emK S k) j k' + 1) s)
      (-(dsum (fun m => emterm s (N0 + 1 + m)) (dμ (emK S k) j k') + -dLim (fun m => emterm s (N0 + 1 + m)) hD)) :=
    eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm ee))) (wr_neg _ _)
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects e2) (norm_neg _)) dl

/-! ## Made total on a box, and holomorphic there -/

section Box
variable {x0 y0 bw : Q} (hbw : Q.Le 0 bw) {N0 S k j : Nat} (hN : S + 2 ≤ N0 + 2)
  (hReg : ∀ s, Box x0 y0 bw s → ER S k j s)

/-- **`(s − 1)ζ_E(s)` made total**: evaluated at the clamp of `s` into the box. -/
def zEtot (s : Cx) : Cx := EzE N0 S k j hN (clampSq x0 y0 bw s) (hReg _ (clampSq_box hbw s))

/-- The approximation index: `‖(s−1)ζ_E − E_{N(k)}‖ ≤ 1/(k+1)`. -/
abbrev zEk (S k j k' : Nat) : Nat := dμ (emK S k) j (2 * (S + 1) * (k' + 1)) + 1

include hReg in
theorem zE_happ (k' : Nat) {w : Cx} (hw : Box x0 y0 bw w) :
    R.Le (norm (zEtot hbw hN hReg w + -EMf N0 (zEk S k j k') w)) (R.ofQ (invSucc k')) := by
  have a := EzE_approx hN (hReg _ (clampSq_box hbw w)) (2 * (S + 1) * (k' + 1))
  have e := EMf_resp N0 (zEk S k j k') (clampSq_eqv hw)
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm e)))) (R.le_trans a
    (R.ofQ_le ?_))
  have hS : (2 * (S + 1)) * (k' + 1) ≤ 2 * (S + 1) * (k' + 1) + 1 := Nat.le_succ _
  refine Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le hS)
  unfold Q.Eqv invSucc mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-- The moduli of continuity of the approximants on `‖s‖ ≤ S`. -/
def zE_Om (S N0 : Nat) (n k : Nat) : Nat := (EMf_totH S N0 n).ω 0 + ((EMf_totH S N0 n).B' + 1) * (k + 1)

theorem ballS_resp (S : Nat) {a b : Cx} (h : Eqv a b) (ha : BallS S a) : BallS S b :=
  R.le_of_eqv_of_le (norm_respects (eqv_symm h)) ha

theorem EMf_uc (S N0 n : Nat) : ∀ k z w, BallS S z → BallS S w →
    R.Le (norm (z + -w)) (R.ofQ (invSucc (zE_Om S N0 n k))) → R.Le (norm (EMf N0 n z + -EMf N0 n w)) (R.ofQ (invSucc k)) :=
  deriv_ucF (ballS_resp S) (EMf_totH S N0 n).d (EMf_totH S N0 n).b' (fun e => EMf_resp N0 n e)

include hReg in
/-- **The Cauchy formula for `(s − 1)ζ_E`** on the discs of the box (`4ρ(m) ≤` half-width). -/
theorem zE_cif {m : Nat} (hm : Q.Le (mq 4 * rho m) bw) {z : Cx}
    (hz4 : R.Le (norm (z + -ctr x0 y0)) (R.ofQ (invSucc (4 * m + 3)))) {ω : Nat → Nat}
    (hG : UC01 (cifI (zEtot hbw hN hReg) (ctr x0 y0) m z (hz_half hz4)) ω) :
    Eqv (int01 _ hG) (c2pi * zEtot hbw hN hReg z) := by
  have hBox : ∀ w, DS (ctr x0 y0) m w → Box x0 y0 bw w := fun w hw => DB_box hm (DS_sub _ m hw)
  refine cif_limit (Fn := fun n => EMf N0 n) (fun k' => ⟨zEk S k j k', fun w hw => zE_happ hbw hN hReg k' (hBox w hw)⟩)
    (fun n => ⟨zE_Om S N0 n, (EMf_totH S N0 n).B, fun k z w hz hw hzw => EMf_uc S N0 n k z w (hReg _ (hBox z hz)).1
      (hReg _ (hBox w hw)).1 hzw, fun w hw => (EMf_totH S N0 n).b w (hReg _ (hBox w hw)).1⟩)
    (fun n z hz4 ω hG => EMf_cif N0 n S (fun w hw => (hReg _ (DB_box hm hw)).1) hz4 hG) hz4 hG

include hReg in
/-- **`(s − 1)ζ_E` is differentiable** on `‖s − z₀‖ ≤ ρ(m)/4`, `z₀` the centre of the box, any `Re s`. -/
theorem zE_holo {m : Nat} (hm : Q.Le (mq 4 * rho m) bw) :
    ∃ (G : (z : Cx) → D4 (ctr x0 y0) m z → Cx) (ω : Nat → Nat),
      HasDerivOnD (D4 (ctr x0 y0) m) (fun z _ => zEtot hbw hN hReg z) G ω := by
  have hBox : ∀ w, DS (ctr x0 y0) m w → Box x0 y0 bw w := fun w hw => DB_box hm (DS_sub _ m hw)
  have hFB : ∀ w, DS (ctr x0 y0) m w → R.Le (norm (zEtot hbw hN hReg w))
      (R.ofQ (mq (1 + (EMf_totH S N0 (zEk S k j 0)).B))) := fun w hw => by
    have a := zE_happ hbw hN hReg 0 (hBox w hw)
    have b := (EMf_totH S N0 (zEk S k j 0)).b w (hReg _ (hBox w hw)).1
    generalize (EMf_totH S N0 (zEk S k j 0)).B = BB at b ⊢
    have c := R.le_trans (norm_add_le _ _) (R.add_le_add a b)
    have e : R.Eqv (norm (zEtot hbw hN hReg w + -EMf N0 (zEk S k j 0) w + EMf N0 (zEk S k j 0) w))
        (norm (zEtot hbw hN hReg w)) := norm_respects (eqv_symm (wr_back _ _))
    refine R.le_trans (R.le_of_eqv (R.eqv_symm e)) (R.le_trans c (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.const (invSucc 0)) (.const (mq BB)))
      (e2 := .const (mq (1 + BB))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc mq ofInt; simp only [add_num, add_den]; push_cast; iring
  have hFuc := uc_of_approx (D := DS (ctr x0 y0) m) (F := zEtot hbw hN hReg) (Fn := fun n => EMf N0 n) (zEk S k j)
    (fun k' w hw => zE_happ hbw hN hReg k' (hBox w hw)) (zE_Om S N0)
    (fun n k z w hz hw hzw => EMf_uc S N0 n k z w (hReg _ (hBox z hz)).1 (hReg _ (hBox w hw)).1 hzw)
  exact ⟨_, _, cif_holo hFuc hFB (fun z hz4 ω hG => zE_cif hbw hN hReg hm hz4 hG)⟩

/-- `‖(s−1)ζ_E(s) − E_{N(k)}(s)‖ ≤ 1/(k+1)` on the region. -/
theorem EzE_approx1 {N0 S k j : Nat} (hN : S + 2 ≤ N0 + 2) {s : Cx} (hs : ER S k j s) (k' : Nat) :
    R.Le (norm (EzE N0 S k j hN s hs + -EMf N0 (zEk S k j k') s)) (R.ofQ (invSucc k')) := by
  refine R.le_trans (EzE_approx hN hs (2 * (S + 1) * (k' + 1))) (R.ofQ_le ?_)
  have hS : (2 * (S + 1)) * (k' + 1) ≤ 2 * (S + 1) * (k' + 1) + 1 := Nat.le_succ _
  refine Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le hS)
  unfold Q.Eqv invSucc mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem zetot_alg (x y f : Cx) : Eqv (x + -y) (x + -f + -(y + -f)) :=
  ⟨RE.eqv [(x).re, (x).im, (y).re, (y).im, (f).re, (f).im]
      (e1 := (.add (.var 0) (.neg (.var 2))))
      (e2 := (.add (.add (.var 0) (.neg (.var 4))) (.neg (.add (.var 2) (.neg (.var 4))))))
      fun v => by qr2,
   RE.eqv [(x).re, (x).im, (y).re, (y).im, (f).re, (f).im]
      (e1 := (.add (.var 1) (.neg (.var 3))))
      (e2 := (.add (.add (.var 1) (.neg (.var 5))) (.neg (.add (.var 3) (.neg (.var 5))))))
      fun v => by qr2⟩


include hReg in
/-- **The total function is `(s − 1)ζ_E(s)` on the box.** -/
theorem zEtot_eqv {s : Cx} (hs : Box x0 y0 bw s) : Eqv (zEtot hbw hN hReg s) (EzE N0 S k j hN s (hReg s hs)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 2) fun k' => ?_)
  have a := zE_happ hbw hN hReg k' hs
  have b := EzE_approx1 hN (hReg s hs) k'
  refine R.le_of_eqv_of_le (norm_respects (zetot_alg _ _ _)) (R.le_trans (norm_add_le _ _) (R.le_trans
    (R.add_le_add a (R.le_of_eqv_of_le (norm_neg _) b)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc k')) (.const (invSucc k')))
    (e2 := .add (.const 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k'))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc ofInt; simp only [add_num, add_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring

end Box

end Cx

end TDLean.Constructive
