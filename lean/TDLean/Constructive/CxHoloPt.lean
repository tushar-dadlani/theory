/-
  TDLean.Constructive.CxHoloPt -- **W438: any function with a monic model is bounded below off the model's near roots**.

  The `ζ`-free core of `Cx.zeta_below`, pointwise: if `‖G(v) − κ p(v)‖ ≤ e` and `‖G(v)‖ ≤ X` on `‖v‖ ≤ 4`
  (`κ = 1/(K_η+1)`, `p` monic), and `‖G(0)‖ ≥ 1/(z+1)`, then under the numeric budget of `Cx.zeta_lowL` (Jensen
  `8G²X²3^{B+1} + 1 ≤ 4^{B+1}`, the `λ` and domination inequalities with a free gap `1/(F+1)`):
  * the near roots of `p` (rational test at `τ = 21/8`) number at most `B`, and
  * **every `x` with `‖x‖ ≤ 9/10` that is `1/(F+1)` away from all of them has `‖κ p(x)‖ ≥ 2e`** (`Cx.holo_pt`),
  so `‖G(x)‖ ≥ e` there.  The samples on `|v| = 2` and the centre come from the model; Borel–Carathéodory and the
  Jensen count are in `Cx.poly_pt`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPdil
import TDLean.Constructive.CxZetaLowL
import TDLean.Constructive.CxHurwitz
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The Jensen count inequality** for a sample bound `(K_η+1)X` (generic in `X`). -/
def hB_okG (z : Nat) {Kη B X : Nat}
    (hBn : 8 * (2 * z + 2) * (2 * z + 2) * (X * X) * 3 ^ (B + 1) + 1 ≤ 4 ^ (B + 1)) :
    R.Lt (R.pw (R.ofQ ρc * R.ofQ ρc) (B + 1) * (R.pw (R.ofQ (mq 2) * R.ofQ (mq 2)) (B + 1) *
      R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X)))))
      (R.pw (R.ofQ (mq 2) * R.ofQ (mq 2) * (R.ofQ (mq 2) * R.ofQ (mq 2))) (B + 1) * R.ofQ (m0c z Kη)) := by
  have hM : 1 ≤ 8 * (2 * z + 2) * (2 * z + 2) := by
    have : 1 ≤ (2 * z + 2) * (2 * z + 2) := Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul (by omega) (by omega))
    rw [Nat.mul_assoc]; exact Nat.le_trans this (Nat.le_mul_of_pos_left _ (by decide))
  have hp : R.Le (R.pw (R.ofQ ρc * R.ofQ ρc) (B + 1) * (R.pw (R.ofQ (mq 2) * R.ofQ (mq 2)) (B + 1) *
      R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X)))))
      (R.ofQ (mq (3 ^ (B + 1) * 4 ^ (B + 1) * ((Kη + 1) * X * ((Kη + 1) * X))))) := by
    have a1 := R.le_of_le_of_eqv (R.pw_mono (R.mul_self_nonneg _) rho_sq_le (B + 1)) (R.eqv_symm (mq_pow 3 (B + 1)))
    have a2 : R.Eqv (R.pw (R.ofQ (mq 2) * R.ofQ (mq 2)) (B + 1)) (R.ofQ (mq (4 ^ (B + 1)))) :=
      R.eqv_trans (R.pw_respects mq22 _) (R.eqv_symm (mq_pow 4 (B + 1)))
    have hz0 : R.Le (R.ofQ 0) (R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X)))) := R.ofQ_le (ofInt_nonneg _)
    refine R.le_trans (rmul_le2 a1 (R.le_of_eqv (R.mul_respects a2 (R.eqv_refl _))) (R.ofQ_le (ofInt_nonneg _))
      (R.mul_nonneg (R.pw_nonneg (R.mul_self_nonneg _) _) hz0)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.const (mq (3 ^ (B + 1)))) (.mul (.const (mq (4 ^ (B + 1)))) (.const (mq ((Kη + 1) * X * ((Kη + 1) * X))))))
      (e2 := .const (mq (3 ^ (B + 1) * 4 ^ (B + 1) * ((Kη + 1) * X * ((Kη + 1) * X))))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring
  have hN : 8 * (2 * z + 2) * (2 * z + 2) * (3 ^ (B + 1) * 4 ^ (B + 1) * ((Kη + 1) * X * ((Kη + 1) * X))) + 1 ≤
      16 ^ (B + 1) * ((Kη + 1) * (Kη + 1)) := by
    have h1 : 1 ≤ 4 ^ (B + 1) * ((Kη + 1) * (Kη + 1)) :=
      Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul (Nat.one_le_pow _ _ (by decide)) (Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul (by omega) (by omega))))
    have h2 := Nat.mul_le_mul_right (4 ^ (B + 1) * ((Kη + 1) * (Kη + 1))) hBn
    have e1 : (8 * (2 * z + 2) * (2 * z + 2) * (X * X) * 3 ^ (B + 1) + 1) * (4 ^ (B + 1) * ((Kη + 1) * (Kη + 1))) =
        8 * (2 * z + 2) * (2 * z + 2) * (3 ^ (B + 1) * 4 ^ (B + 1) * ((Kη + 1) * X * ((Kη + 1) * X))) + 4 ^ (B + 1) * ((Kη + 1) * (Kη + 1)) := by iring
    have e2 : 4 ^ (B + 1) * (4 ^ (B + 1) * ((Kη + 1) * (Kη + 1))) = 16 ^ (B + 1) * ((Kη + 1) * (Kη + 1)) := by
      rw [show (16 : Nat) = 4 * 4 by rfl, Nat.mul_pow]; iring
    rw [e1, e2] at h2; omega
  refine R.lt_of_le_q hp (frac_add_le hM hN) (R.le_of_eqv ?_)
  refine R.eqv_trans ?_ (R.eqv_symm (R.mul_respects (R.eqv_trans (R.pw_respects (R.mul_respects mq22 mq22) _)
    (R.eqv_trans (R.pw_respects (lq_mul_eqv 4 4) _) (R.eqv_symm (mq_pow 16 (B + 1))))) (R.eqv_refl _)))
  exact RE.eqv [] (e1 := .const (mq (16 ^ (B + 1) * ((Kη + 1) * (Kη + 1))) * invSucc (8 * (2 * z + 2) * (2 * z + 2) - 1)))
    (e2 := .mul (.const (mq (16 ^ (B + 1)))) (.const (m0c z Kη))) fun v => by simp only [RE.ev, m0c]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring

/-- **The `λ` inequality** (generic sample bound) from `16G²X²·1200^B·4^m ≤ 49^B·4^{L₀}` (with `λ₀ = L₀`). -/
theorem hlam_okG (z : Nat) {Kη B m X L0 : Nat}
    (hN : 16 * ((2 * z + 2) * (2 * z + 2)) * (X * X) * 1200 ^ B * 4 ^ m ≤ 49 ^ B * 4 ^ L0) :
    R.Le (R.ofQ (mq 2) * (R.pw (R.ofQ ρc * R.ofQ ρc) B * (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X))))))
      (R.ofQ (TDLean.Constructive.qpw ((mq 2 + -ρc) * (mq 2 + -ρc)) B * m0c z Kη) * (R.exp (R.ofQ (mq L0)) * R.exp (R.ofQ (mq L0)))) := by
  -- the left side as one integer
  have a1 := R.le_of_le_of_eqv (R.pw_mono (R.mul_self_nonneg _) rho_sq_le B) (R.eqv_symm (mq_pow 3 B))
  have a2 : R.Le (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X))))
      (R.ofQ (mq (2 ^ m * 2 ^ m)) * R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X)))) :=
    R.le_trans (R.le_of_eqv (R.mul_respects (lq_mul_eqv _ _) (R.eqv_refl _)))
      (R.le_refl _)
  have hz0 : R.Le (R.ofQ 0) (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X)))) :=
    R.mul_nonneg (R.mul_self_nonneg _) (R.ofQ_le (ofInt_nonneg _))
  have hL : R.Le (R.ofQ (mq 2) * (R.pw (R.ofQ ρc * R.ofQ ρc) B * (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * R.ofQ (mq ((Kη + 1) * X * ((Kη + 1) * X))))))
      (R.ofQ (mq (2 * (3 ^ B * (2 ^ m * 2 ^ m * ((Kη + 1) * X * ((Kη + 1) * X))))))) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (rmul_le2 a1 a2 (R.ofQ_le (ofInt_nonneg _)) hz0))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.mul (.const (mq (3 ^ B))) (.mul (.const (mq (2 ^ m * 2 ^ m)))
        (.const (mq ((Kη + 1) * X * ((Kη + 1) * X)))))))
        (e2 := .const (mq (2 * (3 ^ B * (2 ^ m * 2 ^ m * ((Kη + 1) * X * ((Kη + 1) * X))))))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring))
  -- the exponential factor
  have hexp : R.Le (R.ofQ (mq (2 ^ L0 * 2 ^ L0))) (R.exp (R.ofQ (mq L0)) * R.exp (R.ofQ (mq L0))) :=
    R.le_of_eqv_of_le (R.eqv_symm (lq_mul_eqv _ _)) (rmul_le2 (exp_ge_two_pow L0) (exp_ge_two_pow L0)
      (R.exp_nonneg _) (R.ofQ_le (ofInt_nonneg _)))
  -- the right side's rational factor
  have hqm : R.Eqv (R.ofQ (TDLean.Constructive.qpw ((mq 2 + -ρc) * (mq 2 + -ρc)) B * m0c z Kη))
      (R.ofQ (mq (49 ^ B)) * R.ofQ (invSucc ((399 + 1) ^ B - 1)) * R.ofQ (m0c z Kη)) :=
    R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (qpw_gap B) (R.eqv_refl _))
  have hnn : R.Le (R.ofQ 0) (R.ofQ (TDLean.Constructive.qpw ((mq 2 + -ρc) * (mq 2 + -ρc)) B * m0c z Kη)) :=
    R.le_of_le_of_eqv (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _)))
      (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))) (R.eqv_symm hqm)
  have h4 : 1 ≤ 400 ^ B := Nat.one_le_pow _ _ (by decide)
  have hG : 1 ≤ 8 * (2 * z + 2) * (2 * z + 2) :=
    Nat.le_trans (by decide : 1 ≤ 8 * 1 * 1) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 8) (by omega)) (by omega))
  have hM : 1 ≤ 400 ^ B * (8 * (2 * z + 2) * (2 * z + 2)) := Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul h4 hG)
  have hNat : 400 ^ B * (8 * (2 * z + 2) * (2 * z + 2)) * (2 * (3 ^ B * (2 ^ m * 2 ^ m * ((Kη + 1) * X * ((Kη + 1) * X))))) ≤
      49 ^ B * ((Kη + 1) * (Kη + 1)) * (2 ^ L0 * 2 ^ L0) := by
    have h2 := Nat.mul_le_mul_right ((Kη + 1) * (Kη + 1)) hN
    rw [show (1200 : Nat) ^ B = 3 ^ B * 400 ^ B by rw [← Nat.mul_pow], show (4 : Nat) ^ m = 2 ^ m * 2 ^ m by rw [← Nat.mul_pow],
      show (4 : Nat) ^ L0 = 2 ^ L0 * 2 ^ L0 by rw [← Nat.mul_pow]] at h2
    calc _ = 16 * ((2 * z + 2) * (2 * z + 2)) * (X * X) * (3 ^ B * 400 ^ B) * (2 ^ m * 2 ^ m) * ((Kη + 1) * (Kη + 1)) := by iring
      _ ≤ _ := h2
      _ = _ := by iring
  refine R.le_trans hL (R.le_trans (frac_le2 hM hNat) (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' hnn hexp)))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_symm hqm) (R.eqv_refl _))
  refine RE.eqv [] (e1 := .const (mq (49 ^ B * ((Kη + 1) * (Kη + 1)) * (2 ^ L0 * 2 ^ L0)) * invSucc (400 ^ B * (8 * (2 * z + 2) * (2 * z + 2)) - 1)))
    (e2 := .mul (.mul (.mul (.const (mq (49 ^ B))) (.const (invSucc ((399 + 1) ^ B - 1)))) (.const (m0c z Kη))) (.const (mq (2 ^ L0 * 2 ^ L0)))) fun v => ?_
  simp only [RE.ev, m0c]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast
  rw [Nat.cast_sub hM, Nat.cast_sub h4, Nat.cast_sub hG]; push_cast; iring


/-- **A function with a monic model, bounded below off the model's near roots.** -/
theorem holo_pt {Gv : Cx → Cx} {p : List Cx} {n : Nat} (hlen : p.length = n + 1)
    (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1))) {Kη z X Ee B m K w L0 F : Nat}
    (htay : ∀ v, R.Le (norm v) (R.ofQ (mq 4)) →
      R.Le (norm (Gv v + -(ofR (R.ofQ (invSucc Kη)) * peval p v))) (R.ofQ (invSucc Ee)))
    (hX : ∀ v, R.Le (norm v) (R.ofQ (mq 4)) → R.Le (norm (Gv v)) (R.ofQ (mq X)))
    (hg0 : R.Le (R.ofQ (invSucc z)) (norm (Gv (ofR (R.ofQ 0)))))
    (hE : 2 * (2 * z + 2) ≤ Ee + 1)
    (hBn : 8 * (2 * z + 2) * (2 * z + 2) * ((X + 1) * (X + 1)) * 3 ^ (B + 1) + 1 ≤ 4 ^ (B + 1))
    (hM : n + 1 ≤ 2 ^ m) (hKw : K + 1 = 7 * w) (hw : 3 * (n * (4 * eB (9 + 1))) ≤ 2 ^ w) (hK : 2 * K < 2 ^ m)
    (hlamN : 16 * ((2 * z + 2) * (2 * z + 2)) * ((X + 1) * (X + 1)) * 1200 ^ B * 4 ^ m ≤ 49 ^ B * 4 ^ L0)
    (hdomN : 4 * 3 ^ B * (8 * (2 * z + 2) * (2 * z + 2)) * (((F + 1)) ^ B * ((F + 1)) ^ B) * 32 *
      (E1 ^ (40 * (L0 + 2)) * E1 ^ (40 * (L0 + 2))) ≤ (Ee + 1) * (Ee + 1)) :
    ((pfactor n p hlen hlead).1.filter (nearB 15 τc)).length ≤ B ∧
    ∀ x : Cx, R.Le (norm x) (R.ofQ q910 * R.ofQ 1) → R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) →
      (∀ a, a ∈ (pfactor n p hlen hlead).1.filter (nearB 15 τc) →
        R.Le (R.ofQ (invSucc F) * R.ofQ (invSucc F)) (normSq (x + -a))) →
      R.Le (R.ofQ (mq 2 * invSucc Ee)) (norm (ofR (R.ofQ (invSucc Kη)) * peval p x)) := by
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
  have pt := poly_pt (m := m) (K := K) (nθ := 9) (mq_ := 9) (k := 0) (N := 15) (B := B) (τ := τc) (R1 := mq 2) (ρn := ρc)
    (Rs := 1) (q := q910) (θ := q910) (c := cfc) (m0 := m0c z Kη) (lam0 := R.ofQ (mq L0)) (δ := R.ofQ (invSucc F))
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
    (R.ofQ_le (invSucc_nonneg _))
    (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (invSucc_le_one _)) (R.ofQ_le (invSucc_nonneg _)))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc F))) (e2 := .const (invSucc F))
        fun v => by simp only [RE.ev]; qeq)) (R.ofQ_le (invSucc_le_one _))))
  refine ⟨pt.1, fun x hx hxs hδ => ?_⟩
  have hl := pt.2 x hx hxs hδ
  have hdom := hdom_okF F z (Kη := Kη) (B := B) (Ee := Ee) (L0 := L0) hdomN
  have hρq : R.Eqv (R.pw (R.ofQ ρc * R.ofQ ρc) B) (R.ofQ (TDLean.Constructive.qpw (ρc * ρc) B)) :=
    R.eqv_trans (R.pw_respects (ofQ_mulE _ _) B) (pw_ofQc _ _)
  have hη0 : R.Le (R.ofQ 0) (R.ofQ (invSucc Kη) * R.ofQ (invSucc Kη)) := R.mul_self_nonneg _
  have hpw : R.Eqv (R.pw (R.ofQ (invSucc ((F + 1) - 1))) B * R.pw (R.ofQ (invSucc ((F + 1) - 1))) B)
      (R.pw (R.ofQ (invSucc F) * R.ofQ (invSucc F)) B) := R.eqv_symm (R.pw_mul _ _ B)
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
