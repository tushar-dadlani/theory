/-
  TDLean.Constructive.CxPerronD -- **W298d: the Perron kernel lemma**.

  For `y = e^ℓ`, `1 < c ≤ 2` and `V = ∫_{−(T+2)}^{T+2} y^{c+it}/((c+it)(c+it+1)) · i dt`:
  * `Cx.perron_pos` (`ℓ ≥ 0`): **`‖V − 2πi (1 − 1/y)‖ ≤ 128 y^c/(T+2)`**;
  * `Cx.perron_neg` (`ℓ ≤ 0`): **`‖V‖ ≤ 128 y^c/(T+2)`**.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPerronC

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem negmq_le (n : Nat) {p : Q} (h : Q.Le (-mq n) p) : Q.Le (-mq n) p := h

theorem qL (a b : Q) (h : Q.Le a b) : Q.Le a b := h

/-- The widths of the left rectangle. -/
theorem wA_x (c : Q) (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T : Nat) :
    Q.Le (Q.abs (c - -mq (T + 3))) (mq (T + 5)) := by
  have h0 : Q.Le 0 (-(-mq (T + 3))) := by
    unfold Q.Le mq ofInt; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  have h1 : Q.Le (-(-mq (T + 3))) (mq (T + 3)) := by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
  refine pabsQ_le (Q.add_nonneg (Q.le_trans (by decide) (Q.le_of_lt hc)) h0)
    (Q.le_trans (Q.add_le_add hc2 h1) ?_)
  unfold Q.Le mq ofInt; simp only [add_num, add_den, show (2 : Q).num = 2 from rfl,
    show (2 : Q).den = 1 from rfl]; push_cast; omega

theorem wA_y (T : Nat) : Q.Le (Q.abs (mq (T + 2) - -mq (T + 2))) (mq (2 * T + 4)) := by
  change (((((T + 2 : Nat) : Int) * ((1 : Nat) : Int) + -(-((T + 2 : Nat) : Int)) * ((1 : Nat) : Int)).natAbs : Nat) : Int) *
    ((1 : Nat) : Int) ≤ ((2 * T + 4 : Nat) : Int) * (((1 : Nat) * (1 : Nat) : Nat) : Int)
  omega

/-- **The Perron kernel, `y ≥ 1`.** -/
theorem perron_pos (ℓ : R) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T : Nat) (hℓ : R.Le (R.ofQ 0) ℓ)
    {ω : Nat → Nat} (hg : UCI (pI ℓ c T) (pM T T) ω) :
    R.Le (norm (intI (pI ℓ c T) hg (pI_ha T) (pI_hb T) + -prVal ℓ))
      (R.ofQ (mq 128 * invSucc (T + 1)) * R.exp (R.ofQ c * ℓ)) := by
  have hM := rA_bd c hc hc2 T T
  obtain ⟨G, ωd, BE, B', hd, hb, hb'⟩ := holo_ePowA ℓ hc hc2 T T
  have hFe : ∀ {a b : Cx}, Eqv a b → Eqv (ePow ℓ a) (ePow ℓ b) := fun h => ePow_respects ℓ h
  have hDe : ∀ {a b : Cx}, Eqv a b → (rA c hc T T).In a → (rA c hc T T).In b := fun h ha => Rct.In_respects h ha
  have hE := ucs_of_deriv hDe hFe hd hb'
  have k0 := kucs (pM T T) q_abs0 hM
  have k1 := kucs (pM T T) q_absm1 hM
  have kb0 := kb2 (pM T T) q_abs0 hM
  have kb1 := kb2 (pM T T) q_absm1 hM
  have h0 := ucs_mul hE k0 (fun z hz => hb z hz) kb0
  have h1 := ucs_mul hE k1 (fun z hz => hb z hz) kb1
  have hP : UCS (rA c hc T T).In (fun z => ePow ℓ z * pk z) _ :=
    ucs_mul hE (ucs_mul k0 k1 kb0 kb1) (fun z hz => hb z hz) (fun z hz => bd_mul (kb0 z hz) (kb1 z hz))
  have hG := ucs_add h0 (ucs_neg h1)
  -- partial fractions on the boundary
  have far01 : ∀ z, (R.Le (R.ofQ (invSucc 0)) (R.abs (z.re + -R.ofQ 0)) ∧
      R.Le (R.ofQ (invSucc 0)) (R.abs (z.re + -R.ofQ (-1)))) ∨ R.Le (R.ofQ (invSucc 0)) (R.abs (z.im + -R.ofQ 0)) →
      Far 0 0 0 z ∧ Far (-1) 0 0 z := fun z h => by
    rcases h with ⟨a, b⟩ | h
    · exact ⟨Or.inl a, Or.inl b⟩
    · exact ⟨Or.inr h, Or.inr h⟩
  have eB := rint_congr_bd hP hG hM hM
    (fun y t hy => by
      have hf := far01 (hp y (rA c hc T T).x1 (rA c hc T T).x2 t) (Or.inr (by
        rcases hy with rfl | rfl
        · exact farHi (show Q.Le (-mq (T + 2)) (0 + -invSucc 0) by
            unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den,
              show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)
        · exact farLo (show Q.Le (0 + invSucc 0) (mq (T + 2)) by
            unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den,
              show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)))
      exact pk_split ℓ hf.1 hf.2)
    (fun x t hx => by
      have hf := far01 (vp x (rA c hc T T).y1 (rA c hc T T).y2 t) (Or.inl (by
        rcases hx with h | h <;> rw [h]
        · exact ⟨farHi (show Q.Le (-mq (T + 3)) (0 + -invSucc 0) by
            unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den,
              show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _),
            farHi (show Q.Le (-mq (T + 3)) (-1 + -invSucc 0) by
            unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den,
              show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)⟩
        · exact ⟨farLo (show Q.Le (0 + invSucc 0) c from Q.le_trans (show Q.Le (0 + invSucc 0) 1 by
              unfold Q.Le invSucc; decide) (Q.le_of_lt hc)) (R.le_refl _),
            farLo (show Q.Le (-1 + invSucc 0) c from Q.le_trans (show Q.Le (-1 + invSucc 0) 1 by
              unfold Q.Le invSucc; decide) (Q.le_of_lt hc)) (R.le_refl _)⟩))
      exact pk_split ℓ hf.1 hf.2)
  have eS := eqv_trans (rint_add h0 (ucs_neg h1) hG hM) (add_respects (eqv_refl _) (rint_neg h1 (ucs_neg h1) hM))
  have c0 := cifA0 ℓ hc hc2 T T h0
  have c1 := cifA1 ℓ hc hc2 T T h1
  have hval : Eqv (rint (fun z => ePow ℓ z * pk z) (rA c hc T T) hP hM) (prVal ℓ) :=
    eqv_trans eB (eqv_trans eS (eqv_trans (add_respects c0 (neg_respects c1))
      (eqv_trans (add_respects (mul_respects (eqv_refl _) (ePow_ctr0 ℓ)) (neg_respects (mul_respects (eqv_refl _)
        (ePow_ctrm1 ℓ)))) (eqv_symm (pdist_alg _ _ _)))))
  -- the three other sides
  have hre : ∀ z, (rA c hc T T).In z → R.Le (z.re * ℓ) (R.ofQ c * ℓ) := fun z hz => reℓ_le_pos hℓ hz.1.2
  have sb := rint_sub_right hP hM (prE_nonneg ℓ c T) fun t => by
    refine ⟨pt_bd ℓ T (hre _ (hp_in _ (Q.le_refl _) (Q.le_of_lt (rA c hc T T).hy) t)) (kfar T (Or.inr ?_)) (kfar T (Or.inr ?_)),
      pt_bd ℓ T (hre _ (hp_in _ (Q.le_of_lt (rA c hc T T).hy) (Q.le_refl _) t)) (kfar T (Or.inr ?_)) (kfar T (Or.inr ?_)),
      pt_bd ℓ T (hre _ (vp_in _ (Q.le_refl _) (Q.le_of_lt (rA c hc T T).hx) t)) (kfar T (Or.inl ?_)) (kfar T (Or.inl ?_))⟩
    · exact farHi (show Q.Le (-mq (T + 2)) (0 + -mq (T + 2)) by
        unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)
    · exact farHi (show Q.Le (-mq (T + 2)) (0 + -mq (T + 2)) by
        unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)
    · exact farLo (show Q.Le (0 + mq (T + 2)) (mq (T + 2)) by
        unfold Q.Le mq ofInt; simp only [add_num, add_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)
    · exact farLo (show Q.Le (0 + mq (T + 2)) (mq (T + 2)) by
        unfold Q.Le mq ofInt; simp only [add_num, add_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)
    · exact farHi (show Q.Le (-mq (T + 3)) (0 + -mq (T + 2)) by
        unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)
    · exact farHi (show Q.Le (-mq (T + 3)) (-1 + -mq (T + 2)) by
        unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)
  -- numbers
  have X := R.ofQ_le (wA_x c hc hc2 T)
  have Y := R.ofQ_le (wA_y T)
  have e0 := prE_nonneg ℓ c T
  have sb2 := R.le_trans sb (R.add_le_add (R.add_le_add
    (R.add_le_add (R.mul_le_mul_left' e0 X) (R.mul_le_mul_left' e0 X))
    (R.add_le_add (R.mul_le_mul_left' e0 X) (R.mul_le_mul_left' e0 X)))
    (R.add_le_add (R.mul_le_mul_left' e0 Y) (R.mul_le_mul_left' e0 Y)))
  have fin := R.le_trans sb2 (pfin_R _ (R.exp_nonneg _) T)
  have eV := intI_congr (vp_uci hP (Q.le_of_lt (rA c hc T T).hx) (Q.le_refl _) (pM T T)) hg hM.y1 hM.y2
    (pI_ha T) (pI_hb T) (fun _ => eqv_refl _)
  refine R.le_of_eqv_of_le (norm_sub_comm _ _) (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm hval)
    (neg_respects (eqv_symm eV)))) fin)

theorem wB_x (c : Q) (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T : Nat) : Q.Le (Q.abs (mq (T + 3) - c)) (mq (T + 5)) := by
  have hc0 : Q.Le 0 c := Q.le_trans (by decide) (Q.le_of_lt hc)
  have hn : Q.Le (-c) 0 := by
    unfold Q.Le at hc0 ⊢; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl] at hc0 ⊢; omega
  have hlo : Q.Le 0 (mq (T + 3) - c) :=
    Q.le_of_eqv_of_le (Q.add_neg_self c) (Q.add_le_add (Q.le_of_lt (c_lt_mq hc2 T)) (Q.le_refl (-c)))
  refine pabsQ_le hlo (Q.le_trans (Q.add_le_add (Q.le_refl _) hn) ?_)
  unfold Q.Le mq ofInt; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; omega

theorem pswap3 (A B C : R) : R.Eqv (A + B + C) (A + C + B) :=
  RE.eqv [A, B, C] (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.add (.var 0) (.var 2)) (.var 1))
    fun v => by qr2

/-- **The Perron kernel, `y ≤ 1`.** -/
theorem perron_neg (ℓ : R) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T : Nat) (hℓ : R.Le ℓ (R.ofQ 0))
    {ω : Nat → Nat} (hg : UCI (pI ℓ c T) (pM T T) ω) :
    R.Le (norm (intI (pI ℓ c T) hg (pI_ha T) (pI_hb T)))
      (R.ofQ (mq 128 * invSucc (T + 1)) * R.exp (R.ofQ c * ℓ)) := by
  have hM := rB_bd c hc hc2 T T
  obtain ⟨G, ωd, BE, B', hd, hb, hb'⟩ := holo_mono (D := Ball (pM T T + pM T T)) (D' := (rB c hc2 T T).In)
    (F := fun s _ => ePow ℓ s) (fun z hz => in_ball hM hz) (holo_ePow (pM T T + pM T T) ℓ)
  have hFe : ∀ {a b : Cx}, Eqv a b → Eqv (ePow ℓ a) (ePow ℓ b) := fun h => ePow_respects ℓ h
  have hDe : ∀ {a b : Cx}, Eqv a b → (rB c hc2 T T).In a → (rB c hc2 T T).In b := fun h ha => Rct.In_respects h ha
  have hE := ucs_of_deriv hDe hFe hd hb'
  have k0 := kucs (pM T T) q_abs0 hM
  have k1 := kucs (pM T T) q_absm1 hM
  have kb0 := kb2 (pM T T) q_abs0 hM
  have kb1 := kb2 (pM T T) q_absm1 hM
  have hP : UCS (rB c hc2 T T).In (fun z => ePow ℓ z * pk z) _ :=
    ucs_mul hE (ucs_mul k0 k1 kb0 kb1) (fun z hz => hb z hz) (fun z hz => bd_mul (kb0 z hz) (kb1 z hz))
  have h0 := cauchyB ℓ hc hc2 T T hP
  have hre : ∀ z, (rB c hc2 T T).In z → R.Le (z.re * ℓ) (R.ofQ c * ℓ) := fun z hz => reℓ_le_neg hℓ hz.1.1
  have sb := rint_add_left hP hM (prE_nonneg ℓ c T) fun t => by
    refine ⟨pt_bd ℓ T (hre _ (hp_in _ (Q.le_refl _) (Q.le_of_lt (rB c hc2 T T).hy) t)) (kfar T (Or.inr ?_)) (kfar T (Or.inr ?_)),
      pt_bd ℓ T (hre _ (hp_in _ (Q.le_of_lt (rB c hc2 T T).hy) (Q.le_refl _) t)) (kfar T (Or.inr ?_)) (kfar T (Or.inr ?_)),
      pt_bd ℓ T (hre _ (vp_in _ (Q.le_of_lt (rB c hc2 T T).hx) (Q.le_refl _) t)) (kfar T (Or.inl ?_)) (kfar T (Or.inl ?_))⟩
    · exact farHi (show Q.Le (-mq (T + 2)) (0 + -mq (T + 2)) by
        unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)
    · exact farHi (show Q.Le (-mq (T + 2)) (0 + -mq (T + 2)) by
        unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)
    · exact farLo (show Q.Le (0 + mq (T + 2)) (mq (T + 2)) by
        unfold Q.Le mq ofInt; simp only [add_num, add_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)
    · exact farLo (show Q.Le (0 + mq (T + 2)) (mq (T + 2)) by
        unfold Q.Le mq ofInt; simp only [add_num, add_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)
    · exact farLo (show Q.Le (0 + mq (T + 2)) (mq (T + 3)) by
        unfold Q.Le mq ofInt; simp only [add_num, add_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)
    · exact farLo (show Q.Le (-1 + mq (T + 2)) (mq (T + 3)) by
        unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega) (R.le_refl _)
  have X := R.ofQ_le (wB_x c hc hc2 T)
  have Y := R.ofQ_le (wA_y T)
  have e0 := prE_nonneg ℓ c T
  have sb2 := R.le_trans sb (R.le_trans (R.le_of_eqv (pswap3 _ _ _)) (R.add_le_add (R.add_le_add
    (R.add_le_add (R.mul_le_mul_left' e0 X) (R.mul_le_mul_left' e0 X))
    (R.add_le_add (R.mul_le_mul_left' e0 X) (R.mul_le_mul_left' e0 X)))
    (R.add_le_add (R.mul_le_mul_left' e0 Y) (R.mul_le_mul_left' e0 Y))))
  have fin := R.le_trans sb2 (pfin_R _ (R.exp_nonneg _) T)
  have eV := intI_congr (vp_uci hP (Q.le_refl _) (Q.le_of_lt (rB c hc2 T T).hx) (pM T T)) hg hM.y1 hM.y2
    (pI_ha T) (pI_hb T) (fun _ => eqv_refl _)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (eqv_symm eV) (eqv_symm (eqv_trans (add_respects h0 (eqv_refl _))
    (zero_add' _))))) fin

end Cx

end TDLean.Constructive
