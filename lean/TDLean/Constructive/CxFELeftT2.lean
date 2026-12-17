/-
  TDLean.Constructive.CxFELeftT2 -- **W682: the Stirling-ratio bound at height `T`** (practical Turing constants,
  part 31: the Stirling ratio for `K₁`, step 3).

  At the left samples `s = 2z`, `−13/8 ≤ Re s ≤ −1/16`, `|Im s − T| ≤ 4`, `T ≥ 24`: `δ = Re(z+3) − Re(½ − z) ∈ [7/8, 39/16]`,
  `Im z ≥ M = ⌊T/2⌋ − 2`, so `Cx.fe_gam_ratio` and `Cx.E_left_core2` give `|E|² ≤ 4900H⁸·e^{2X}`,
  `2X ≤ 5 − (7/4) log M` (`Cx.rho2_le`: `2ρ ≤ 1/16`). With `M^{1/4} ≤ 4^k`, `k = ⌈lg(T+8)/8⌉` (`Cx.lgY_quarter`, an
  eighth power compared, no roots) and `1479800H⁸ ≤ 108900(T+8)⁶M²` (`Cx.fe_nat_core`):
  **`‖(s−1)ζ_E(s)‖ ≤ X_L′(T) = 330(T+8)³·2^k`** (`Cx.fe_T_conv`, `Cx.E_left_T2`), `lg X_L′ ≈ 3.125 lg T + 10`
  (was `4 lg T + 22`, `Cx.E_left_T`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFELeftT
import TDLean.Constructive.CxFELeftS
import TDLean.Constructive.CxKnData
import TDLean.Constructive.CxHardyNum
import TDLean.Constructive.CxPolyLowAsm

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `δ⁻ = 7/8`, `δ⁺ = 39/16`. -/
abbrev dloF : Q := mq 7 * invSucc 7
abbrev dhiF : Q := mq 39 * invSucc 15
/-- `k = ⌈lg(T+8)/8⌉`. -/
abbrev kT8 (T : Nat) : Nat := (lg2N (T + 8) + 7) / 8
/-- **`X_L′(T) = 330(T+8)³·2^k`**. -/
abbrev XL2 (T : Nat) : Nat := 330 * (T + 8) ^ 3 * 2 ^ kT8 T

/-- **`2ρ_Y ≤ 1/16`** for `Y ≥ 10`. -/
theorem rho2_le {Y' : Nat} (h : 9 ≤ Y') : R.Le (R.ofQ (rhoBd Y' + rhoBd Y')) (R.ofQ (invSucc 15)) := by
  have hi : R.Le (R.ofQ (invSucc Y')) (R.ofQ (invSucc 9)) := R.ofQ_le (invSucc_anti h)
  have hb : R.Le (R.ofQ (mq (Y' + 2)) * R.ofQ (invSucc Y')) (R.ofQ 2) := by
    refine R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le ?_)
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl,
      show (2 : Q).den = 1 from rfl]; push_cast; omega
  have h0 : R.Le (R.ofQ 0) (R.ofQ (invSucc Y')) := R.ofQ_le (invSucc_nonneg _)
  have hp := rmul_le2 hb hi (R.ofQ_le (by decide)) h0
  have e : R.Eqv (R.ofQ (rhoBd Y' + rhoBd Y')) (R.ofQ (invSucc 11) * ((R.ofQ (mq (Y' + 2)) * R.ofQ (invSucc Y')) *
      R.ofQ (invSucc Y') + R.ofQ (invSucc Y')) + R.ofQ (invSucc 11) * ((R.ofQ (mq (Y' + 2)) * R.ofQ (invSucc Y')) *
      R.ofQ (invSucc Y') + R.ofQ (invSucc Y'))) :=
    RE.eqv [] (e1 := .const (rhoBd Y' + rhoBd Y')) (e2 := .add (.mul (.const (invSucc 11)) (.add (.mul (.mul
      (.const (mq (Y' + 2))) (.const (invSucc Y'))) (.const (invSucc Y'))) (.const (invSucc Y')))) (.mul
      (.const (invSucc 11)) (.add (.mul (.mul (.const (mq (Y' + 2))) (.const (invSucc Y'))) (.const (invSucc Y')))
      (.const (invSucc Y'))))) fun v => by unfold rhoBd; qrh2
  have hc : R.Le (R.ofQ (invSucc 11) * ((R.ofQ (mq (Y' + 2)) * R.ofQ (invSucc Y')) * R.ofQ (invSucc Y') +
      R.ofQ (invSucc Y'))) (R.ofQ (invSucc 11) * (R.ofQ 2 * R.ofQ (invSucc 9) + R.ofQ (invSucc 9))) :=
    R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) (R.add_le_add hp hi)
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.add_le_add hc hc) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .add (.mul (.const (invSucc 11)) (.add (.mul (.const 2) (.const (invSucc 9))) (.const (invSucc 9))))
      (.mul (.const (invSucc 11)) (.add (.mul (.const 2) (.const (invSucc 9))) (.const (invSucc 9)))))
    (e2 := .const (invSucc 19)) fun v => by qrh2)) (R.ofQ_le (invSucc_anti (by decide)))))

/-- **`M^{1/4} ≤ F`** from `M² ≤ F⁸`, `M = Y + 1`, `log M = lgY`. -/
theorem lgY_quarter {Y' F : Nat} (hF : 1 ≤ F) (h : (Y' + 1) * (Y' + 1) ≤ F ^ 8) :
    R.Le (R.exp (R.ofQ (invSucc 3) * lgY Y')) (R.ofQ (mq F)) := by
  have pF : R.PosBound (R.ofQ (mq F)) := R.posBound_of_ge 0 (R.ofQ_le (by
    unfold Q.Le mq ofInt invSucc; push_cast; omega))
  have eb := R.exp_log (R.ofQ (mq F)) pF
  refine R.le_trans (R.exp_pw_le (b := R.log (R.ofQ (mq F)) pF) 7 ?_) (R.le_of_eqv eb)
  have e1 : R.Eqv (R.pw (R.exp (R.ofQ (invSucc 3) * lgY Y')) (7 + 1))
      (R.exp (R.log (R.ofQ (mq (Y' + 1)) * R.ofQ (mq (Y' + 1))) (R.posBound_of_ge 0 (sqY_ge Y')))) :=
    R.eqv_trans (R.pw_exp _ _) (R.exp_respects (RE.eqv [R.log (R.ofQ (mq (Y' + 1)) * R.ofQ (mq (Y' + 1)))
      (R.posBound_of_ge 0 (sqY_ge Y'))] (e1 := .mul (.const (mq (7 + 1))) (.mul (.const (invSucc 3))
        (.mul (.const qhalf) (.var 0)))) (e2 := .var 0) fun v => by unfold qhalf; qrh2))
  refine R.le_trans (R.le_of_eqv e1) (R.le_trans (R.le_of_eqv (R.exp_log _ _)) ?_)
  refine R.le_trans (R.le_of_eqv (lq_mul_eqv _ _)) (R.le_trans (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr h)))
    (R.le_trans (R.le_of_eqv (R.eqv_symm (pw_mq F 8))) ?_))
  exact R.pw_mono (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (R.eqv_symm eb)) 8

theorem eB5_eq' : eB 5 = 151 := by decide

/-- **`1479800 H⁸ ≤ 108900 (T+8)⁶ M²`**, `H = ⌊T/2⌋ + 5`, `M = ⌊T/2⌋ − 2`, `T ≥ 24`. -/
theorem fe_nat_core {T : Nat} (hT : 24 ≤ T) :
    1479800 * HhT T ^ 8 ≤ 108900 * (T + 8) ^ 6 * ((T / 2 - 3 + 1) * (T / 2 - 3 + 1)) := by
  have eH : HhT T = T / 2 + 5 := rfl
  have a1 : 16 * (T / 2 + 5) ≤ 17 * (T / 2 + 4) := by omega
  have a2 : 10 * (T / 2 + 4) ≤ 16 * (T / 2 - 3 + 1) := by omega
  have a3 : 2 * (T / 2 + 4) ≤ T + 8 := by omega
  have p1 := Nat.pow_le_pow_left a1 8
  have p3 := Nat.pow_le_pow_left a3 6
  rw [Nat.mul_pow, Nat.mul_pow] at p1
  rw [Nat.mul_pow] at p3
  have p2 := Nat.mul_le_mul a2 a2
  rw [eH]
  generalize T / 2 - 3 + 1 = D at p2 ⊢
  generalize (T + 8) ^ 6 = S6 at p3 ⊢
  have e8 : (T / 2 + 4) ^ 8 = (T / 2 + 4) ^ 6 * ((T / 2 + 4) * (T / 2 + 4)) := by iring
  rw [e8] at p1
  generalize (T / 2 + 4) ^ 6 = B at p1 p3 ⊢
  generalize (T / 2 + 5) ^ 8 = A at p1 ⊢
  have q : B * (10 * (T / 2 + 4) * (10 * (T / 2 + 4))) ≤ B * (16 * D * (16 * D)) := Nat.mul_le_mul_left B p2
  have q2 : 2 ^ 6 * B * (D * D) ≤ S6 * (D * D) := Nat.mul_le_mul_right _ p3
  have e1 : B * (10 * (T / 2 + 4) * (10 * (T / 2 + 4))) = 100 * (B * ((T / 2 + 4) * (T / 2 + 4))) := by iring
  have e2 : B * (16 * D * (16 * D)) = 256 * (B * (D * D)) := by iring
  have e3 : 108900 * S6 * (D * D) = 108900 * (S6 * (D * D)) := by iring
  have e4 : 2 ^ 6 * B * (D * D) = 64 * (B * (D * D)) := by iring
  rw [e1, e2] at q
  rw [e4] at q2
  rw [e3]
  generalize B * ((T / 2 + 4) * (T / 2 + 4)) = BC at p1 q
  generalize B * (D * D) = BD at q q2
  generalize S6 * (D * D) = SD at q2 ⊢
  have c1 : (16 : Nat) ^ 8 = 4294967296 := by decide
  have c2 : (17 : Nat) ^ 8 = 6975757441 := by decide
  rw [c1, c2] at p1
  omega

/-- `2·4900H⁸·151·F ≤ X_L′² M²` with `F = 4^k`. -/
theorem fe_nat2 {T : Nat} (hT : 24 ≤ T) :
    2 * (HhT T * HhT T * (HhT T * HhT T) * (2 * (HhT T * HhT T) * (2 * (HhT T * HhT T))) * (35 * 35) *
      (151 * (2 ^ kT8 T * 2 ^ kT8 T))) ≤ XL2 T * XL2 T * ((T / 2 - 3 + 1) * (T / 2 - 3 + 1)) := by
  have c := Nat.mul_le_mul_right (2 ^ kT8 T * 2 ^ kT8 T) (fe_nat_core hT)
  have e1 : 2 * (HhT T * HhT T * (HhT T * HhT T) * (2 * (HhT T * HhT T) * (2 * (HhT T * HhT T))) * (35 * 35) *
      (151 * (2 ^ kT8 T * 2 ^ kT8 T))) = 1479800 * HhT T ^ 8 * (2 ^ kT8 T * 2 ^ kT8 T) := by iring
  have e2 : XL2 T * XL2 T * ((T / 2 - 3 + 1) * (T / 2 - 3 + 1)) =
      108900 * (T + 8) ^ 6 * ((T / 2 - 3 + 1) * (T / 2 - 3 + 1)) * (2 ^ kT8 T * 2 ^ kT8 T) := by
    show 330 * (T + 8) ^ 3 * 2 ^ kT8 T * (330 * (T + 8) ^ 3 * 2 ^ kT8 T) * _ = _; iring
  rw [e1, e2]; exact c

/-- **From `|E|² ≤ 4900H⁸·e^{2X}` to `‖E‖ ≤ X_L′(T)`**, `T ≥ 24`. -/
theorem fe_T_conv {T : Nat} (hT : 24 ≤ T) {E : Cx}
    (hE : R.Le (normSq E) (R.ofQ (mq (HhT T * HhT T * (HhT T * HhT T) * (2 * (HhT T * HhT T) * (2 * (HhT T * HhT T))) *
      (35 * 35))) * R.exp (XSt dloF dhiF (T / 2 - 3) + XSt dloF dhiF (T / 2 - 3)))) :
    R.Le (norm E) (R.ofQ (mq (XL2 T))) := by
  have hY9 : 9 ≤ T / 2 - 3 := by omega
  -- `M² ≤ F⁸`, `F = 4^k`
  have hL : T + 8 < 2 ^ lg2N (T + 8) := Nat.lt_log2_self
  have h8 : lg2N (T + 8) ≤ 8 * kT8 T := by unfold kT8; omega
  have hp : 2 ^ lg2N (T + 8) ≤ 2 ^ (8 * kT8 T) := Nat.pow_le_pow_right (by decide) h8
  have hM : T / 2 - 3 + 1 ≤ 2 ^ (8 * kT8 T) := by omega
  have hMF : (T / 2 - 3 + 1) * (T / 2 - 3 + 1) ≤ (2 ^ kT8 T * 2 ^ kT8 T) ^ 8 := by
    have e : (2 ^ kT8 T * 2 ^ kT8 T) ^ 8 = 2 ^ (8 * kT8 T) * 2 ^ (8 * kT8 T) := by
      rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_two, ← Nat.pow_mul]; iring_nf
    rw [e]; exact Nat.mul_le_mul hM hM
  have hF1 : 1 ≤ 2 ^ kT8 T * 2 ^ kT8 T := Nat.mul_le_mul Nat.one_le_two_pow Nat.one_le_two_pow
  have hq := lgY_quarter hF1 hMF
  -- `e^{2c} ≤ 151`
  have hρ := rho2_le hY9
  have hc : R.Le (R.exp (R.ofQ (dhiF + (rhoBd (T / 2 - 3) + rhoBd (T / 2 - 3))) +
      R.ofQ (dhiF + (rhoBd (T / 2 - 3) + rhoBd (T / 2 - 3))))) (R.ofQ (mq 151)) := by
    refine R.le_trans (R.exp_mono ?_) (R.le_trans (exp_le_eB 5) (R.le_of_eqv (by rw [eB5_eq']; exact R.eqv_refl _)))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (dhiF + (rhoBd (T / 2 - 3) + rhoBd (T / 2 - 3))))
      (.const (dhiF + (rhoBd (T / 2 - 3) + rhoBd (T / 2 - 3)))))
      (e2 := .add (.add (.const dhiF) (.const dhiF)) (.add (.const (rhoBd (T / 2 - 3) + rhoBd (T / 2 - 3)))
        (.const (rhoBd (T / 2 - 3) + rhoBd (T / 2 - 3))))) fun v => by qrh2))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.add_le_add hρ hρ)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.add (.const dhiF) (.const dhiF)) (.add (.const (invSucc 15)) (.const (invSucc 15))))
      (e2 := .const (mq 5)) fun v => by unfold dhiF; qrh2
  -- `e^{2ℓ} = M²`
  have he2 : R.Eqv (R.exp (lgY (T / 2 - 3) + lgY (T / 2 - 3))) (R.ofQ (mq ((T / 2 - 3 + 1) * (T / 2 - 3 + 1)))) := by
    refine R.eqv_trans (R.exp_respects (RE.eqv [R.log (R.ofQ (mq (T / 2 - 3 + 1)) * R.ofQ (mq (T / 2 - 3 + 1)))
      (R.posBound_of_ge 0 (sqY_ge (T / 2 - 3)))] (e1 := .add (.mul (.const qhalf) (.var 0)) (.mul (.const qhalf) (.var 0)))
      (e2 := .var 0) fun v => by unfold qhalf; qrh2)) (R.eqv_trans (R.exp_log _ _) (lq_mul_eqv _ _))
  -- `e^{2X}·M² ≤ 151·F`
  have hX : R.Eqv (R.exp (XSt dloF dhiF (T / 2 - 3) + XSt dloF dhiF (T / 2 - 3)) * R.exp (lgY (T / 2 - 3) + lgY (T / 2 - 3)))
      (R.exp (R.ofQ (dhiF + (rhoBd (T / 2 - 3) + rhoBd (T / 2 - 3))) + R.ofQ (dhiF + (rhoBd (T / 2 - 3) + rhoBd (T / 2 - 3)))) *
        R.exp (R.ofQ (invSucc 3) * lgY (T / 2 - 3))) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [lgY (T / 2 - 3)]
      (e1 := .add (.add (.add (.const (dhiF + (rhoBd (T / 2 - 3) + rhoBd (T / 2 - 3)))) (.neg (.mul (.const dloF) (.var 0))))
        (.add (.const (dhiF + (rhoBd (T / 2 - 3) + rhoBd (T / 2 - 3)))) (.neg (.mul (.const dloF) (.var 0)))))
        (.add (.var 0) (.var 0)))
      (e2 := .add (.add (.const (dhiF + (rhoBd (T / 2 - 3) + rhoBd (T / 2 - 3))))
        (.const (dhiF + (rhoBd (T / 2 - 3) + rhoBd (T / 2 - 3))))) (.mul (.const (invSucc 3)) (.var 0)))
      fun v => by unfold dloF; qrh2)) (R.exp_add _ _))
  have hk : R.Le (R.exp (XSt dloF dhiF (T / 2 - 3) + XSt dloF dhiF (T / 2 - 3)) * R.ofQ (mq ((T / 2 - 3 + 1) * (T / 2 - 3 + 1))))
      (R.ofQ (mq 151) * R.ofQ (mq (2 ^ kT8 T * 2 ^ kT8 T))) :=
    R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (R.eqv_symm he2)) (R.le_of_eqv_of_le hX
      (rmul_le2 hc hq (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)))
  -- assemble
  have nat := fe_nat2 hT
  generalize HhT T * HhT T * (HhT T * HhT T) * (2 * (HhT T * HhT T) * (2 * (HhT T * HhT T))) * (35 * 35) = P at hE nat
  have hMp : 1 ≤ (T / 2 - 3 + 1) * (T / 2 - 3 + 1) := by
    have h : 1 ≤ T / 2 - 3 + 1 := by omega
    exact Nat.mul_le_mul h h
  generalize T / 2 - 3 + 1 = M at hk nat hMp
  generalize 2 ^ kT8 T * 2 ^ kT8 T = F at hk nat
  have hN1 : 1 ≤ XL2 T := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) Nat.one_le_two_pow
  generalize XL2 T = N at nat hN1 ⊢
  generalize R.exp (XSt dloF dhiF (T / 2 - 3) + XSt dloF dhiF (T / 2 - 3)) = G at hE hk
  have hM0 : R.Le (R.ofQ 0) (R.ofQ (mq (M * M))) := R.ofQ_le (ofInt_nonneg _)
  have hn : R.Le (normSq E * R.ofQ (mq (M * M))) (R.ofQ (mq P) * (R.ofQ (mq 151) * R.ofQ (mq F))) :=
    R.le_trans (R.mul_le_mul_nonneg hE hM0) (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq P), G, R.ofQ (mq (M * M))]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qrh2))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hk))
  have h2 : R.Le (norm E * norm E * R.ofQ (mq (M * M))) (R.ofQ (mq (2 * (P * (151 * F))))) := by
    refine R.le_trans (R.mul_le_mul_nonneg (norm_sq_le_two E) hM0) (R.le_trans (R.le_of_eqv (RE.eqv
      [R.ofQ (mq 2), normSq E, R.ofQ (mq (M * M))] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qrh2)) (R.le_trans
        (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hn) (R.le_of_eqv ?_)))
    exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_respects (R.eqv_refl _) (lq_mul_eqv _ _))
      (lq_mul_eqv _ _))) (lq_mul_eqv _ _)
  have h3 : R.Le (R.ofQ (mq (M * M)) * (norm E * norm E)) (R.ofQ (mq (M * M)) * (R.ofQ (mq N) * R.ofQ (mq N))) := by
    refine R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans h2 (R.le_trans (R.ofQ_le (ofInt_le
      (Int.ofNat_le.mpr nat))) (R.le_of_eqv ?_)))
    exact R.eqv_trans (R.eqv_symm (lq_mul_eqv _ _)) (R.eqv_trans (R.mul_comm _ _) (R.mul_respects (R.eqv_refl _)
      (R.eqv_symm (lq_mul_eqv _ _))))
  have pb : R.PosBound (R.ofQ (mq (M * M))) := R.posBound_of_ge 0 (R.ofQ_le (by
    unfold Q.Le mq ofInt invSucc; push_cast; omega))
  exact R.le_of_sq_le_ge1 (norm_nonneg E) (R.ofQ_le (show Q.Le 1 (mq N) by
    unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega))
    (R.le_of_mul_le_mul_pos pb h3)

/-- **`‖(s − 1)ζ_E(s)‖ ≤ X_L′(T) = 330(T+8)³2^k`** for `−13/8 ≤ Re s ≤ −1/16`, `|Im s − T| ≤ 4`, `T ≥ 24`. -/
theorem E_left_T2 {T : Nat} (hT : 24 ≤ T) {s : Cx} (hre1 : R.Le (R.ofQ (-q13e)) s.re)
    (hre2 : R.Le s.re (R.ofQ (-invSucc 15))) (him1 : R.Le (R.ofQ (mq T + -mq 4)) s.im)
    (him2 : R.Le s.im (R.ofQ (mq T + mq 4))) {N0' K' j' : Nat} (a : Apart0 (s + -ofR (R.ofQ 1)))
    (hD : DBound (fun m => emterm s (N0' + 1 + m)) K' j') :
    R.Le (norm ((s + -ofR (R.ofQ 1)) * zetaE N0' s a hD)) (R.ofQ (mq (XL2 T))) := by
  have hT8 : 8 ≤ T := by omega
  let z : Cx := ⟨s.re * R.ofQ (invSucc 1), s.im * R.ofQ (invSucc 1)⟩
  have hx1 : R.Le (R.ofQ (-q13s)) z.re := hlf_lo hre1 (by
    unfold Q.Le q13s q13e invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; decide)
  have hx2 : R.Le z.re (R.ofQ (-invSucc 31)) := hlf_hi hre2 (by
    unfold Q.Le invSucc; simp only [mul_num, mul_den, neg_num, neg_den]; decide)
  have hy1 : R.Le (R.ofQ (mq T * invSucc 1 + -mq 2)) z.im := hlf_lo him1 (by
    unfold Q.Le invSucc mq ofInt; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; omega)
  have hy2 : R.Le z.im (R.ofQ (mq T * invSucc 1 + mq 2)) := hlf_hi him2 (by
    unfold Q.Le invSucc mq ofInt; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; omega)
  have ylo := hy1
  have yhi := hy2
  have hzE : Ew (T + 4) 0 (T + 8) (2 * T + 12) 0 19 z :=
    EwT hT8 (R.le_trans (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) hx1) (R.le_trans hx2 (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega))) (R.le_trans (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) hy1)
      (R.le_trans hy2 (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)))
  have hH := H_zero (N0 := 2 * T + 12) (Nat.le_refl _) (xL := xLq) (yL := yLq T) (yH := yHq T) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
    (fun p h1 h2 h3 h4 => EwT hT8 h1 h2 h3 h4) (fun p h1 h2 h3 h4 => FDT hT8 h1 h2 h3 h4)
    (R.le_trans (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) hx1) (R.le_trans hx2 (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega))) (R.le_trans (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) hy1)
    (R.le_trans hy2 (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega))) hzE
  -- `u = 1/2 − z`
  have ur1 : R.Le (R.ofQ (invSucc 1 + invSucc 31)) (hf + -z).re := le_cneg (c := invSucc 1) hx2 (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
  have ur2 : R.Le (hf + -z).re (R.ofQ (invSucc 1 + q13s)) := cneg_le (c := invSucc 1) hx1 (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
  have ui1 : R.Le (R.ofQ (-(mq T * invSucc 1 + mq 2))) (hf + -z).im := le_cneg (c := 0) hy2 (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
  have ui2 : R.Le (hf + -z).im (R.ofQ (-(mq T * invSucc 1 + -mq 2))) := cneg_le (c := 0) hy1 (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
  have ehf : Eqv ((hf + -z) + -hf) (ofR (R.ofQ 0) + -z) :=
    ⟨RE.eqv [z.re] (e1 := .add (.add (.const (invSucc 1)) (.neg (.var 0))) (.neg (.const (invSucc 1))))
      (e2 := .add (.const 0) (.neg (.var 0))) fun v => by qringc,
     RE.eqv [z.im] (e1 := .add (.add (.const 0) (.neg (.var 0))) (.neg (.const 0)))
      (e2 := .add (.const 0) (.neg (.var 0))) fun v => by qringc⟩
  have nu : R.Le (norm (hf + -z)) (R.ofQ (mq (HhT T))) := normI ur1 ur2 ui1 ui2 (e := 2) (f := mq T * invSucc 1 + mq 2) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
  have nuh : R.Le (norm ((hf + -z) + -hf)) (R.ofQ (mq (HhT T))) :=
    R.le_of_eqv_of_le (norm_respects ehf) (normI (le_cneg (c := 0) hx2 (b := invSucc 31) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega))
      (cneg_le (c := 0) hx1 (b := q13s) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) (le_cneg (c := 0) hy2 (b := -(mq T * invSucc 1 + mq 2)) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) (cneg_le (c := 0) hy1 (b := -(mq T * invSucc 1 + -mq 2)) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) (e := 1) (f := mq T * invSucc 1 + mq 2) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega))
  have nz : R.Le (R.ofQ (invSucc 0)) (norm ((hf + -z) + -hf)) := by
    refine R.le_of_le_of_eqv ?_ (R.eqv_symm (norm_respects ehf))
    refine R.le_trans (R.le_trans (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) hy1) (R.le_trans (R.le_of_eqv (RE.eqv [z.im] (e1 := .var 0)
      (e2 := .neg (.add (.const 0) (.neg (.var 0)))) fun v => by qringc)) (R.le_trans (neg_le_absT _) (norm_ge_im _)))
  have hF : FD 1 (T + 4) 0 (hf + -z) :=
    ⟨R.le_trans (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) ur1, R.le_trans nu (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)), nz⟩
  have hz0 : R.Le z.re (R.ofQ 0) := R.le_trans hx2 (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega))
  have hu : R.Le (R.ofQ (invSucc (2 * 0 + 1))) (hf + -z).re := R.le_trans (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) ur1
  have vr1 : R.Le (R.ofQ (-q13s + mq 3)) (shN 3 z).re := le_addc hx1 (Q.le_refl _)
  have vr2 : R.Le (shN 3 z).re (R.ofQ (-invSucc 31 + mq 3)) := addc_le hx2 (Q.le_refl _)
  have vi1 : R.Le (R.ofQ (mq T * invSucc 1 + -mq 2 + 0)) (shN 3 z).im := le_addc hy1 (Q.le_refl _)
  have vi2 : R.Le (shN 3 z).im (R.ofQ (mq T * invSucc 1 + mq 2 + 0)) := addc_le hy2 (Q.le_refl _)
  have hv : R.Le (R.ofQ (invSucc (2 * 0 + 1))) (shN 3 z).re := R.le_trans (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) vr1
  have hSu : R.Le (norm (hf + -z)) (R.ofQ (mq (T + 8))) := R.le_trans nu (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega))
  have hSv : R.Le (norm (shN 3 z)) (R.ofQ (mq (T + 8))) :=
    normI vr1 vr2 vi1 vi2 (e := 3) (f := mq T * invSucc 1 + mq 2) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
  have hSur : R.Le (norm (ofR (hf + -z).re)) (R.ofQ (mq (T + 8))) := normR ur1 ur2 (e := 2) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
  have hSvr : R.Le (norm (ofR (shN 3 z).re)) (R.ofQ (mq (T + 8))) := normR vr1 vr2 (e := 3) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
  have hSa2 : R.Le (norm (ofR (hf + -z).re)) (R.ofQ (mq 2)) := normR ur1 ur2 (e := 2) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
  have h1 : R.Le (hf + -z).re (shN 3 z).re := R.le_trans ur2 (R.le_trans (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) vr1)
  have hzh : ZHalf 15 ((hf + -z) + (hf + -z)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 15)))
      (e2 := .add (.const (invSucc 1 + invSucc 31)) (.const (invSucc 1 + invSucc 31))) fun v => by
        simp only [RE.ev, Q.Eqv, invSucc, add_num, add_den, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; decide)) (R.add_le_add ur1 ur1)
  have hv3 : R.Le (R.ofQ (invSucc 3)) (shN 3 z).re := R.le_trans (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) vr1
  have hH0 : Q.Le 0 (mq (HhT T)) := ofInt_nonneg _
  have hBQ : R.Le (norm (((z + ofR (R.ofQ 1)) + ofR (R.ofQ 1)) * (z + ofR (R.ofQ 1)))) (R.ofQ (mq (HhT T * HhT T))) := by
    have nA : R.Le (norm ((z + ofR (R.ofQ 1)) + ofR (R.ofQ 1))) (R.ofQ (mq (HhT T))) :=
      normI (le_addc (le_addc hx1 (Q.le_refl _)) (Q.le_refl _)) (addc_le (addc_le hx2 (Q.le_refl _)) (Q.le_refl _))
        (le_addc (le_addc hy1 (Q.le_refl _)) (Q.le_refl _)) (addc_le (addc_le hy2 (Q.le_refl _)) (Q.le_refl _))
        (e := 2) (f := mq T * invSucc 1 + mq 2) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
    have nB : R.Le (norm (z + ofR (R.ofQ 1))) (R.ofQ (mq (HhT T))) :=
      normI (le_addc hx1 (Q.le_refl _)) (addc_le hx2 (Q.le_refl _)) (le_addc hy1 (Q.le_refl _))
        (addc_le hy2 (Q.le_refl _)) (e := 1) (f := mq T * invSucc 1 + mq 2) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
    exact R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 nA nB (R.ofQ_le hH0) (norm_nonneg _))
      (R.le_of_eqv (mqT_mul _ _)))
  have hBA : R.Le (norm (ofR (R.ofQ 2) * ((hf + -z) * ((hf + -z) + -hf)))) (R.ofQ (mq (2 * (HhT T * HhT T)))) := by
    have n2 : R.Le (norm (ofR (R.ofQ 2))) (R.ofQ (mq 2)) := normR (R.le_refl _) (R.le_refl _) (e := 2) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 n2 (R.le_trans (norm_mul_le _ _)
      (rmul_le2 nu nuh (R.ofQ_le hH0) (norm_nonneg _))) (R.ofQ_le (ofInt_nonneg 2)) (norm_nonneg _))
      (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) (mqT_mul _ _)) (mqT_mul _ _))))
  have hB1 : 1 ≤ HhT T * HhT T := Nat.mul_le_mul (by show 1 ≤ T / 2 + 5; omega) (by show 1 ≤ T / 2 + 5; omega)
  have hSc : R.Le (norm (⟨(hf + -z).re, z.im⟩ : Cx)) (R.ofQ (mq (T + 8))) :=
    normI ur1 ur2 hy1 hy2 (e := 2) (f := mq T * invSucc 1 + mq 2) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega) (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)
  have eδ : R.Eqv ((shN 3 z).re + -(hf + -z).re) (z.re + z.re + R.ofQ (mq 5 * invSucc 1)) :=
    RE.eqv [z.re] (e1 := .add (.add (.var 0) (.const (mq 3))) (.neg (.add (.const (invSucc 1)) (.neg (.var 0)))))
      (e2 := .add (.add (.var 0) (.var 0)) (.const (mq 5 * invSucc 1))) fun v => by qrh2
  have hδ1 : R.Le (R.ofQ dloF) ((shN 3 z).re + -(hf + -z).re) :=
    R.le_trans (R.ofQ_le (show Q.Le dloF (-q13s + -q13s + mq 5 * invSucc 1) by
      unfold dloF q13s; simp only [Q.Le, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num, neg_den]; decide))
      (R.le_trans (R.le_of_eqv (ofq_add _ _)) (R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (ofq_add _ _))
        (R.add_le_add hx1 hx1)) (R.le_refl _)) (R.le_of_eqv (R.eqv_symm eδ))))
  have hδ2 : R.Le ((shN 3 z).re + -(hf + -z).re) (R.ofQ dhiF) :=
    R.le_trans (R.le_of_eqv eδ) (R.le_trans (R.add_le_add (R.le_trans (R.add_le_add hx2 hx2)
      (R.le_of_eqv (R.eqv_symm (ofq_add _ _)))) (R.le_refl _)) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofq_add _ _)))
      (R.ofQ_le (show Q.Le (-invSucc 31 + -invSucc 31 + mq 5 * invSucc 1) dhiF by
        unfold dhiF; simp only [Q.Le, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num, neg_den]; decide))))
  have hY : R.Le (R.ofQ (mq (T / 2 - 3 + 1))) z.im := R.le_trans (R.ofQ_le (by
      simp only [Q.Le, xLq, yLq, yHq, q13s, q13e, invSucc, mq, ofInt, add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
      all_goals push_cast
      all_goals omega)) hy1
  have hrat := fe_gam_ratio (Y' := T / 2 - 3) (Sh := T + 8) hzE hF hu hv hY hSu hSc hSur hSv hδ1 hδ2
    (by unfold dloF; simp only [Q.Le, invSucc, mq, ofInt, mul_num, mul_den]; decide)
  have core2 := E_left_core2 (N0 := 2 * T + 12) (Nat.le_refl _) (jf := 1) (Sf := T + 4) (kf := 0)
    (BQ := HhT T * HhT T) (BA := 2 * (HhT T * HhT T)) (Sh := T + 8) hzE hH hF hz0 hu hSv hzh hv3 hBQ hBA
    (R.exp_nonneg _) hrat
  have core := fe_T_conv hT core2
  have ezs : Eqv (z + z) s :=
    ⟨RE.eqv [s.re] (e1 := .add (.mul (.var 0) (.const (invSucc 1))) (.mul (.var 0) (.const (invSucc 1))))
      (e2 := .var 0) fun v => by unfold invSucc; qringc,
     RE.eqv [s.im] (e1 := .add (.mul (.var 0) (.const (invSucc 1))) (.mul (.var 0) (.const (invSucc 1))))
      (e2 := .var 0) fun v => by unfold invSucc; qringc⟩
  have hsER : ER (2 * T + 12) 0 19 s := ER_close hzE.2.2 (R.le_of_eqv_of_le
    (norm_respects (add_respects (eqv_refl s) (neg_respects ezs))) (norm_self_sub s))
  have e1 := EzE_resp (N0 := 2 * T + 12) (Nat.le_refl _) (ER_close hzE.2.2 (norm_self_sub _)) hsER ezs
  have key : Eqv ((s + -ofR (R.ofQ 1)) * zetaE N0' s a hD) (EzE (2 * T + 12) (2 * T + 12) 0 19 (Nat.le_refl _) s hsER) := by
    unfold EzE
    refine mul_respects (eqv_refl _) (eqv_trans (zetaE_acongr a ⟨0, hsER.2.1⟩ hD) ?_)
    rcases Nat.le_total N0' (2 * T + 12) with h | h
    · exact zetaE_indep h _ _ _
    · exact eqv_symm (zetaE_indep h _ _ _)
  exact R.le_of_eqv_of_le (norm_respects (eqv_trans key (eqv_symm e1))) core

end Cx

end TDLean.Constructive
