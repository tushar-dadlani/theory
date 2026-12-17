/-
  TDLean.Constructive.CxLogChain -- **W387: one disk of the chain: a lower bound for `|G|` that is polynomial in the
  lower bound at the centre**.

  W386 bounded `Re L` by `log(2(K+1)A)` with `K` the apartness rate of the whole disk. Using instead a rate `k₀` at the
  centre only (`Cx.LogHyp.lgS_re_le'`, `Cx.LogHyp.log_bc'`), Borel–Carathéodory gives `‖L(x)‖ ≤ 4(λ+ε)(n+1) + ε`,
  `λ = log(2(k₀+1)A)`, and since `G(c₀) = e^{−L(x)} G(x)`:

    **`|G(x)| ≥ 1/((k₀+1) · 2e · (2(k₀+1)A)^{4(n+1)})`** on the inner disk (`Cx.LogHyp.disk_step`, `Cx.stepK`)

  once `ε(4(n+1)+1) ≤ 1`. The (uncontrolled) rate `K` of the region only enters the construction of `L` and the
  size of `ε`, never the bound: iterating the step along a chain of disks gives lower bounds polynomial in `A`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLogBC
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem lc_r (F0 E Fx I : Cx) : Eqv (F0 * (E * (Fx * I))) ((E * Fx) * (F0 * I)) :=
  ⟨RE.eqv [(F0).re, (F0).im, (E).re, (E).im, (Fx).re, (Fx).im, (I).re, (I).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))))
      (e2 := (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7))))) (.neg (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))))))
      fun v => by qr2,
   RE.eqv [(F0).re, (F0).im, (E).re, (E).im, (Fx).re, (Fx).im, (I).re, (I).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))))
      (e2 := (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6)))) (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))))))
      fun v => by qr2⟩


/-- **The rate after one disk**: `(k+1)·2e·(2(k+1)A)^{4(n+1)} − 1`. -/
abbrev stepK (k A n : Nat) : Nat := (k + 1) * (2 * ((A * (2 * (k + 1))) ^ (4 * (n + 1)) * eN1)) - 1

theorem mq_pow' (a : Nat) : ∀ n, R.Eqv (R.ofQ (mq (a ^ n))) (R.pw (R.ofQ (mq a)) n)
  | 0 => RE.eqv [] (e1 := .const (mq (a ^ 0))) (e2 := .const 1) fun v => by
      simp only [RE.ev, Nat.pow_zero]; unfold Q.Eqv mq ofInt; simp only [show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; try iring
  | n + 1 => R.eqv_trans (RE.eqv [] (e1 := .const (mq (a ^ (n + 1)))) (e2 := .mul (.const (mq (a ^ n))) (.const (mq a)))
      fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Nat.pow_succ]; first | iring | (push_cast; iring))
      (R.mul_respects (mq_pow' a n) (R.eqv_refl _))

theorem exp_lin_le {lam : R} {c : Nat} {e : Q} {X : Nat} (hX : 1 ≤ X) (hl : R.Eqv (R.exp lam) (R.ofQ (mq X)))
    (he0 : Q.Le 0 e) (he : Q.Le e 1) :
    R.Le (R.exp (R.ofQ (mq c) * lam + R.ofQ e)) (R.ofQ (mq (X ^ c * eN1))) := by
  refine R.le_of_eqv_of_le (R.exp_add _ _) (R.le_trans (rmul_le2 (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.pw_exp lam c))
    (R.eqv_trans (R.pw_respects hl c) (R.eqv_symm (mq_pow' X c))))) (R.le_trans (R.exp_mono (R.ofQ_le he)) e_le)
    (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (X ^ c))) (.const (mq eN1)))
      (e2 := .const (mq (X ^ c * eN1))) fun v => by qrlf)))

theorem q_div_step (k Y : Nat) (hY : 1 ≤ Y) : Q.Le (invSucc ((k + 1) * Y - 1) * mq (Y - 1 + 1)) (invSucc k) := by
  have h1 : (k + 1) * Y - 1 + 1 = (k + 1) * Y := by have := Nat.le_mul_of_pos_left Y (show 0 < k + 1 by omega); omega
  have h2 : Y - 1 + 1 = Y := by omega
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; rw [h1, h2]; push_cast; iring_nf; omega

namespace LogHyp

variable (H : LogHyp)

/-- **`e^{Re L(z)} ≤ 2(k₀+1)A`** with a rate `k₀` at the centre. -/
theorem lgS_re_le' {z : Cx} (hz : DB H.c0 H.m z) {A k0 : Nat} (hA : R.Le (norm (H.F z)) (R.ofQ (mq A)))
    (hk0 : R.Le (R.ofQ (invSucc k0)) (norm (H.F H.c0))) :
    R.Le (R.exp (H.lgS hz).re) (R.ofQ (mq (A * (2 * (k0 + 1))))) :=
  R.le_trans (exp_re_le_norm _) (R.le_of_eqv_of_le (norm_respects (eqv_trans (H.exp_lgS hz H.c0_D)
    (mul_respects (eqv_refl _) (inv_resp (eqv_refl (H.F H.c0)) _ ⟨k0, hk0⟩)))) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (rmul_le2 hA (norm_inv_le _ _) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq A)) (.const (mq (2 * (k0 + 1))))) (e2 := .const (mq (A * (2 * (k0 + 1))))) fun v => by qrlf)))))

section
variable {x0 y0 a : Q} (hD : ∀ w, DB H.c0 H.m (sqP x0 y0 a w))

theorem lgT_re_le' {A k0 : Nat} (hA1 : 1 ≤ A) (hA : ∀ w, DB H.c0 H.m w → R.Le (norm (H.F w)) (R.ofQ (mq A)))
    (hk0 : R.Le (R.ofQ (invSucc k0)) (norm (H.F H.c0))) (w : Cx) :
    R.Le (H.lgT hD w).re (R.lnat (A * (2 * (k0 + 1)) - 1)) := by
  refine R.le_of_exp_le (R.le_trans (H.lgS_re_le' (hD w) (hA _ (hD w)) hk0) (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.exp_lnat _)
    (R.ofQ_eqv ?_)))))
  rw [show A * (2 * (k0 + 1)) - 1 + 1 = A * (2 * (k0 + 1)) by
    have : 1 ≤ A * (2 * (k0 + 1)) := Nat.le_trans hA1 (Nat.le_mul_of_pos_right _ (by omega))
    omega]
  exact Q.eqv_refl _

/-- Borel–Carathéodory with the rate `k₀` at the centre. -/
theorem log_bc' (hc : H.c0 = ctr x0 y0) (ha : Q.Le 0 a)
    {mT mB Kt n A BG k0 : Nat}
    (hin : ∀ w, DB H.c0 mT w → DB H.c0 H.m w ∧ R.Le (norm (w + -ctr x0 y0)) (R.ofQ a))
    (G' : Cx → Cx) (hG'e : ∀ {a b : Cx}, Eqv a b → Eqv (G' a) (G' b)) {ωF : Nat → Nat}
    (hder : HasDerivOnD (DB H.c0 H.m) (fun z _ => H.F z) (fun z _ => G' z) ωF)
    (hG' : ∀ w, DB H.c0 H.m w → R.Le (norm (G' w)) (R.ofQ (mq BG)))
    (hA1 : 1 ≤ A) (hA : ∀ w, DB H.c0 H.m w → R.Le (norm (H.F w)) (R.ofQ (mq A)))
    (hk0 : R.Le (R.ofQ (invSucc k0)) (norm (H.F H.c0)))
    {R0 θ : Q} (hR00 : Q.Le 0 R0) (hR0 : Q.Le (mq 2 * R0) (invSucc (4 * mT + 3))) (hθ0 : Q.Le 0 θ)
    (hθ : R.Le (R.ofQ θ + R.ofQ (invSucc n)) (R.ofQ 1)) (hθ1 : Q.Le θ 1) (hK : 2 * Kt < 2 ^ mB)
    {x : Cx} (hx : R.Le (norm (x + -H.c0)) (R.ofQ θ * R.ofQ R0)) :
    R.Le (norm (H.lgT hD x))
      (R.ofQ (mq 4) * (R.lnat (A * (2 * (k0 + 1)) - 1) + R.ofQ ((cR mT (H.LamL * 4) (Kt + 1) + cR mT (H.LamL * 4) (Kt + 1)) +
        (cR mT (H.LamL * 4) (Kt + 1) + cR mT (H.LamL * 4) (Kt + 1)))) * R.ofQ (mq (n + 1)) +
        R.ofQ ((cR mT (H.LamL * 4) (Kt + 1) + cR mT (H.LamL * 4) (Kt + 1)) +
          (cR mT (H.LamL * 4) (Kt + 1) + cR mT (H.LamL * 4) (Kt + 1)))) := by
  have h0 : Eqv (H.lgT hD H.c0) (ofR (R.ofQ 0)) := by
    have hcc : R.Le (norm (H.c0 + -ctr x0 y0)) (R.ofQ a) := by
      rw [hc]; exact R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le ha)
    exact eqv_trans (H.lgT_eq hD hc ha H.c0_D hcc) H.lgS_c0
  exact holo_bc (m := mT) (mB := mB) (K := Kt) (n := n) (z0 := H.c0) (F := H.lgT hD) (F' := H.lgTD hD G')
    (BF := H.LamL * 4) (BF' := BG * (2 * (H.K + 1))) (BS := H.LamL * 4) (ωu := fun k => H.LamL * (k + 1))
    (H.lgT_hasDeriv hD hc ha hin G' hG'e hder) (fun h => H.lgT_resp hD h) (fun h => H.lgTD_resp hD hG'e h)
    (fun w _ => H.lgT_bd hD w) (fun w _ => H.lgTD_bd hD hG' w)
    (fun k z w _ _ hzw => R.le_trans (H.lgT_lip hD z w) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hzw)
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq H.LamL)) (.const (invSucc (H.LamL * (k + 1)))))
        (e2 := .const (mq H.LamL * invSucc (H.LamL * (k + 1)))) fun _ => Q.eqv_refl _)) (R.ofQ_le (q_lipk _ _)))))
    (fun w _ => H.lgT_bd hD w) h0 hR00 hR0 hθ0 hθ hθ1 (R.lnat_nonneg _) (fun w _ => H.lgT_re_le' hD hA1 hA hk0 w) hK hx

include hD in
/-- **One disk of the chain**: `|G(c₀)| ≥ 1/(k₀+1)` gives `|G(x)| ≥ 1/(stepK k₀ A n + 1)` on the inner disk. -/
theorem disk_step (hc : H.c0 = ctr x0 y0) (ha : Q.Le 0 a)
    {mT mB Kt n A BG k0 : Nat}
    (hin : ∀ w, DB H.c0 mT w → DB H.c0 H.m w ∧ R.Le (norm (w + -ctr x0 y0)) (R.ofQ a))
    (G' : Cx → Cx) (hG'e : ∀ {a b : Cx}, Eqv a b → Eqv (G' a) (G' b)) {ωF : Nat → Nat}
    (hder : HasDerivOnD (DB H.c0 H.m) (fun z _ => H.F z) (fun z _ => G' z) ωF)
    (hG' : ∀ w, DB H.c0 H.m w → R.Le (norm (G' w)) (R.ofQ (mq BG)))
    (hA1 : 1 ≤ A) (hA : ∀ w, DB H.c0 H.m w → R.Le (norm (H.F w)) (R.ofQ (mq A)))
    (hk0 : R.Le (R.ofQ (invSucc k0)) (norm (H.F H.c0)))
    {R0 θ : Q} (hR00 : Q.Le 0 R0) (hR0 : Q.Le (mq 2 * R0) (invSucc (4 * mT + 3))) (hθ0 : Q.Le 0 θ)
    (hθ : R.Le (R.ofQ θ + R.ofQ (invSucc n)) (R.ofQ 1)) (hθ1 : Q.Le θ 1) (hK : 2 * Kt < 2 ^ mB)
    (hε : Q.Le (((cR mT (H.LamL * 4) (Kt + 1) + cR mT (H.LamL * 4) (Kt + 1)) +
        (cR mT (H.LamL * 4) (Kt + 1) + cR mT (H.LamL * 4) (Kt + 1))) * mq (4 * (n + 1) + 1)) 1)
    {x : Cx} (hx : R.Le (norm (x + -H.c0)) (R.ofQ θ * R.ofQ R0)) (hxD : DB H.c0 H.m x)
    (hxa : R.Le (norm (x + -ctr x0 y0)) (R.ofQ a)) :
    R.Le (R.ofQ (invSucc (stepK k0 A n))) (norm (H.F x)) := by
  have b := H.log_bc' hD hc ha hin G' hG'e hder hG' hA1 hA hk0 hR00 hR0 hθ0 hθ hθ1 hK hx
  have hL := R.le_of_eqv_of_le (norm_respects (eqv_symm (H.lgT_eq hD hc ha hxD hxa))) b
  generalize hε' : (cR mT (H.LamL * 4) (Kt + 1) + cR mT (H.LamL * 4) (Kt + 1)) +
    (cR mT (H.LamL * 4) (Kt + 1) + cR mT (H.LamL * 4) (Kt + 1)) = ε at hL hε
  have hε0 : Q.Le 0 ε := by
    rw [← hε']
    exact Q.add_nonneg (Q.add_nonneg (cR_nonneg _ _ _) (cR_nonneg _ _ _)) (Q.add_nonneg (cR_nonneg _ _ _) (cR_nonneg _ _ _))
  have hX1 : 1 ≤ A * (2 * (k0 + 1)) := Nat.le_trans hA1 (Nat.le_mul_of_pos_right _ (by omega))
  have hlam : R.Eqv (R.exp (R.lnat (A * (2 * (k0 + 1)) - 1))) (R.ofQ (mq (A * (2 * (k0 + 1))))) := by
    refine R.eqv_trans (R.exp_lnat _) (R.ofQ_eqv ?_)
    rw [show A * (2 * (k0 + 1)) - 1 + 1 = A * (2 * (k0 + 1)) by omega]; exact Q.eqv_refl _
  have hM : R.Le (R.exp (norm (H.lgS hxD))) (R.ofQ (mq ((A * (2 * (k0 + 1))) ^ (4 * (n + 1)) * eN1))) := by
    refine R.le_trans (R.exp_mono (R.le_trans hL (R.le_of_eqv (RE.eqv [R.lnat (A * (2 * (k0 + 1)) - 1)]
      (e1 := .add (.mul (.mul (.const (mq 4)) (.add (.var 0) (.const ε))) (.const (mq (n + 1)))) (.const ε))
      (e2 := .add (.mul (.const (mq (4 * (n + 1)))) (.var 0)) (.const (ε * mq (4 * (n + 1) + 1)))) fun v => by qrlf))))
      (exp_lin_le hX1 hlam (Q.mul_nonneg hε0 (ofInt_nonneg _)) hε)
  have eF : Eqv (H.F H.c0) (exp (-H.lgS hxD) * H.F x) :=
    eqv_trans (eqv_symm (lf_one _)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (eqv_trans (mul_comm' _ _) (exp_mul_exp_neg' _))))
      (eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (H.exp_lgS hxD H.c0_D)))
        (eqv_trans (lc_r _ _ _ _) (eqv_trans (mul_respects (eqv_refl _) (mul_inv _ _)) (lf_one _)))))
  have hE : R.Le (norm (exp (-H.lgS hxD))) (R.ofQ (mq (2 * ((A * (2 * (k0 + 1))) ^ (4 * (n + 1)) * eN1)))) := by
    refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_trans (R.exp_mono (R.le_trans (R.neg_le_abs _) (abs_re_le _))) hM)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq 2)) (.const (mq ((A * (2 * (k0 + 1))) ^ (4 * (n + 1)) * eN1))))
        (e2 := .const (mq (2 * ((A * (2 * (k0 + 1))) ^ (4 * (n + 1)) * eN1)))) fun v => by qrlf)))
  have hY1 : 1 ≤ 2 * ((A * (2 * (k0 + 1))) ^ (4 * (n + 1)) * eN1) := by
    have e2 := eN1_ge2
    have p1 : 1 ≤ (A * (2 * (k0 + 1))) ^ (4 * (n + 1)) := Nat.one_le_pow _ _ hX1
    have p2 : 1 * 1 ≤ (A * (2 * (k0 + 1))) ^ (4 * (n + 1)) * eN1 := Nat.mul_le_mul p1 (by omega)
    omega
  have h2 : R.Le (R.ofQ (invSucc k0)) (R.ofQ (mq (2 * ((A * (2 * (k0 + 1))) ^ (4 * (n + 1)) * eN1) - 1 + 1)) * norm (H.F x)) := by
    rw [show 2 * ((A * (2 * (k0 + 1))) ^ (4 * (n + 1)) * eN1) - 1 + 1 = 2 * ((A * (2 * (k0 + 1))) ^ (4 * (n + 1)) * eN1) by omega]
    exact R.le_trans hk0 (R.le_of_eqv_of_le (norm_respects eF) (R.le_trans (norm_mul_le _ _)
      (R.mul_le_mul_nonneg hE (norm_nonneg _))))
  exact div_out1 h2 (q_div_step _ _ hY1)

end

end LogHyp

end Cx

end TDLean.Constructive
