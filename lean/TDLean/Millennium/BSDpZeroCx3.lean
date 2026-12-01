/-
  TDLean.Millennium.BSDpZeroCx3 -- **Birch's twist identity for `E_p : y² = x³ − p²x`, uniform in the odd prime
  `p = q + 1`**, choice-free.

  **`twistP`**: for `t = 4eᵘ/√(32p²) = e^{u − log p − (1/2) log 2}` (`tZp`),
    `Σ_{a<p} χ_p(a) R(t − 4ai/p) = τ_p · e^{lB − log p} · P(u)`,
  where `R` is the Eichler integral of `32a2` in the rotated coordinate (`RZ41`), `P = PZ41 (cP p) (log p)` and
  `τ_p = Σ_{a<p} χ_p(a) e(a/p)`: termwise, `e^{−Λₘ(t − 4ai/p)} = e^{−λₘeᵘ} e((m+1)a/p)` and the Gauss sum
  `Σ_a χ_p(a) e((m+1)a/p) = χ_p(m+1) τ_p` (`gaussP`), with `cP p (m+1) = χ_p(m+1) a_{m+1}(32a2)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41ZeroCx4
import TDLean.Millennium.BSDpZeroCx1
import TDLean.Millennium.BSDpThetaQ3

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSimpArgs false

/-- `t(u) = 4eᵘ/√(32p²) = e^{u − log p − (1/2) log 2}` (`p = q + 1`). -/
abbrev tZp (q : Nat) (u : R) : R := R.exp (u + -R.lnat q + -(R.ofQ (invSucc 1) * R.lnat 1))

/-- `w_a = t − 4ai/p` (`w = −iz`, `z = 4a/p + it`). -/
abbrev waZp (q : Nat) (u : R) (a : Nat) : Cx := ⟨tZp q u, R.ofQ (-(mq (4 * a) * invSucc q))⟩

/-- `Λₘ t(u) = e^{Lb m} e^{u − log p}`. -/
theorem lamT_Zp (q : Nat) (m : Nat) (u : R) :
    R.Eqv (LamZ41 m * tZp q u) (R.exp (Lb m) * R.exp (u + -R.lnat q)) := by
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.exp_add _ _)) (R.eqv_symm (R.eqv_trans
    (R.mul_respects (R.eqv_trans (expLb m) (R.mul_respects explB_Z41d (R.eqv_refl _))) (R.eqv_refl _)) ?_))
  exact RE.eqv [R.pi, R.exp (-(R.ofQ (invSucc 1) * R.lnat 1)), R.exp (u + -R.lnat q)]
    (e1 := .mul (.mul (.mul (.var 0) (.mul (.const (invSucc 1)) (.var 1))) (.const (mq (m + 1)))) (.var 2))
    (e2 := .mul (.mul (.var 0) (.const (mq (m + 1) * invSucc 1))) (.mul (.var 2) (.var 1))) fun v => by qrc

/-- `e^{lB − log p} e^{log p − Lb m} = 1/(m+1)`. -/
theorem coefZp (q : Nat) (m : Nat) :
    R.Eqv (R.exp (lB + -R.lnat q) * R.exp (R.lnat q + -Lb m)) (R.ofQ (invSucc m)) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [lB, R.lnat q, R.lnat m]
    (e1 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.add (.var 0) (.var 2)))))
    (e2 := .neg (.var 2)) fun v => by qrc)) (R.exp_neg_lnat m))

/-- The exponent: `−Λₘ (t − iθ) = −Λₘ t + 2πi (m+1)a/p`. -/
theorem expo_Zp (q m a : Nat) (t : R) :
    Eqv (-(ofR (LamZ41 m)) * (⟨t, R.ofQ (-(mq (4 * a) * invSucc q))⟩ : Cx))
      (-(ofR (LamZ41 m)) * ofR t + c2pi * ofR (R.ofQ (mq ((m + 1) * a) * invSucc q))) :=
  ⟨RE.eqv [R.pi, t]
      (e1 := .add (.mul (.neg (.mul (.var 0) (.const (mq (m + 1) * invSucc 1)))) (.var 1))
        (.neg (.mul (.neg (.const 0)) (.const (-(mq (4 * a) * invSucc q))))))
      (e2 := .add (.add (.mul (.neg (.mul (.var 0) (.const (mq (m + 1) * invSucc 1)))) (.var 1))
        (.neg (.mul (.neg (.const 0)) (.const 0))))
        (.add (.mul (.const 0) (.const (mq ((m + 1) * a) * invSucc q)))
          (.neg (.mul (.mul (.const 2) (.var 0)) (.const 0))))) fun v => by qrc,
   RE.eqv [R.pi, t]
      (e1 := .add (.mul (.neg (.mul (.var 0) (.const (mq (m + 1) * invSucc 1)))) (.const (-(mq (4 * a) * invSucc q))))
        (.mul (.neg (.const 0)) (.var 1)))
      (e2 := .add (.add (.mul (.neg (.mul (.var 0) (.const (mq (m + 1) * invSucc 1)))) (.const 0))
        (.mul (.neg (.const 0)) (.var 1)))
        (.add (.mul (.const 0) (.const 0))
          (.mul (.mul (.const 2) (.var 0)) (.const (mq ((m + 1) * a) * invSucc q))))) fun v => by
        simp only [RE.ev]; generalize v 0 = x; generalize v 1 = y; unfold Q.Eqv mq ofInt invSucc
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul,
          show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; push_cast; ring⟩

/-- `e^{−Λₘ w_a} = e^{−e^{Lb m} e^{u − log p}} e((m+1)a/p)`. -/
theorem expw_Zp (q m a : Nat) (u : R) :
    Eqv (exp (-(ofR (LamZ41 m)) * waZp q u a))
      (exp (-ofR (R.exp (Lb m) * R.exp (u + -R.lnat q))) * eQ q ((m + 1) * a)) :=
  eqv_trans (exp_respects (expo_Zp q m a (tZp q u))) (eqv_trans (exp_add _ _) (mul_respects
    (exp_respects (eqv_trans (negmul_Z41d _ _) (neg_respects (ofR_respects' (lamT_Zp q m u))))) (eqv_refl _)))

theorem chiP_bdZp (p r : Nat) : -1 ≤ chiP p r ∧ chiP p r ≤ 1 := by
  rcases chiP_valsP p r with h | h | h <;> rw [h] <;> exact ⟨by decide, by decide⟩

/-- **One term of the twist**: `Σ_a χ(a) · (m-th term of R at w_a) = τ · e^{lB − log p} · (m-th term of P)`. -/
theorem twist_termZp {q : Nat} (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) (m : Nat) (u : R) :
    Eqv (esum (fun a => ofZ (chiP (q + 1) a) * rtZ41 (CF.aN CF.W32) m (waZp q u a)) (q + 1))
      (tauGc q (chiP (q + 1)) * (ofR (R.exp (lB + -R.lnat q)) *
        (wPZ41 (R.lnat q) m * qB (cP (q + 1)) (u + -R.lnat q) m))) := by
  have e1 : Eqv (esum (fun a => ofZ (chiP (q + 1) a) * rtZ41 (CF.aN CF.W32) m (waZp q u a)) (q + 1))
      (esum (fun a => (ofZ (CF.aN CF.W32 (m + 1)) * ofR (R.ofQ (invSucc m)) *
        exp (-ofR (R.exp (Lb m) * R.exp (u + -R.lnat q)))) * (ofZ (chiP (q + 1) a) * eQ q ((m + 1) * a))) (q + 1)) :=
    esum_respects' fun a _ => eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (expw_Zp q m a u)))
      (term_algZ41d _ _ _ _ _)
  refine eqv_trans e1 (eqv_trans (eqv_symm (mul_esum' _ _ (q + 1))) ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (gaussP hp h3 (m + 1))) ?_
  have hc : Eqv (ofR (R.exp (lB + -R.lnat q)) * wPZ41 (R.lnat q) m) (ofR (R.ofQ (invSucc m))) :=
    eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' (coefZp q m))
  refine eqv_trans (fin_algZ41d _ _ _ _ _ _ _ hc) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (mul_respects (eqv_refl _) ?_)))
  show Eqv _ (ofZ (chiP (q + 1) ((m + 1) % (q + 1)) * CF.aN CF.W32 (m + 1)) * _)
  rw [chiP_modP]
  exact mul_respects (eqv_symm (ofZ_mul _ _)) (eqv_refl _)

/-- **Birch's twist identity**: for `t = 4eᵘ/√(32p²) ≥ 1/(k+1)`,
  `Σ_{a<p} χ_p(a) R(t − 4ai/p) = τ_p · e^{lB − log p} · P(u)`, `P = PZ41 (cP p) (log p)`. -/
theorem twistP {q : Nat} (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) (u : R) (k : Nat)
    (ht : R.Le (R.ofQ (invSucc k)) (tZp q u)) :
    Eqv (esum (fun a => ofZ (chiP (q + 1) a) * RZ41 (CF.aN CF.W32) aN_W32_bd k (waZp q u a)) (q + 1))
      (tauGc q (chiP (q + 1)) * (ofR (R.exp (lB + -R.lnat q)) *
        PZ41 (cP (q + 1)) (cP_bd (Nat.succ_pos q)) (R.lnat q) u)) := by
  have hf : ∀ a, DBound (fun m => ofZ (chiP (q + 1) a) * rtZ41 (CF.aN CF.W32) m (clZ41 k (waZp q u a)))
      (KZ41 256 k) 0 := fun a =>
    dbound_ofZ_mul (z := fun _ => chiP (q + 1) a) (fun _ => chiP_bdZp (q + 1) a) (rtZ41_dbound aN_W32_bd k _)
  have e1 : Eqv (esum (fun a => ofZ (chiP (q + 1) a) * RZ41 (CF.aN CF.W32) aN_W32_bd k (waZp q u a)) (q + 1))
      (esum (fun a => dLim _ (hf a)) (q + 1)) :=
    esum_respects' fun a _ => eqv_symm (dLim_cmul _ (rtZ41_dbound aN_W32_bd k _) (hf a))
  have hP := PZ41_dbound (cP_bd (Nat.succ_pos q)) (R.lnat q) u
  have hCP := DBound_cmul (ofR (R.exp (lB + -R.lnat q))) hP
  have hTCP := DBound_cmul (tauGc q (chiP (q + 1))) hCP
  have e3 : Eqv (tauGc q (chiP (q + 1)) * (ofR (R.exp (lB + -R.lnat q)) *
      PZ41 (cP (q + 1)) (cP_bd (Nat.succ_pos q)) (R.lnat q) u)) (dLim _ hTCP) :=
    eqv_symm (eqv_trans (dLim_cmul _ hCP hTCP) (mul_respects (eqv_refl _) (dLim_cmul _ hP hCP)))
  refine eqv_trans e1 (eqv_trans (esum_dLim hf (q + 1)) (eqv_trans (dLim_congr _ hTCP fun m => ?_) (eqv_symm e3)))
  have hw : ∀ a, Eqv (clZ41 k (waZp q u a)) (waZp q u a) := fun a => clZ41_fix ht
  exact eqv_trans (esum_respects' fun a _ => mul_respects (eqv_refl _) (rtZ41_respects _ m (hw a)))
    (twist_termZp hp h3 m u)

end TDLean.Millennium.BSD.MCx
