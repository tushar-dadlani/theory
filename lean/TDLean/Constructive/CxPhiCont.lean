/-
  TDLean.Constructive.CxPhiCont -- `Φ(s) = Σ_p log p · p^{−s}` continued to the line `Re s = 1`,
  away from `s = 1`.

  * **`Φ_C(s) = −ζ_C'(s)/ζ_C(s) − R(s)`** (`Cx.PhiC`) wherever the continuation `ζ_C` is defined,
    apart from `0` (a rate, as data), and `Re s > 1/2` (for `R`, `Cx.Rh`).
  * **`Φ_C = Φ` on `Re s > 1`** (`Cx.PhiC_eq_Phi`): from `(Φ + R) ζ = −ζ'` (path A, or path B via
    `L = Φ + P₂`), `ζ = ζ_C`, `ζ' = ζ_C'` (`Cx.zetaD_eq_zetaCD`) and `R = Rh`.
  * **Near the line** (`Cx.PhiNear`): for `|σ − 1| ≤ ρ(m, T)` and `1/(m+1) ≤ |t| ≤ T`, the explicit
    lower bound `|ζ(σ+it)| ≥ c(m,T)/2` (`Cx.zeta_near_lower`) is the apartness, so `Φ` is
    continued to a neighbourhood of every point `1 + it`, `t ≠ 0`, of the line
    (`Cx.PhiNear_eq_Phi`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaDerivAgree
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem id1_alg (P W : Cx) : Eqv P ((P + W) * ofR (R.ofQ 1) + -W) :=
  ⟨RE.eqv [P.re, P.im, W.re, W.im]
    (e1 := (.var 0))
    (e2 := (.add (.add (.mul (.add (.var 0) (.var 2)) (.const 1)) (.neg (.mul (.add (.var 1) (.var
      3)) (.const 0)))) (.neg (.var 2))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [P.re, P.im, W.re, W.im]
    (e1 := (.var 1))
    (e2 := (.add (.add (.mul (.add (.var 0) (.var 2)) (.const 0)) (.mul (.add (.var 1) (.var 3))
      (.const 1))) (.neg (.var 3))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem negmul_alg (D u : Cx) : Eqv ((-D) * u) (-(D * u)) :=
  ⟨RE.eqv [D.re, D.im, u.re, u.im]
    (e1 := (.add (.mul (.neg (.var 0)) (.var 2)) (.neg (.mul (.neg (.var 1)) (.var 3)))))
    (e2 := (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))))
    fun v => by qring,
  RE.eqv [D.re, D.im, u.re, u.im]
    (e1 := (.add (.mul (.neg (.var 0)) (.var 3)) (.mul (.neg (.var 1)) (.var 2))))
    (e2 := (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))
    fun v => by qring⟩

/-- `R` does not depend on the half-plane parameter. -/
theorem Rh_eqv {j j' : Nat} {s : Cx} (h : RHalf j s) (h' : RHalf j' s) :
    Eqv (Rh j s h) (Rh j' s h') :=
  CauchySeq.lim_eqv _ _ (fun _ => eqv_refl _)

/-- **`Φ_C(s) = −ζ_C'(s)/ζ_C(s) − R(s)`**, given `ζ_C(s)` apart from `0`. -/
def PhiC {j S k j' : Nat} (s : Cx) (hC : CDom j S k s) (hR : RHalf j' s)
    (a : Apart0 (zetaC j S s hC.1.1 hC.1.2 ⟨k, hC.2⟩)) : Cx :=
  -(zetaCD j S k s hC * inv _ a) + -Rh j' s hR

/-- **`Φ_C = Φ` on `Re s > 1`.** -/
theorem PhiC_eq_Phi {j0 j S k j' : Nat} {s : Cx} (hs : ZHalf j0 s) (hC : CDom j S k s)
    (hR : RHalf j' s) (a : Apart0 (zetaC j S s hC.1.1 hC.1.2 ⟨k, hC.2⟩)) :
    Eqv (PhiC s hC hR a) (Phi j0 s hs) := by
  have hPR := Phi_R_zeta hs
  have hZ := zeta_eqv_zetaC hs hC.1.1 hC.1.2 ⟨k, hC.2⟩
  have hu := mul_inv _ a
  have hD := zetaD_eq_zetaCD hs hC
  have hRR : Eqv (Rh j' s hR) (Rs j0 s hs) := eqv_trans (Rh_eqv _ _) (Rh_eq_Rs hs)
  unfold PhiC
  generalize inv (zetaC j S s hC.1.1 hC.1.2 ⟨k, hC.2⟩) a = u at hu ⊢
  generalize zetaC j S s hC.1.1 hC.1.2 ⟨k, hC.2⟩ = ZC at hZ hu
  generalize zetaCD j S k s hC = DC at hD ⊢
  generalize Rh j' s hR = R' at hRR ⊢
  generalize zeta j0 s hs = Z at hPR hZ
  generalize zetaD j0 s hs = D at hPR hD
  generalize Rs j0 s hs = W at hPR hRR
  generalize Phi j0 s hs = P at hPR ⊢
  have e1 : Eqv (Z * u) (ofR (R.ofQ 1)) := eqv_trans (mul_respects hZ (eqv_refl _)) hu
  refine eqv_symm (eqv_trans (id1_alg P W) (add_respects (eqv_trans (mul_respects (eqv_refl _)
    (eqv_symm e1)) (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects hPR
      (eqv_refl _)) (eqv_trans (negmul_alg _ _) (neg_respects (mul_respects hD (eqv_refl _)))))))
    (neg_respects (eqv_symm hRR))))

/-! ## Near the line -/

theorem rhalf_near {t x : R} (hx : R.Le (R.abs (x + -R.ofQ 1)) (R.ofQ (invSucc 7))) :
    RHalf 3 ⟨x, t⟩ := by
  have hnx : R.Le (-R.abs (x + -R.ofQ 1)) (x + -R.ofQ 1) :=
    R.le_of_le_of_eqv (R.neg_le_neg (R.le_of_le_of_eqv (R.le_abs_self' (-(x + -R.ofQ 1)))
      (R.abs_neg_eqv _))) (RE.eqv [x + -R.ofQ 1] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
        fun v => by qring)
  have hlow : R.Le (R.ofQ 1 + -R.ofQ (invSucc 7)) x :=
    R.le_of_le_of_eqv (R.add_le_add (R.le_refl (R.ofQ 1)) (R.le_trans (R.neg_le_neg hx) hnx))
      (RE.eqv [x] (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) (e2 := .var 0)
        fun v => by qring)
  refine R.le_trans (R.le_of_eqv_of_le (RE.eqv []
    (e1 := .add (.const (invSucc 1)) (.const (invSucc 3)))
    (e2 := .const (invSucc 1 + invSucc 3)) fun v => by
      simp only [RE.ev]; exact Q.eqv_refl _) (R.le_trans (R.ofQ_le
        (show Q.Le (invSucc 1 + invSucc 3) (1 + -invSucc 7) by unfold Q.Le; decide))
      (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + -invSucc 7))
        (e2 := .add (.const 1) (.neg (.const (invSucc 7)))) fun v => by
          simp only [RE.ev]; exact Q.eqv_refl _)))) hlow

theorem lineL_pos (m T : Nat) : 1 ≤ lineL m T := by
  unfold lineL zLip
  have : 1 ≤ 2 * (m + 1) * (2 * (m + 1)) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
    (by omega)
  omega

theorem near_rate (m T : Nat) :
    Q.Le (invSucc (2 * lineX m T + 1)) (invSucc 1 * lineC m T) := by
  unfold lineC
  refine Q.le_trans (show Q.Le (invSucc (2 * lineX m T + 1))
    (invSucc 1 * (mq 1 * invSucc (lineX m T))) by
      unfold Q.Le; simp only [mul_num, mul_den, invSucc, mq, ofInt]; push_cast; omega) ?_
  exact Q.mul_le_mul (invSucc_nonneg 1) (Q.le_refl _) (Q.mul_nonneg (ofInt_nonneg 1)
    (invSucc_nonneg _)) (Q.mul_le_mul (ofInt_nonneg 1) (by
      have := lineL_pos m T
      unfold Q.Le mq ofInt; push_cast; omega) (invSucc_nonneg _) (Q.le_refl _))

/-- `ζ(σ+it)` is apart from `0` near the line, with the explicit rate of `zeta_near_lower`. -/
def apart_near {m T : Nat} {t σ : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (mq T)))
    (hσ : R.Le (R.abs (σ + -R.ofQ 1)) (R.ofQ (nearRho m T))) : Apart0 (zetaNear hm hT hσ) :=
  ⟨2 * lineX m T + 1, R.le_trans (R.ofQ_le (near_rate m T)) (zeta_near_lower hm hT hσ)⟩

/-- **`Φ(σ+it)` near the line**: `|σ − 1| ≤ ρ(m, T)`, `1/(m+1) ≤ |t| ≤ T`. -/
def PhiNear {m T : Nat} {t σ : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (mq T)))
    (hσ : R.Le (R.abs (σ + -R.ofQ 1)) (R.ofQ (nearRho m T))) : Cx :=
  PhiC ⟨σ, t⟩ (near_dom hm hT hσ) (rhalf_near (R.le_trans hσ (R.ofQ_le (nearRho_le m T))))
    (apart_near hm hT hσ)

/-- **`PhiNear = Φ`** where both are defined (`Re s > 1`). -/
theorem PhiNear_eq_Phi {j0 m T : Nat} {t σ : R} (hm : R.Le (R.ofQ (invSucc m)) (R.abs t))
    (hT : R.Le (R.abs t) (R.ofQ (mq T)))
    (hσ : R.Le (R.abs (σ + -R.ofQ 1)) (R.ofQ (nearRho m T))) (hs : ZHalf j0 ⟨σ, t⟩) :
    Eqv (PhiNear hm hT hσ) (Phi j0 ⟨σ, t⟩ hs) :=
  PhiC_eq_Phi hs _ _ _

end Cx

end TDLean.Constructive
