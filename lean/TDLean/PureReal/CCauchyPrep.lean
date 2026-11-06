/-
  TDLean.PureReal.CCauchyPrep -- **H15: preparations for the Cauchy integral formula, with no axioms at all** (the parts of
  `TDLean.Constructive.CxCauchyPrep` the RH chain uses; `R.integral_abs_le_q` is in `IntegralAdd`).

  * `n1 (∫₀¹ g) ≤ 2c` for a rational bound `c` (`C.int01_bound_q`).
  * **A derivative with a uniform modulus makes the function Lipschitz at small scales** (`C.deriv_lip`), uniformly
    continuous (`C.deriv_ucF`), **and the derivative uniformly continuous** (`C.deriv_uc`): comparing the two
    difference quotients at `z` and `w` with the same small real increment `h`, `(F'(z) − F'(w)) h` is small against
    `|h|`.

  Guards: `TDLean/Audit/PureRealWave53.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CUC

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def ducL : CE := .mul (.add (.var 4) (.neg (.var 5))) (.var 6)
def ducR : CE := .add (.add (.add (.neg (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 4) (.var 6)))))
    (.add (.add (.var 2) (.neg (.var 3))) (.neg (.mul (.var 5) (.var 6))))) (.add (.var 0) (.neg (.var 2))))
  (.neg (.add (.var 1) (.neg (.var 3))))

theorem duc_alg (Fzh Fz Fwh Fw Dz Dw h : C) :
    Eqv ((Dz + -Dw) * h) (((-(Fzh + -Fz + -(Dz * h)) + (Fwh + -Fw + -(Dw * h))) + (Fzh + -Fwh)) + -(Fz + -Fw)) := by
  have e : Eqv (ducL.toC [Fzh, Fz, Fwh, Fw, Dz, Dw, h]) (ducR.toC [Fzh, Fz, Fwh, Fw, Dz, Dw, h]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem diff_alg' (A1 A0 g H : C) : Eqv (A1 + -A0) ((A1 + -A0 + -(g * H)) + g * H) := diff_eqv A1 A0 g H

theorem shift_sub (z w h : C) : Eqv ((z + h) + -(w + h)) (z + -w) :=
  eqv_trans (add2_alg _ _ _ _) (eqv_trans (add_respects (eqv_refl _) (sub_self_zero _)) (neg0_alg' _))
where
  neg0_alg' (A : C) : Eqv (A + ofR (R.ofQ 0)) A := by
    have e : Eqv ((CE.add (.var 0) (.ofQ 0)).toC [A]) ((CE.var 0).toC [A]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
    exact e

/-- **`n1 (∫₀¹ g) ≤ 2c`** for `n1 g ≤ c` on `[−1, 1]`, `c` rational. -/
theorem int01_bound_q {g : R → C} {ω : Nat → Nat} (hg : UC01 g ω) {c : Q} (hc : Q.Le 0 c)
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (qn 1)) → R.Le (n1 (g y)) (R.ofQ c)) : R.Le (n1 (int01 g hg)) (R.ofQ (c + c)) := by
  have e1 := R.integral_abs_le_q hc (reUC hg) (fun y hy => R.le_trans (abs_re_le _) (hB y hy)) q_abs0 q_abs1
  have e2 := R.integral_abs_le_q hc (imUC hg) (fun y hy => R.le_trans (abs_im_le _) (hB y hy)) q_abs0 q_abs1
  have ha : Q.Eqv (Q.abs (1 - 0)) 1 := by decide
  exact R.le_trans (R.add_le_add e1 e2) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_of_eqv
    (Q.add_respects (Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) ha) (by generalize c = x; pring))
      (Q.eqv_trans' (Q.mul_respects (Q.eqv_refl' _) ha) (by generalize c = x; pring))))))

/-! ### Derivatives with a uniform modulus -/

/-- **Lipschitz at small scales**: `n1 (F a − F b) ≤ (B+1) n1 (a − b)` for `n1 (a − b) ≤ 1/(ω 0 + 1)`. -/
theorem deriv_lip {D : C → Prop} (hDe : ∀ {a b : C}, Eqv a b → D a → D b) {F F' : C → C}
    {ω : Nat → Nat} {B : Nat} (hF : HasDerivOnD D (fun z _ => F z) (fun z _ => F' z) ω)
    (hB : ∀ z, D z → R.Le (n1 (F' z)) (R.ofQ (qn B))) (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) {a b : C}
    (ha : D a) (hb : D b) (hab : R.Le (n1 (a + -b)) (R.ofQ (invSucc (ω 0)))) :
    R.Le (n1 (F a + -F b)) (R.ofQ (qn (B + 1)) * n1 (a + -b)) := by
  have hsh := shift_eqv a b
  have rem := hF 0 b (a + -b) hb (hDe hsh ha) hab
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects (hFe hsh) (eqv_refl _)) (diff_alg' _ _ (F' b) (a + -b))))
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add rem (n1_mul_le_ofQ (hB b hb))) (R.le_of_eqv ?_)))
  exact RE.eqv [n1 (a + -b)] (e1 := .add (.mul (.const (invSucc 0)) (.var 0)) (.mul (.const (qn B)) (.var 0)))
    (e2 := .mul (.const (qn (B + 1))) (.var 0)) fun v => by
      show Q.Eqv (invSucc 0 * v 0 + qn B * v 0) (qn (B + 1) * v 0)
      generalize v 0 = y; pring

/-- **`F` is uniformly continuous** on `D`, modulus `ω 0 + (B+1)(k+1)`. -/
theorem deriv_ucF {D : C → Prop} (hDe : ∀ {a b : C}, Eqv a b → D a → D b) {F F' : C → C}
    {ω : Nat → Nat} {B : Nat} (hF : HasDerivOnD D (fun z _ => F z) (fun z _ => F' z) ω)
    (hB : ∀ z, D z → R.Le (n1 (F' z)) (R.ofQ (qn B))) (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) :
    ∀ k z w, D z → D w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ω 0 + (B + 1) * (k + 1)))) →
      R.Le (n1 (F z + -F w)) (R.ofQ (invSucc k)) := fun _ _ _ hz hw hzw =>
  R.le_trans (deriv_lip hDe hF hB hFe hz hw (R.le_trans hzw (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _)))))
    (small_mul (R.le_trans hzw (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _)))))

theorem q_small (S n K : Nat) : Q.Le (qn S * invSucc (S * ((n + 1) * (K + 1)))) (invSucc n * invSucc K) := by
  have e : (n + 1) * (K + 1) = n * K + n + K + 1 := by nring
  refine Q.le_trans (Q.ofNat_mul_invSucc_le (m := n * K + n + K) ?_) (Q.le_of_eqv ?_)
  · rw [e]; exact Nat.le_succ _
  · pring

/-- `n1 (A · q) = q · n1 A` for a rational `q ≥ 0`. -/
theorem n1_mul_ofQ {q : Q} (hq : Q.Le 0 q) (A : C) : R.Eqv (n1 (A * ofR (R.ofQ q))) (R.ofQ q * n1 A) :=
  RE.eqv [A.re, A.im]
    (e1 := .add (.abs (.add (.mul (.var 0) (.const q)) (.neg (.mul (.var 1) (.const 0)))))
      (.abs (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const q)))))
    (e2 := .mul (.const q) (.add (.abs (.var 0)) (.abs (.var 1)))) fun v => by
      show Q.Eqv (Q.abs (v 0 * q + -(v 1 * 0)) + Q.abs (v 0 * 0 + v 1 * q)) (q * (Q.abs (v 0) + Q.abs (v 1)))
      have a1 : Q.Eqv (Q.abs (v 0 * q + -(v 1 * 0))) (Q.abs (v 0) * q) :=
        Q.eqv_trans' (Q.abs_respects (show Q.Eqv (v 0 * q + -(v 1 * 0)) (v 0 * q) by
          generalize v 0 = a; generalize v 1 = b; generalize q = c; pring))
          (Q.eqv_trans' (Q.abs_mul _ _) (Q.mul_respects (Q.eqv_refl' _) (Q.abs_of_nonneg hq)))
      have a2 : Q.Eqv (Q.abs (v 0 * 0 + v 1 * q)) (Q.abs (v 1) * q) :=
        Q.eqv_trans' (Q.abs_respects (show Q.Eqv (v 0 * 0 + v 1 * q) (v 1 * q) by
          generalize v 0 = a; generalize v 1 = b; generalize q = c; pring))
          (Q.eqv_trans' (Q.abs_mul _ _) (Q.mul_respects (Q.eqv_refl' _) (Q.abs_of_nonneg hq)))
      refine Q.eqv_trans' (Q.add_respects a1 a2) ?_
      generalize Q.abs (v 0) = x; generalize Q.abs (v 1) = y; generalize q = c; pring

/-- The modulus of `F'`. -/
abbrev ducω (ω : Nat → Nat) (B Mδ : Nat) (k : Nat) : Nat :=
  ω 0 + 2 * (B + 1) * ((ω (3 * k + 2) + Mδ + 1) * (3 * k + 2 + 1))

/-- **The derivative is uniformly continuous** on `DS`, when `DS` sits in `D` with room for small real shifts. -/
theorem deriv_uc {D DS : C → Prop} (hDe : ∀ {a b : C}, Eqv a b → D a → D b) {F F' : C → C}
    {ω : Nat → Nat} {B Mδ : Nat} (hF : HasDerivOnD D (fun z _ => F z) (fun z _ => F' z) ω)
    (hB : ∀ z, D z → R.Le (n1 (F' z)) (R.ofQ (qn B))) (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b))
    (hsub : ∀ z, DS z → D z) (hsh : ∀ z n, DS z → Mδ ≤ n → D (z + ofR (R.ofQ (invSucc n)))) :
    ∀ k z w, DS z → DS w → R.Le (n1 (z + -w)) (R.ofQ (invSucc (ducω ω B Mδ k))) →
      R.Le (n1 (F' z + -F' w)) (R.ofQ (invSucc k)) := by
  intro k z w hz hw hzw
  have hn : Mδ ≤ ω (3 * k + 2) + Mδ := Nat.le_add_left _ _
  have hq0 := Q.invSucc_nonneg (ω (3 * k + 2) + Mδ)
  have hhn : R.Le (n1 (ofR (R.ofQ (invSucc (ω (3 * k + 2) + Mδ))))) (R.ofQ (invSucc (ω (3 * k + 2) + Mδ))) := n1_ofQ_le hq0
  have hhs := R.le_trans hhn (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right (ω (3 * k + 2)) Mδ)))
  have rz := hF _ z _ (hsub z hz) (hsh z _ hz hn) hhs
  have rw := hF _ w _ (hsub w hw) (hsh w _ hw hn) hhs
  have hzw0 := R.le_trans hzw (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _)))
  have hzw1 := R.le_trans hzw (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _)))
  have l1 := deriv_lip hDe hF hB hFe (hsh z _ hz hn) (hsh w _ hw hn) (R.le_of_eqv_of_le (n1_respects (shift_sub z w _)) hzw0)
  have l0 := deriv_lip hDe hF hB hFe (hsub z hz) (hsub w hw) hzw0
  have l1' : R.Le (n1 (F (z + ofR (R.ofQ (invSucc (ω (3 * k + 2) + Mδ)))) + -F (w + ofR (R.ofQ (invSucc (ω (3 * k + 2) + Mδ))))))
      (R.ofQ (qn (B + 1)) * n1 (z + -w)) :=
    R.le_of_le_of_eqv l1 (R.mul_respects (R.eqv_refl _) (n1_respects (shift_sub z w _)))
  have hX := n1_mul_ofQ hq0 (F' z + -F' w)
  have main := R.le_of_eqv_of_le (R.eqv_symm hX) (R.le_of_eqv_of_le (n1_respects (duc_alg _ _ _ _ _ _ _))
    (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_trans (n1_add_le _ _)
      (R.add_le_add (R.le_of_eqv_of_le (n1_neg _) rz) rw)) l1')) (R.le_of_eqv_of_le (n1_neg _) l0))))
  generalize n1 (F' z + -F' w) = X at main ⊢
  generalize n1 (z + -w) = d at main hzw1
  generalize n1 (ofR (R.ofQ (invSucc (ω (3 * k + 2) + Mδ)))) = nh at main hhn
  generalize ω (3 * k + 2) + Mδ = n at main hhn hzw1 hq0
  have hd : R.Le (R.ofQ (qn (2 * (B + 1))) * d) (R.ofQ (invSucc n * invSucc (3 * k + 2))) :=
    R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hzw1) (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _))
      (R.ofQ_le (q_small _ _ _)))
  have m2 : R.Le (R.ofQ (invSucc n) * X)
      (R.ofQ (invSucc n * invSucc (3 * k + 2) + invSucc n * invSucc (3 * k + 2) + invSucc n * invSucc (3 * k + 2))) := by
    refine R.le_trans main (R.le_trans (R.le_of_eqv (RE.eqv [nh, d]
      (e1 := .add (.add (.add (.mul (.const (invSucc (3 * k + 2))) (.var 0)) (.mul (.const (invSucc (3 * k + 2))) (.var 0)))
        (.mul (.const (qn (B + 1))) (.var 1))) (.mul (.const (qn (B + 1))) (.var 1)))
      (e2 := .add (.add (.mul (.const (invSucc (3 * k + 2))) (.var 0)) (.mul (.const (invSucc (3 * k + 2))) (.var 0)))
        (.mul (.const (qn (2 * (B + 1)))) (.var 1))) fun v => by
          show Q.Eqv (invSucc (3 * k + 2) * v 0 + invSucc (3 * k + 2) * v 0 + qn (B + 1) * v 1 + qn (B + 1) * v 1)
            (invSucc (3 * k + 2) * v 0 + invSucc (3 * k + 2) * v 0 + qn (2 * (B + 1)) * v 1)
          generalize v 0 = a; generalize v 1 = b; generalize invSucc (3 * k + 2) = i; pring))
      (R.le_trans (R.add_le_add (R.add_le_add (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) hhn)
        (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg _)) hhn)) hd) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.add (.mul (.const (invSucc (3 * k + 2))) (.const (invSucc n))) (.mul (.const (invSucc (3 * k + 2))) (.const (invSucc n))))
            (.const (invSucc n * invSucc (3 * k + 2))))
          (e2 := .const (invSucc n * invSucc (3 * k + 2) + invSucc n * invSucc (3 * k + 2) + invSucc n * invSucc (3 * k + 2))) fun _ => by
            show Q.Eqv (invSucc (3 * k + 2) * invSucc n + invSucc (3 * k + 2) * invSucc n + invSucc n * invSucc (3 * k + 2))
              (invSucc n * invSucc (3 * k + 2) + invSucc n * invSucc (3 * k + 2) + invSucc n * invSucc (3 * k + 2))
            generalize invSucc n = a; generalize invSucc (3 * k + 2) = b; pring))))
  refine R.le_of_eqv_of_le (RE.eqv [X] (e1 := .var 0) (e2 := .mul (.const (qn (n + 1))) (.mul (.const (invSucc n)) (.var 0))) fun v => by
      show Q.Eqv (v 0) (qn (n + 1) * (invSucc n * v 0))
      generalize v 0 = y; pring)
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) m2) (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv ?_))))
  pring

end C

end TDLean.PureReal
