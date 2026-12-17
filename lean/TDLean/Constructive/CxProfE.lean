/-
  TDLean.Constructive.CxProfE -- **D3 (Selberg): the ε-weighted universal profile**.

  On the Hardy box, `ψ_L(z) = ψ_T(z)` at real `z` (uniformly continuous, `Cx.psL_uci`; equal to the real
  series `psR`, `Cx.psL_eq`), and `G_L(z) = e^{z/2}ψ_L(z)`.  For `ε = 1/(e+1) ≤ ½` the weighted profile
  `e^{−εz/2}G(z)` splits as `P_ε + R_ε` with
  * **`P_ε = −(1/ε)·(e^{−εz/2}e^{−e^z})′`**, explicit primitive (`Cx.PE`, `Cx.PE_eqv`:
    `P_ε = e^{−εz/2}e^{−e^z}(½ + e^z/ε)`, which tends to `½e^{−εz/2}` at `−∞`);
  * **`|R_ε(z)| ≤ K_ε e^{(1−ε)z/2}` for `z ≤ 0`** and **`|R_ε(z)| ≤ K_ε e^{−z}` for `z ≥ 0`**,
    `K_ε = 4e + 10` (`Cx.Rpf_neg`, `Cx.Rpf_pos`).
  So `R_ε` decays on both sides and its integral is one universal constant (next wave).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiR
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section Prof
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

/-- `ψ(e^z)` at real `z`, from the Hardy box. -/
abbrev psL (z : R) : Cx := psiT A hy0 hcos (ofR z)

include hy0 hcos in
theorem psL_eq {z : R} (hz : R.Le (R.abs z) (R.ofQ (mq A))) : Eqv (psL A hy0 hcos z) (psR A z) :=
  eqv_trans (psiT_eq A hy0 hcos (sBox_ofR A hy0 (abs_box hz).1 (abs_box hz).2))
    (eqv_trans (dLim_congr _ (qt_dbound hz) (fun n => tmC_real n z)) (eqv_symm (psR_eq hz (qt_dbound hz))))

/-- The modulus of `ψ_L`. -/
abbrev ωPL (A C0 : Nat) : Nat → Nat := fun k => (tK2 (bK A C0) (2 * E1 ^ A) * (0 + 2) * (0 + 1) + 0) + (bPs' A C0 + 1) * (k + 1)

theorem nofR_sub (x x' : R) : R.Eqv (norm (ofR x + -ofR x')) (R.abs (x + -x')) :=
  R.eqv_trans (norm_respects ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun _ => by
    simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA⟩) (norm_ofR _)

theorem ofR_box {M : Nat} (hM : M ≤ A) {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (R.abs x) (R.ofQ (mq A)) := R.le_trans hx (mqle hM)

include hy0 hcos in
/-- **`ψ_L` is uniformly continuous on `[−M, M]`, `M ≤ A`.** -/
theorem psL_uci {M : Nat} (hM : M ≤ A) : UCI (psL A hy0 hcos) M (ωPL A C0) := by
  intro k x x' hx hx' hxx
  have bx := ofR_box A hM hx
  have bx' := ofR_box A hM hx'
  exact uc_of_deriv (fun e h => sBox_resp e h) (psiT_hasDeriv A hy0 hcos) (fun z _ => psiT'_bd A hy0 hcos z)
    (fun e => psiT_resp A hy0 hcos e) k _ _ (sBox_ofR A hy0 (abs_box bx).1 (abs_box bx).2)
    (sBox_ofR A hy0 (abs_box bx').1 (abs_box bx').2) (R.le_of_eqv_of_le (nofR_sub x x') hxx)

/-- `G_L(z) = e^{z/2}ψ_L(z)`. -/
abbrev gLp (z : R) : Cx := ofR (R.exp (R.ofQ (invSucc 1) * z)) * psL A hy0 hcos z

include hy0 hcos in
theorem gL_eq {z : R} (hz : R.Le (R.abs z) (R.ofQ (mq A))) : Eqv (gLp A hy0 hcos z) (gzR A z) :=
  mul_respects (eqv_refl _) (psL_eq A hy0 hcos hz)

end Prof

/-! ## The explicit part `P_ε` -/

/-- `ε/2` for `ε = 1/(e+1)`. -/
abbrev hqe (e : Nat) : Q := invSucc e * invSucc 1

/-- `e^{−εz/2}`. -/
abbrev wv (e : Nat) (z : R) : R := R.exp (R.ofQ (-(hqe e)) * z)

/-- `e^{−e^z}`. -/
abbrev tauE (z : R) : R := R.exp (-(R.exp z))

/-- `P_ε` in real form: `e^{−εz/2}e^{−e^z}(½ + e^z/ε)`. -/
abbrev peE (e : Nat) (z : R) : R := wv e z * tauE z * (R.ofQ (invSucc 1) + R.ofQ (mq (e + 1)) * R.exp z)

/-- `−ε/2` as a complex constant. -/
abbrev cEp (e : Nat) : Cx := ofR (R.ofQ (-(hqe e)))

/-- `−1`. -/
abbrev cmOne : Cx := -ofR (R.ofQ 1)

/-- **`P_ε = −(1/ε)·(e^{−εz/2}e^{−e^z})′`.** -/
abbrev PE (e : Nat) (z : R) : Cx :=
  ofR (R.ofQ (-(mq (e + 1)))) * (eE (cEp e) cmOne z * eKdv (cEp e) cmOne (ofR z))

theorem eE_cE_eqv (e : Nat) (z : R) : Eqv (eE (cEp e) cmOne z) (ofR (wv e z * tauE z)) := by
  have h1 : Eqv (eKf (cEp e) cmOne (ofR z)) (ofR (R.ofQ (-(hqe e)) * z + -(R.exp z))) :=
    eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (exp_ofR z)))
      ⟨RE.eqv [z, R.exp z] (e1 := .add (.add (.mul (.const (-(hqe e))) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
          (.add (.mul (.neg (.const 1)) (.var 1)) (.neg (.mul (.neg (.const 0)) (.const 0)))))
        (e2 := .add (.mul (.const (-(hqe e))) (.var 0)) (.neg (.var 1))) fun _ => by simp only [RE.ev]; qeqA,
       RE.eqv [z, R.exp z] (e1 := .add (.add (.mul (.const (-(hqe e))) (.const 0)) (.mul (.const 0) (.var 0)))
          (.add (.mul (.neg (.const 1)) (.const 0)) (.mul (.neg (.const 0)) (.var 1))))
        (e2 := .const 0) fun _ => by simp only [RE.ev]; qeqA⟩
  exact eqv_trans (exp_respects h1) (eqv_trans (exp_ofR _) (ofR_respects' (R.exp_add _ _)))

theorem eKdv_cE_eqv (e : Nat) (z : R) : Eqv (eKdv (cEp e) cmOne (ofR z)) (ofR (R.ofQ (-(hqe e)) + -(R.exp z))) :=
  eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (exp_ofR z)))
    ⟨RE.eqv [R.exp z] (e1 := .add (.add (.mul (.const (-(hqe e))) (.const 1)) (.neg (.mul (.const 0) (.const 0))))
        (.add (.mul (.neg (.const 1)) (.var 0)) (.neg (.mul (.neg (.const 0)) (.const 0)))))
      (e2 := .add (.const (-(hqe e))) (.neg (.var 0))) fun _ => by simp only [RE.ev]; qeqA,
     RE.eqv [R.exp z] (e1 := .add (.add (.mul (.const (-(hqe e))) (.const 0)) (.mul (.const 0) (.const 1)))
        (.add (.mul (.neg (.const 1)) (.const 0)) (.mul (.neg (.const 0)) (.var 0))))
      (e2 := .const 0) fun _ => by simp only [RE.ev]; qeqA⟩

theorem ofR_mul3 (a b c : R) : Eqv (ofR a * (ofR b * ofR c)) (ofR (a * (b * c))) :=
  ⟨RE.eqv [a, b, c] (e1 := .add (.mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.const 0) (.const 0)))))
      (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 2))))))
    (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun _ => by simp only [RE.ev]; qeqA,
   RE.eqv [a, b, c] (e1 := .add (.mul (.var 0) (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 2))))
      (.mul (.const 0) (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.const 0) (.const 0))))))
    (e2 := .const 0) fun _ => by simp only [RE.ev]; qeqA⟩

theorem mq_hq (e : Nat) : Q.Eqv (mq (e + 1) * hqe e) (invSucc 1) := by
  unfold Q.Eqv hqe mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring

/-- **`P_ε = e^{−εz/2}e^{−e^z}(½ + e^z/ε)`.** -/
theorem PE_eqv (e : Nat) (z : R) : Eqv (PE e z) (ofR (peE e z)) := by
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eE_cE_eqv e z) (eKdv_cE_eqv e z)))
    (eqv_trans (ofR_mul3 _ _ _) (ofR_respects' ?_))
  have hm := mq_hq e
  refine RE.eqv [wv e z * tauE z, R.exp z] (e1 := .mul (.const (-(mq (e + 1)))) (.mul (.var 0) (.add (.const (-(hqe e))) (.neg (.var 1)))))
    (e2 := .mul (.var 0) (.add (.const (invSucc 1)) (.mul (.const (mq (e + 1))) (.var 1)))) fun v => ?_
  simp only [RE.ev]
  generalize v 0 = a at *; generalize v 1 = b at *
  -- `−(e+1)·a·(−ε/2 − b) = a(½ + (e+1)b)` using `(e+1)ε/2 = ½`
  refine Q.eqv_trans ?_ (Q.mul_respects (Q.eqv_refl a) (Q.add_respects hm (Q.eqv_refl _)))
  unfold Q.Eqv; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den]; push_cast; iring

/-! ## The remainder `R_ε` -/

/-- **`R_ε(z) = e^{−εz/2}G(z) − P_ε(z)`.** -/
abbrev Rpf (A : Nat) (e : Nat) (z : R) : Cx := ofR (wv e z) * gzR A z + -ofR (peE e z)

/-- `K_ε = 4e + 10`. -/
abbrev Kpf (e : Nat) : Nat := 4 * e + 10

theorem wv_nonneg (e : Nat) (z : R) : R.Le (R.ofQ 0) (wv e z) := R.exp_nonneg _

theorem tau_le_one (z : R) : R.Le (tauE z) (R.ofQ 1) :=
  R.le_trans (R.exp_mono (R.le_trans (R.neg_le_neg (R.exp_nonneg z)) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0))
    (e2 := .const 0) fun _ => by simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA)))) (R.le_of_eqv R.exp_zero)

/-- `1 − e^{−t} ≤ t`. -/
theorem one_sub_tau (z : R) : R.Le (R.ofQ 1 + -(tauE z)) (R.exp z) := by
  have h := R.one_sub_le_exp_neg (R.exp_nonneg z)
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h)) (R.le_of_eqv ?_)
  exact RE.eqv [R.exp z] (e1 := .add (.const 1) (.neg (.add (.const 1) (.neg (.var 0))))) (e2 := .var 0) fun _ => by
    simp only [RE.ev]; qeqA

theorem exp_le_half {z : R} (h0 : R.Le z (R.ofQ 0)) : R.Le (R.exp z) (R.exp (R.ofQ (invSucc 1) * z)) :=
  R.exp_mono (R.le_trans (R.le_of_eqv (RE.eqv [z] (e1 := .var 0) (e2 := .add (.mul (.const (invSucc 1)) (.var 0))
    (.mul (.const (invSucc 1)) (.var 0))) fun _ => by simp only [RE.ev]; qeqA))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) h0))
      (R.le_of_eqv (RE.eqv [z] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.const 0)))
        (e2 := .mul (.const (invSucc 1)) (.var 0)) fun _ => by simp only [RE.ev]; qeqA))))

theorem wv_half (e : Nat) (z : R) :
    R.Eqv (wv e z * R.exp (R.ofQ (invSucc 1) * z)) (R.exp (R.ofQ ((1 + -invSucc e) * invSucc 1) * z)) :=
  R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv [z]
    (e1 := .add (.mul (.const (-(hqe e))) (.var 0)) (.mul (.const (invSucc 1)) (.var 0)))
    (e2 := .mul (.const ((1 + -invSucc e) * invSucc 1)) (.var 0)) fun _ => by simp only [RE.ev]; qeqA))

/-- **`|R_ε(z)| ≤ K_ε e^{(1−ε)z/2}` for `z ≤ 0`.** -/
theorem Rpf_neg {A : Nat} (e : Nat) {z : R} (hz : R.Le (R.abs z) (R.ofQ (mq A))) (h0 : R.Le z (R.ofQ 0)) :
    R.Le (norm (Rpf A e z)) (R.ofQ (mq (Kpf e)) * R.exp (R.ofQ ((1 + -invSucc e) * invSucc 1) * z)) := by
  have hG := gz_neg hz h0
  have hw := wv_nonneg e z
  have hτ0 := R.exp_nonneg (-(R.exp z))
  have hτ1 := tau_le_one z
  have hE := R.exp_nonneg z
  have hEh := exp_le_half h0
  have hh0 := R.exp_nonneg (R.ofQ (invSucc 1) * z)
  -- `R = w(G − ½) + (½w − peE)`, `½w − peE = w(½(1 − τ) − (e+1)τ eᶻ)`
  have e1 : Eqv (Rpf A e z) (ofR (wv e z) * (gzR A z + -ofR (R.ofQ (invSucc 1))) +
      ofR (wv e z * (R.ofQ (invSucc 1) * (R.ofQ 1 + -(tauE z)) + -(R.ofQ (mq (e + 1)) * (tauE z * R.exp z))))) := by
    show Eqv (ofR (wv e z) * gzR A z + -ofR (wv e z * tauE z * (R.ofQ (invSucc 1) + R.ofQ (mq (e + 1)) * R.exp z))) _
    generalize gzR A z = Gz
    exact ⟨RE.eqv [wv e z, tauE z, R.exp z, Gz.re, Gz.im, R.ofQ (mq (e + 1))]
        (e1 := .add (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.const 0) (.var 4))))
          (.neg (.mul (.mul (.var 0) (.var 1)) (.add (.const (invSucc 1)) (.mul (.var 5) (.var 2))))))
        (e2 := .add (.add (.mul (.var 0) (.add (.var 3) (.neg (.const (invSucc 1))))) (.neg (.mul (.const 0) (.add (.var 4) (.neg (.const 0))))))
          (.mul (.var 0) (.add (.mul (.const (invSucc 1)) (.add (.const 1) (.neg (.var 1))))
            (.neg (.mul (.var 5) (.mul (.var 1) (.var 2))))))) fun _ => by simp only [RE.ev]; qeqA,
      RE.eqv [wv e z, Gz.re, Gz.im]
        (e1 := .add (.add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1))) (.neg (.const 0)))
        (e2 := .add (.add (.mul (.var 0) (.add (.var 2) (.neg (.const 0)))) (.mul (.const 0) (.add (.var 1) (.neg (.const (invSucc 1))))))
          (.const 0)) fun _ => by simp only [RE.ev]; qeqA⟩
  -- the real bracket: `|½(1 − τ) − (e+1)τeᶻ| ≤ (e+2)e^{z/2}`
  have hb : R.Le (R.abs (R.ofQ (invSucc 1) * (R.ofQ 1 + -(tauE z)) + -(R.ofQ (mq (e + 1)) * (tauE z * R.exp z))))
      (R.ofQ (mq (e + 2)) * R.exp (R.ofQ (invSucc 1) * z)) := by
    have h1 : R.Le (R.ofQ 0) (R.ofQ 1 + -(tauE z)) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
      (e2 := .add (.const 1) (.neg (.const 1))) fun _ => by simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA)) (R.add_le_add (R.le_refl _) (R.neg_le_neg hτ1))
    have hA1 : R.Le (R.abs (R.ofQ (invSucc 1) * (R.ofQ 1 + -(tauE z)))) (R.ofQ (invSucc 1) * R.exp z) :=
      R.le_of_eqv_of_le (R.abs_of_nonneg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) h1))
        (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (one_sub_tau z))
    have hA2 : R.Le (R.abs (-(R.ofQ (mq (e + 1)) * (tauE z * R.exp z)))) (R.ofQ (mq (e + 1)) * R.exp z) :=
      R.le_of_eqv_of_le (R.eqv_trans (R.abs_neg_eqv _) (R.abs_of_nonneg (R.mul_nonneg (mq_nn _) (R.mul_nonneg hτ0 hE))))
        (R.mul_le_mul_left' (mq_nn _) (R.le_trans (R.mul_le_mul_nonneg hτ1 hE) (R.le_of_eqv (RE.eqv [R.exp z]
          (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA))))
    refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hA1 hA2) (R.le_trans (R.le_of_eqv ?_)
      (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (show Q.Le (invSucc 1 + mq (e + 1)) (mq (e + 2)) by
        unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den]; push_cast; omega)) hE) (R.mul_le_mul_left' (mq_nn _) hEh))))
    exact RE.eqv [R.exp z] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (mq (e + 1))) (.var 0)))
      (e2 := .mul (.const (invSucc 1 + mq (e + 1))) (.var 0)) fun _ => by simp only [RE.ev]; qeqA
  refine R.le_of_eqv_of_le (norm_respects e1) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_of_eqv_of_le (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg hw) (R.eqv_refl _)))
      (R.mul_le_mul_left' hw hG))
    (R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_nonneg
      (R.le_of_eqv (R.abs_of_nonneg hw)) (R.abs_nonneg _)) (R.mul_le_mul_left' hw hb)))) ?_))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_nonneg (mqle (show 5 + (e + 2) ≤ Kpf e by unfold Kpf; omega))
    (R.mul_nonneg hw hh0)) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (wv_half e z))))
  · exact R.eqv_trans (RE.eqv [wv e z, R.exp (R.ofQ (invSucc 1) * z)]
      (e1 := .add (.mul (.var 0) (.mul (.const (mq 5)) (.var 1))) (.mul (.var 0) (.mul (.const (mq (e + 2))) (.var 1))))
      (e2 := .mul (.const (mq (5 + (e + 2)))) (.mul (.var 0) (.var 1))) fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring)
      (R.eqv_refl _)

theorem wv_le_one (e : Nat) {z : R} (h0 : R.Le (R.ofQ 0) z) : R.Le (wv e z) (R.ofQ 1) :=
  R.le_trans (R.exp_mono (R.le_trans (R.le_of_eqv (RE.eqv [z] (e1 := .mul (.const (-(hqe e))) (.var 0))
    (e2 := .neg (.mul (.const (hqe e)) (.var 0))) fun _ => by simp only [RE.ev]; qeqA))
    (R.le_trans (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (by unfold Q.Le hqe invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega)) h0))
      (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by
        simp only [RE.ev]; first | decide | (unfold Q.Eqv; decide) | qeqA))))) (R.le_of_eqv R.exp_zero)

/-- **`|R_ε(z)| ≤ K_ε e^{−z}` for `z ≥ 0`.** -/
theorem Rpf_pos {A : Nat} (e : Nat) {z : R} (hz : R.Le (R.abs z) (R.ofQ (mq A))) (h0 : R.Le (R.ofQ 0) z) :
    R.Le (norm (Rpf A e z)) (R.ofQ (mq (Kpf e)) * R.exp (-z)) := by
  have hG := gz_pos hz h0
  have hw := wv_nonneg e z
  have hw1 := wv_le_one e h0
  have hE0 := R.exp_nonneg z
  have hE1 := R.one_le_exp h0
  have h4 := exp_neg_sq hE0
  have hτ0 : R.Le (R.ofQ 0) (tauE z) := R.exp_nonneg _
  have hD0 := R.exp_nonneg (-z)
  have hED := R.exp_mul_exp_neg z
  have hpe0 : R.Le (R.ofQ 0) (peE e z) := R.mul_nonneg (R.mul_nonneg hw hτ0)
    (R.add_nonneg' (R.ofQ_le (invSucc_nonneg 1)) (R.mul_nonneg (mq_nn _) hE0))
  have hn1 : R.Le (norm (ofR (wv e z) * gzR A z)) (R.ofQ (mq 4) * R.exp (-z)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg hw) (R.eqv_refl _)))
      (R.le_trans (R.mul_le_mul_nonneg hw1 (norm_nonneg _)) (R.le_trans (R.le_of_eqv (RE.eqv [norm (gzR A z)]
        (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA)) hG))
  have hn2 : R.Le (norm (-ofR (peE e z))) (R.ofQ (mq (4 * e + 6)) * R.exp (-z)) := by
    refine R.le_of_eqv_of_le (R.eqv_trans (norm_neg _) (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg hpe0))) ?_
    show R.Le (wv e z * tauE z * (R.ofQ (invSucc 1) + R.ofQ (mq (e + 1)) * R.exp z)) _
    generalize R.exp (-z) = D at hD0 hED ⊢
    generalize hτd : tauE z = τ at hτ0
    have h4' : R.Le (τ * (R.exp z * R.exp z)) (R.ofQ (mq 4)) := by rw [← hτd]; exact h4
    generalize R.exp z = E at hE0 hE1 h4' hED ⊢
    generalize wv e z = w at hw hw1 ⊢
    -- `τE ≤ 4D`, `τ ≤ τE`
    have hτE : R.Le (τ * E) (R.ofQ (mq 4) * D) :=
      R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [τ, E] (e1 := .mul (.var 0) (.var 1))
        (e2 := .mul (.mul (.var 0) (.var 1)) (.const 1)) fun _ => by simp only [RE.ev]; qeqA)
        (R.mul_respects (R.eqv_refl _) (R.eqv_symm hED))))
        (R.le_trans (R.le_of_eqv (RE.eqv [τ, E, D] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 2)))
          (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 1))) (.var 2)) fun _ => by simp only [RE.ev]; qeqA))
          (R.mul_le_mul_nonneg h4' hD0))
    have hτ : R.Le τ (τ * E) := R.le_trans (R.le_of_eqv (RE.eqv [τ] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
      fun _ => by simp only [RE.ev]; qeqA)) (R.mul_le_mul_left' hτ0 hE1)
    have hb : R.Le (τ * (R.ofQ (invSucc 1) + R.ofQ (mq (e + 1)) * E)) (R.ofQ (mq (4 * e + 6)) * D) := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [τ, E] (e1 := .mul (.var 0) (.add (.const (invSucc 1)) (.mul (.const (mq (e + 1))) (.var 1))))
        (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (mq (e + 1))) (.mul (.var 0) (.var 1)))) fun _ => by
          simp only [RE.ev]; qeqA)) (R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.le_trans hτ hτE))
          (R.mul_le_mul_left' (mq_nn _) hτE)) (R.le_of_eqv ?_))
      exact RE.eqv [D] (e1 := .add (.mul (.const (invSucc 1)) (.mul (.const (mq 4)) (.var 0)))
        (.mul (.const (mq (e + 1))) (.mul (.const (mq 4)) (.var 0)))) (e2 := .mul (.const (mq (4 * e + 6))) (.var 0)) fun v => by
          simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring
    have hb0 : R.Le (R.ofQ 0) (τ * (R.ofQ (invSucc 1) + R.ofQ (mq (e + 1)) * E)) :=
      R.mul_nonneg hτ0 (R.add_nonneg' (R.ofQ_le (invSucc_nonneg 1)) (R.mul_nonneg (mq_nn _) hE0))
    refine R.le_trans (R.le_of_eqv (RE.eqv [w, τ, R.ofQ (invSucc 1) + R.ofQ (mq (e + 1)) * E]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun _ => by
        simp only [RE.ev]; qeqA)) (R.le_trans (R.mul_le_mul_nonneg hw1 hb0) (R.le_trans (R.le_of_eqv (RE.eqv
      [τ * (R.ofQ (invSucc 1) + R.ofQ (mq (e + 1)) * E)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun _ => by
        simp only [RE.ev]; qeqA)) hb))
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hn1 hn2) (R.le_of_eqv ?_))
  exact RE.eqv [R.exp (-z)] (e1 := .add (.mul (.const (mq 4)) (.var 0)) (.mul (.const (mq (4 * e + 6))) (.var 0)))
    (e2 := .mul (.const (mq (Kpf e))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv Kpf mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

end Cx

end TDLean.Constructive
