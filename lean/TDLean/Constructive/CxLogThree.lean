/-
  TDLean.Constructive.CxLogThree -- **W406: three circles for the logarithm of a disk of the chain**.

  * `Cx.re_add_logs`: if `e^u = X/C`, `e^v = C′/C`, `e^w = X/C′`, then `Re w + Re v = Re u` — real parts of the
    disk logarithms are `log|G|` differences and add exactly, with no branch bookkeeping;
  * `Cx.LogHyp.log_bc2`: Hadamard's three circles (`Cx.holo_bc2`) for `L = log(G/G(c₀))` on a disk: `Re L ≤ α` near
    the centre and `Re L ≤ log(2(k₀+1)A)` on the whole disk give `‖L(x)‖ ≤ 4(α+ε)4^{n₀} + 8(λ+ε)8^{−n₀} + ε`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThreeCircles
import TDLean.Constructive.CxLogChain
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem nsq_mul_inv (C : Cx) (a : Apart0 C) : R.Eqv (normSq C * normSq (inv C a)) (R.ofQ 1) :=
  R.eqv_trans (R.eqv_symm (normSq_mul _ _)) (R.eqv_trans (normSq_respects (mul_inv C a)) normSq_one)

/-- **Real parts of logarithms add**: `e^u = X/C`, `e^v = C′/C`, `e^w = X/C′` give `Re w + Re v = Re u`. -/
theorem re_add_logs {u v w X C C' : Cx} (a : Apart0 C) (a' : Apart0 C')
    (hu : Eqv (exp u) (X * inv C a)) (hv : Eqv (exp v) (C' * inv C a)) (hw : Eqv (exp w) (X * inv C' a')) :
    R.Eqv (w.re + v.re) u.re := by
  have ew := R.eqv_trans (R.eqv_symm (normSq_exp w)) (R.eqv_trans (normSq_respects hw) (normSq_mul _ _))
  have ev := R.eqv_trans (R.eqv_symm (normSq_exp v)) (R.eqv_trans (normSq_respects hv) (normSq_mul _ _))
  have eu := R.eqv_trans (R.eqv_symm (normSq_exp u)) (R.eqv_trans (normSq_respects hu) (normSq_mul _ _))
  have h1 := nsq_mul_inv C' a'
  -- `exp(2(Re w + Re v)) = e^{2Re w} e^{2Re v}` and the normSq bookkeeping
  have e2 : R.Eqv (R.exp ((w.re + v.re) + (w.re + v.re))) (R.exp (w.re + w.re) * R.exp (v.re + v.re)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [w.re, v.re] (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
      (e2 := .add (.add (.var 0) (.var 0)) (.add (.var 1) (.var 1))) fun v => by qr2)) (R.exp_add _ _)
  have key : R.Eqv (R.exp ((w.re + v.re) + (w.re + v.re))) (R.exp (u.re + u.re)) := by
    refine R.eqv_trans e2 (R.eqv_trans (R.mul_respects ew ev) ?_)
    refine R.eqv_trans ?_ (R.eqv_symm eu)
    refine R.eqv_trans (RE.eqv [normSq X, normSq (inv C' a'), normSq C', normSq (inv C a)]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1))) fun v => by qr2) ?_
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.eqv_refl _) h1)) ?_
    exact RE.eqv [normSq X * normSq (inv C a)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qr2
  have r1 := R.eqv_of_exp_eqv key
  exact R.eqv_trans (RE.eqv [w.re + v.re] (e1 := .var 0) (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0)))
    fun v => by
      simp only [RE.ev]; generalize v 0 = y
      unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)) (R.eqv_trans (R.mul_respects (R.eqv_refl _) r1) (RE.eqv [u.re]
      (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (e2 := .var 0) fun v => by
        simp only [RE.ev]; generalize v 0 = y
        unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)))

namespace LogHyp

variable (H : LogHyp)

section
variable {x0 y0 a : Q} (hD : ∀ w, DB H.c0 H.m (sqP x0 y0 a w))

include hD in
/-- **Three circles for the disk logarithm**: `Re L ≤ α` on `‖w − c₀‖ ≤ 2R₁` and the rate `k₀` at the centre give,
at `‖x − c₀‖ ≤ 4R₁`, `‖L(x)‖ ≤ 4(α+ε)4^{n₀} + 2·4(λ+ε)8^{−n₀} + ε`, `λ = log(2(k₀+1)A)`. -/
theorem log_bc2 (hc : H.c0 = ctr x0 y0) (ha : Q.Le 0 a)
    {mT mB Kt A BG k0 : Nat}
    (hin : ∀ w, DB H.c0 mT w → DB H.c0 H.m w ∧ R.Le (norm (w + -ctr x0 y0)) (R.ofQ a))
    (G' : Cx → Cx) (hG'e : ∀ {a b : Cx}, Eqv a b → Eqv (G' a) (G' b)) {ωF : Nat → Nat}
    (hder : HasDerivOnD (DB H.c0 H.m) (fun z _ => H.F z) (fun z _ => G' z) ωF)
    (hG' : ∀ w, DB H.c0 H.m w → R.Le (norm (G' w)) (R.ofQ (mq BG)))
    (hA1 : 1 ≤ A) (hA : ∀ w, DB H.c0 H.m w → R.Le (norm (H.F w)) (R.ofQ (mq A)))
    (hk0 : R.Le (R.ofQ (invSucc k0)) (norm (H.F H.c0)))
    {R1 : Q} (hR10 : Q.Le 0 R1) (hR3 : Q.Le (mq 2 * (32 * R1)) (invSucc (4 * mT + 3))) (hK : 2 * Kt < 2 ^ mB)
    {α : R} (hα0 : R.Le (R.ofQ 0) α)
    (hreA : ∀ w, R.Le (norm (w + -H.c0)) (R.ofQ (mq 2 * R1)) → R.Le (H.lgT hD w).re α) (n0 : Nat)
    {x : Cx} (hx : R.Le (norm (x + -H.c0)) (R.ofQ 4 * R.ofQ R1)) :
    R.Le (norm (H.lgT hD x))
      (R.ofQ (mq 4) * (α + R.ofQ ((cR mT (H.LamL * 4) (Kt + 1) + cR mT (H.LamL * 4) (Kt + 1)) +
          (cR mT (H.LamL * 4) (Kt + 1) + cR mT (H.LamL * 4) (Kt + 1)))) * R.pw (R.ofQ 4) n0 +
        R.ofQ 2 * (R.ofQ (mq 4) * (R.lnat (A * (2 * (k0 + 1)) - 1) + R.ofQ ((cR mT (H.LamL * 4) (Kt + 1) +
          cR mT (H.LamL * 4) (Kt + 1)) + (cR mT (H.LamL * 4) (Kt + 1) + cR mT (H.LamL * 4) (Kt + 1)))) *
          R.pw (R.ofQ (invSucc 7)) n0) +
        R.ofQ ((cR mT (H.LamL * 4) (Kt + 1) + cR mT (H.LamL * 4) (Kt + 1)) +
          (cR mT (H.LamL * 4) (Kt + 1) + cR mT (H.LamL * 4) (Kt + 1)))) := by
  have h0 : Eqv (H.lgT hD H.c0) (ofR (R.ofQ 0)) := by
    have hcc : R.Le (norm (H.c0 + -ctr x0 y0)) (R.ofQ a) := by
      rw [hc]; exact R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le ha)
    exact eqv_trans (H.lgT_eq hD hc ha H.c0_D hcc) H.lgS_c0
  exact holo_bc2 (m := mT) (mB := mB) (K := Kt) (z0 := H.c0) (F := H.lgT hD) (F' := H.lgTD hD G')
    (BF := H.LamL * 4) (BF' := BG * (2 * (H.K + 1))) (BS := H.LamL * 4) (ωu := fun k => H.LamL * (k + 1))
    (H.lgT_hasDeriv hD hc ha hin G' hG'e hder) (fun h => H.lgT_resp hD h) (fun h => H.lgTD_resp hD hG'e h)
    (fun w _ => H.lgT_bd hD w) (fun w _ => H.lgTD_bd hD hG' w)
    (fun k z w _ _ hzw => R.le_trans (H.lgT_lip hD z w) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hzw)
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq H.LamL)) (.const (invSucc (H.LamL * (k + 1)))))
        (e2 := .const (mq H.LamL * invSucc (H.LamL * (k + 1)))) fun _ => Q.eqv_refl _)) (R.ofQ_le (q_lipk _ _)))))
    (fun w _ => H.lgT_bd hD w) h0 hR10 hR3 hα0 (R.lnat_nonneg _) hreA
    (fun w _ => H.lgT_re_le' hD hA1 hA hk0 w) hK n0 hx

end

end LogHyp

end Cx

end TDLean.Constructive
