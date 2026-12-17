/-
  TDLean.Constructive.CxOddT1 -- **W1355: the odd theta function of a character, regrouped**
  (Dirichlet L-function layer, odd characters, rung L3e).

  UNCONDITIONAL. For an integer table `v` mod `N = P + 1` with `|v| ≤ 1`, `v(0) = 0`, and rational `x > 0`:
  * `Cx.thetaO`: `Θ₁(x) = Σ_{n≥0} v(n mod N) n e^{−πxn²/N²}`;
  * `Cx.thetaO_regroup`: `Θ₁ = Σ_{r<P} v(r+1) O^R_r`, `O^R_r = Σ_k (Nk+r+1) e^{−π(x/N²)(Nk+r+1)²}`;
  * **`Cx.thetaO_regroupL`**: for an odd table (`v(P − r) = −v(r+1)`), also `Θ₁ = −Σ_{r<P} v(r+1) O^L_r`,
    `O^L_r = Σ_k (Nk+P−r) e^{−π(x/N²)(Nk+P−r)²}`;
  * **`Cx.ORr_eq`**, **`Cx.OLr_eq`**: `O^R_r = N Σ_k t g(t)` at `t = k + a_r` and `O^L_r = −N Σ_k t g(t)` at
    `t = a_r − k − 1`, `a_r = (r+1)/N`, `g(t) = e^{−πxt²}` — the two halves of odd Poisson summation.
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddP4
import TDLean.Constructive.CxThChi2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem ofQ_negE (x : Q) : R.Eqv (R.ofQ (-x)) (-R.ofQ x) :=
  RE.eqv [] (e1 := .const (-x)) (e2 := .neg (.const x)) fun v => by qrv

theorem ofZ_negE (z : Int) : Eqv (ofZ (-z)) (-ofZ z) :=
  ⟨RE.eqv [] (e1 := .const (ofInt (-z))) (e2 := .neg (.const (ofInt z))) fun v => by qrv,
   RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qrv⟩

/-- **Real Gaussians at rational points agree when `x₂s² = xt²`.** -/
theorem gRl_eq_of (p' q q2 : Nat) (s t : Q) (h : Q.Eqv (gx p' q2 * (s * s)) (gx p' q * (t * t))) :
    R.Eqv (gRl (ga p' q2) (R.ofQ s)) (gRl (ga p' q) (R.ofQ t)) :=
  R.exp_respects (R.neg_respects (R.eqv_trans (RE.eqv [R.pi]
    (e1 := .mul (.mul (.var 0) (.const (gx p' q2))) (.mul (.const s) (.const s)))
    (e2 := .mul (.var 0) (.const (gx p' q2 * (s * s)))) fun v => by qrv) (R.eqv_trans
      (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv h)) (RE.eqv [R.pi]
        (e1 := .mul (.var 0) (.const (gx p' q * (t * t))))
        (e2 := .mul (.mul (.var 0) (.const (gx p' q))) (.mul (.const t) (.const t))) fun v => by qrv))))

section
variable (p' q P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)

/-- `n e^{−π(x/N²)n²}` at the integer `n`. -/
abbrev oT2 (n : Nat) : Cx := oT p' (qSq q P) (R.ofQ (mq n))

theorem oT2_dbound : DBound (oT2 p' q P) (gwK (4 * (p' + 1)) (qSq q P) * 6) 0 := fun n =>
  oT_bd p' (qSq q P) _ (gG_abs_ge n)

/-- **`Θ₁(x) = Σ_{n≥0} v(n mod N) n e^{−πxn²/N²}`.** -/
def thetaO : Cx :=
  dLim (fun n => ofZ (vN P v n) * oT2 p' q P n) (dbound_ofZ_mul (vN_bd P v hb) (oT2_dbound p' q P))

/-- The right halves `Σ_k (Nk + r + 1) e^{−π(x/N²)(Nk + r + 1)²}`. -/
def ORr (r : Nat) : Cx :=
  dLim (fun k => oT2 p' q P ((P + 1) * k + (r + 1))) (dbound_res (oT2_dbound p' q P) P (r + 1))

/-- The left halves `Σ_k (Nk + P − r) e^{−π(x/N²)(Nk + P − r)²}`. -/
def OLr (r : Nat) : Cx :=
  dLim (fun k => oT2 p' q P ((P + 1) * k + (P - r))) (dbound_res (oT2_dbound p' q P) P (P - r))

/-! ## Regrouping by residues -/

theorem thetaO_regroup (h0 : v 0 = 0) :
    Eqv (thetaO p' q P v hb) (esum (fun r => ofZ (vN P v (r + 1)) * ORr p' q P r) P) := by
  unfold thetaO
  refine eqv_trans (dLim_regroup _ P) (eqv_trans (esum_shift1 _ P) (eqv_trans (add_respects ?_
    (esum_respects' fun r hr => ?_)) (zero_add' _)))
  · refine eqv_trans (dLim_congr _ (dbound_ofZ_mul (z := fun _ => 0)
      (fun _ => (⟨by decide, by decide⟩ : (-1 : Int) ≤ 0 ∧ (0 : Int) ≤ 1))
      (dbound_res (oT2_dbound p' q P) P 0)) fun k => by
        change Eqv (ofZ (v (((P + 1) * k + 0) % (P + 1))) * _) (ofZ 0 * _)
        rw [Nat.add_zero, Nat.mul_mod_right, h0]; exact eqv_refl _) ?_
    exact eqv_trans (dLim_cmul (ofZ 0) (dbound_res (oT2_dbound p' q P) P 0) _) (ofZ_zero_mul _)
  · have hm : ∀ k, ((P + 1) * k + (r + 1)) % (P + 1) = (r + 1) % (P + 1) := fun k => by
      rw [Nat.mul_add_mod]
    refine eqv_trans (dLim_congr _ (dbound_ofZ_mul (z := fun _ => vN P v (r + 1)) (fun _ => vN_bd P v hb _)
      (dbound_res (oT2_dbound p' q P) P (r + 1))) fun k => by
        change Eqv (ofZ (v (((P + 1) * k + (r + 1)) % (P + 1))) * _) (ofZ (v ((r + 1) % (P + 1))) * _)
        rw [hm k]; exact eqv_refl _) ?_
    exact dLim_cmul _ (dbound_res (oT2_dbound p' q P) P (r + 1)) _

theorem neg_esum (f : Nat → Cx) : ∀ n, Eqv (esum (fun i => -f i) n) (-esum f n)
  | 0 => by
    have e : Eqv (ofR (R.ofQ 0)) (-ofR (R.ofQ 0)) :=
      ⟨RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qrv,
       RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qrv⟩
    exact e
  | n + 1 => eqv_trans (add_respects (neg_esum f n) (eqv_refl _))
      (CE.eqv [esum f n, f n] (e1 := .add (.neg (.var 0)) (.neg (.var 1))) (e2 := .neg (.add (.var 0) (.var 1)))
        (fun v => by cering) (fun v => by cering))

theorem neg_mul_lE (a b : Cx) : Eqv ((-a) * b) (-(a * b)) :=
  CE.eqv [a, b] (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)

/-- **For an odd table, the left halves give `−Θ₁`.** -/
theorem thetaO_regroupL (h0 : v 0 = 0) (hodd : ∀ r, r < P → v (P - r) = -v (r + 1)) :
    Eqv (thetaO p' q P v hb) (-esum (fun r => ofZ (vN P v (r + 1)) * OLr p' q P r) P) := by
  refine eqv_trans (thetaO_regroup p' q P v hb h0) (eqv_trans (esum_rev P _) (eqv_trans
    (esum_respects' fun r hr => ?_) (neg_esum _ P)))
  have e1 : P - 1 - r + 1 = P - r := by omega
  have e2 : P - (P - 1 - r) = r + 1 := by omega
  change Eqv (ofZ (v ((P - 1 - r + 1) % (P + 1))) * ORr p' q P (P - 1 - r))
    (-(ofZ (v ((r + 1) % (P + 1))) * OLr p' q P r))
  rw [e1, Nat.mod_eq_of_lt (by omega : P - r < P + 1), Nat.mod_eq_of_lt (by omega : r + 1 < P + 1), hodd r hr]
  refine eqv_trans (mul_respects (ofZ_negE _) ?_) (neg_mul_lE _ _)
  unfold ORr OLr
  refine dLim_congr _ _ fun k => ?_
  rw [e1]; exact eqv_refl _

/-! ## Each class is a half of odd Poisson summation -/

theorem oT_res_alg (N t g : R) : Eqv (ofR (N * t * g)) (ofR N * ofR (t * g)) :=
  eqv_trans (ofR_respects' (RE.eqv [N, t, g] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qrv)) (ofR_mul' _ _)

/-- `(Nk + r + 1) e^{−π(x/N²)(Nk+r+1)²} = N t e^{−πxt²}` at `t = k + (r+1)/N`. -/
theorem oT2_resR (k r : Nat) :
    Eqv (oT2 p' q P ((P + 1) * k + (r + 1))) (ofR (R.ofQ (mq (P + 1))) * oT p' q (tAo (aR P r) k)) := by
  have hQ : Q.Eqv (mq ((P + 1) * k + (r + 1))) (mq (P + 1) * (mq k + aR P r)) := by
    unfold aR Q.Eqv mq ofInt invSucc
    simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]; push_cast; iring
  have hg : R.Eqv (gRl (ga p' (qSq q P)) (R.ofQ (mq ((P + 1) * k + (r + 1)))))
      (gRl (ga p' q) (tAo (aR P r) k)) := by
    refine R.eqv_trans (gRl_eq_of p' q (qSq q P) _ (mq k + aR P r) ?_) (R.exp_respects (R.neg_respects
      (R.mul_respects (R.eqv_refl _) (R.mul_respects (ofQ_add' _ _) (ofQ_add' _ _)))))
    unfold aR gx qr qSq Q.Eqv mq ofInt invSucc
    simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]
    push_cast; iring
  refine eqv_trans (ofR_respects' (R.mul_respects (R.eqv_trans (R.ofQ_eqv hQ) (R.eqv_trans
    (ofQ_mulO _ _) (R.mul_respects (R.eqv_refl _) (ofQ_add' _ _)))) hg)) (oT_res_alg _ _ _)

/-- `(Nk + P − r) e^{−π(x/N²)(Nk+P−r)²} = −N t e^{−πxt²}` at `t = (r+1)/N − k − 1`. -/
theorem oT2_resL (k r : Nat) (hr : r ≤ P) :
    Eqv (oT2 p' q P ((P + 1) * k + (P - r))) (-(ofR (R.ofQ (mq (P + 1))) * oT p' q (tBo (aR P r) k))) := by
  obtain ⟨d, rfl⟩ : ∃ d, P = r + d := ⟨P - r, by omega⟩
  rw [show r + d - r = d by omega]
  have hQ : Q.Eqv (mq ((r + d + 1) * k + d)) (-(mq (r + d + 1) * (-mq (k + 1) + aR (r + d) r))) := by
    unfold aR Q.Eqv mq ofInt invSucc
    simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]
    push_cast; iring
  have hg : R.Eqv (gRl (ga p' (qSq q (r + d))) (R.ofQ (mq ((r + d + 1) * k + d))))
      (gRl (ga p' q) (tBo (aR (r + d) r) k)) := by
    refine R.eqv_trans (gRl_eq_of p' q (qSq q (r + d)) _ (-mq (k + 1) + aR (r + d) r) ?_) (R.exp_respects
      (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (hneg_add _ _) (hneg_add _ _)))))
    unfold aR gx qr qSq Q.Eqv mq ofInt invSucc
    simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]
    push_cast; iring
  refine eqv_trans (ofR_respects' (R.mul_respects (R.eqv_trans (R.ofQ_eqv hQ) (R.eqv_trans
    (ofQ_negE _) (R.neg_respects (R.eqv_trans (ofQ_mulO _ _) (R.mul_respects (R.eqv_refl _)
      (hneg_add _ _)))))) hg)) ?_
  refine eqv_trans (ofR_respects' (RE.eqv [R.ofQ (mq (r + d + 1)), tBo (aR (r + d) r) k,
    gRl (ga p' q) (tBo (aR (r + d) r) k)] (e1 := .mul (.neg (.mul (.var 0) (.var 1))) (.var 2))
    (e2 := .neg (.mul (.mul (.var 0) (.var 1)) (.var 2))) fun v => by qrv)) ?_
  exact eqv_trans (ofR_neg_eqv _) (neg_respects (oT_res_alg _ _ _))
where
  hneg_add (x y : Q) : R.Eqv (R.ofQ (-x + y)) (-R.ofQ x + R.ofQ y) :=
    RE.eqv [] (e1 := .const (-x + y)) (e2 := .add (.neg (.const x)) (.const y)) fun v => by qrv

theorem aR_nonneg (P r : Nat) : Q.Le 0 (aR P r) := Q.le_of_lt (aR_pos P r)

theorem aR_le1 (P r : Nat) (hr : r < P) : Q.Le (aR P r) 1 := Q.le_of_lt (aR_lt P r hr)

/-- **`O^R_r = N Σ_k t g(t)`, `t = k + (r+1)/N`.** -/
theorem ORr_eq (r : Nat) :
    Eqv (ORr p' q P r) (ofR (R.ofQ (mq (P + 1))) * dLim _ (oA_dbound p' q (aR_nonneg P r))) := by
  unfold ORr
  exact eqv_trans (dLim_congr _ (DBound_cmul _ (oA_dbound p' q (aR_nonneg P r))) fun k => oT2_resR p' q P k r)
    (dLim_cmul _ _ _)

/-- **`O^L_r = −N Σ_k t g(t)`, `t = (r+1)/N − k − 1`.** -/
theorem OLr_eq (r : Nat) (hr : r < P) :
    Eqv (OLr p' q P r) (-(ofR (R.ofQ (mq (P + 1))) * dLim _ (oB_dbound p' q (aR_le1 P r hr)))) := by
  unfold OLr
  have hB := DBound_cmul (ofR (R.ofQ (mq (P + 1)))) (oB_dbound p' q (aR_le1 P r hr))
  exact eqv_trans (dLim_congr _ (DBound_neg hB) fun k => oT2_resL p' q P k r (by omega))
    (eqv_trans (dLim_neg hB _) (neg_respects (dLim_cmul _ _ _)))

end

end Cx

end TDLean.Constructive
