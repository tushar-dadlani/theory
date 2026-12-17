/-
  TDLean.Constructive.CxGoodLine3 -- **W1376: good lines for any holomorphic function: `|G| ≥ 1/A` and `G′/G`
  bounded** (move 21, explicit formula, step E6c: good heights, generic).

  UNCONDITIONAL. For `F` holomorphic on the Taylor disc of index `m'` around `z₀` (the hypotheses of `Cx.hm_good`,
  W440) with `‖F(z₀)‖ ≥ 1/(z+1)`, in the coordinate `G(v) = F(z₀ + v/(16m'+16))` (`Cx.hGv`):
  * `Cx.affDc`: the chain rule for `v ↦ F(z₀ + cv)`, `‖c‖ ≤ 1`, with the same modulus; so `G` has derivative
    `G′(v) = c·F′(z₀ + cv)` (`Cx.hGv'`) on `‖v‖ ≤ 4` (`Cx.hGv_der`);
  * `Cx.hm_line`: `Cx.holo_line2` (W1375) for the rescaled models of `Cx.hm_mod` at gap index `4S+3`;
  * **`Cx.holo_logd_line`**: `∃ i ≤ B` such that on the line `Im x = y₀ + i/(S+1)` (window `‖x‖ ≤ 9/10`)
    **`|G(x)| ≥ 1/A`** and **`‖G′(x)/G(x)‖ ≤ 2(32 + q) + q`**, `q = B·2(4S+4) + 400(L₀+2) + 40(d+2)`
    (`Cx.qHL`), from the model's derivative error `Cx.deriv_err_pt` (Cauchy, disc radius `1/4`) and
    `Cx.logd_line_bd`. The factor `1/A` cancels, so the bound does not involve the model error.
  This is the generic form of `Cx.logd_lowL` (stated for `ζ` only): a good height for any holomorphic function with
  a lower bound at one point. Instantiating it for `Λ(s, χ)` (centre at `Re ≥ 1 + δ`, lower bound from
  `Cx.lamE_apart`) is next.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGoodLine2
import TDLean.Constructive.CxZetaLogdL
import TDLean.Constructive.CxLogDerivHolo
import TDLean.Constructive.CxEFZetaA
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The chain rule for `v ↦ F(z₀ + cv)`**, `‖c‖ ≤ 1`, same modulus. -/
theorem affDc {E : Cx → Prop} (hEe : ∀ {a b : Cx}, Eqv a b → E a → E b) (z0 c : Cx)
    (hc : R.Le (norm c) (R.ofQ 1)) {F G : Cx → Cx} {ω : Nat → Nat}
    (hF : HasDerivOnD E (fun w _ => F w) (fun w _ => G w) ω) (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) :
    HasDerivOnD (fun v => E (z0 + c * v)) (fun v _ => F (z0 + c * v)) (fun v _ => c * G (z0 + c * v)) ω := by
  intro k z h hz hzh hh
  have ea : Eqv (z0 + c * (z + h)) ((z0 + c * z) + c * h) :=
    CE.eqv [z0, c, z, h] (e1 := .add (.var 0) (.mul (.var 1) (.add (.var 2) (.var 3))))
      (e2 := .add (.add (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 1) (.var 3))) (fun v => by cering)
      (fun v => by cering)
  have hE : E ((z0 + c * z) + c * h) := hEe ea hzh
  have hch : R.Le (norm (c * h)) (norm h) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg hc (norm_nonneg h))
      (R.le_of_eqv (RE.eqv [norm h] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc)))
  have d := hF k (z0 + c * z) (c * h) hz hE (R.le_trans hch hh)
  have eg : Eqv (c * G (z0 + c * z) * h) (G (z0 + c * z) * (c * h)) :=
    CE.eqv [c, G (z0 + c * z), h] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) (fun v => by cering) (fun v => by cering)
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (hFe ea) (eqv_refl _)) (neg_respects eg)))
    (R.le_trans d (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg k)) hch))

theorem sub0c (w : Cx) : Eqv (w + -ofR (R.ofQ 0)) w :=
  ⟨RE.eqv [w.re] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc,
   RE.eqv [w.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qrc⟩

theorem norm_ofR_invc (n : Nat) : R.Le (norm (ofR (R.ofQ (invSucc n)))) (R.ofQ 1) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _)))))
    (R.ofQ_le (invSucc_le_one _))

theorem norm_le_four {v x : Cx} (hv : R.Le (norm (v + -x)) (R.ofQ (mq 8 * rho 3)))
    (hx : R.Le (norm x) (R.ofQ q910 * R.ofQ 1)) : R.Le (norm v) (R.ofQ (mq 4)) := by
  have e : Eqv v ((v + -x) + x) :=
    CE.eqv [v, x] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (fun v => by cering)
      (fun v => by cering)
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hv hx)
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 8 * rho 3)) (.mul (.const q910) (.const 1)))
      (e2 := .const (mq 8 * rho 3 + q910 * 1)) fun _ => Q.eqv_refl _)) (R.ofQ_le ?_))))
  unfold q910 rho Q.Le mq ofInt invSucc; decide

/-- `4(ε′ + qε)² = (εe)²` for `ε′ = 32ε`, `e = 2(32 + q)`. -/
theorem hcondH (t : Q) (c : Nat) :
    Q.Le (mq 4 * ((mq (2 * (1 * 2)) * mq (2 * (3 + 1)) * t + mq c * t) * (mq (2 * (1 * 2)) * mq (2 * (3 + 1)) * t + mq c * t)))
      ((t * mq (2 * (4 * (2 * (3 + 1)) + c))) * (t * mq (2 * (4 * (2 * (3 + 1)) + c)))) :=
  Q.le_of_eqv (by
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; iring)

/-- The derivative of `v ↦ F(z₀ + v/(16m'+16))`. -/
abbrev hGv' (F' : Cx → Cx) (z0 : Cx) (m' : Nat) (v : Cx) : Cx :=
  ofR (R.ofQ (invSucc (16 * m' + 15))) * F' (z0 + ofR (R.ofQ (invSucc (16 * m' + 15))) * v)

/-- **Landau's bound on the line**, the generic `q`. -/
abbrev qHL (S z X m' : Nat) : Nat :=
  hbB z X * (2 * (4 * S + 3 + 1)) + 400 * (hbL0 (4 * S + 3) z X m' + 2) + 40 * (hbd (4 * S + 3) z X m' + 1)

/-- The transfer error `2(32 + q)`. -/
abbrev eHL (S z X m' : Nat) : Nat := 2 * (4 * (2 * (3 + 1)) + qHL S z X m')

section HL
variable {F F' : Cx → Cx} {z0 : Cx} {m' : Nat} {ωF ωu : Nat → Nat} {BF BF' X : Nat}
  (hF : HasDerivOnD (DB z0 m') (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, DB z0 m' w → R.Le (norm (F w)) (R.ofQ (mq BF)))
  (hBF' : ∀ w, DB z0 m' w → R.Le (norm (F' w)) (R.ofQ (mq BF')))
  (hFuc : ∀ k z w, DS z0 m' z → DS z0 m' w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
  (hFB : ∀ w, DS z0 m' w → R.Le (norm (F w)) (R.ofQ (mq X)))

include hF hFe in
set_option maxHeartbeats 1000000 in
/-- **`G = F(z₀ + ·/(16m'+16))` is differentiable on `‖v‖ ≤ 4`.** -/
theorem hGv_der : HasDerivOnD (fun v => R.Le (norm v) (R.ofQ (mq 4))) (fun v _ => hGv F z0 m' v)
    (fun v _ => hGv' F' z0 m' v) ωF := by
  have h := hasDerivOnD_mono (D := fun v => DB z0 m' (z0 + ofR (R.ofQ (invSucc (16 * m' + 15))) * v))
    (fun v hv => DS_sub z0 m' (in_DS m' z0 hv))
    (affDc (E := DB z0 m') (fun e h => R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm e) (eqv_refl _))) h)
      z0 _ (norm_ofR_invc _) hF hFe)
  exact h

include hF hFe hF'e hBF hBF' hFuc hFB in
set_option maxHeartbeats 2000000 in
/-- **`holo_line2` for the rescaled models.** -/
theorem hm_line (hX : 1 ≤ X) {z : Nat} (hg : R.Le (R.ofQ (invSucc z)) (norm (F z0))) (S : Nat) (y0 : Q) :
    ∃ i, i ≤ hbB z X ∧ ∀ x : Cx, R.Eqv x.im (R.ofQ (y0 + mq i * invSucc S)) → R.Le (norm x) (R.ofQ q910 * R.ofQ 1) →
      R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) →
      R.Le (R.ofQ (mq 2 * invSucc (hbA (4 * S + 3) z X m' - 1)))
        (norm (ofR (R.ofQ (hmκ m' z X (4 * S + 3))) * peval (hmP hFuc hFB z (4 * S + 3)) x)) ∧
      R.Le (R.ofQ 1 * norm (wsumL (pfactor (hbd (4 * S + 3) z X m' + 1) (hmP hFuc hFB z (4 * S + 3))
          (hm_len hFuc hFB z (4 * S + 3)) (hm_lead hFuc hFB z (4 * S + 3))).1 (2 * (4 * S + 3) + 9) x))
        (R.ofQ 1 * R.ofQ (mq (hbB z X * (2 * (4 * S + 3 + 1)))) +
          ((R.ofQ (mq 4) * (R.ofQ (mq (hbL0 (4 * S + 3) z X m')) + R.ofQ 2)) * (R.ofQ (mq (9 + 1)) * R.ofQ (mq (9 + 1))) +
            R.ofQ 1 * (R.ofQ (mq (hbd (4 * S + 3) z X m' + 1)) * (R.ofQ (mq (2 * (0 + 1))) *
              (R.pw (R.ofQ q910) (hbK (4 * S + 3) z X m') * R.ofQ (mq (2 * (9 + 1)))))))) ∧
      ∀ zr, zr ∈ (pfactor (hbd (4 * S + 3) z X m' + 1) (hmP hFuc hFB z (4 * S + 3))
          (hm_len hFuc hFB z (4 * S + 3)) (hm_lead hFuc hFB z (4 * S + 3))).1 →
        R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq ((2 * (4 * S + 3) + 9) * (2 * (4 * S + 3) + 9))) * dsq 0 0 (x + -zr)) := by
  have h := holo_line2 (Gv := hGv F z0 m') (hm_len hFuc hFB z (4 * S + 3)) (hm_lead hFuc hFB z (4 * S + 3))
    (Kη := kres 0 (16 * m' + 15) (hbd (4 * S + 3) z X m' + 1))
    (z := z) (X := X) (Ee := hbA (4 * S + 3) z X m' - 1) (B := hbB z X) (m := hbm (4 * S + 3) z X m')
    (K := hbK (4 * S + 3) z X m') (w := hbw (4 * S + 3) z X m') (L0 := hbL0 (4 * S + 3) z X m') S y0
    (fun v hv => hm_mod hF hFe hF'e hBF hBF' hFuc hFB hX z (4 * S + 3) hv)
    (fun v hv => hFB _ (in_DS m' z0 hv))
    (R.le_trans hg (R.le_of_eqv (norm_respects (hFe (eqv_symm (zr_zero z0 _))))))
    (hb_hE (4 * S + 3) z X m') (hb_hB z X) (hb_hM (4 * S + 3) z X m' hX) (hb_hKw (4 * S + 3) z X m')
    (hb_hw (4 * S + 3) z X m') (hb_hK (4 * S + 3) z X m' hX) (hb_hlam (4 * S + 3) z X m') (hb_hdom (4 * S + 3) z X m')
  exact h

include hF hFe hF'e hBF hBF' hFuc hFB in
set_option maxHeartbeats 2000000 in
/-- **A good line for any holomorphic function**: `|G| ≥ 1/A` and `‖G′/G‖ ≤ 2(32 + q) + q` on the whole line. -/
theorem holo_logd_line (hX : 1 ≤ X) {z : Nat} (hg : R.Le (R.ofQ (invSucc z)) (norm (F z0))) (S : Nat) (y0 : Q) :
    ∃ i, i ≤ hbB z X ∧ ∀ x : Cx, R.Eqv x.im (R.ofQ (y0 + mq i * invSucc S)) → R.Le (norm x) (R.ofQ q910 * R.ofQ 1) →
      R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) →
      R.Le (R.ofQ (invSucc (hbA (4 * S + 3) z X m' - 1))) (norm (hGv F z0 m' x)) ∧
      ∀ a : Apart0 (hGv F z0 m' x),
        R.Le (norm (hGv' F' z0 m' x * inv (hGv F z0 m' x) a)) (R.ofQ (mq (eHL S z X m')) + R.ofQ (mq (qHL S z X m'))) := by
  obtain ⟨i, hi, H⟩ := hm_line hF hFe hF'e hBF hBF' hFuc hFB hX hg S y0
  refine ⟨i, hi, fun x hxim hxn hxs => ?_⟩
  obtain ⟨hl, hland, hsep⟩ := H x hxim hxn hxs
  have hx4 : R.Le (norm x) (R.ofQ (mq 4)) := R.le_trans hxn q910_le4
  -- the model error at `x`, in `Hp` form with centre `0`
  have hHp : ∀ w, Eqv (Hp (ofR (R.ofQ 0)) (ofR (R.ofQ (hmκ m' z X (4 * S + 3)))) (hmP hFuc hFB z (4 * S + 3)) w)
      (ofR (R.ofQ (hmκ m' z X (4 * S + 3))) * peval (hmP hFuc hFB z (4 * S + 3)) w) := fun w =>
    mul_respects (eqv_refl _) (peval_respects_arg _ (sub0c w))
  have hmw : ∀ w, R.Le (norm w) (R.ofQ (mq 4)) →
      R.Le (norm (hGv F z0 m' w + -Hp (ofR (R.ofQ 0)) (ofR (R.ofQ (hmκ m' z X (4 * S + 3))))
        (hmP hFuc hFB z (4 * S + 3)) w)) (R.ofQ (invSucc (hbA (4 * S + 3) z X m' - 1))) := fun w hw =>
    R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (hHp w))))
      (hm_mod hF hFe hF'e hBF hBF' hFuc hFB hX z (4 * S + 3) hw)
  -- the lower bound
  have hM' : R.Le (norm (ofR (R.ofQ (hmκ m' z X (4 * S + 3))) * peval (hmP hFuc hFB z (4 * S + 3)) x +
      -hGv F z0 m' x)) (R.ofQ (invSucc (hbA (4 * S + 3) z X m' - 1))) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects (CE.eqv [hGv F z0 m' x,
        ofR (R.ofQ (hmκ m' z X (4 * S + 3))) * peval (hmP hFuc hFB z (4 * S + 3)) x]
      (e1 := .add (.var 1) (.neg (.var 0))) (e2 := .neg (.add (.var 0) (.neg (.var 1))))
      (fun v => by cering) (fun v => by cering))) (norm_neg _))
      (hm_mod hF hFe hF'e hBF hBF' hFuc hFB hX z (4 * S + 3) hx4)
  have hGlow : R.Le (R.ofQ (invSucc (hbA (4 * S + 3) z X m' - 1))) (norm (hGv F z0 m' x)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (two_minus_one _))) (norm_lower_of_close hl hM')
  refine ⟨hGlow, fun a => ?_⟩
  -- the derivative of the model at `x` (Cauchy on the disc of radius `1/4` around a reading of `x`)
  have hq := norm_qa (32 * 3 + 31) x
  have hsub : ∀ v, DB (ctr (rqa (32 * 3 + 31) x).1 (rqa (32 * 3 + 31) x).2) 3 v → R.Le (norm v) (R.ofQ (mq 4)) :=
    fun v hv => norm_le_four (R.le_trans (R.le_of_eqv (norm_respects
      (eftri_alg v (ctr (rqa (32 * 3 + 31) x).1 (rqa (32 * 3 + 31) x).2) x)))
      (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hv (R.le_trans (R.le_of_eqv (norm_sub_comm _ _)) hq))
        (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 4 * rho 3))
          (.const (invSucc (32 * 3 + 31) + invSucc (32 * 3 + 31))))
          (e2 := .const (mq 4 * rho 3 + (invSucc (32 * 3 + 31) + invSucc (32 * 3 + 31)))) fun _ => Q.eqv_refl _))
          (R.ofQ_le (near_q 3)))))) hxn
  have hGd := hasDerivOnD_mono hsub (hGv_der hF hFe (F' := F'))
  have hD := deriv_err_pt hGd (fun h => hFe (add_respects (eqv_refl _) (mul_respects (eqv_refl _) h)))
    (fun h => mul_respects (eqv_refl _) (hF'e (add_respects (eqv_refl _) (mul_respects (eqv_refl _) h))))
    (fun v hv => hBF _ (DS_sub z0 m' (in_DS m' z0 (hsub v hv))))
    (fun v hv => R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (norm_ofR_invc _) (norm_nonneg _))
      (R.le_trans (R.le_of_eqv (RE.eqv [norm (F' (z0 + ofR (R.ofQ (invSucc (16 * m' + 15))) * v))]
        (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc))
        (hBF' _ (DS_sub z0 m' (in_DS m' z0 (hsub v hv)))))))
    (ofR (R.ofQ 0)) (Rc := 4) (Cκ := 1) (fun v hv => R.le_of_eqv_of_le (norm_respects (sub0c v)) (hsub v hv))
    (R.le_trans (norm_ofR_invc _) (R.ofQ_le (by unfold Q.Le mq ofInt; decide))) (hmP hFuc hFB z (4 * S + 3))
    (fun v hv => hmw v (hsub v (DS_sub _ 3 hv)))
  -- separation and Landau's bound, recentred at `0`
  have hex : ∀ zr, zr ∈ (pfactor (hbd (4 * S + 3) z X m' + 1) (hmP hFuc hFB z (4 * S + 3))
      (hm_len hFuc hFB z (4 * S + 3)) (hm_lead hFuc hFB z (4 * S + 3))).1 →
      R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq ((2 * (4 * S + 3) + 9) * (2 * (4 * S + 3) + 9))) *
        dsq 0 0 ((x + -ofR (R.ofQ 0)) + -zr)) :=
    fun zr hz => R.le_of_le_of_eqv (hsep zr hz)
      (R.mul_respects (R.eqv_refl _) (dsq_respects (add_respects (eqv_symm (sub0c x)) (eqv_refl _))))
  have hQb : R.Le (norm (wsumL (pfactor (hbd (4 * S + 3) z X m' + 1) (hmP hFuc hFB z (4 * S + 3))
      (hm_len hFuc hFB z (4 * S + 3)) (hm_lead hFuc hFB z (4 * S + 3))).1 (2 * (4 * S + 3) + 9) (x + -ofR (R.ofQ 0))))
      (R.ofQ (mq (qHL S z X m'))) := by
    refine R.le_of_eqv_of_le (norm_respects (wsumL_respects _ (sub0c x) _)) (R.le_trans (R.le_trans (R.le_of_eqv ?_)
      hland) (landau_nat _ _ _ _ _))
    exact RE.eqv [norm (wsumL (pfactor (hbd (4 * S + 3) z X m' + 1) (hmP hFuc hFB z (4 * S + 3))
      (hm_len hFuc hFB z (4 * S + 3)) (hm_lead hFuc hFB z (4 * S + 3))).1 (2 * (4 * S + 3) + 9) x)]
      (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qrpr
  have hgp : 0 < (invSucc (hbA (4 * S + 3) z X m' - 1)).num := by show (0 : Int) < 1; decide
  have heg : 0 < (invSucc (hbA (4 * S + 3) z X m' - 1) * mq (eHL S z X m')).num :=
    qmul_pos (by show (0 : Int) < 1; decide) (by show (0 : Int) < ((2 * (4 * (2 * (3 + 1)) + qHL S z X m') : Nat) : Int); omega)
  exact logd_line_bd (hm_len hFuc hFB z (4 * S + 3)) (hm_lead hFuc hFB z (4 * S + 3)) a hex
    (R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_refl _)))) (hmw x hx4))
    hD hQb hGlow hgp heg (hcondH _ _)

end HL

end Cx

end TDLean.Constructive
