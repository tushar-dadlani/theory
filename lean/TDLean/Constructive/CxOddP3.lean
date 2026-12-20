/-
  TDLean.Constructive.CxOddP3 -- **W1353: the shift derivative of the twisted theta side**
  (Dirichlet L-function layer, odd characters, rung L3c).

  UNCONDITIONAL. For rational `x > 0` (data `p', q`) and `W_α = 1 + Σ_{m≥1} (e(mα) + e(−mα)) e^{−πm²/x}`
  (`Cx.twW`):
  * `Cx.eeRem`: `‖e(δ) − 1 − 2πiδ‖ ≤ 64 δ² e^{8|δ|}`;
  * `Cx.coreG`: `e^{9m} e^{−πm²/x} ≤ K (m)^{−2}` — the Gaussian coefficients beat any exponential;
  * **`Cx.twW_rem`**: `‖W_{α+h} − W_α − h W'_α‖ ≤ C h²` for `|h| ≤ 1`, with
    `W'_α = Σ_{m≥1} 2πi m (e(mα) − e(−mα)) e^{−πm²/x}` (`Cx.twD1`).
  Nothing about zeros.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddP2
import TDLean.Constructive.CxCE
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qrvN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; (try simp only [add_num, add_den, neg_num,
  neg_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, Int.natCast_add,
  show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
  show (1 : Q).den = 1 from rfl]); (try iring)))


/-- **`‖e(δ) − 1 − 2πiδ‖ ≤ 64 δ² e^{8|δ|}`.** -/
theorem eeRem (δ : R) :
    R.Le (norm (ee δ + -(ofR (R.ofQ 1) + c2pi * ofR δ)))
      (R.ofQ (mq 64) * (δ * δ) * R.exp (R.ofQ (mq 8) * R.abs δ)) := by
  have hw : R.Le (norm (c2pi * ofR δ)) (R.ofQ (mq 8) * R.abs δ) :=
    R.le_trans (norm_mul_le_of norm_c2pi_le) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (norm_ofR δ)))
  have hw0 := norm_nonneg (c2pi * ofR δ)
  have hY0 : R.Le (R.ofQ 0) (R.ofQ (mq 8) * R.abs δ) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.abs_nonneg _)
  refine R.le_trans (exp_rem_sharp (c2pi * ofR δ)) (R.le_trans (rmul_le2 (rmul_le2 hw hw hY0 hw0)
    (R.exp_mono hw) (R.mul_nonneg hY0 hY0) (R.exp_nonneg _)) (R.le_of_eqv (R.mul_respects ?_ (R.eqv_refl _))))
  exact R.eqv_trans (RE.eqv [R.abs δ] (e1 := .mul (.mul (.const (mq 8)) (.var 0)) (.mul (.const (mq 8)) (.var 0)))
    (e2 := .mul (.const (mq 64)) (.mul (.var 0) (.var 0))) fun v => by qrv)
    (R.mul_respects (R.eqv_refl _) (abs_sqE δ))

theorem ofQ_mulO (x y : Q) : R.Eqv (R.ofQ (x * y)) (R.ofQ x * R.ofQ y) :=
  RE.eqv [] (e1 := .const (x * y)) (e2 := .mul (.const x) (.const y)) fun _ => Q.eqv_refl _

theorem neg_mul_rE (a b : Cx) : Eqv (-(a * b)) (a * -b) :=
  CE.eqv [a, b] (e1 := .neg (.mul (.var 0) (.var 1))) (e2 := .mul (.var 0) (.neg (.var 1)))
    (fun v => by cering) (fun v => by cering)

section
variable (p' q : Nat)

/-- `m = i + 1`. -/
abbrev mIo (i : Nat) : R := R.ofQ (mq (i + 1))
/-- `b = m/x`. -/
abbrev bIo (i : Nat) : R := R.ofQ (gb p' q (i + 1))

theorem gC_norm (i : Nat) : R.Eqv (norm (gC p' q (i + 1))) (R.exp (-(ga p' q * (bIo p' q i * bIo p' q i)))) := by
  have e : Eqv (-ofR (ga p' q * (bIo p' q i * bIo p' q i))) (ofR (-(ga p' q * (bIo p' q i * bIo p' q i)))) :=
    ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qrv⟩
  exact R.eqv_trans (norm_respects (eqv_trans (exp_respects e) (exp_ofR _))) (R.eqv_trans (norm_ofR _)
    (R.abs_of_nonneg (R.exp_nonneg _)))

/-- The constant of `coreG`. -/
abbrev kCo : Nat :=
  eB (4 * (p' + 1) * (((q + 1) * (9 * (p' + 1) + 1)) * ((q + 1) * (9 * (p' + 1) + 1)))) * (6 * (p' + 1) * (p' + 1))

theorem gb_lo (i : Nat) : Q.Le (invSucc p' * mq (i + 1)) (gb p' q (i + 1)) := by
  have h : ((i : Int) + 1) * ((p' : Int) + 1) * 1 ≤ ((i : Int) + 1) * ((p' : Int) + 1) * ((q : Int) + 1) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.mul_nonneg (by omega) (by omega))
  unfold gb qr Q.Le mq ofInt
  simp only [mul_num, mul_den, show (invSucc p').num = 1 from rfl, show (invSucc p').den = p' + 1 from rfl]
  push_cast
  exact le_of_le_of_eq (le_of_eq_of_le (by iring) h) (by iring)

theorem gb_hi (i : Nat) : Q.Le (mq 9 * mq (i + 1)) (mq (9 * (p' + 1)) * gb p' q (i + 1)) := by
  have h : ((i : Int) + 1) * ((p' : Int) + 1) * 1 ≤ ((i : Int) + 1) * ((p' : Int) + 1) * ((q : Int) + 1) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (Int.mul_nonneg (by omega) (by omega))
  unfold gb qr Q.Le mq ofInt
  simp only [mul_num, mul_den, show (invSucc p').num = 1 from rfl, show (invSucc p').den = p' + 1 from rfl]
  push_cast
  exact le_of_le_of_eq (le_of_eq_of_le (by iring) (Int.mul_le_mul_of_nonneg_left h (by decide : (0 : Int) ≤ 9))) (by iring)

theorem bI_nonneg (i : Nat) : R.Le (R.ofQ 0) (bIo p' q i) :=
  R.ofQ_le (Q.le_trans (Q.mul_nonneg (invSucc_nonneg _) (ofInt_nonneg _)) (gb_lo p' q i))

/-- **`e^{9m} e^{−πm²/x} ≤ K m^{−2}`**. -/
theorem coreG (i : Nat) :
    R.Le (R.exp (R.ofQ (mq 9) * mIo i) * R.exp (-(ga p' q * (bIo p' q i * bIo p' q i))))
      (R.ofQ (mq (kCo p' q)) * r2 i) := by
  have hb0 := bI_nonneg p' q i
  have h1 : R.Le (R.ofQ (mq 9) * mIo i) (R.ofQ (mq (9 * (p' + 1))) * bIo p' q i) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulO _ _))) (R.le_trans (R.ofQ_le (gb_hi p' q i))
      (R.le_of_eqv (ofQ_mulO _ _)))
  have hG := gl_bd (9 * (p' + 1)) (ga_ge p' q) (ga_le p' q) hb0
  have h2 : R.Le (R.exp (-bIo p' q i)) (R.ofQ (mq (6 * (p' + 1) * (p' + 1))) * r2 i) :=
    R.le_trans (R.exp_mono (R.neg_le_neg (R.ofQ_le (gb_lo p' q i)))) (R.le_trans (exp_neg_lin_le p' (i + 1))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (r2_anti (Nat.le_succ i))))
  refine R.le_trans (R.le_trans (R.mul_le_mul_nonneg (R.exp_mono h1) (R.exp_nonneg _)) (R.le_of_eqv
    (R.mul_comm _ _))) (R.le_trans hG (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h2)
      (R.le_of_eqv ?_)))
  exact RE.eqv [r2 i]
    (e1 := .mul (.const (mq (eB (4 * (p' + 1) * (((q + 1) * (9 * (p' + 1) + 1)) * ((q + 1) * (9 * (p' + 1) + 1)))))))
      (.mul (.const (mq (6 * (p' + 1) * (p' + 1)))) (.var 0)))
    (e2 := .mul (.const (mq (kCo p' q))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold kCo
      generalize eB (4 * (p' + 1) * (((q + 1) * (9 * (p' + 1) + 1)) * ((q + 1) * (9 * (p' + 1) + 1)))) = E
      unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; iring

/-! ## The derivative series -/

/-- `d'_i = 2πi m (e(mα) − e(−mα)) e^{−πm²/x}`, `m = i + 1`. -/
def twd1 (α : R) (i : Nat) : Cx :=
  (ofR (mIo i) * c2pi) * ((ee (mIo i * α) + -ee (-(mIo i * α))) * gC p' q (i + 1))

theorem mI_nonneg (i : Nat) : R.Le (R.ofQ 0) (mIo i) := R.ofQ_le (ofInt_nonneg _)

theorem mI_le_exp (i : Nat) : R.Le (mIo i) (R.exp (R.ofQ (mq 9) * mIo i)) :=
  R.le_trans (R.le_exp_self (mI_nonneg i)) (R.exp_mono (R.le_trans (R.le_of_eqv (RE.eqv [mIo i]
    (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qrv)) (R.mul_le_mul_nonneg
      (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) (mI_nonneg i))))

theorem twd1_bd (α : R) (i : Nat) : R.Le (norm (twd1 p' q α i)) (R.ofQ (mq (32 * kCo p' q)) * r2 i) := by
  have hM : R.Le (norm (ofR (mIo i) * c2pi)) (mIo i * R.ofQ (mq 8)) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg
      (mI_nonneg i)))) norm_c2pi_le (mI_nonneg i) (norm_nonneg _))
  have hX : R.Le (norm (ee (mIo i * α) + -ee (-(mIo i * α)))) (R.ofQ (mq 4)) :=
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (norm_ee_le _) (R.le_of_eqv_of_le (norm_neg _)
      (norm_ee_le _))) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 2)) (.const (mq 2)))
        (e2 := .const (mq 4)) fun v => by qrv)))
  have hM0 : R.Le (R.ofQ 0) (mIo i * R.ofQ (mq 8)) := R.mul_nonneg (mI_nonneg i) (R.ofQ_le (ofInt_nonneg _))
  have hG : R.Le (norm (gC p' q (i + 1))) (R.exp (-(ga p' q * (bIo p' q i * bIo p' q i)))) :=
    R.le_of_eqv (gC_norm p' q i)
  have hXG : R.Le (norm ((ee (mIo i * α) + -ee (-(mIo i * α))) * gC p' q (i + 1)))
      (R.ofQ (mq 4) * R.exp (-(ga p' q * (bIo p' q i * bIo p' q i)))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 hX hG (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  show R.Le (norm ((ofR (mIo i) * c2pi) * ((ee (mIo i * α) + -ee (-(mIo i * α))) * gC p' q (i + 1)))) _
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hM hXG hM0 (norm_nonneg _)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [mIo i, R.exp (-(ga p' q * (bIo p' q i * bIo p' q i)))]
    (e1 := .mul (.mul (.var 0) (.const (mq 8))) (.mul (.const (mq 4)) (.var 1)))
    (e2 := .mul (.const (mq 32)) (.mul (.var 0) (.var 1))) fun v => by qrv))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (R.mul_le_mul_nonneg
      (mI_le_exp i) (R.exp_nonneg _)) (coreG p' q i))) (R.le_of_eqv ?_))
  exact RE.eqv [r2 i] (e1 := .mul (.const (mq 32)) (.mul (.const (mq (kCo p' q))) (.var 0)))
    (e2 := .mul (.const (mq (32 * kCo p' q))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize kCo p' q = K; unfold Q.Eqv
      simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; iring

theorem twd1_dbound (α : R) : DBound (twd1 p' q α) (32 * kCo p' q) 0 := fun i => twd1_bd p' q α i

/-- `W'_α = Σ d'_i`. -/
def twD1 (α : R) : Cx := dLim (twd1 p' q α) (twd1_dbound p' q α)

/-! ## The pointwise remainder -/

theorem twd_alg (X1 X2 D1 D2 G H M C : Cx) :
    Eqv ((X1 * D1 + X2 * D2) * G + -((X1 + X2) * G) + -(H * ((M * C) * ((X1 + -X2) * G))))
      (G * (X1 * (D1 + -(ofR (R.ofQ 1) + C * (M * H)))) +
        G * (X2 * (D2 + -(ofR (R.ofQ 1) + -(C * (M * H)))))) :=
  CE.eqv [X1, X2, D1, D2, G, H, M, C]
    (e1 := .add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (.var 4))
      (.neg (.mul (.add (.var 0) (.var 1)) (.var 4))))
      (.neg (.mul (.var 5) (.mul (.mul (.var 6) (.var 7)) (.mul (.add (.var 0) (.neg (.var 1))) (.var 4))))))
    (e2 := .add (.mul (.var 4) (.mul (.var 0) (.add (.var 2) (.neg (.add (.const 1)
        (.mul (.var 7) (.mul (.var 6) (.var 5))))))))
      (.mul (.var 4) (.mul (.var 1) (.add (.var 3) (.neg (.add (.const 1)
        (.neg (.mul (.var 7) (.mul (.var 6) (.var 5))))))))))
    (fun v => by cering) (fun v => by cering)

theorem ofR_neg_eqv (x : R) : Eqv (ofR (-x)) (-ofR x) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qrv⟩

/-- **The pointwise remainder of `W`**: `‖d_i(α') − d_i(α) − h d'_i(α)‖ ≤ 512 K h² (i+1)^{−2}` for
  `α' = α + h`, `|h| ≤ 1`. -/
theorem twd_rem {α α' h : R} (hα : R.Eqv α' (α + h)) (hh : R.Le (R.abs h) (R.ofQ 1)) (i : Nat) :
    R.Le (norm (twd p' q α' i + -twd p' q α i + -(ofR h * twd1 p' q α i)))
      ((h * h) * R.ofQ (mq (512 * kCo p' q)) * r2 i) := by
  have hm0 := mI_nonneg i
  have e1 : Eqv (ee (R.ofQ (mq (i + 1)) * α')) (ee (mIo i * α) * ee (mIo i * h)) :=
    eqv_trans (ee_respects (R.eqv_trans (R.mul_respects (R.eqv_refl _) hα) (RE.eqv [mIo i, α, h]
      (e1 := .mul (.var 0) (.add (.var 1) (.var 2))) (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
      fun v => by qrv))) (eqv_symm (ee_add _ _))
  have e2 : Eqv (ee (-(R.ofQ (mq (i + 1)) * α'))) (ee (-(mIo i * α)) * ee (-(mIo i * h))) :=
    eqv_trans (ee_respects (R.eqv_trans (R.neg_respects (R.mul_respects (R.eqv_refl _) hα)) (RE.eqv [mIo i, α, h]
      (e1 := .neg (.mul (.var 0) (.add (.var 1) (.var 2))))
      (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.var 0) (.var 2)))) fun v => by qrv)))
      (eqv_symm (ee_add _ _))
  have eMH : Eqv (c2pi * (ofR (mIo i) * ofR h)) (c2pi * ofR (mIo i * h)) :=
    mul_respects (eqv_refl _) (eqv_symm (ofR_mul' _ _))
  have eMH' : Eqv (-(c2pi * (ofR (mIo i) * ofR h))) (c2pi * ofR (-(mIo i * h))) :=
    eqv_trans (neg_respects eMH) (eqv_trans (neg_mul_rE _ _) (mul_respects (eqv_refl _)
      (eqv_symm (ofR_neg_eqv _))))
  have E : Eqv (twd p' q α' i + -twd p' q α i + -(ofR h * twd1 p' q α i))
      (gC p' q (i + 1) * (ee (mIo i * α) * (ee (mIo i * h) + -(ofR (R.ofQ 1) + c2pi * ofR (mIo i * h)))) +
        gC p' q (i + 1) * (ee (-(mIo i * α)) * (ee (-(mIo i * h)) +
          -(ofR (R.ofQ 1) + c2pi * ofR (-(mIo i * h)))))) := by
    unfold twd twd1
    refine eqv_trans (add_respects (add_respects (mul_respects (add_respects e1 e2) (eqv_refl _))
      (eqv_refl _)) (eqv_refl _)) (eqv_trans (twd_alg _ _ _ _ _ _ _ _) (add_respects ?_ ?_))
    · exact mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects (eqv_refl _)
        (neg_respects (add_respects (eqv_refl _) eMH))))
    · exact mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects (eqv_refl _)
        (neg_respects (add_respects (eqv_refl _) eMH'))))
  -- each bracket: `≤ 2 · 64 (mh)² e^{8m}`
  have hδ : R.Le (R.abs (mIo i * h)) (mIo i) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg hm0)
      (R.eqv_refl _)))) (R.le_trans (R.mul_le_mul_left' hm0 hh) (R.le_of_eqv (RE.eqv [mIo i]
        (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrv)))
  have hδ' : R.Le (R.abs (-(mIo i * h))) (mIo i) := R.le_of_eqv_of_le (R.abs_neg_eqv _) hδ
  have sq1 : R.Eqv ((mIo i * h) * (mIo i * h)) ((mIo i * mIo i) * (h * h)) :=
    RE.eqv [mIo i, h] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qrv
  have sq2 : R.Eqv ((-(mIo i * h)) * (-(mIo i * h))) ((mIo i * mIo i) * (h * h)) :=
    RE.eqv [mIo i, h] (e1 := .mul (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.var 0) (.var 1))))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qrv
  have hT : ∀ δ : R, R.Eqv (δ * δ) ((mIo i * mIo i) * (h * h)) → R.Le (R.abs δ) (mIo i) →
      R.Le (norm (ee δ + -(ofR (R.ofQ 1) + c2pi * ofR δ)))
        (R.ofQ (mq 64) * ((mIo i * mIo i) * (h * h)) * R.exp (R.ofQ (mq 8) * mIo i)) := fun δ hs ha =>
    R.le_trans (eeRem δ) (rmul_le2 (R.le_of_eqv (R.mul_respects (R.eqv_refl _) hs))
      (R.exp_mono (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) ha))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.mul_self_nonneg _) (R.mul_self_nonneg _)))
      (R.exp_nonneg _))
  have hR0 : R.Le (R.ofQ 0) (R.ofQ (mq 64) * ((mIo i * mIo i) * (h * h)) * R.exp (R.ofQ (mq 8) * mIo i)) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.mul_self_nonneg _)
      (R.mul_self_nonneg _))) (R.exp_nonneg _)
  have b1 := R.le_trans (norm_mul_le _ _) (rmul_le2 (norm_ee_le (mIo i * α)) (hT _ sq1 hδ)
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  have b2 := R.le_trans (norm_mul_le _ _) (rmul_le2 (norm_ee_le (-(mIo i * α))) (hT _ sq2 hδ')
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  have hG0 := norm_nonneg (gC p' q (i + 1))
  refine R.le_of_eqv_of_le (norm_respects E) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' hG0 b1))
    (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' hG0 b2))) ?_))
  -- `m² ≤ 2 e^m`, then `coreG`
  have mm := sq_le_2exp hm0
  have core := coreG p' q i
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm (gC p' q (i + 1)), mIo i * mIo i, h * h,
      R.exp (R.ofQ (mq 8) * mIo i)]
    (e1 := .add (.mul (.var 0) (.mul (.const (mq 2)) (.mul (.mul (.const (mq 64)) (.mul (.var 1) (.var 2)))
        (.var 3))))
      (.mul (.var 0) (.mul (.const (mq 2)) (.mul (.mul (.const (mq 64)) (.mul (.var 1) (.var 2))) (.var 3)))))
    (e2 := .mul (.mul (.var 2) (.const (mq 256))) (.mul (.var 1) (.mul (.var 3) (.var 0)))) fun v => by qrvN)) ?_
  have hHH := R.mul_self_nonneg h
  refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hHH (R.ofQ_le (ofInt_nonneg _))) (R.mul_le_mul_nonneg mm
    (R.mul_nonneg (R.exp_nonneg _) hG0))) ?_
  have e9 : R.Eqv (R.ofQ (mq 2) * R.exp (mIo i) * (R.exp (R.ofQ (mq 8) * mIo i) * norm (gC p' q (i + 1))))
      (R.ofQ (mq 2) * (R.exp (R.ofQ (mq 9) * mIo i) * R.exp (-(ga p' q * (bIo p' q i * bIo p' q i))))) := by
    refine R.eqv_trans (RE.eqv [R.exp (mIo i), R.exp (R.ofQ (mq 8) * mIo i), norm (gC p' q (i + 1))]
      (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.const (mq 2)) (.mul (.mul (.var 0) (.var 1)) (.var 2))) fun v => by qrv)
      (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_trans (R.eqv_symm (R.exp_add _ _))
        (R.exp_respects (RE.eqv [mIo i] (e1 := .add (.var 0) (.mul (.const (mq 8)) (.var 0)))
          (e2 := .mul (.const (mq 9)) (.var 0)) fun v => by qrv))) (gC_norm p' q i)))
  refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hHH (R.ofQ_le (ofInt_nonneg _))) (R.le_trans
    (R.le_of_eqv e9) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) core))) (R.le_of_eqv ?_)
  exact RE.eqv [h * h, r2 i]
    (e1 := .mul (.mul (.var 0) (.const (mq 256))) (.mul (.const (mq 2)) (.mul (.const (mq (kCo p' q))) (.var 1))))
    (e2 := .mul (.mul (.var 0) (.const (mq (512 * kCo p' q)))) (.var 1)) fun v => by
      simp only [RE.ev]; generalize kCo p' q = K; unfold Q.Eqv
      simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; iring

theorem twW_alg (A B T : Cx) : Eqv ((ofR (R.ofQ 1) + A) + -(ofR (R.ofQ 1) + B) + -T) (A + -B + -T) :=
  CE.eqv [A, B, T] (e1 := .add (.add (.add (.const 1) (.var 0)) (.neg (.add (.const 1) (.var 1)))) (.neg (.var 2)))
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (fun v => by cering) (fun v => by cering)

/-- **`W` is differentiable in the shift**: `‖W_{α+h} − W_α − h W'_α‖ ≤ 1024 K h²` for `|h| ≤ 1`. -/
theorem twW_rem {α α' h : R} (hα : R.Eqv α' (α + h)) (hh : R.Le (R.abs h) (R.ofQ 1)) :
    R.Le (norm (twW p' q α' + -twW p' q α + -(ofR h * twD1 p' q α)))
      ((h * h) * R.ofQ (mq (512 * kCo p' q)) * R.ofQ (mq (0 + 2))) := by
  unfold twW twD twD1
  refine R.le_of_eqv_of_le (norm_respects (twW_alg _ _ _)) (dLim_rem _ _ _ _
    (R.mul_nonneg (R.mul_self_nonneg h) (R.ofQ_le (ofInt_nonneg _))) fun i => twd_rem p' q hα hh i)

end

end Cx

end TDLean.Constructive
