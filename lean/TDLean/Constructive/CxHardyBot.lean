/-
  TDLean.Constructive.CxHardyBot -- **G6i (Hardy): the kernel integral is `Ξ`**.

  On `x ≥ 0` the integrand of `Cx.xi_HlF` is `H(x)e^{itx/2}` (`Cx.HlF_eq`), so
  `Ξ(t) = (1/4 + t²)·Re ∫_0^∞ H(x)e^{itx/2} dx`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyComb
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `e^{−(1/4 − it/2)x} = e^{−x/4}e^{itx/2}`. -/
theorem eL_split (t x : R) : Eqv (eL (ccH t) x) (eq4 (-ofR x) * phH t x) := by
  refine eqv_trans (exp_respects ?_) (exp_add _ _)
  exact ⟨RE.eqv [t, x] (e1 := .neg (.add (.mul (.const (invSucc 3)) (.var 1)) (.neg (.mul (.neg (.mul (.const (invSucc 1)) (.var 0))) (.const 0)))))
      (e2 := .add (.add (.mul (.const (invSucc 3)) (.neg (.var 1))) (.neg (.mul (.const 0) (.neg (.const 0)))))
        (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const 0))))) fun v => by simp only [RE.ev]; qeq,
    RE.eqv [t, x] (e1 := .neg (.add (.mul (.const (invSucc 3)) (.const 0)) (.mul (.neg (.mul (.const (invSucc 1)) (.var 0))) (.var 1))))
      (e2 := .add (.add (.mul (.const (invSucc 3)) (.neg (.const 0))) (.mul (.const 0) (.neg (.var 1))))
        (.add (.mul (.const 0) (.const 0)) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1)))) fun v => by simp only [RE.ev]; qeq⟩

/-- `e^{(1/4 + it/2)x} = e^{x/4}e^{itx/2}`. -/
theorem wl_split (t x : R) : Eqv (exp (wLine t * ofR x)) (eq4 (ofR x) * phH t x) := by
  refine eqv_trans (exp_respects ?_) (exp_add _ _)
  exact ⟨RE.eqv [t, x] (e1 := .add (.mul (.const (invSucc 3)) (.var 1)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const 0))))
      (e2 := .add (.add (.mul (.const (invSucc 3)) (.var 1)) (.neg (.mul (.const 0) (.const 0))))
        (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const 0))))) fun v => by simp only [RE.ev]; qeq,
    RE.eqv [t, x] (e1 := .add (.mul (.const (invSucc 3)) (.const 0)) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1)))
      (e2 := .add (.add (.mul (.const (invSucc 3)) (.const 0)) (.mul (.const 0) (.var 1)))
        (.add (.mul (.const 0) (.const 0)) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1)))) fun v => by simp only [RE.ev]; qeq⟩

theorem thT_split' (w : Cx) (m : Nat) (u : R) : Eqv (thT w m u) (exp (w * ofR u) * tmC m (ofR u)) := by
  refine eqv_trans (exp_add _ _) (mul_respects (eqv_refl _) (eqv_symm ?_))
  exact eqv_trans (exp_respects (eqv_trans (mul_respects (eqv_refl _) (exp_ofR u)) (negmul_ofR _ _)))
    (exp_respects (eqv_symm (neg_ofR' _)))

theorem hlf_alg (N P X S : Cx) :
    Eqv (ofR (R.ofQ (invSucc 1)) * (N * P) + ofR (R.ofQ (-1)) * ((X * P) * S)) ((ofR (R.ofQ (invSucc 1)) * N + -(X * S)) * P) :=
  ⟨RE.eqv [(N).re, (N).im, (P).re, (P).im, (X).re, (X).im, (S).re, (S).im]
      (e1 := (.add (.add (.mul (.const (invSucc 1)) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.neg (.mul (.const 0) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))) (.add (.mul (.const (-1)) (.add (.mul (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3)))) (.var 6)) (.neg (.mul (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2))) (.var 7))))) (.neg (.mul (.const 0) (.add (.mul (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3)))) (.var 7)) (.mul (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2))) (.var 6))))))))
      (e2 := (.add (.mul (.add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))) (.var 2)) (.neg (.mul (.add (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0))) (.neg (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))) (.var 3)))))
      fun v => by simp only [RE.ev]; qeq,
    RE.eqv [(N).re, (N).im, (P).re, (P).im, (X).re, (X).im, (S).re, (S).im]
      (e1 := (.add (.add (.mul (.const (invSucc 1)) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.mul (.const 0) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))) (.add (.mul (.const (-1)) (.add (.mul (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3)))) (.var 7)) (.mul (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2))) (.var 6)))) (.mul (.const 0) (.add (.mul (.add (.mul (.var 4) (.var 2)) (.neg (.mul (.var 5) (.var 3)))) (.var 6)) (.neg (.mul (.add (.mul (.var 4) (.var 3)) (.mul (.var 5) (.var 2))) (.var 7))))))))
      (e2 := (.add (.mul (.add (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))) (.var 3)) (.mul (.add (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0))) (.neg (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))) (.var 2))))
      fun v => by simp only [RE.ev]; qeq⟩

theorem negone_ofR : Eqv (ofR (-R.ofQ 1)) (ofR (R.ofQ (-1))) := ofR_respects' (RE.eqv [] (e1 := .neg (.const 1)) (e2 := .const (-1))
  fun _ => Q.eqv_refl _)

section HlFeq
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

include hy0 hcos in
/-- **`GV(1/4 + it/2)(x) = e^{x/4}e^{itx/2}ψ(eˣ)`** for `0 ≤ x ≤ A`. -/
theorem GV_eq (t : R) {x : R} (h0 : R.Le (R.ofQ 0) x) (h1 : R.Le x (R.ofQ (mq A))) :
    Eqv (GV (wLine t) x) ((eq4 (ofR x) * phH t x) * psiT A hy0 hcos (ofR x)) := by
  have hx : sBox A y0 (ofR x) := sBox_ofR A hy0 (R.le_trans (R.ofQ_le (qneg_nonpos (ofInt_nonneg _))) h0) h1
  have db := tmC_dbound (sbox_hk A hcos) hx
  have hr := R.rpos_of_nonneg h0
  have e1 : ∀ m, Eqv (thTc (wLine t) m x) (exp (wLine t * ofR x) * tmC m (ofR x)) := fun m =>
    eqv_trans (exp_respects (add_respects (mul_respects (eqv_refl _) (ofR_respects' hr))
      (neg_respects (ofR_respects' (R.mul_respects (R.eqv_refl _) (R.exp_respects hr)))))) (thT_split' _ m x)
  have dbc := DBound_cmul (exp (wLine t * ofR x)) db
  unfold GV Gv tsumR
  refine eqv_trans (dLim_congr _ dbc e1) (eqv_trans (dLim_cmul _ db dbc) ?_)
  exact mul_respects (wl_split t x) (eqv_symm (eqv_trans (psiT_eq A hy0 hcos hx) (dLim_congr _ _ (fun _ => eqv_refl _))))

include hy0 hcos in
/-- **The integrand of `Cx.xi_HlF` is `H(x)e^{itx/2}`** for `0 ≤ x ≤ A`. -/
theorem HlF_eq (t : R) {x : R} (h0 : R.Le (R.ofQ 0) x) (h1 : R.Le x (R.ofQ (mq A))) :
    Eqv (HlF t x) (HT A hy0 hcos (ofR x) * phH t x) :=
  eqv_trans (add_respects (mul_respects (eqv_refl _) (eL_split t x)) (mul_respects negone_ofR (GV_eq A hy0 hcos t h0 h1)))
    (hlf_alg _ _ _ _)

end HlFeq

/-! ### The tail of `∫_0^∞ H(x)e^{itx/2} dx` -/

/-- **`|H(x)e^{itx/2}| ≤ 9e^{−x/4}`** for `x ≥ 0`. -/
theorem HlF_bd (t : R) {u : R} (hu : R.Le (R.ofQ 0) u) :
    R.Le (norm (HlF t u)) (R.ofQ (mq 9) * R.exp (-(R.ofQ (invSucc 3) * u))) := by
  have hr := R.rpos_of_nonneg hu
  have heu : R.Le (R.ofQ 1) (R.exp u) := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 1) (.const 0))
    fun v => by qr2)) (R.add_le_add (R.le_refl _) hu)) (R.one_add_le_exp hu)
  have hw : R.Le (R.exp u) (exp (ofR u)).re := R.le_of_eqv (R.eqv_symm (exp_ofR u).1)
  -- the theta part
  have tb : ∀ m, R.Le (norm (thTc (wLine t) m u)) ((R.ofQ (mq 2) * R.exp (R.ofQ (invSucc 3) * u)) *
      ((R.ofQ (mq 2) * R.exp (-R.exp u)) * r2 m)) := fun m => by
    have e : Eqv (thTc (wLine t) m u) (exp (wLine t * ofR u) * tmC m (ofR u)) :=
      eqv_trans (exp_respects (add_respects (mul_respects (eqv_refl _) (ofR_respects' hr))
        (neg_respects (ofR_respects' (R.mul_respects (R.eqv_refl _) (R.exp_respects hr)))))) (thT_split' _ m u)
    refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_mul_le _ _) (rmul_le2 ?_ (tmC_big heu hw m)
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (norm_nonneg _)))
    exact R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (R.exp_respects
      (RE.eqv [t, u] (e1 := .add (.mul (.const (invSucc 3)) (.var 1)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const 0))))
        (e2 := .mul (.const (invSucc 3)) (.var 1)) fun v => by simp only [RE.ev]; qeq))))
  have c0 : R.Le (R.ofQ 0) ((R.ofQ (mq 2) * R.exp (R.ofQ (invSucc 3) * u)) * (R.ofQ (mq 2) * R.exp (-R.exp u))) :=
    R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _))
  have gvb : R.Le (norm (GV (wLine t) u)) (((R.ofQ (mq 2) * R.exp (R.ofQ (invSucc 3) * u)) * (R.ofQ (mq 2) * R.exp (-R.exp u))) *
      R.ofQ (mq (0 + 2))) := by
    unfold GV Gv tsumR
    exact dLim_norm_real _ c0 fun m => R.le_trans (tb m) (R.le_of_eqv (RE.eqv [R.ofQ (mq 2) * R.exp (R.ofQ (invSucc 3) * u),
      R.ofQ (mq 2) * R.exp (-R.exp u), r2 m] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      fun v => by qring))
  -- `e^{u/4 − eᵘ} ≤ e^{−u/4}`
  have hx : R.Le (R.exp (R.ofQ (invSucc 3) * u) * R.exp (-R.exp u)) (R.exp (-(R.ofQ (invSucc 3) * u))) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_add _ _))) (R.exp_mono ?_)
    have h1 := R.one_add_le_exp hu
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)) (R.le_trans (R.le_of_eqv (RE.eqv [u]
      (e1 := .add (.mul (.const (invSucc 3)) (.var 0)) (.neg (.add (.const 1) (.var 0))))
      (e2 := .add (.neg (.mul (.const (invSucc 3)) (.var 0))) (.add (.neg (.const 1)) (.neg (.mul (.const (invSucc 1)) (.var 0)))))
      fun v => by simp only [RE.ev]; qeq)) (R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.add_le_add (R.ofQ_le
        (show Q.Le (-1) 0 by unfold Q.Le; decide) |> fun h => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 1)) (e2 := .const (-1))
          fun _ => Q.eqv_refl _)) h) (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) hu))) (R.le_of_eqv (RE.eqv []
            (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide))))
        (R.le_of_eqv (RE.eqv [R.ofQ (invSucc 3) * u] (e1 := .add (.neg (.var 0)) (.const 0)) (e2 := .neg (.var 0)) fun v => by qr2))))
  have elb : R.Le (norm (ofR (R.ofQ (invSucc 1)) * eL (ccH t) u)) (R.exp (-(R.ofQ (invSucc 3) * u))) := by
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg
      (R.ofQ_le (invSucc_nonneg 1))))) (norm_exp_le2 _) (R.ofQ_le (invSucc_nonneg 1)) (norm_nonneg _)) (R.le_of_eqv ?_))
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.exp_respects (RE.eqv [t, u]
      (e1 := .neg (.add (.mul (.const (invSucc 3)) (.var 1)) (.neg (.mul (.neg (.mul (.const (invSucc 1)) (.var 0))) (.const 0)))))
      (e2 := .neg (.mul (.const (invSucc 3)) (.var 1))) fun v => by simp only [RE.ev]; qeq)))) ?_
    exact RE.eqv [R.exp (-(R.ofQ (invSucc 3) * u))] (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0)))
      (e2 := .var 0) fun v => by simp only [RE.ev]; qeq
  have gvb' : R.Le (norm (ofR (-R.ofQ 1) * GV (wLine t) u)) (R.ofQ (mq 8) * R.exp (-(R.ofQ (invSucc 3) * u))) := by
    have n1 : R.Le (norm (ofR (-R.ofQ 1))) (R.ofQ 1) :=
      R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.eqv_trans (R.abs_neg_eqv _) (R.abs_of_nonneg (R.ofQ_le (by unfold Q.Le; decide)))))
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 n1 gvb (R.ofQ_le (by unfold Q.Le; decide)) (norm_nonneg _))
      (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hx)))
    exact RE.eqv [R.exp (R.ofQ (invSucc 3) * u), R.exp (-R.exp u)]
      (e1 := .mul (.const 1) (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 1))) (.const (mq (0 + 2)))))
      (e2 := .mul (.const (mq 8)) (.mul (.var 0) (.var 1))) fun v => by simp only [RE.ev]; qeq
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add elb gvb') (R.le_of_eqv ?_))
  exact RE.eqv [R.exp (-(R.ofQ (invSucc 3) * u))] (e1 := .add (.var 0) (.mul (.const (mq 8)) (.var 0)))
    (e2 := .mul (.const (mq 9)) (.var 0)) fun v => by simp only [RE.ev]; qeq

/-- `e^{−i/4} ≤ 256E₁(i+1)^{−2}`. -/
theorem exp_neg_quarter_i (i : Nat) : R.Le (R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq i)))) (R.ofQ (mq (256 * E1)) * r2 i) := by
  have hy : R.Le (R.ofQ 0) (R.ofQ (invSucc 7 * mq (i + 1))) := R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (ofInt_nonneg _))
  have sq := exp_neg_sq hy
  have h1 : R.Le (R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq i)))) (R.exp (R.ofQ 1) * R.exp (-R.ofQ (invSucc 7 * mq (i + 1)))) := by
    refine R.le_trans (R.exp_mono ?_) (R.le_of_eqv (R.exp_add _ _))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.mul (.const (invSucc 3)) (.const (mq i))))
      (e2 := .const (-(invSucc 3 * mq i))) fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (RE.eqv []
        (e1 := .const (1 + -(invSucc 7 * mq (i + 1)))) (e2 := .add (.const 1) (.neg (.const (invSucc 7 * mq (i + 1))))) fun _ => Q.eqv_refl _)))
    unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring_nf; omega
  have h2 : R.Le (R.exp (-R.ofQ (invSucc 7 * mq (i + 1)))) (R.ofQ (mq 256) * (R.ofQ (invSucc i) * R.ofQ (invSucc i))) := by
    refine div_sq i (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 64)) sq) |> fun h =>
      R.le_trans h (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 64)) (.const 4)) (e2 := .const (mq 256)) fun v => by
        simp only [RE.ev]; decide)))
    exact RE.eqv [R.exp (-R.ofQ (invSucc 7 * mq (i + 1)))] (e1 := .mul (.var 0) (.const (mq ((i + 1) * (i + 1)))))
      (e2 := .mul (.const (mq 64)) (.mul (.var 0) (.mul (.const (invSucc 7 * mq (i + 1))) (.const (invSucc 7 * mq (i + 1))))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring
  refine R.le_trans h1 (R.le_trans (rmul_le2 exp_one_le_E1 h2 (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (R.le_of_eqv ?_))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rpow2 i)))
  exact RE.eqv [R.ofQ (invSucc i) * R.ofQ (invSucc i)] (e1 := .mul (.const (mq E1)) (.mul (.const (mq 256)) (.var 0)))
    (e2 := .mul (.const (mq (256 * E1))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize E1 = e; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- The tail constant `9·256E₁·e^{−(U+1)/4}`. -/
abbrev cH (U : Nat) : R := R.ofQ (mq (9 * (256 * E1))) * R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (U + 1))))

theorem cH_nonneg (U : Nat) : R.Le (R.ofQ 0) (cH U) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)

/-- **`|∫_0^∞ H e^{itx/2} − ∫_0^{U+1} H e^{itx/2}| ≤ 4·9·256E₁e^{−(U+1)/4}`.** -/
theorem HlF_tail (t : R) (U : Nat) {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (HlF t) ω) (hD : RDecay (HlF t) K) :
    R.Le (norm (HInt (HlF t) hU hD + -intI (HlF t) (hU (U + 1)) (zero_abs_le (U + 1)) (mq_abs_le (U + 1))))
      ((R.ofQ (mq 2) * cH U) * R.ofQ (mq (0 + 2))) := by
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm (hpiece_dsum hU U)))))
    (HInt_tail hU hD U (cH_nonneg U) fun i u hu => ?_)
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (ofInt_nonneg _)) hu
  refine R.le_trans (HlF_bd t hu0) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (b := R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (U + 1)))) * (R.ofQ (mq (256 * E1)) * r2 i)) ?_) (R.le_of_eqv ?_))
  · exact R.le_trans (R.exp_mono (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) hu)))
      (R.le_trans (R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.mul (.const (invSucc 3)) (.const (mq (U + 1 + i)))))
        (e2 := .add (.neg (.mul (.const (invSucc 3)) (.const (mq (U + 1))))) (.neg (.mul (.const (invSucc 3)) (.const (mq i)))))
        fun v => by simp only [RE.ev]; qeq)) (R.exp_add _ _))) (R.mul_le_mul_left' (R.exp_nonneg _) (exp_neg_quarter_i i)))
  · exact RE.eqv [R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (U + 1)))), r2 i]
      (e1 := .mul (.const (mq 9)) (.mul (.var 0) (.mul (.const (mq (256 * E1))) (.var 1))))
      (e2 := .mul (.mul (.const (mq (9 * (256 * E1)))) (.var 0)) (.var 1)) fun v => by
        simp only [RE.ev]; generalize E1 = e; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-! ### `Re Bot(t) = 2 Re ∫_0^{U+1} H(x)e^{itx/2} dx` -/

theorem real_mul_conj {H P : Cx} (h : R.Eqv H.im (R.ofQ 0)) : Eqv (H * conj P) (conj (H * P)) :=
  ⟨R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects h (R.eqv_refl _)))) (R.eqv_trans
      (RE.eqv [H.re, P.re, P.im] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.neg (.var 2)))))
        (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) fun v => by simp only [RE.ev]; qeq)
      (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_symm h) (R.eqv_refl _))))),
    R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects h (R.eqv_refl _))) (R.eqv_trans
      (RE.eqv [H.re, P.re, P.im] (e1 := .add (.mul (.var 0) (.neg (.var 2))) (.mul (.const 0) (.var 1)))
        (e2 := .neg (.add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1)))) fun v => by simp only [RE.ev]; qeq)
      (R.neg_respects (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_symm h) (R.eqv_refl _)))))⟩

theorem phH_neg (t x : R) : Eqv (phH t (-x)) (conj (phH t x)) := by
  have e : Eqv (cHt t * ofR (-x)) ⟨R.ofQ 0, -(R.ofQ (invSucc 1) * t * x)⟩ :=
    ⟨RE.eqv [t, x] (e1 := .add (.mul (.const 0) (.neg (.var 1))) (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const 0))))
        (e2 := .const 0) fun v => by simp only [RE.ev]; qeq,
      RE.eqv [t, x] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.neg (.var 1))))
        (e2 := .neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1))) fun v => by simp only [RE.ev]; qeq⟩
  have e2 : Eqv (cHt t * ofR x) ⟨R.ofQ 0, R.ofQ (invSucc 1) * t * x⟩ :=
    ⟨RE.eqv [t, x] (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const 0))))
        (e2 := .const 0) fun v => by simp only [RE.ev]; qeq,
      RE.eqv [t, x] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1)))
        (e2 := .mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1)) fun v => by simp only [RE.ev]; qeq⟩
  refine eqv_trans (exp_respects e) (eqv_trans ?_ (conj_respects (exp_respects (eqv_symm e2))))
  exact ⟨R.mul_respects (R.eqv_refl _) (R.cos_neg _), R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.sin_neg _))
    (RE.eqv [R.exp (R.ofQ 0), R.sin (R.ofQ (invSucc 1) * t * x)] (e1 := .mul (.var 0) (.neg (.var 1))) (e2 := .neg (.mul (.var 0) (.var 1)))
      fun v => by qring)⟩

section BotRe
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

include hy0 hcos in
theorem HT_im_zero {x : R} (h1 : R.Le (R.ofQ (-(mq A))) x) (h2 : R.Le x (R.ofQ (mq A))) :
    R.Eqv (HT A hy0 hcos (ofR x)).im (R.ofQ 0) := by
  have e := HT_real A hy0 hcos h1 h2 (qtE_dbound A hy0 hcos h1 h2)
  have dz := dLim_im_zero (qtE_dbound A hy0 hcos h1 h2) (fun n => R.eqv_refl _)
  refine R.eqv_trans e.2 ?_
  change R.Eqv (R.ofQ (invSucc 1) * R.ofQ 0 + R.ofQ 0 * R.exp (R.ofQ (invSucc 3) * -x) +
    -(R.exp (R.ofQ (invSucc 3) * x) * (dLim (qt x) _).im + R.ofQ 0 * (dLim (qt x) _).re)) (R.ofQ 0)
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.add_respects (R.mul_respects (R.eqv_refl _) dz) (R.eqv_refl _)))) ?_
  exact RE.eqv [R.exp (R.ofQ (invSucc 3) * -x), R.exp (R.ofQ (invSucc 3) * x), (dLim (qt x) (qtE_dbound A hy0 hcos h1 h2)).re]
    (e1 := .add (.add (.mul (.const (invSucc 1)) (.const 0)) (.mul (.const 0) (.var 0))) (.neg (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.var 2)))))
    (e2 := .const 0) fun v => by simp only [RE.ev]; qeq

theorem Kf_resp (t : R) (U : Nat) (y : Q) {s s' : R} (e : R.Eqv s s') :
    Eqv (Kf A hy0 hcos U y t s) (Kf A hy0 hcos U y t s') :=
  mul_respects (HT_resp A hy0 hcos ⟨R.clampQ_respects _ _ e, R.eqv_refl _⟩)
    (exp_respects (mul_respects (eqv_refl _) (ofR_respects' (R.clampQ_respects _ _ e))))

include hy0 hcos in
/-- **`Re Bot(t) = 2 Re ∫_0^{U+1} H(x)e^{itx/2} dx`.** -/
theorem bot_re (hy : Q.Le y0 2) {U A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hUA : U + 1 ≤ A')
    (hy1 : Q.Le (y1 + mq 4 * rho m) y0) (hy10 : Q.Le 0 y1) (t : R) {M : Nat} (hUM : U + 1 ≤ M) {ωK : Nat → Nat}
    (hK : UCI (Kf A hy0 hcos U 0 t) M ωK) (hc : Q.Le (Q.abs (-(mq (U + 1)))) (mq M)) (hd : Q.Le (Q.abs (mq (U + 1))) (mq M))
    {ω : Nat → Nat → Nat} (hUH : LocUC (HlF t) ω) :
    R.Eqv (intI (Kf A hy0 hcos U 0 t) hK hc hd).re
      ((intI (HlF t) (hUH (U + 1)) (zero_abs_le (U + 1)) (mq_abs_le (U + 1))).re +
        (intI (HlF t) (hUH (U + 1)) (zero_abs_le (U + 1)) (mq_abs_le (U + 1))).re) := by
  have hKe : ∀ x y, R.Eqv x y → Eqv (Kf A hy0 hcos U 0 t x) (Kf A hy0 hcos U 0 t y) := fun x y e => Kf_resp A hy0 hcos t U 0 e
  have l1 : Q.Lt (-mq (U + 1)) 0 := by
    unfold Q.Lt mq ofInt; simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  have l2 : Q.Lt 0 (mq (U + 1)) := by
    unfold Q.Lt mq ofInt; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  have h0M : Q.Le (Q.abs 0) (mq M) := zero_abs_le M
  have sp := intI_split hK hKe hc h0M hd l1 l2
  have hHM := hUH M
  have hUA' : Q.Le (mq (U + 1)) (mq A) := rHk_q2' (by omega)
  -- the right half
  have rgt : Eqv (intI (Kf A hy0 hcos U 0 t) hK h0M hd) (intI (HlF t) hHM h0M hd) :=
    intI_congr_on hK hHM h0M hd h0M hd (Q.le_of_lt l2) fun q hq1 hq2 => by
      have cl : R.Eqv (R.clampQ (-(mq (U + 1))) (mq (U + 1)) (R.ofQ q)) (R.ofQ q) :=
        R.clampQ_eqv (R.ofQ_le (Q.le_trans (Q.le_of_lt l1) hq1)) (R.ofQ_le hq2)
      have hpe : Eqv (hp 0 (-(mq (U + 1))) (mq (U + 1)) (R.ofQ q)) (ofR (R.ofQ q)) := ⟨cl, R.eqv_refl _⟩
      show Eqv (HT A hy0 hcos (hp 0 (-(mq (U + 1))) (mq (U + 1)) (R.ofQ q)) * phH t (clU U (R.ofQ q))) (HlF t (R.ofQ q))
      exact eqv_trans (mul_respects (HT_resp A hy0 hcos hpe) (exp_respects (mul_respects (eqv_refl _) (ofR_respects' cl))))
        (eqv_symm (HlF_eq A hy0 hcos t (R.ofQ_le hq1) (R.ofQ_le (Q.le_trans hq2 hUA'))))
  have rgt' : Eqv (intI (HlF t) hHM h0M hd) (intI (HlF t) (hUH (U + 1)) (zero_abs_le (U + 1)) (mq_abs_le (U + 1))) :=
    intI_congr _ _ _ _ _ _ (fun _ => eqv_refl _)
  -- the left half, reflected
  have hneg : ∀ x : R, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs (R.ofQ 0 + -x)) (R.ofQ (mq M)) := fun x hx =>
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [x] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0))
      fun v => by qr2)) (R.abs_neg_eqv x))) hx
  have hKr : UCI (fun x => Kf A hy0 hcos U 0 t (R.ofQ 0 + -x)) M ωK := fun k x y hx hy hxy =>
    hK k _ _ (hneg x hx) (hneg y hy) (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [x, y]
      (e1 := .add (.add (.const 0) (.neg (.var 0))) (.neg (.add (.const 0) (.neg (.var 1))))) (e2 := .neg (.add (.var 0) (.neg (.var 1))))
      fun v => by qr2)) (R.abs_neg_eqv _))) hxy)
  have ha' : Q.Le (Q.abs (0 - mq (U + 1))) (mq M) := Q.le_trans (Q.le_of_eqv (Q.abs_respects (show Q.Eqv (0 - mq (U + 1)) (-(mq (U + 1))) by
    unfold Q.Eqv; show (0 + -mq (U + 1)).num * ((-(mq (U + 1))).den : Int) = (-(mq (U + 1))).num * ((0 + -mq (U + 1)).den : Int)
    simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring))) hc
  have hb' : Q.Le (Q.abs (0 - 0)) (mq M) := Q.le_trans (Q.le_of_eqv (Q.abs_respects (show Q.Eqv (0 - 0) 0 by
    unfold Q.Eqv; show (0 + -0 : Q).num * ((0 : Q).den : Int) = (0 : Q).num * ((0 + -0 : Q).den : Int)
    simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast))) h0M
  have lf := intI_refl 0 hK hKr hKe (Q.le_of_lt l2) h0M hd ha' hb'
  have q1 : Q.Eqv (0 - mq (U + 1)) (-(mq (U + 1))) := by
    unfold Q.Eqv; show (0 + -mq (U + 1)).num * ((-(mq (U + 1))).den : Int) = (-(mq (U + 1))).num * ((0 + -mq (U + 1)).den : Int)
    simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring
  have q2 : Q.Eqv (0 - 0) (0 : Q) := by
    unfold Q.Eqv; show (0 + -0 : Q).num * ((0 : Q).den : Int) = (0 : Q).num * ((0 + -0 : Q).den : Int)
    simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; try iring
  have ep : Eqv (intI (Kf A hy0 hcos U 0 t) hK ha' hb') (intI (Kf A hy0 hcos U 0 t) hK hc h0M) :=
    intI_endpoints hK hK hKe q1 q2 ha' hb' hc h0M
  have cnj : Eqv (intI (fun x => Kf A hy0 hcos U 0 t (R.ofQ 0 + -x)) hKr h0M hd) (intI (fun x => conj (HlF t x)) (uci_conj hHM) h0M hd) :=
    intI_congr_on hKr (uci_conj hHM) h0M hd h0M hd (Q.le_of_lt l2) fun q hq1 hq2 => by
      have hn : R.Eqv (R.ofQ 0 + -R.ofQ q) (-R.ofQ q) := RE.eqv [] (e1 := .add (.const 0) (.neg (.const q))) (e2 := .neg (.const q))
        fun v => by simp only [RE.ev]; qeq
      have lo : R.Le (R.ofQ (-(mq (U + 1)))) (R.ofQ 0 + -R.ofQ q) :=
        R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(mq (U + 1)))) (e2 := .neg (.const (mq (U + 1)))) fun _ => Q.eqv_refl _))
          (R.le_trans (R.neg_le_neg (R.ofQ_le hq2)) (R.le_of_eqv (R.eqv_symm hn)))
      have hi : R.Le (R.ofQ 0 + -R.ofQ q) (R.ofQ (mq (U + 1))) :=
        R.le_trans (R.le_of_eqv hn) (R.le_trans (R.neg_le_neg (R.ofQ_le hq1)) (R.le_trans (R.le_of_eqv (RE.eqv []
          (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)) (R.ofQ_le (ofInt_nonneg _))))
      have cl : R.Eqv (R.clampQ (-(mq (U + 1))) (mq (U + 1)) (R.ofQ 0 + -R.ofQ q)) (-R.ofQ q) :=
        R.eqv_trans (R.clampQ_eqv lo hi) hn
      have hre : R.Le (R.abs (ofR (R.ofQ q)).re) (R.ofQ (mq A')) :=
        R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le hq1))) (R.ofQ_le (Q.le_trans hq2 (rHk_q2' hUA)))
      have him : R.Le (R.abs (ofR (R.ofQ q)).im) (R.ofQ y1) :=
        R.le_trans (R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))) (R.ofQ_le hy10)
      have ev := HT_even A hy0 hcos hy hm hA hy1 hre him
      have hq0A : R.Le (R.ofQ (-(mq A))) (R.ofQ q) := R.ofQ_le (Q.le_trans (qneg_nonpos (ofInt_nonneg _)) hq1)
      have hqA : R.Le (R.ofQ q) (R.ofQ (mq A)) := R.ofQ_le (Q.le_trans hq2 hUA')
      refine eqv_trans (mul_respects (eqv_trans (HT_resp A hy0 hcos (show Eqv (⟨R.clampQ (-(mq (U + 1))) (mq (U + 1)) (R.ofQ 0 + -R.ofQ q),
        R.ofQ 0⟩ : Cx) (-ofR (R.ofQ q)) from ⟨cl, RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by simp only [RE.ev]; decide⟩)) ev)
        (eqv_trans (exp_respects (mul_respects (eqv_refl _) (ofR_respects' cl))) (phH_neg t _))) ?_
      exact eqv_trans (real_mul_conj (HT_im_zero A hy0 hcos hq0A hqA)) (conj_respects (eqv_symm (HlF_eq A hy0 hcos t (R.ofQ_le hq1) hqA)))
  have left : Eqv (intI (Kf A hy0 hcos U 0 t) hK hc h0M) (conj (intI (HlF t) hHM h0M hd)) :=
    eqv_trans (eqv_symm ep) (eqv_trans (eqv_symm lf) (eqv_trans cnj (intI_conj hHM (uci_conj hHM) h0M hd)))
  have tot := eqv_trans sp (add_respects left (eqv_trans rgt rgt'))
  refine R.eqv_trans tot.1 (R.add_respects ?_ (R.eqv_refl _))
  exact (intI_congr hHM (hUH (U + 1)) h0M hd (zero_abs_le (U + 1)) (mq_abs_le (U + 1)) (fun _ => eqv_refl _)).1

end BotRe

end Cx

end TDLean.Constructive
