/-
  TDLean.Constructive.CxNewmanBound -- **the estimate of Newman's contour integral**.

  The sides on `Re s = 1` cancel (`Cx.mid_zero`), and the remaining nine sides are bounded by
  the pointwise bounds of `Cx.CxNewmanEst`: **`‖2πi F(1)‖ ≤` an explicit sum of
  `O(1/R)` terms and terms small for large `N`** (`Cx.newman_bound`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNewmanSplit
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The sides of a rectangle -/

section
variable (F : Cx → Cx) (r : Rct) {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M)

abbrev sBot : Cx :=
  intI (fun t => F (hp r.y1 r.x1 r.x2 t)) (hp_uci hF (Q.le_refl _) (Q.le_of_lt r.hy) M)
    hM.x1 hM.x2
abbrev sRt : Cx :=
  intI (fun t => F (vp r.x2 r.y1 r.y2 t) * cI) (vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) M)
    hM.y1 hM.y2
abbrev sTop : Cx :=
  intI (fun t => F (hp r.y2 r.x1 r.x2 t)) (hp_uci hF (Q.le_of_lt r.hy) (Q.le_refl _) M)
    hM.x1 hM.x2
abbrev sLft : Cx :=
  intI (fun t => F (vp r.x1 r.y1 r.y2 t) * cI) (vp_uci hF (Q.le_refl _) (Q.le_of_lt r.hx) M)
    hM.y1 hM.y2

theorem rint_sides :
    rint F r hF hM = sBot F r hF hM + sRt F r hF hM + -sTop F r hF hM + -sLft F r hF hM := rfl

variable {F r hF hM}

theorem sBot_bd {C : R} (hC : R.Le (R.ofQ 0) C)
    (h : ∀ t, R.Le (norm (F (hp r.y1 r.x1 r.x2 t))) C) :
    R.Le (norm (sBot F r hF hM))
      (C * R.ofQ (Q.abs (r.x2 - r.x1)) + C * R.ofQ (Q.abs (r.x2 - r.x1))) :=
  intI_bound_R _ hM.x1 hM.x2 hC fun t _ => h t

theorem sTop_bd {C : R} (hC : R.Le (R.ofQ 0) C)
    (h : ∀ t, R.Le (norm (F (hp r.y2 r.x1 r.x2 t))) C) :
    R.Le (norm (sTop F r hF hM))
      (C * R.ofQ (Q.abs (r.x2 - r.x1)) + C * R.ofQ (Q.abs (r.x2 - r.x1))) :=
  intI_bound_R _ hM.x1 hM.x2 hC fun t _ => h t

theorem sRt_bd {C : R} (hC : R.Le (R.ofQ 0) C)
    (h : ∀ t, R.Le (norm (F (vp r.x2 r.y1 r.y2 t))) C) :
    R.Le (norm (sRt F r hF hM))
      (C * R.ofQ (Q.abs (r.y2 - r.y1)) + C * R.ofQ (Q.abs (r.y2 - r.y1))) :=
  intI_bound_R _ hM.y1 hM.y2 hC fun t _ => R.le_trans (norm_mul_cI _) (h t)

theorem sLft_bd {C : R} (hC : R.Le (R.ofQ 0) C)
    (h : ∀ t, R.Le (norm (F (vp r.x1 r.y1 r.y2 t))) C) :
    R.Le (norm (sLft F r hF hM))
      (C * R.ofQ (Q.abs (r.y2 - r.y1)) + C * R.ofQ (Q.abs (r.y2 - r.y1))) :=
  intI_bound_R _ hM.y1 hM.y2 hC fun t _ => R.le_trans (norm_mul_cI _) (h t)

end

/-! ## The middle line cancels -/

theorem dci_alg (a b c : Cx) : Eqv ((a + -b) * c) (a * c + -(b * c)) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im]
    (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg
      (.var 3))) (.var 5)))))
    (e2 := (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.add (.mul
      (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
    fun v => by qring,
  RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im]
    (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var
      3))) (.var 4))))
    (e2 := (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.neg (.add (.mul (.var
      2) (.var 5)) (.mul (.var 3) (.var 4))))))
    fun v => by qring⟩

theorem mc_alg (I1 I2 : Cx) : Eqv ((I1 + -I2) + -(I1 + -I2)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [I1.re, I1.im, I2.re, I2.im]
    (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 0) (.neg (.var 2))))))
    (e2 := (.const 0))
    fun v => by qringc,
  RE.eqv [I1.re, I1.im, I2.re, I2.im]
    (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.var 1) (.neg (.var 3))))))
    (e2 := (.const 0))
    fun v => by qringc⟩

/-- **The sides on `Re s = 1` cancel.** -/
theorem mid_zero (T n : Nat) {ωB ωG ωS : Nat → Nat} (hFB : UCS (nRtB T).In (Fn T n) ωB)
    (hG : UCS (nA T).In (Gt T n) ωG) (hS : UCS (nW T).In (St T n) ωS) :
    Eqv (sRt (Gt T n) (nA T) hG (nA_bd T) + -sRt (St T n) (nW T) hS (nW_bd T) +
      -sLft (Fn T n) (nRtB T) hFB (nB_bd T)) (ofR (R.ofQ 0)) := by
  have u1 := vp_uci hG (Q.le_of_lt (nA T).hx) (Q.le_refl _) (nM2 T)
  have u2 := vp_uci hS (Q.le_of_lt (nW T).hx) (Q.le_refl _) (nM2 T)
  have u3 := vp_uci hFB (Q.le_refl _) (Q.le_of_lt (nRtB T).hx) (nM2 T)
  have u2n := uci_neg u2
  have u12 := uci_add u1 u2n
  have e1 := intI_congr u3 u12 (nB_bd T).y1 (nB_bd T).y2 (nA_bd T).y1 (nA_bd T).y2
    fun t => eqv_trans (mul_respects (Fn_eq T n _) (eqv_refl _)) (dci_alg _ _ _)
  have e2 := intI_add u1 u2n u12 (nA_bd T).y1 (nA_bd T).y2
  have e3 := intI_neg u2 u2n (nA_bd T).y1 (nA_bd T).y2
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_trans e1 (eqv_trans e2
    (add_respects (eqv_refl _) e3))))) (mc_alg _ _)

/-! ## Assembling -/

theorem asm_alg (bB rB tB lB bA rA tA lA bW rW tW lW : Cx) :
    Eqv ((bB + rB + -tB + -lB) + (bA + rA + -tA + -lA) + -(bW + rW + -tW + -lW))
      (((bB + rB + -tB) + (bA + -tA + -lA) + -(bW + -tW + -lW)) + ((rA + -rW) + -lB)) :=
  ⟨RE.eqv [bB.re, bB.im, rB.re, rB.im, tB.re, tB.im, lB.re, lB.im, bA.re, bA.im, rA.re, rA.im,
      tA.re, tA.im, lA.re, lA.im, bW.re, bW.im, rW.re, rW.im, tW.re, tW.im, lW.re, lW.im]
    (e1 := (.add (.add (.add (.add (.add (.var 0) (.var 2)) (.neg (.var 4))) (.neg (.var 6)))
      (.add (.add (.add (.var 8) (.var 10)) (.neg (.var 12))) (.neg (.var 14)))) (.neg (.add (.add
      (.add (.var 16) (.var 18)) (.neg (.var 20))) (.neg (.var 22))))))
    (e2 := (.add (.add (.add (.add (.add (.var 0) (.var 2)) (.neg (.var 4))) (.add (.add (.var 8)
      (.neg (.var 12))) (.neg (.var 14)))) (.neg (.add (.add (.var 16) (.neg (.var 20))) (.neg
      (.var 22))))) (.add (.add (.var 10) (.neg (.var 18))) (.neg (.var 6)))))
    fun v => by qring,
  RE.eqv [bB.re, bB.im, rB.re, rB.im, tB.re, tB.im, lB.re, lB.im, bA.re, bA.im, rA.re, rA.im,
      tA.re, tA.im, lA.re, lA.im, bW.re, bW.im, rW.re, rW.im, tW.re, tW.im, lW.re, lW.im]
    (e1 := (.add (.add (.add (.add (.add (.var 1) (.var 3)) (.neg (.var 5))) (.neg (.var 7)))
      (.add (.add (.add (.var 9) (.var 11)) (.neg (.var 13))) (.neg (.var 15)))) (.neg (.add (.add
      (.add (.var 17) (.var 19)) (.neg (.var 21))) (.neg (.var 23))))))
    (e2 := (.add (.add (.add (.add (.add (.var 1) (.var 3)) (.neg (.var 5))) (.add (.add (.var 9)
      (.neg (.var 13))) (.neg (.var 15)))) (.neg (.add (.add (.var 17) (.neg (.var 21))) (.neg
      (.var 23))))) (.add (.add (.var 11) (.neg (.var 19))) (.neg (.var 7)))))
    fun v => by qring⟩

theorem norm3_le (a b c : Cx) :
    R.Le (norm (a + b + c)) (norm a + norm b + norm c) :=
  R.le_trans (norm_add_le _ _) (R.add_le_add (norm_add_le _ _) (R.le_refl _))

theorem norm9_le (a1 a2 a3 a4 a5 a6 a7 a8 a9 : Cx) :
    R.Le (norm ((a1 + a2 + -a3) + (a4 + -a5 + -a6) + -(a7 + -a8 + -a9)))
      ((norm a1 + norm a2 + norm a3) + (norm a4 + norm a5 + norm a6) +
        (norm a7 + norm a8 + norm a9)) := by
  have n3 : ∀ x y z : Cx, R.Le (norm (x + y + -z)) (norm x + norm y + norm z) := fun x y z =>
    R.le_trans (norm3_le _ _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg _)))
  have n3' : ∀ x y z : Cx, R.Le (norm (x + -y + -z)) (norm x + norm y + norm z) := fun x y z =>
    R.le_trans (norm3_le _ _ _) (R.add_le_add (R.add_le_add (R.le_refl _)
      (R.le_of_eqv (norm_neg _))) (R.le_of_eqv (norm_neg _)))
  refine R.le_trans (norm3_le _ _ _) (R.add_le_add (R.add_le_add (n3 _ _ _) (n3' _ _ _))
    (R.le_of_eqv_of_le (norm_neg _) (n3' _ _ _)))

/-! ## Facts about the sides -/

theorem habs_pos (T : Nat) :
    R.Eqv (R.abs (R.ofQ (mq (T + 1)) + -R.ofQ 0)) (R.ofQ (mq (T + 1))) :=
  R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const (mq (T + 1))) (.neg (.const 0)))
    (e2 := .const (mq (T + 1))) fun v => by qr2)) (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _)))

theorem habs_neg (T : Nat) :
    R.Eqv (R.abs (R.ofQ (-mq (T + 1)) + -R.ofQ 0)) (R.ofQ (mq (T + 1))) :=
  R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const (-mq (T + 1))) (.neg (.const 0)))
    (e2 := .neg (.const (mq (T + 1)))) fun v => by qr2)) (R.eqv_trans (R.abs_neg_eqv _)
      (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))))

theorem hsq_pos (T : Nat) :
    R.Eqv ((R.ofQ (mq (T + 1)) + -R.ofQ 0) * (R.ofQ (mq (T + 1)) + -R.ofQ 0))
      (R.ofQ (mq ((T + 1) * (T + 1)))) :=
  RE.eqv [] (e1 := .mul (.add (.const (mq (T + 1))) (.neg (.const 0)))
      (.add (.const (mq (T + 1))) (.neg (.const 0))))
    (e2 := .const (mq ((T + 1) * (T + 1)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, mq, ofInt, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        Int.natCast_mul]; first | iring | (push_cast; iring)

theorem hsq_neg (T : Nat) :
    R.Eqv ((R.ofQ (-mq (T + 1)) + -R.ofQ 0) * (R.ofQ (-mq (T + 1)) + -R.ofQ 0))
      (R.ofQ (mq ((T + 1) * (T + 1)))) :=
  RE.eqv [] (e1 := .mul (.add (.const (-mq (T + 1))) (.neg (.const 0)))
      (.add (.const (-mq (T + 1))) (.neg (.const 0))))
    (e2 := .const (mq ((T + 1) * (T + 1)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num,
        neg_den, mq, ofInt, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
        Int.natCast_mul]; first | iring | (push_cast; iring)

theorem clampH_abs (T : Nat) (t : R) :
    R.Le (R.abs (R.clampQ (-mq (T + 1)) (mq (T + 1)) t + -R.ofQ 0)) (R.ofQ (mq (T + 1))) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [R.clampQ (-mq (T + 1)) (mq (T + 1)) t]
    (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qr2)))
    (R.abs_le_of_both (R.clampQ_hi (Q.le_of_lt (neg_lt_mq T)) t) (R.le_trans (R.neg_le_neg
      (R.clampQ_lo _ _ t)) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-mq (T + 1))))
        (e2 := .const (mq (T + 1))) fun v => by qr2))))

/-! ## The constants -/

/-- `C ℓ + C ℓ`. -/
abbrev two (C : R) (l : Q) : R := C * R.ofQ (Q.abs l) + C * R.ofQ (Q.abs l)

abbrev KB (T : Nat) : R := R.ofQ (nq T) * (R.ofQ (mq 144) * R.exp (R.ofQ 1) + R.ofQ (mq 3))
abbrev KR (T : Nat) : R := R.ofQ (nq T) * (R.ofQ (mq 144) * R.exp (R.ofQ 1))
abbrev KA (T n J BG : Nat) : R := R.ofQ (mq 6 * mq BG * nq T) * (R.ofQ (invSucc J) +
  R.exp (-(R.ofQ (invSucc (4 * J + 3)) * R.lnat (n + 2))))
abbrev KL (T n BG : Nat) : R := R.ofQ (mq 2 * mq BG * mq (2 * (nwE T + 1) + (T + 2))) *
  R.exp (-(R.ofQ (invSucc (nwE T)) * R.lnat (n + 2)))
abbrev KW (T : Nat) : R := R.ofQ (mq 3 * nq T) * (R.ofQ (mq 80) * (R.exp (R.ofQ 1) *
  (R.exp (R.ofQ 1) + R.ofQ 1)))

/-- **The right-hand side of Newman's estimate.** -/
abbrev nRHS (T n J BG : Nat) : R :=
  (two (KB T) (mq (T + 1 + 1) - 1) + two (KR T) (mq (T + 1) - -mq (T + 1)) +
      two (KB T) (mq (T + 1 + 1) - 1)) +
    (two (KA T n J BG) (1 - (1 + -invSucc (nwE T))) + two (KA T n J BG) (1 - (1 + -invSucc (nwE T)))
      + two (KL T n BG) (mq (T + 1) - -mq (T + 1))) +
    (two (KW T) (1 - -mq T) + two (KW T) (1 - -mq T) + two (KW T) (mq (T + 1) - -mq (T + 1)))

theorem nn_mul {a b : R} (ha : R.Le (R.ofQ 0) a) (hb : R.Le (R.ofQ 0) b) :
    R.Le (R.ofQ 0) (a * b) := R.mul_nonneg ha hb

theorem nn_add {a b : R} (ha : R.Le (R.ofQ 0) a) (hb : R.Le (R.ofQ 0) b) :
    R.Le (R.ofQ 0) (a + b) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0))
    fun v => by qr2)) (R.add_le_add ha hb)

theorem nn_q {q : Q} (h : Q.Le 0 q) : R.Le (R.ofQ 0) (R.ofQ q) := R.ofQ_le h

/-- **Newman's estimate**: `‖2πi F(1)‖ ≤ nRHS`, for `T ≤ n` and a bound `BG` of `g̃`. -/
theorem newman_bound (T n J BG : Nat) (hTn : T ≤ n)
    (hBG : ∀ z, (nwR T (T + 1)).In z → R.Le (norm (gH T (T + 1) z)) (R.ofQ (mq BG))) :
    R.Le (norm (c2pi * nF T (T + 1) n (ctr 1 0))) (nRHS T n J BG) := by
  obtain ⟨ωF, _, hF, _⟩ := Fn_ucs T n
  obtain ⟨ωB, _, hFB, _⟩ := FnB_ucs T n
  obtain ⟨ωG, _, hG, _⟩ := Gt_ucs T n
  obtain ⟨ωS, _, hS, _⟩ := St_ucs T n
  have id := newman_ident T (T + 1) n T (by omega) hF
  have sp := split_eq T n hF hFB hG hS
  have hasm := asm_alg (sBot (Fn T n) (nRtB T) hFB (nB_bd T)) (sRt (Fn T n) (nRtB T) hFB (nB_bd T))
    (sTop (Fn T n) (nRtB T) hFB (nB_bd T)) (sLft (Fn T n) (nRtB T) hFB (nB_bd T))
    (sBot (Gt T n) (nA T) hG (nA_bd T)) (sRt (Gt T n) (nA T) hG (nA_bd T))
    (sTop (Gt T n) (nA T) hG (nA_bd T)) (sLft (Gt T n) (nA T) hG (nA_bd T))
    (sBot (St T n) (nW T) hS (nW_bd T)) (sRt (St T n) (nW T) hS (nW_bd T))
    (sTop (St T n) (nW T) hS (nW_bd T)) (sLft (St T n) (nW T) hS (nW_bd T))
  have mz := mid_zero T n hFB hG hS
  have he := R.exp_nonneg (R.ofQ 1)
  have hq := nn_q (invSucc_nonneg (T * T + 2 * T))
  have kB : R.Le (R.ofQ 0) (KB T) := nn_mul hq (nn_add (nn_mul (nn_q (ofInt_nonneg _)) he)
    (nn_q (ofInt_nonneg _)))
  have kR : R.Le (R.ofQ 0) (KR T) := nn_mul hq (nn_mul (nn_q (ofInt_nonneg _)) he)
  have kA : R.Le (R.ofQ 0) (KA T n J BG) := nn_mul (nn_q (Q.mul_nonneg (Q.mul_nonneg
    (ofInt_nonneg _) (ofInt_nonneg _)) (invSucc_nonneg _))) (nn_add (nn_q (invSucc_nonneg _))
      (R.exp_nonneg _))
  have kL : R.Le (R.ofQ 0) (KL T n BG) := nn_mul (nn_q (Q.mul_nonneg (Q.mul_nonneg
    (ofInt_nonneg _) (ofInt_nonneg _)) (ofInt_nonneg _))) (R.exp_nonneg _)
  have kW : R.Le (R.ofQ 0) (KW T) := nn_mul (nn_q (Q.mul_nonneg (ofInt_nonneg _)
    (invSucc_nonneg _))) (nn_mul (nn_q (ofInt_nonneg _)) (nn_mul he (nn_add he
      (nn_q (by unfold Q.Le; decide)))))
  have hT2 : T ≤ n + 2 := by omega
  -- the nine sides
  have b1 := sBot_bd (F := Fn T n) (r := nRtB T) (hF := hFB) (hM := nB_bd T) kB fun t =>
    nFk_topB hTn (nB_sub (hp_in (nRtB T) (Q.le_refl _) (Q.le_of_lt (nRtB T).hy) t))
      (R.sub_nonneg (R.clampQ_lo _ _ t)) (habs_neg T) (hsq_neg T)
  have b2 := sRt_bd (F := Fn T n) (r := nRtB T) (hF := hFB) (hM := nB_bd T) kR fun t =>
    nFk_rightB hTn (nB_sub (vp_in (nRtB T) (Q.le_of_lt (nRtB T).hx) (Q.le_refl _) t))
      (R.eqv_refl _) (clampH_abs T t)
  have b3 := sTop_bd (F := Fn T n) (r := nRtB T) (hF := hFB) (hM := nB_bd T) kB fun t =>
    nFk_topB hTn (nB_sub (hp_in (nRtB T) (Q.le_of_lt (nRtB T).hy) (Q.le_refl _) t))
      (R.sub_nonneg (R.clampQ_lo _ _ t)) (habs_pos T) (hsq_pos T)
  have hx0A : ∀ t, R.Le (R.clampQ (1 + -invSucc (nwE T)) 1 t + -R.ofQ 1) (R.ofQ 0) := fun t =>
    R.le_trans (R.add_le_add (R.clampQ_hi (Q.le_of_lt (nA T).hx) t) (R.le_refl _))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0)
        fun v => by qr2))
  have b4 := sBot_bd (F := Gt T n) (r := nA T) (hF := hG) (hM := nA_bd T) kA fun t =>
    gH_topA (nA_sub (hp_in (nA T) (Q.le_refl _) (Q.le_of_lt (nA T).hy) t))
      (hBG _ (nA_sub (hp_in (nA T) (Q.le_refl _) (Q.le_of_lt (nA T).hy) t))) (hx0A t)
      (habs_neg T) (hsq_neg T) J
  have b5 := sTop_bd (F := Gt T n) (r := nA T) (hF := hG) (hM := nA_bd T) kA fun t =>
    gH_topA (nA_sub (hp_in (nA T) (Q.le_of_lt (nA T).hy) (Q.le_refl _) t))
      (hBG _ (nA_sub (hp_in (nA T) (Q.le_of_lt (nA T).hy) (Q.le_refl _) t))) (hx0A t)
      (habs_pos T) (hsq_pos T) J
  have b6 := sLft_bd (F := Gt T n) (r := nA T) (hF := hG) (hM := nA_bd T) kL fun t =>
    gH_leftA (hBG _ (nA_sub (vp_in (nA T) (Q.le_refl _) (Q.le_of_lt (nA T).hx) t)))
      (R.eqv_refl _) (clampH_abs T t)
  have hx0W : ∀ t, R.Le (R.clampQ (-mq T) 1 t + -R.ofQ 1) (R.ofQ 0) := fun t =>
    R.le_trans (R.add_le_add (R.clampQ_hi (Q.le_of_lt (nW T).hx) t) (R.le_refl _))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0)
        fun v => by qr2))
  have hxTW : ∀ t, R.Le (-(R.clampQ (-mq T) 1 t + -R.ofQ 1)) (R.ofQ (mq (T + 1))) := fun t =>
    R.le_trans (R.neg_le_neg (R.add_le_add (R.clampQ_lo _ _ t) (R.le_refl _))) (R.le_of_eqv
      (RE.eqv [] (e1 := .neg (.add (.const (-mq T)) (.neg (.const 1))))
        (e2 := .const (mq (T + 1))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mq,
            ofInt, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
            Int.natCast_mul]; first | iring | (push_cast; iring)))
  have b7 := sBot_bd (F := St T n) (r := nW T) (hF := hS) (hM := nW_bd T) kW fun t =>
    tsum_topW hT2 (hx0W t) (hxTW t) (habs_neg T) (hsq_neg T)
  have b8 := sTop_bd (F := St T n) (r := nW T) (hF := hS) (hM := nW_bd T) kW fun t =>
    tsum_topW hT2 (hx0W t) (hxTW t) (habs_pos T) (hsq_pos T)
  have b9 := sLft_bd (F := St T n) (r := nW T) (hF := hS) (hM := nW_bd T) kW fun t =>
    tsum_leftW hT2 (R.eqv_refl _) (clampH_abs T t)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (eqv_symm id) (eqv_trans sp hasm)))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (norm9_le _ _ _ _ _ _ _ _ _)
      (R.le_of_eqv (norm_zero_eqv mz))) (R.le_trans (R.le_of_eqv (RE.eqv
        [(norm (sBot (Fn T n) (nRtB T) hFB (nB_bd T)) + norm (sRt (Fn T n) (nRtB T) hFB (nB_bd T)) +
          norm (sTop (Fn T n) (nRtB T) hFB (nB_bd T))) +
          (norm (sBot (Gt T n) (nA T) hG (nA_bd T)) + norm (sTop (Gt T n) (nA T) hG (nA_bd T)) +
            norm (sLft (Gt T n) (nA T) hG (nA_bd T))) +
          (norm (sBot (St T n) (nW T) hS (nW_bd T)) + norm (sTop (St T n) (nW T) hS (nW_bd T)) +
            norm (sLft (St T n) (nW T) hS (nW_bd T)))]
        (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qr2)) ?_)))
  exact R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add b1 b2) b3)
    (R.add_le_add (R.add_le_add b4 b5) b6)) (R.add_le_add (R.add_le_add b7 b8) b9)

end Cx

end TDLean.Constructive
