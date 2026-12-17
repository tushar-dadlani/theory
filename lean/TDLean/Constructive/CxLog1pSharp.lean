/-
  TDLean.Constructive.CxLog1pSharp -- **`‖log(1 + u)‖ ≤ 5‖u‖` for `‖u‖ ≤ 1/8`**, with a small explicit constant
  (W652, practical Turing constant, part 1).

  `Cx.log1p_lip` bounds `log(1 + u)` through the generic Lipschitz constant `lgK 1 2 = 4 810 616` of `log` on its
  domain; that constant fixes the Stirling threshold `Z₀ = 8(lgK 1 2 + 1) ≈ 3.8·10⁷` and with it the least height of
  Turing's rectangle. Here, directly:
  * `log Y ≤ |Y − 1|` (`R.log_le_abs_sub`, from `1 + t ≤ eᵗ`) and `−4|Y − 1| ≤ log Y` when `|Y − 1| ≤ 1/2`
    (`R.neg4_le_log`, from `e^{−4x} ≤ 1 − x` on `[0, 1/2]`, `R.exp_neg4_le`);
  * with `Y = |1 + u|² = 1 + 2a + a² + b²`: `|Re log(1 + u)| ≤ 2|Y − 1| ≤ 4|a| + ‖u‖/4`, and
    `|Im log(1 + u)| = |arctan(b/(1 + a))| ≤ 2|b|`;
  * **`Cx.log1p_sharp`**: `‖log(1 + u)‖ ≤ 5‖u‖` (`ℓ¹` norm).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLog1p
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

macro "l1qs" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; (try unfold invSucc); (try unfold qhalf); simp only [add_num, add_den,
    neg_num, neg_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl] <;> (try push_cast) <;> first | done | iring | decide))

/-- **`log Y ≤ |Y − 1|`**, from `Y ≤ 1 + |Y − 1| ≤ e^{|Y−1|}`. -/
theorem R.log_le_abs_sub {Y : R} (hY : R.PosBound Y) : R.Le (R.log Y hY) (R.abs (Y + -R.ofQ 1)) := by
  refine R.le_of_exp_le (R.le_trans (R.le_of_eqv (R.exp_log Y hY)) ?_)
  refine R.le_trans ?_ (R.one_add_le_exp (R.abs_nonneg _))
  exact R.le_trans (R.le_of_eqv (RE.eqv [Y] (e1 := .var 0)
    (e2 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) fun v => by l1qs))
    (R.add_le_add (R.le_refl _) (R.le_abs_self' _))

/-- **`e^{−4x} ≤ 1 − x`** on `[0, 1/2]`: `e^{−4x}(1 + 4x) ≤ 1 ≤ (1 − x)(1 + 4x)`. -/
theorem R.exp_neg4_le {x : R} (h0 : R.Le (R.ofQ 0) x) (h1 : R.Le x (R.ofQ (invSucc 1))) :
    R.Le (R.exp (-(R.ofQ (mq 4) * x))) (R.ofQ 1 + -x) := by
  have hE0 := R.exp_nonneg (-(R.ofQ (mq 4) * x))
  have hEF : R.Eqv (R.exp (-(R.ofQ (mq 4) * x)) * R.exp (R.ofQ (mq 4) * x)) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [x]
      (e1 := .add (.neg (.mul (.const (mq 4)) (.var 0))) (.mul (.const (mq 4)) (.var 0))) (e2 := .const 0)
      fun v => by l1qs)) R.exp_zero)
  have h4 : R.Le (R.ofQ 0) (R.ofQ (mq 4) * x) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg 4)) h0
  have hA : R.Le (R.exp (-(R.ofQ (mq 4) * x)) * (R.ofQ 1 + R.ofQ (mq 4) * x)) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_left' hE0 (R.one_add_le_exp h4)) (R.le_of_eqv hEF)
  -- `3 − 4x ≥ 0`
  have h34 : R.Le (R.ofQ 0) (R.ofQ (mq 3) + -(R.ofQ (mq 4) * x)) := by
    have := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 4)) h1
    refine R.le_trans (R.le_trans (R.ofQ_le (by unfold Q.Le; decide : Q.Le 0 1)) (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
      (e2 := .add (.const (mq 3)) (.neg (.mul (.const (mq 4)) (.const (invSucc 1))))) fun v => by l1qs)))
      (R.add_le_add (R.le_refl _) (R.neg_le_neg this))
  have hP : R.Le (R.ofQ 1) ((R.ofQ 1 + -x) * (R.ofQ 1 + R.ofQ (mq 4) * x)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 1) (.const 0))
      fun v => by l1qs)) (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_nonneg h0 h34)) (R.le_of_eqv ?_))
    exact RE.eqv [x] (e1 := .add (.const 1) (.mul (.var 0) (.add (.const (mq 3)) (.neg (.mul (.const (mq 4)) (.var 0))))))
      (e2 := .mul (.add (.const 1) (.neg (.var 0))) (.add (.const 1) (.mul (.const (mq 4)) (.var 0)))) fun v => by l1qs
  have h1x : R.Le (R.ofQ 0) (R.ofQ 1 + -x) :=
    R.le_trans (R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide : Q.Le 0 (invSucc 1))) (R.le_of_eqv (RE.eqv []
      (e1 := .const (invSucc 1)) (e2 := .add (.const 1) (.neg (.const (invSucc 1)))) fun v => by l1qs))) (R.add_le_add (R.le_refl _) (R.neg_le_neg h1))
  generalize R.exp (-(R.ofQ (mq 4) * x)) = E at hE0 hA ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [E] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by l1qs))
    (R.le_trans (R.mul_le_mul_left' hE0 hP) (R.le_trans (R.le_of_eqv ?_) (R.le_trans
      (R.mul_le_mul_left' h1x hA) (R.le_of_eqv (RE.eqv [x] (e1 := .mul (.add (.const 1) (.neg (.var 0))) (.const 1))
        (e2 := .add (.const 1) (.neg (.var 0))) fun v => by l1qs)))))
  exact RE.eqv [E, x] (e1 := .mul (.var 0) (.mul (.add (.const 1) (.neg (.var 1))) (.add (.const 1) (.mul (.const (mq 4)) (.var 1)))))
    (e2 := .mul (.add (.const 1) (.neg (.var 1))) (.mul (.var 0) (.add (.const 1) (.mul (.const (mq 4)) (.var 1)))))
    fun v => by l1qs

theorem l1_negabs (x : R) : R.Le (-R.abs x) x :=
  R.le_trans (R.neg_le_neg (R.le_trans (R.le_abs_self' (-x)) (R.le_of_eqv (R.abs_neg_eqv x))))
    (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by l1qs))

/-- **`−4|Y − 1| ≤ log Y`** when `|Y − 1| ≤ 1/2`. -/
theorem R.neg4_le_log {Y : R} (hY : R.PosBound Y) (h : R.Le (R.abs (Y + -R.ofQ 1)) (R.ofQ (invSucc 1))) :
    R.Le (-(R.ofQ (mq 4) * R.abs (Y + -R.ofQ 1))) (R.log Y hY) := by
  have hE : R.Le (R.exp (-(R.ofQ (mq 4) * R.abs (Y + -R.ofQ 1)))) (R.exp (R.log Y hY)) := by
    refine R.le_trans (R.exp_neg4_le (R.abs_nonneg _) h) (R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.exp_log Y hY))))
    exact R.le_trans (R.add_le_add (R.le_refl _) (l1_negabs _))
      (R.le_of_eqv (RE.eqv [Y] (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) (e2 := .var 0)
        fun v => by l1qs))
  exact R.le_of_exp_le hE

/-- **`|log Y| ≤ 4|Y − 1|`** when `|Y − 1| ≤ 1/2`. -/
theorem R.abs_log_le4 {Y : R} (hY : R.PosBound Y) (h : R.Le (R.abs (Y + -R.ofQ 1)) (R.ofQ (invSucc 1))) :
    R.Le (R.abs (R.log Y hY)) (R.ofQ (mq 4) * R.abs (Y + -R.ofQ 1)) := by
  have h0 := R.abs_nonneg (Y + -R.ofQ 1)
  refine R.abs_le_of_both (R.le_trans (R.log_le_abs_sub hY) ?_) ?_
  · refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs (Y + -R.ofQ 1)] (e1 := .var 0)
      (e2 := .add (.var 0) (.mul (.const 0) (.var 0))) fun v => by l1qs)) (R.le_trans (R.add_le_add (R.le_refl _)
        (R.mul_le_mul_nonneg (R.ofQ_le (by unfold Q.Le mq ofInt; decide) : R.Le (R.ofQ 0) (R.ofQ (mq 3))) h0))
        (R.le_of_eqv (RE.eqv [R.abs (Y + -R.ofQ 1)] (e1 := .add (.var 0) (.mul (.const (mq 3)) (.var 0)))
          (e2 := .mul (.const (mq 4)) (.var 0)) fun v => by l1qs)))
  · refine R.le_trans (R.neg_le_neg (R.neg4_le_log hY h)) (R.le_of_eqv (RE.eqv [R.abs (Y + -R.ofQ 1)]
      (e1 := .neg (.neg (.mul (.const (mq 4)) (.var 0)))) (e2 := .mul (.const (mq 4)) (.var 0)) fun v => by l1qs))

namespace Cx

/-- `|inv x| ≤ 2` for `x ≥ 1/2`. -/
theorem inv_le_two {x : R} (h : R.Le (R.ofQ (invSucc 1)) x) (hx : R.PosBound x) :
    R.Le (R.inv x hx) (R.ofQ (mq 2)) := by
  have hi := R.inv_nonneg x hx
  have h1 : R.Le (R.ofQ (invSucc 1) * R.inv x hx) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_nonneg h hi) (R.le_of_eqv (R.mul_inv x hx))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.inv x hx] (e1 := .var 0)
    (e2 := .mul (.const (mq 2)) (.mul (.const (invSucc 1)) (.var 0))) fun v => by l1qs))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) h1) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq 2)) (.const 1)) (e2 := .const (mq 2)) fun v => by l1qs)))

/-- **`log` near `1`**: `‖log z‖ ≤ 2D + 2B` when `|z|² − 1| ≤ D ≤ 1/2`, `|Im z| ≤ B ≤ 1/2`, `Re z ≥ 1/2`. -/
theorem log_near1 {z : Cx} (hz : R.Le (R.ofQ (invSucc 1)) z.re) {D B : R}
    (hd : R.Le (R.abs ((z.re * z.re + z.im * z.im) + -R.ofQ 1)) D) (hD : R.Le D (R.ofQ (invSucc 1)))
    (hi : R.Le (R.abs z.im) B) (hB : R.Le B (R.ofQ (invSucc 1))) :
    R.Le (norm (Cx.log z (R.posBound_of_ge 1 hz))) (R.ofQ (mq 2) * D + R.ofQ (mq 2) * B) := by
  have hB0 : R.Le (R.ofQ 0) B := R.le_trans (R.abs_nonneg _) hi
  have hl := R.abs_log_le4 ((R.posBound_of_ge 1 hz).sumSq z.im) (R.le_trans hd hD)
  have hq : Q.Le 0 qhalf := by unfold Q.Le qhalf; decide
  have hinv := inv_le_two hz (R.posBound_of_ge 1 hz)
  have hinv0 := R.inv_nonneg _ (R.posBound_of_ge 1 hz)
  unfold norm Cx.log
  dsimp only
  generalize R.inv z.re (R.posBound_of_ge 1 hz) = I at hinv hinv0 ⊢
  have hX : R.Le (R.abs (z.im * I)) (B * R.ofQ (mq 2)) :=
    R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (rmul_le2 hi (R.le_trans (R.le_of_eqv (R.abs_of_nonneg hinv0)) hinv)
      hB0 (R.abs_nonneg _))
  have hX1 : R.Le (R.abs (z.im * I)) (R.ofQ (mq 1)) :=
    R.le_trans hX (R.le_trans (R.mul_le_mul_nonneg hB (R.ofQ_le (ofInt_nonneg 2))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (invSucc 1)) (.const (mq 2))) (e2 := .const (mq 1)) fun v => by l1qs)))
  have him := R.le_trans (R.abs_arctan_le (Nat.le_refl 1) hX1) hX
  have hre : R.Le (R.abs (R.ofQ qhalf * R.log _ ((R.posBound_of_ge 1 hz).sumSq z.im))) (R.ofQ qhalf * (R.ofQ (mq 4) * D)) :=
    R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (rmul_le2 (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le hq)))
      (R.le_trans hl (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 4)) hd)) (R.ofQ_le hq) (R.abs_nonneg _))
  exact R.le_trans (R.add_le_add hre him) (R.le_of_eqv (RE.eqv [D, B]
    (e1 := .add (.mul (.const qhalf) (.mul (.const (mq 4)) (.var 0))) (.mul (.var 1) (.const (mq 2))))
    (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 1))) fun v => by l1qs))

theorem ld1p8 {u : Cx} (hu : R.Le (norm u) (R.ofQ (invSucc 7))) : R.Le (norm u) (R.ofQ (invSucc 1)) :=
  R.le_trans hu (R.ofQ_le (by unfold Q.Le invSucc; decide))

/-- **`‖log(1 + u)‖ ≤ 5‖u‖`** for `‖u‖ ≤ 1/8`. -/
theorem log1p_sharp {u : Cx} (hu : R.Le (norm u) (R.ofQ (invSucc 1))) (h8 : R.Le (norm u) (R.ofQ (invSucc 7))) :
    R.Le (norm (lgD 1 2 (ofR (R.ofQ 1) + u) (ld1p hu))) (R.ofQ (mq 5) * norm u) := by
  have hρ : R.Eqv (norm u) (R.abs u.re + R.abs u.im) := R.eqv_refl _
  have ha := R.abs_nonneg u.re
  have hb := R.abs_nonneg u.im
  -- the real part
  have hd : R.Le (R.abs (((R.ofQ 1 + u.re) * (R.ofQ 1 + u.re) + (R.ofQ 0 + u.im) * (R.ofQ 0 + u.im)) + -R.ofQ 1))
      (R.ofQ (mq 2) * R.abs u.re + R.ofQ (invSucc 7) * norm u) := by
    refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [u.re, u.im]
      (e1 := .add (.add (.mul (.add (.const 1) (.var 0)) (.add (.const 1) (.var 0)))
        (.mul (.add (.const 0) (.var 1)) (.add (.const 0) (.var 1)))) (.neg (.const 1)))
      (e2 := .add (.add (.var 0) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) fun v => by l1qs)))
      (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.abs_add_le _ _) (R.abs_add_le _ _)) ?_))
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.add_le_add (R.le_of_eqv (R.abs_mul_eqv _ _))
      (R.le_of_eqv (R.abs_mul_eqv _ _)))) ?_
    have hsq : R.Le (R.abs u.re * R.abs u.re + R.abs u.im * R.abs u.im) (norm u * norm u) := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs u.re, R.abs u.im]
        (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
        (e2 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.const 0) (.mul (.var 0) (.var 1))))
        fun v => by l1qs)) (R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_nonneg
          (R.ofQ_le (by unfold Q.Le mq ofInt; decide) : R.Le (R.ofQ 0) (R.ofQ (mq 2))) (R.mul_nonneg ha hb)))
          (R.le_of_eqv (RE.eqv [R.abs u.re, R.abs u.im]
            (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.const (mq 2)) (.mul (.var 0) (.var 1))))
            (e2 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) fun v => by l1qs)))
    have hsq8 := R.le_trans hsq (R.mul_le_mul_nonneg h8 (norm_nonneg u))
    exact R.le_trans (R.add_le_add (R.le_refl _) hsq8) (R.le_of_eqv (RE.eqv [R.abs u.re, R.ofQ (invSucc 7) * norm u]
      (e1 := .add (.add (.var 0) (.var 0)) (.var 1)) (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.var 1))
      fun v => by l1qs))
  have h2a : R.Le (R.ofQ (mq 2) * R.abs u.re + R.ofQ (invSucc 7) * norm u) (R.ofQ (invSucc 1)) := by
    have t1 := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.le_trans (abs_re_le u) h8)
    have t2 := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 7)) h8
    refine R.le_trans (R.add_le_add t1 t2) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.mul (.const (mq 2)) (.const (invSucc 7))) (.mul (.const (invSucc 7)) (.const (invSucc 7))))
      (e2 := .const (mq 2 * invSucc 7 + invSucc 7 * invSucc 7)) fun v => by l1qs))
      (R.ofQ_le (by unfold Q.Le invSucc mq ofInt; decide)))
  have hbi : R.Le (R.abs (ofR (R.ofQ 1) + u).im) (R.abs u.im) :=
    R.le_of_eqv (R.abs_respects (RE.eqv [u.im] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by l1qs))
  have hb2 : R.Le (R.abs u.im) (R.ofQ (invSucc 1)) :=
    R.le_trans (R.le_trans (abs_im_le u) h8) (R.ofQ_le (by unfold Q.Le invSucc; decide))
  refine R.le_trans (log_near1 (ld1p hu).1 hd h2a hbi hb2) ?_
  -- `2(2|a| + ρ/8) + 2|b| ≤ 5ρ`
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs u.re, R.abs u.im]
    (e1 := .add (.mul (.const (mq 2)) (.add (.mul (.const (mq 2)) (.var 0))
      (.mul (.const (invSucc 7)) (.add (.var 0) (.var 1))))) (.mul (.const (mq 2)) (.var 1)))
    (e2 := .add (.mul (.const (frac 17 3)) (.var 0)) (.mul (.const (frac 9 3)) (.var 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv frac invSucc; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        Int.natCast_mul]; first | iring | (push_cast; iring))) ?_
  refine R.le_trans (R.add_le_add (R.mul_le_mul_nonneg (R.ofQ_le (by unfold Q.Le frac mq ofInt; decide) :
    R.Le (R.ofQ (frac 17 3)) (R.ofQ (mq 5))) ha) (R.mul_le_mul_nonneg (R.ofQ_le (by unfold Q.Le frac mq ofInt; decide) :
    R.Le (R.ofQ (frac 9 3)) (R.ofQ (mq 5))) hb)) (R.le_of_eqv ?_)
  exact RE.eqv [R.abs u.re, R.abs u.im] (e1 := .add (.mul (.const (mq 5)) (.var 0)) (.mul (.const (mq 5)) (.var 1)))
    (e2 := .mul (.const (mq 5)) (.add (.var 0) (.var 1))) fun v => by l1qs

/-- The constant of `Cx.log1p_sharp`. -/
abbrev l1pK : Nat := 5

theorem l1p_h8 {u : Cx} (hK : R.Le (R.ofQ (mq l1pK) * norm u) (R.ofQ (invSucc 3))) :
    R.Le (norm u) (R.ofQ (invSucc 7)) := by
  have hn := norm_nonneg u
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm u] (e1 := .var 0)
    (e2 := .add (.mul (.const (invSucc 4)) (.mul (.const (mq 5)) (.var 0))) (.const 0)) fun v => by l1qs)) ?_
  refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 4)) hK) (R.le_refl _)) ?_
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (invSucc 4)) (.const (invSucc 3))) (.const 0))
    (e2 := .const (invSucc 4 * invSucc 3)) fun v => by l1qs)) (R.ofQ_le (by unfold Q.Le invSucc; decide))

/-- **The logarithm of a shift**, with the sharp constant: `log(z + 1) − log z = log(1 + 1/z)` when
  `5‖1/z‖ ≤ 1/4`. -/
theorem log_shift5 {z : Cx} (hz : R.PosBound z.re) (hz1 : R.PosBound (z + ofR (R.ofQ 1)).re)
    (a : Apart0 z) (hu : R.Le (norm (inv z a)) (R.ofQ (invSucc 1)))
    (hK : R.Le (R.ofQ (mq l1pK) * norm (inv z a)) (R.ofQ (invSucc 3))) :
    Eqv (Cx.log (z + ofR (R.ofQ 1)) hz1 + -Cx.log z hz) (lgD 1 2 (ofR (R.ofQ 1) + inv z a) (ld1p hu)) := by
  have hv := R.le_trans (log1p_sharp hu (l1p_h8 hK)) hK
  refine exp_inj_small ?_ ?_
  · refine eqv_trans (exp_add _ _) (eqv_trans (mul_respects (Cx.exp_log _ _) (exp_neg_log z hz a))
      (eqv_trans (dm_alg z _) (eqv_trans (add_respects (mul_inv z a) (one_mul_eqv' _))
        (eqv_symm (Cx.exp_log _ _)))))
  · refine R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_trans (R.abs_add_le _ _)
      (R.add_le_add (abs_im_log _ _) (R.le_of_eqv_of_le (R.abs_neg_eqv _) (abs_im_log _ _))))
      (R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.le_trans (abs_im_le _) hv)))

end Cx

end TDLean.Constructive
