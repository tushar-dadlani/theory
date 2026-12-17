/-
  TDLean.Constructive.CxNewmanKernel -- **Newman's kernel on the rectangle**.

  With `z = s − 1`, `R = Rp + 1` and `q = 1/R²`, Newman's kernel is
  `N(s) = 1/z + z/R²` (`Cx.nkern`, with the total `Cx.kern` for `1/z`). Writing `1/z = z̄ W`,
  `W |z|² = 1`:
  * **top and bottom** (`|Im z| = R`, `|Re z| ≤ R`): `‖N‖ ≤ 3 |Re z|/R²` (`Cx.nkern_top`), since
    `1/R² − W = W (Re z)²/R²`;
  * **right side** (`|Re z| = R`, `|Im z| ≤ R`): `‖N‖ ≤ 3/R` (`Cx.nkern_right`);
  * **away from `0`** (e.g. the left side): `‖N‖ ≤ 2(E+1) + ‖z‖/R²` (`Cx.nkern_far`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNewmanGlobal
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `1/R²`, `R = Rp + 1`. -/
abbrev nq (Rp : Nat) : Q := invSucc (Rp * Rp + 2 * Rp)

theorem nq_R2 (Rp : Nat) : Q.Eqv (mq ((Rp + 1) * (Rp + 1)) * nq Rp) 1 := by
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- **Newman's kernel** `1/(s−1) + (s−1)/R²`. -/
def nkern (Rp m : Nat) (s : Cx) : Cx :=
  kern 1 0 m s + (s + -ofR (R.ofQ 1)) * ofR (R.ofQ (nq Rp))

theorem wK_nonneg (m : Nat) (s : Cx) : R.Le (R.ofQ 0) (wK 1 0 m s) :=
  R.ofQ_mul_nonneg (ofInt_nonneg _) (R.inv_nonneg _ _)

/-- `W |z|² = 1` away from `0`. -/
theorem wK_dsq {E E' : Nat} (hE : E ≤ E') {s : Cx} (h : Far 1 0 E s) :
    R.Eqv (wK 1 0 (E' + 1) s * dsq 1 0 s) (R.ofQ 1) :=
  R.eqv_trans (RE.eqv [R.invC 0 (R.ofQ (mq ((E' + 1) * (E' + 1))) * dsq 1 0 s), dsq 1 0 s]
    (e1 := .mul (.mul (.const (mq ((E' + 1) * (E' + 1)))) (.var 0)) (.var 1))
    (e2 := .mul (.mul (.const (mq ((E' + 1) * (E' + 1)))) (.var 1)) (.var 0)) fun v => by qring)
    (R.mul_invC0 (far_dsq hE h))

section
variable {a b W : R} {Rp : Nat}

theorem W_le_q (hW0 : R.Le (R.ofQ 0) W) (hP : R.Eqv (W * (a * a + b * b)) (R.ofQ 1))
    (hR : R.Le (R.ofQ (mq ((Rp + 1) * (Rp + 1)))) (a * a + b * b)) :
    R.Le W (R.ofQ (nq Rp)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [W] (e1 := .var 0)
    (e2 := .mul (.mul (.var 0) (.const (mq ((Rp + 1) * (Rp + 1))))) (.const (nq Rp)))
    fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)))
    (R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' hW0 hR) (R.ofQ_le (invSucc_nonneg _)))
      (R.le_of_eqv (R.eqv_trans (R.mul_respects hP (R.eqv_refl _)) (RE.eqv []
        (e1 := .mul (.const 1) (.const (nq Rp))) (e2 := .const (nq Rp)) fun v => by qr2))))

theorem q_sub_W (hP : R.Eqv (W * (a * a + b * b)) (R.ofQ 1))
    (hb : R.Eqv (b * b) (R.ofQ (mq ((Rp + 1) * (Rp + 1))))) :
    R.Eqv (R.ofQ (nq Rp) + -W) (R.ofQ (nq Rp) * W * (a * a)) := by
  have e1 : R.Eqv (R.ofQ (nq Rp)) (R.ofQ (nq Rp) * (W * (a * a + b * b))) :=
    R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _) hP) (RE.eqv []
      (e1 := .mul (.const (nq Rp)) (.const 1)) (e2 := .const (nq Rp)) fun v => by qr2))
  have e2 : R.Eqv W (W * (R.ofQ (nq Rp) * (b * b))) :=
    R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) hb))
      (RE.eqv [W] (e1 := .mul (.var 0) (.mul (.const (nq Rp))
        (.const (mq ((Rp + 1) * (Rp + 1)))))) (e2 := .var 0) fun v => by
          simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num, mul_den, mq,
            ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)))
  exact R.eqv_trans (R.add_respects e1 (R.neg_respects e2)) (RE.eqv [a, b, W]
    (e1 := .add (.mul (.const (nq Rp)) (.mul (.var 2) (.add (.mul (.var 0) (.var 0))
      (.mul (.var 1) (.var 1))))) (.neg (.mul (.var 2) (.mul (.const (nq Rp))
        (.mul (.var 1) (.var 1))))))
    (e2 := .mul (.mul (.const (nq Rp)) (.var 2)) (.mul (.var 0) (.var 0))) fun v => by qring)

theorem sq_le_absR {x : R} {B : Q} (h : R.Le (R.abs x) (R.ofQ B)) :
    R.Le (x * x) (R.abs x * R.ofQ B) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_of_nonneg (R.mul_self_nonneg x)))
    (R.abs_mul_eqv x x))) (R.mul_le_mul_left' (R.abs_nonneg x) h)

end

theorem nkern_parts (Rp m : Nat) (s : Cx) :
    R.Eqv (norm (nkern Rp m s))
      (R.abs ((s.re + -R.ofQ 1) * wK 1 0 m s + (s.re + -R.ofQ 1) * R.ofQ (nq Rp)) +
        R.abs (-((s.im + -R.ofQ 0) * wK 1 0 m s) + (s.im + -R.ofQ 0) * R.ofQ (nq Rp))) :=
  R.add_respects (R.abs_respects (RE.eqv [s.re + -R.ofQ 1, s.im + -R.ofQ 0, wK 1 0 m s]
    (e1 := .add (.mul (.var 0) (.var 2)) (.add (.mul (.var 0) (.const (nq Rp)))
      (.neg (.mul (.var 1) (.const 0)))))
    (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.const (nq Rp)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring))
    (R.abs_respects (RE.eqv [s.re + -R.ofQ 1, s.im + -R.ofQ 0, wK 1 0 m s]
    (e1 := .add (.neg (.mul (.var 1) (.var 2))) (.add (.mul (.var 0) (.const 0))
      (.mul (.var 1) (.const (nq Rp)))))
    (e2 := .add (.neg (.mul (.var 1) (.var 2))) (.mul (.var 1) (.const (nq Rp)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring))

theorem first_part {a W : R} {q : Q} (hW0 : R.Le (R.ofQ 0) W) (hWq : R.Le W (R.ofQ q))
    (hq : Q.Le 0 q) :
    R.Le (R.abs (a * W + a * R.ofQ q)) (R.abs a * R.ofQ (q + q)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [a, W]
    (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.const q)))
    (e2 := .mul (.var 0) (.add (.var 1) (.const q))) fun v => by qring))
    (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _)
      (R.abs_of_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
        (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide))
        (R.add_le_add hW0 (R.ofQ_le hq))))))))
    (R.mul_le_mul_left' (R.abs_nonneg a) (R.le_trans (R.add_le_add hWq (R.le_refl _))
      (R.le_of_eqv R.ofQ_add)))

/-- **Top and bottom sides**: `‖N(s)‖ ≤ 3 |Re z|/R²` for `|Im z| = R`, `|Re z| ≤ R`. -/
theorem nkern_top {Rp E E' : Nat} (hE : E ≤ E') {s : Cx} (hfar : Far 1 0 E s)
    (hb : R.Eqv ((s.im + -R.ofQ 0) * (s.im + -R.ofQ 0)) (R.ofQ (mq ((Rp + 1) * (Rp + 1)))))
    (hbR : R.Le (R.abs (s.im + -R.ofQ 0)) (R.ofQ (mq (Rp + 1))))
    (haR : R.Le (R.abs (s.re + -R.ofQ 1)) (R.ofQ (mq (Rp + 1)))) :
    R.Le (norm (nkern Rp (E' + 1) s)) (R.abs (s.re + -R.ofQ 1) * R.ofQ (mq 3 * nq Rp)) := by
  have hP := wK_dsq hE hfar
  have hW0 := wK_nonneg (E' + 1) s
  refine R.le_of_eqv_of_le (nkern_parts Rp (E' + 1) s) ?_
  generalize wK 1 0 (E' + 1) s = W at hP hW0 ⊢
  change R.Eqv (W * ((s.re + -R.ofQ 1) * (s.re + -R.ofQ 1) +
    (s.im + -R.ofQ 0) * (s.im + -R.ofQ 0))) (R.ofQ 1) at hP
  generalize s.re + -R.ofQ 1 = a at hP haR ⊢
  generalize s.im + -R.ofQ 0 = b at hP hb hbR ⊢
  have hR : R.Le (R.ofQ (mq ((Rp + 1) * (Rp + 1)))) (a * a + b * b) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm hb) (RE.eqv [b * b] (e1 := .var 0)
      (e2 := .add (.const 0) (.var 0)) fun v => by qr2)))
      (R.add_le_add (R.mul_self_nonneg a) (R.le_refl _))
  have hWq := W_le_q hW0 hP hR
  have T1 := first_part (a := a) hW0 hWq (invSucc_nonneg _)
  have hqW := q_sub_W hP hb
  have hq0 : R.Le (R.ofQ 0) (R.ofQ (nq Rp) * W * (a * a)) :=
    R.mul_nonneg (R.ofQ_mul_nonneg (invSucc_nonneg _) hW0) (R.mul_self_nonneg a)
  have T2 : R.Le (R.abs (-(b * W) + b * R.ofQ (nq Rp)))
      (R.ofQ (mq (Rp + 1)) * (R.ofQ (nq Rp) * R.ofQ (nq Rp) * (R.abs a * R.ofQ (mq (Rp +
        1))))) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [b, W]
      (e1 := .add (.neg (.mul (.var 0) (.var 1))) (.mul (.var 0) (.const (nq Rp))))
      (e2 := .mul (.var 0) (.add (.const (nq Rp)) (.neg (.var 1)))) fun v => by qring))
      (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _)
        (R.eqv_trans (R.abs_respects hqW) (R.abs_of_nonneg hq0)))))) ?_
    exact rmul_le2 hbR (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _))
      hWq) (R.mul_self_nonneg a) |> fun h => R.le_trans h (R.mul_le_mul_left'
        (R.ofQ_mul_nonneg (invSucc_nonneg _) (R.ofQ_le (invSucc_nonneg _))) (sq_le_absR haR)))
      (R.ofQ_le (ofInt_nonneg _)) hq0
  refine R.le_trans (R.add_le_add T1 T2) (R.le_of_eqv ?_)
  exact RE.eqv [R.abs a]
    (e1 := .add (.mul (.var 0) (.const (nq Rp + nq Rp))) (.mul (.const (mq (Rp + 1)))
      (.mul (.mul (.const (nq Rp)) (.const (nq Rp))) (.mul (.var 0) (.const (mq (Rp + 1)))))))
    (e2 := .mul (.var 0) (.const (mq 3 * nq Rp))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [add_num, add_den, mul_num,
        mul_den, mq, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **The right side**: `‖N(s)‖ ≤ 3/R` for `|Re z| = R`, `|Im z| ≤ R`. -/
theorem nkern_right {Rp E E' : Nat} (hE : E ≤ E') {s : Cx} (hfar : Far 1 0 E s)
    (ha : R.Eqv ((s.re + -R.ofQ 1) * (s.re + -R.ofQ 1)) (R.ofQ (mq ((Rp + 1) * (Rp + 1)))))
    (haR : R.Le (R.abs (s.re + -R.ofQ 1)) (R.ofQ (mq (Rp + 1))))
    (hbR : R.Le (R.abs (s.im + -R.ofQ 0)) (R.ofQ (mq (Rp + 1)))) :
    R.Le (norm (nkern Rp (E' + 1) s)) (R.ofQ (mq 3 * (mq (Rp + 1) * nq Rp))) := by
  have hP := wK_dsq hE hfar
  have hW0 := wK_nonneg (E' + 1) s
  refine R.le_of_eqv_of_le (nkern_parts Rp (E' + 1) s) ?_
  generalize wK 1 0 (E' + 1) s = W at hP hW0 ⊢
  change R.Eqv (W * ((s.re + -R.ofQ 1) * (s.re + -R.ofQ 1) +
    (s.im + -R.ofQ 0) * (s.im + -R.ofQ 0))) (R.ofQ 1) at hP
  generalize s.re + -R.ofQ 1 = a at hP ha haR ⊢
  generalize s.im + -R.ofQ 0 = b at hP hbR ⊢
  have hR : R.Le (R.ofQ (mq ((Rp + 1) * (Rp + 1)))) (a * a + b * b) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm ha) (RE.eqv [a * a] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qr2)))
      (R.add_le_add (R.le_refl _) (R.mul_self_nonneg b))
  have hWq := W_le_q hW0 hP hR
  have T1 := R.le_trans (first_part (a := a) hW0 hWq (invSucc_nonneg _))
    (R.mul_le_mul_nonneg haR (R.ofQ_le (add_nonneg (invSucc_nonneg _) (invSucc_nonneg _))))
  have hd : R.Le (R.abs (R.ofQ (nq Rp) + -W)) (R.ofQ (nq Rp)) :=
    R.abs_le_of_both (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hW0))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (nq Rp)) (.neg (.const 0)))
        (e2 := .const (nq Rp)) fun v => by qr2)))
      (R.le_trans (R.le_of_eqv (RE.eqv [W] (e1 := .neg (.add (.const (nq Rp)) (.neg (.var 0))))
        (e2 := .add (.var 0) (.neg (.const (nq Rp)))) fun v => by qring)) (R.le_trans
          (R.add_le_add hWq (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv []
            (e1 := .add (.const (nq Rp)) (.neg (.const (nq Rp)))) (e2 := .const 0)
            fun v => by
              simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
                Int.natCast_mul, show (0 : Q).num = 0 from rfl,
                show (0 : Q).den = 1 from rfl]; iring)) (R.ofQ_le (invSucc_nonneg _)))))
  have T2 : R.Le (R.abs (-(b * W) + b * R.ofQ (nq Rp))) (R.ofQ (mq (Rp + 1)) * R.ofQ (nq Rp)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [b, W]
      (e1 := .add (.neg (.mul (.var 0) (.var 1))) (.mul (.var 0) (.const (nq Rp))))
      (e2 := .mul (.var 0) (.add (.const (nq Rp)) (.neg (.var 1)))) fun v => by qring))
      (R.abs_mul_eqv _ _))) (rmul_le2 hbR hd (R.ofQ_le (ofInt_nonneg _)) (R.abs_nonneg _))
  refine R.le_trans (R.add_le_add T1 T2) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.mul (.const (mq (Rp + 1))) (.const (nq Rp + nq Rp)))
      (.mul (.const (mq (Rp + 1))) (.const (nq Rp))))
    (e2 := .const (mq 3 * (mq (Rp + 1) * nq Rp))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **Away from `0`**: `‖N(s)‖ ≤ 2(E+1) + ‖s − 1‖/R²`. -/
theorem nkern_far {Rp E E' : Nat} (hE : E ≤ E') {s : Cx} (hfar : Far 1 0 E s) :
    R.Le (norm (nkern Rp (E' + 1) s))
      (R.ofQ (mq (2 * (E + 1))) + norm (s + -ofR (R.ofQ 1)) * R.ofQ (nq Rp)) :=
  R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le (norm_respects
    (kern_eq_inv (far_dsq hE hfar) ⟨E, far_norm hfar⟩)) (inv_bdK ⟨E, far_norm hfar⟩ rfl))
    (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _) (R.le_of_eqv
      (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _))))))))

end Cx

end TDLean.Constructive
