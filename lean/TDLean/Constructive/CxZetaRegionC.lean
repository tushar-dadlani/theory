/-
  TDLean.Constructive.CxZetaRegionC -- **W370a: the arithmetic of the lower bound in the region**.

  Small facts kept out of the big proof: the step `h ≤ 2/(M+1)` gives `2h/q ≤ 4/5` for `q = 5/(M+1)` and `16h ≤ 4/5`;
  the root sum `Σ_a w_a ≤ 6`; `e^{−30} ≥ 1/C`; `|z|₂² ≤ ‖z‖₁²`; the shifted point `x₁` is within `3/8` of `0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaRegionB
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

abbrev q45 : Q := ⟨4, 5, by decide⟩
abbrev q18 : Q := ⟨1, 8, by decide⟩

theorem q5_pos (Mm : Nat) : 0 < (mq 5 * invSucc Mm).num := by
  unfold mq ofInt invSucc; simp only [mul_num]; decide

theorem q_hq (Mm : Nat) : Q.Le (mq 2 * (mq 2 * invSucc Mm) * Q.inv (mq 5 * invSucc Mm) (q5_pos Mm)) q45 := by
  unfold Q.inv q45 mq ofInt invSucc Q.Le
  simp only [mul_num, mul_den]
  push_cast
  iring_nf
  omega

theorem hhq_of {h : R} {Mm : Nat} (_hh0 : R.Le (R.ofQ 0) h) (hh : R.Le h (R.ofQ (mq 2 * invSucc Mm))) :
    R.Le (R.ofQ 2 * h * R.ofQ (Q.inv (mq 5 * invSucc Mm) (q5_pos Mm))) (R.ofQ q45) := by
  refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (by decide)) hh) (R.ofQ_le (qinv_nonneg _)))
    (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le (q_hq Mm)))
  exact RE.eqv [] (e1 := .mul (.mul (.const 2) (.const (mq 2 * invSucc Mm))) (.const (Q.inv (mq 5 * invSucc Mm) (q5_pos Mm))))
    (e2 := .const (mq 2 * (mq 2 * invSucc Mm) * Q.inv (mq 5 * invSucc Mm) (q5_pos Mm))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, mq, ofInt]; push_cast; iring

theorem q_h8 {Mm : Nat} (hM : 39 ≤ Mm) : Q.Le (mq 2 * (mq 2 * invSucc Mm) * mq 8) q45 := by
  unfold q45 mq ofInt invSucc Q.Le; simp only [mul_num, mul_den]; push_cast; omega

theorem hh8_of {h : R} {Mm : Nat} (hM : 39 ≤ Mm) (hh : R.Le h (R.ofQ (mq 2 * invSucc Mm))) :
    R.Le (R.ofQ 2 * h * R.ofQ (mq 8)) (R.ofQ q45) := by
  refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (by decide)) hh) (R.ofQ_le (ofInt_nonneg _)))
    (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le (q_h8 hM)))
  exact RE.eqv [] (e1 := .mul (.mul (.const 2) (.const (mq 2 * invSucc Mm))) (.const (mq 8)))
    (e2 := .const (mq 2 * (mq 2 * invSucc Mm) * mq 8)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl, mq, ofInt]; push_cast; iring

/-- `4/(M+1) · (3 + (M+1) + C₀ + 8n) ≤ 5` when `4(3 + C₀) + 32n ≤ M + 1`. -/
theorem q_sum {Mm C0 n : Nat} (h : 4 * (3 + C0) + 32 * n ≤ Mm + 1) :
    Q.Le (mq 2 * (mq 2 * invSucc Mm) * ((1 + 2 + (mq (Mm + 1) + mq C0)) + mq 8 * mq n)) (mq 5) := by
  unfold mq ofInt invSucc Q.Le; simp only [mul_num, mul_den, add_num, add_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast
  iring_nf; omega

/-- **The root sum**: `A Re W + A·8·n ≤ 5` for `0 ≤ A ≤ 4/(M+1)`, `Re W ≤ 3 + (M+1) + C₀`. -/
theorem sumw_le {A W : R} {Mm C0 n : Nat} (hA0 : R.Le (R.ofQ 0) A) (hA : R.Le A (R.ofQ (mq 2 * (mq 2 * invSucc Mm))))
    (hW : R.Le W (R.ofQ (1 + 2 + (mq (Mm + 1) + mq C0)))) (h : 4 * (3 + C0) + 32 * n ≤ Mm + 1) :
    R.Le (A * W + A * R.ofQ (mq 8) * R.ofQ (mq n)) (R.ofQ (mq 5)) := by
  have hU0 : Q.Le 0 (1 + 2 + (mq (Mm + 1) + mq C0)) :=
    Q.add_nonneg (by decide) (Q.add_nonneg (ofInt_nonneg _) (ofInt_nonneg _))
  have t1 : R.Le (A * W) (R.ofQ (mq 2 * (mq 2 * invSucc Mm)) * R.ofQ (1 + 2 + (mq (Mm + 1) + mq C0))) :=
    R.le_trans (R.mul_le_mul_left' hA0 hW) (R.mul_le_mul_nonneg hA (R.ofQ_le hU0))
  have t2 : R.Le (A * R.ofQ (mq 8) * R.ofQ (mq n)) (R.ofQ (mq 2 * (mq 2 * invSucc Mm)) * R.ofQ (mq 8) * R.ofQ (mq n)) :=
    R.mul_le_mul_nonneg (R.mul_le_mul_nonneg hA (R.ofQ_le (ofInt_nonneg _))) (R.ofQ_le (ofInt_nonneg _))
  refine R.le_trans (R.add_le_add t1 t2) (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le (q_sum h)))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq 2 * (mq 2 * invSucc Mm))) (.const (1 + 2 + (mq (Mm + 1) + mq C0))))
      (.mul (.mul (.const (mq 2 * (mq 2 * invSucc Mm))) (.const (mq 8))) (.const (mq n))))
    (e2 := .const (mq 2 * (mq 2 * invSucc Mm) * ((1 + 2 + (mq (Mm + 1) + mq C0)) + mq 8 * mq n))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring

/-- **`e^{−30} · C ≥ 1`**, `C = Cbd 34`. -/
theorem exp30_low : R.Le (R.ofQ 1) (R.exp (-R.ofQ (mq 30)) * R.ofQ (mq (Cbd 34))) := by
  have hb := R.exp_bounded 32 (R.ofQ (mq 30)) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _)))
    (R.ofQ_le (by unfold mq ofInt Q.Le; decide)))
  have he : R.Le (R.exp (R.ofQ (mq 30))) (R.ofQ (mq (Cbd 34))) := R.le_trans (R.le_abs_self' _) hb
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.mul_comm _ _) (R.exp_mul_exp_neg _))))
    (R.mul_le_mul_left' (R.exp_nonneg _) he)

/-- The shifted point: `‖⟨σ₁, y⟩ − c‖ ≤ 3/8` when `|y − T| ≤ 1/4`. -/
theorem x1_norm {Mm T : Nat} (hM : 7 ≤ Mm) {y : R} (hy : R.Le (R.abs (y + -R.ofQ (mq T))) (R.ofQ q14)) :
    R.Le (norm ((⟨σM Mm, y⟩ : Cx) + -zcT T)) (R.ofQ q38) := by
  change R.Le (R.abs (σM Mm + -R.ofQ σc) + R.abs (y + -R.ofQ (mq T))) _
  have h1 : R.Le (R.abs (σM Mm + -R.ofQ σc)) (R.ofQ q18) := by
    refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [] (e1 := .add (.add (.const 1) (.const (invSucc Mm))) (.neg (.const σc)))
      (e2 := .const (1 + invSucc Mm + -σc)) fun _ => Q.eqv_refl _)) (abs_le_bothQ (R.ofQ_le ?_) (R.ofQ_le ?_))
    · unfold q18 σc invSucc Q.Le; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; omega
    · unfold q18 σc invSucc Q.Le; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; omega
  exact R.le_trans (R.add_le_add h1 hy) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (by unfold q18 q14 q38 Q.Le; decide)))

end Cx

end TDLean.Constructive
