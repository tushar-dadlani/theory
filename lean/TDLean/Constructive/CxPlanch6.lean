/-
  TDLean.Constructive.CxPlanch6 -- **P2a (Selberg): real-part tools for interval integrals**.

  Moduli restrict to smaller intervals (`uci_mono`); for an integrand with nonnegative real part the real part of the
  integral grows with the interval (`intI_re_ext`); and `e·e^{−t²/W²} ≥ 1` on `|t| ≤ W` (`e_gEa_ge`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPlanch5
import TDLean.Core.Ring
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem uci_mono {f : R → Cx} {M A : Nat} {ω : Nat → Nat} (hf : UCI f M ω) (hA : A ≤ M) : UCI f A ω :=
  fun k x y hx hy h => hf k x y (R.le_trans hx (R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega)))
    (R.le_trans hy (R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega))) h

/-- **Monotonicity in the interval**: `Re ∫_{−A}^{A} f ≤ Re ∫_{−B}^{B} f` for `0 ≤ Re f ≤ C` on `[−B, B]`. -/
theorem intI_re_ext {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) (hfe : ∀ x y, R.Eqv x y → Eqv (f x) (f y))
    {A B : Nat} (hA : 1 ≤ A) (hAB : A < B) (hBM : B ≤ M) {C : R}
    (h0 : ∀ y, R.Le (R.ofQ (-mq B)) y → R.Le y (R.ofQ (mq B)) → R.Le (R.ofQ 0) (f y).re)
    (hC : ∀ y, R.Le (f y).re C) :
    R.Le (intI f hf (negmq_abs_le' (show A ≤ M by omega)) (mq_abs_le' (show A ≤ M by omega))).re
      (intI f hf (negmq_abs_le' hBM) (mq_abs_le' hBM)).re := by
  have hM : 1 ≤ M := by omega
  have qa : Q.Le (Q.abs (-mq A)) (mq M) := negmq_abs_le' (show A ≤ M by omega)
  have qb : Q.Le (Q.abs (mq A)) (mq M) := mq_abs_le' (show A ≤ M by omega)
  have l1 : Q.Lt (-mq B) (-mq A) := by unfold Q.Lt mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
  have l2 : Q.Lt (-mq A) (mq A) := by unfold Q.Lt mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
  have l3 : Q.Lt (mq A) (mq B) := by unfold Q.Lt mq ofInt; push_cast; omega
  have l13 : Q.Lt (-mq A) (mq B) := by unfold Q.Lt mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
  have s1 := intI_split hf hfe (negmq_abs_le' hBM) qa (mq_abs_le' hBM) l1 l13
  have s2 := intI_split hf hfe qa qb (mq_abs_le' hBM) l2 l3
  have p1 : R.Le (R.ofQ 0 * R.ofQ (Q.abs (-mq A - -mq B))) (intI f hf (negmq_abs_le' hBM) qa).re :=
    intI_re_ge hf hM _ _ (Q.le_of_lt l1) (fun y h1 h2 => h0 y h1 (R.le_trans h2 (R.ofQ_le (Q.le_of_lt l13)))) (fun y _ _ => hC y)
  have p3 : R.Le (R.ofQ 0 * R.ofQ (Q.abs (mq B - mq A))) (intI f hf qb (mq_abs_le' hBM)).re :=
    intI_re_ge hf hM _ _ (Q.le_of_lt l3) (fun y h1 h2 => h0 y (R.le_trans (R.ofQ_le (Q.le_of_lt (Q.lt_trans l1 l2))) h1) h2)
      (fun y _ _ => hC y)
  have z1 : R.Le (R.ofQ 0) (intI f hf (negmq_abs_le' hBM) qa).re :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (Q.abs (-mq A - -mq B))] (e1 := .const 0) (e2 := .mul (.const 0) (.var 0))
      fun _ => by simp only [RE.ev]; qeqA)) p1
  have z3 : R.Le (R.ofQ 0) (intI f hf qb (mq_abs_le' hBM)).re :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (Q.abs (mq B - mq A))] (e1 := .const 0) (e2 := .mul (.const 0) (.var 0))
      fun _ => by simp only [RE.ev]; qeqA)) p3
  iset X := (intI f hf (negmq_abs_le' hBM) qa).re
  iset Y := (intI f hf qa qb).re
  iset Z := (intI f hf qb (mq_abs_le' hBM)).re
  have key : R.Le Y (X + (Y + Z)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [Y] (e1 := .var 0) (e2 := .add (.const 0) (.add (.var 0) (.const 0))) fun _ => by
      simp only [RE.ev]; qeqA)) (R.add_le_add z1 (R.add_le_add (R.le_refl Y) z3))
  exact R.le_trans key (R.le_of_eqv (R.eqv_symm (R.eqv_trans s1.1 (R.add_respects (R.eqv_refl _) s2.1))))

/-- `1 ≤ e·e^{−t²/W²}` for `|t| ≤ W`, `E + 1 = W²`. -/
theorem e_gEa_ge {E W : Nat} (hE : E + 1 = W * W) {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq W))) :
    R.Le (R.ofQ 1) (R.exp (R.ofQ 1) * R.exp (-(R.ofQ (invSucc E) * (t * t)))) := by
  have h0 : R.Le (R.ofQ 0) (R.ofQ (mq W)) := R.ofQ_le (ofInt_nonneg _)
  have hsq : R.Le (t * t) (R.ofQ (mq W) * R.ofQ (mq W)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_of_nonneg (R.mul_self_nonneg t))) (R.abs_mul_eqv _ _)))
      (rmul_le2 ht ht h0 (R.abs_nonneg _))
  have h1 : R.Le (R.ofQ (invSucc E) * (t * t)) (R.ofQ 1) := by
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg E)) hsq) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (ofQ_mulE _ _)) (R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv ?_))
    have hE' : (E : Int) + 1 = (W : Int) * W := by have := congrArg (fun n : Nat => (n : Int)) hE; push_cast at this; exact this
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; rw [hE']; iring
  refine R.le_trans (R.le_of_eqv (R.eqv_symm R.exp_zero)) (R.le_trans (R.exp_mono ?_) (R.le_of_eqv (R.exp_add _ _)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 1) (.neg (.const 1))) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv; decide)) (R.add_le_add (R.le_refl _) (R.neg_le_neg h1))

end Cx

end TDLean.Constructive
