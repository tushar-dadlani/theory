/-
  TDLean.Constructive.CxPsiShiftA -- **W897: `∫_{Im z = 1} e^{imz} z^{−4}(z − a_k)^{−1} dx` for both signs of `m`**
  (Move 10, digamma identity, stage C, part 3).

  With `ψ_{m,k} = e^{imz}K⁴K_a` (`Cx.PsA`, W896), `a_k = i p_k`, `b_k = 1/a_k = i·2/(4k+1)` (`Cx.bk`, `Cx.ab_k`) and
  the residue value `V_{m,k} = b_k⁴·2πi(e^{ca} − 1 − ac − a²c²/2 − a³c³/6)`, `c = im` (`Cx.VAk`, from `Cx.pa_resA`):
  * `Cx.psR_rint`: `∮ ψ = V` on the rectangles `[−(N+1), N+1] × [y₁, y₂]`, `y₁ ≤ −(2k+2)`, `y₂ ≥ 1`;
  * `Cx.psA_vside`: the vertical sides are `≤ 4·C/(N+1)`;
  * **`Cx.pA_shift`**: `∫ ψ(u + iy₂) du − ∫ ψ(u + iy₁) du = −V` (`Cx.shift_gen`);
  * `Cx.pA_far`: `‖∫ ψ(u+iy) du‖ ≤ 24576/(Y'+1)` on far lines where the exponential does not grow;
  * **`Cx.JA_pos`**: `m ≥ 0 ⇒ ∫ ψ(u + i) du = 0`, **`Cx.JA_neg`**: `m ≤ 0 ⇒ ∫ ψ(u + i) du = −V`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiLineA
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qrcN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; try iring))


/-- **`b_k = 1/a_k = i·2/(4k+1)`.** -/
abbrev bk (k : Nat) : Cx := ctr 0 (mq 2 * invSucc (4 * k))

theorem ab_k (k : Nat) : Eqv (ctr 0 (pyk k) * bk k) (ofR (R.ofQ 1)) :=
  ⟨RE.eqv [] (e1 := .add (.mul (.const 0) (.const 0)) (.neg (.mul (.const (pyk k)) (.const (mq 2 * invSucc (4 * k))))))
      (e2 := .const 1) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
          invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring,
   RE.eqv [] (e1 := .add (.mul (.const 0) (.const (mq 2 * invSucc (4 * k)))) (.mul (.const (pyk k)) (.const 0)))
      (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
          invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring⟩

/-- **The residue value** `V_{m,k}`. -/
abbrev VAk (k : Nat) (m : R) : Cx := paVA (cIm m) (ctr 0 (pyk k)) (bk k)

theorem psA_resp (k : Nat) {m : R} {Bm : Nat} (hm : R.Le (R.abs m) (R.ofQ (mq Bm))) {a b : Cx} (h : Eqv a b) :
    Eqv (PsA k m a) (PsA k m b) :=
  mul_respects ((phiEnt m hm).eF h) (mul_respects (mul_respects (mul_respects (mul_respects (kern_respects 0 0 _ h)
    (kern_respects 0 0 _ h)) (kern_respects 0 0 _ h)) (kern_respects 0 0 _ h)) (kern_respects 0 (pyk k) _ h))

theorem vs4 (C : Nat) (q : Q) : R.Eqv (R.ofQ (mq 4) * R.ofQ (mq C * q)) (R.ofQ (mq (4 * C) * q)) :=
  RE.eqv [] (e1 := .mul (.const (mq 4)) (.const (mq C * q))) (e2 := .const (mq (4 * C) * q)) fun v => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

section
variable (k : Nat) {m : R} {Bm : Nat} (hm : R.Le (R.abs m) (R.ofQ (mq Bm)))
  {y1 y2 : Q} (hy : Q.Lt y1 y2) {Bb : Nat} (hb1 : Q.Le (Q.abs y1) (mq Bb)) (hb2 : Q.Le (Q.abs y2) (mq Bb))

include hm hb1 hb2 in
theorem psR_ucs (N : Nat) : UCS (sgR N hy).In (PsA k m) (psA_ucs k hm (rxBB (N + 1 + Bb))).1 :=
  (psA_ucs k hm (rxBB (N + 1 + Bb))).2.mono fun _ hz => in_lkD (sgR_bd N hy hb1 hb2) hz

include hm hb1 hb2 in
/-- **`∮ ψ = V_{m,k}`** on the rectangles. -/
theorem psR_rint (N : Nat) (hy1 : Q.Le y1 (-mq (2 * k + 2))) (hy2 : Q.Le (mq 1) y2) :
    Eqv (rint (PsA k m) (sgR N hy) (psR_ucs k hm hy hb1 hb2 N) (sgR_bd N hy hb1 hb2)) (VAk k m) := by
  have hM := sgR_bd N hy hb1 hb2
  have pt : ∀ z, Eqv (PsA k m z)
      (exp (cIm m * z) * (rxKK 1 z * rxKK 1 z * rxKK 1 z * rxKK 1 z * kern 0 (pyk k) (1 + 1) z)) := fun z =>
    mul_respects (eqv_symm (eqv_trans (exp_respects (pa_cz0 _ _)) (exp_eqv_expS _))) (eqv_refl _)
  have hU' := rxucs_congr (psR_ucs k hm hy hb1 hb2 N) pt
  refine eqv_trans (rint_congr _ hU' hM hM fun z _ => pt z) ?_
  have hx1 : Q.Lt (sgR N hy).x1 (0 + -invSucc 1) :=
    qlt_half_neg (show Q.Le (-mq (N + 1)) (-mq 1) from Q.neg_le_neg' (mq_le_of (Nat.succ_le_succ (Nat.zero_le N))))
  have hx2 : Q.Lt (0 + invSucc 1) (sgR N hy).x2 := qlt_half_pos (mq_le_of (Nat.succ_le_succ (Nat.zero_le N)))
  exact pa_resA hM (Nat.le_add_right_of_le (Nat.succ_le_succ (Nat.zero_le N))) hx1 hx2
    (qlt_half_neg (Q.le_trans hy1 (pk_dn0 k))) (qlt_half_pos hy2) (cIm m) (norm_cIm hm) (pyk_abs k)
    (Q.lt_of_le_of_lt hy1 (pk_dn k)) (Q.lt_of_lt_of_le (pk_up k) hy2) (bk k) (ab_k k) hU'

include hm hy hb1 hb2 in
/-- **A vertical side point**: `‖ψ(x + it)‖ ≤ 4C/(N+1)` for `|x| ≥ N+1`. -/
theorem psA_vside (N : Nat) {x : Q} (hx : Q.Le (mq (N + 1)) (Q.abs x)) (t : R) :
    R.Le (norm (PsA k m (vp x y1 y2 t))) (R.ofQ (mq (4 * k4C Bm Bb) * invSucc N)) := by
  have h1 := k4_vside hm hy hb1 hb2 N hx t
  have hre : R.Le (R.ofQ (mq (N + 1))) (R.abs (vp x y1 y2 t).re) := by
    show R.Le _ (R.abs (R.ofQ x))
    exact R.le_trans (R.ofQ_le hx) (R.le_of_eqv (R.eqv_symm (R.abs_ofQ_eqv x)))
  have hfar : Far 0 (pyk k) 1 (vp x y1 y2 t) := Or.inl (R.le_trans (R.ofQ_le (Q.le_trans (invSucc_le_one 1)
    (mq_le_of (Nat.succ_le_succ (Nat.zero_le N))))) (R.le_trans hre (R.le_of_eqv (R.abs_respects
      (RE.eqv [(vp x y1 y2 t).re] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qrc)))))
  exact R.le_of_eqv_of_le (norm_respects (psA_split k m _)) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (rmul_le2 (KA_bd hfar) h1 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) (R.le_of_eqv (vs4 _ _))))

include hm hy hb1 hb2 in
/-- **The shift across both poles**: `J(y₂) − J(y₁) = −V_{m,k}`. -/
theorem pA_shift (hy1 : Q.Le y1 (-mq (2 * k + 2))) (hy2 : Q.Le (mq 1) y2)
    {ωT ωB : Nat → Nat → Nat} {KT KB : Nat} (hUT : LocUC (lineA k m y2) ωT) (hDT : TDecay (lineA k m y2) KT)
    (hUB : LocUC (lineA k m y1) ωB) (hDB : TDecay (lineA k m y1) KB) :
    Eqv (LInt (lineA k m y2) hUT hDT + -LInt (lineA k m y1) hUB hDB) (-VAk k m) :=
  shift_gen (fun h => psA_resp k hm h) hy hb1 hb2 (fun N => psR_ucs k hm hy hb1 hb2 N)
    (fun N => psR_rint k hm hy hb1 hb2 N hy1 hy2) hUT hDT hUB hDB
    (fun N t => psA_vside k hm hy hb1 hb2 N (k4_shift.mq_abs_ge N) t)
    (fun N t => psA_vside k hm hy hb1 hb2 N (k4_shift.negmq_abs_ge N) t)

end

/-! ## Far lines -/

theorem fq4 (q : Q) (x : R) : R.Eqv (R.ofQ (mq 4) * (R.ofQ (mq 512 * q) * x)) (R.ofQ (mq 2048 * q) * x) :=
  RE.eqv [x] (e1 := .mul (.const (mq 4)) (.mul (.const (mq 512 * q)) (.var 0))) (e2 := .mul (.const (mq 2048 * q)) (.var 0))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; iring

theorem fq4' (q : Q) : R.Eqv (R.ofQ (mq 4) * R.ofQ (mq 512 * q)) (R.ofQ (mq 2048 * q)) :=
  RE.eqv [] (e1 := .mul (.const (mq 4)) (.const (mq 512 * q))) (e2 := .const (mq 2048 * q))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; iring

theorem pfar_sum (b : Q) : R.Eqv ((R.ofQ (mq 2) * R.ofQ (mq 2048 * b)) * R.ofQ (mq (0 + 2)) +
    (R.ofQ (mq 2) * R.ofQ (mq 2048 * b)) * R.ofQ (mq (0 + 2)) +
    (R.ofQ (mq 2048 * b) * R.ofQ (mq (1 + 1)) + R.ofQ (mq 2048 * b) * R.ofQ (mq (1 + 1)))) (R.ofQ (mq 24576 * b)) :=
  RE.eqv [] (e1 := .add (.add (.mul (.mul (.const (mq 2)) (.const (mq 2048 * b))) (.const (mq (0 + 2))))
      (.mul (.mul (.const (mq 2)) (.const (mq 2048 * b))) (.const (mq (0 + 2)))))
      (.add (.mul (.const (mq 2048 * b)) (.const (mq (1 + 1)))) (.mul (.const (mq 2048 * b)) (.const (mq (1 + 1))))))
    (e2 := .const (mq 24576 * b)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring

section Far
variable (k : Nat) {m : R} {y : Q} {Y' : Nat} (hre : R.Le (-(m * R.ofQ y)) (R.ofQ 0))
  (hlo : R.Le (R.ofQ (mq (Y' + 1))) (R.abs (R.ofQ y)))
  (hyA : R.Le (R.ofQ (invSucc 1)) (R.abs (R.ofQ y + -R.ofQ (pyk k))))

include hre hlo hyA in
theorem pfar_tail (i : Nat) (u : R) (hu : R.Le (R.ofQ (mq (0 + 1 + i))) (R.abs u)) :
    R.Le (norm (lineA k m y u)) (R.ofQ (mq 2048 * invSucc Y') * r2 i) :=
  R.le_of_eqv_of_le (norm_respects (psA_split k m _)) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (rmul_le2 (KA_bd (Or.inr hyA)) (far_pt_tail hre hlo i u hu) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
      (R.le_of_eqv (fq4 _ _))))

include hre hlo hyA in
theorem pfar_mid (u : R) : R.Le (norm (lineA k m y u)) (R.ofQ (mq 2048 * invSucc Y')) :=
  R.le_of_eqv_of_le (norm_respects (psA_split k m _)) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (rmul_le2 (KA_bd (Or.inr hyA)) (far_pt_mid hre hlo u) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
      (R.le_of_eqv (fq4' _))))

include hre hlo hyA in
/-- **A far line**: `‖∫ ψ(u + iy) du‖ ≤ 24576/(Y'+1)`. -/
theorem pA_far {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (lineA k m y) ω) (hD : TDecay (lineA k m y) K) :
    R.Le (norm (LInt (lineA k m y) hU hD)) (R.ofQ (mq 24576 * invSucc Y')) := by
  have hc : R.Le (R.ofQ 0) (R.ofQ (mq 2048 * invSucc Y')) := R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  have tail := LInt_tail hU hD 0 hc fun i u hu => pfar_tail k hre hlo hyA i u hu
  have mid := intI_bound_R (hU (0 + 1)) (negmq_abs_le (0 + 1)) (mq_abs_le (0 + 1)) hc fun u _ => pfar_mid k hre hlo hyA u
  have hab : Q.Le (Q.abs (mq (0 + 1) - -mq (0 + 1))) (mq (1 + 1)) := qabs_sub_le (negmq_abs_le 1) (mq_abs_le 1)
  have mid2 := R.le_trans mid (R.add_le_add (R.mul_le_mul_left' hc (R.ofQ_le hab)) (R.mul_le_mul_left' hc (R.ofQ_le hab)))
  generalize LInt (lineA k m y) hU hD = L at tail ⊢
  generalize intI (lineA k m y) (hU (0 + 1)) (negmq_abs_le (0 + 1)) (mq_abs_le (0 + 1)) = I at tail mid2
  have e : Eqv L ((L + -I) + I) := CE.eqv [L, I] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    (fun v => by cering) (fun v => by cering)
  exact R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add tail mid2)
    (R.le_of_eqv (pfar_sum _))))

end Far

/-! ## The two sign cases -/

/-- **`m ≥ 0`: `∫ ψ_{m,k}(u + i) du = 0`** (shift up). -/
theorem JA_pos (k : Nat) {m : R} {Bm : Nat} (hm : R.Le (R.abs m) (R.ofQ (mq Bm))) (hm0 : R.Le (R.ofQ 0) m)
    {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (lineA k m (mq 1)) ω) (hD : TDecay (lineA k m (mq 1)) K) :
    Eqv (LInt (lineA k m (mq 1)) hU hD) (ofR (R.ofQ 0)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 24576) fun j => ?_)
  have hL : Q.Le (-mq (2 * k + 2)) (-mq (2 * k + 2)) := Q.le_refl _
  have hyA : Q.Lt (-mq (2 * k + 2)) (mq (j + 1)) :=
    Q.lt_of_le_of_lt (pk_dn0 k) (Q.lt_of_lt_of_le (negmq_lt_mq 0) (mq_le_of (Nat.succ_le_succ (Nat.zero_le j))))
  have b1 : Q.Le (Q.abs (-mq (2 * k + 2))) (mq (2 * k + 2 + (j + 1))) :=
    Q.le_trans (negmq_abs_le _) (mq_le_of (Nat.le_add_right _ _))
  have b2 : Q.Le (Q.abs (mq (j + 1))) (mq (2 * k + 2 + (j + 1))) := Q.le_trans (mq_abs_le _) (mq_le_of (Nat.le_add_left _ _))
  have Y1 : R.Le (R.abs (R.ofQ (-mq (2 * k + 2)))) (R.ofQ (mq (2 * k + 2))) := R.abs_ofQ_le (negmq_abs_le _)
  have Y2 : R.Le (R.abs (R.ofQ (mq (j + 1)))) (R.ofQ (mq (j + 1))) := R.abs_ofQ_le (mq_abs_le _)
  have h1j : Q.Le (mq 1) (mq (j + 1)) := mq_le_of (Nat.succ_le_succ (Nat.zero_le j))
  have F1 := far0_dn hL
  have A1 := farA_dn (k := k) hL
  have F2 := far0_up h1j
  have A2 := farA_up (k := k) h1j
  have sA := pA_shift k hm hyA b1 b2 hL h1j (lineA_loc k hm Y2).2 (lineA_tdecay k hm F2 A2 Y2)
    (lineA_loc k hm Y1).2 (lineA_tdecay k hm F1 A1 Y1)
  have hyB : Q.Lt (-mq (2 * k + 2)) (mq 1) := Q.lt_of_le_of_lt (pk_dn0 k) (negmq_lt_mq 0)
  have c1 : Q.Le (Q.abs (-mq (2 * k + 2))) (mq (2 * k + 2)) := negmq_abs_le _
  have c2 : Q.Le (Q.abs (mq 1)) (mq (2 * k + 2)) := Q.le_trans (mq_abs_le 1) (mq_le_of (Nat.succ_le_succ (Nat.zero_le _)))
  have sB := pA_shift k hm hyB c1 c2 hL (Q.le_refl _) hU hD (lineA_loc k hm Y1).2 (lineA_tdecay k hm F1 A1 Y1)
  have e := line_alg2 _ _ _ _ _ sB sA (eqv_refl _)
  have hre : R.Le (-(m * R.ofQ (mq (j + 1)))) (R.ofQ 0) :=
    R.le_trans (R.neg_le_neg (R.mul_nonneg hm0 (R.ofQ_le (ofInt_nonneg _)))) (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide))
  have far := pA_far k (Y' := j) hre (absQ_ge_pos (j + 1)) A2 (lineA_loc k hm Y2).2 (lineA_tdecay k hm F2 A2 Y2)
  have e2 : Eqv (LInt (lineA k m (mq 1)) hU hD + -ofR (R.ofQ 0))
      ((LInt (lineA k m (mq 1)) hU hD + -LInt (lineA k m (mq (j + 1))) (lineA_loc k hm Y2).2 (lineA_tdecay k hm F2 A2 Y2)) +
        LInt (lineA k m (mq (j + 1))) (lineA_loc k hm Y2).2 (lineA_tdecay k hm F2 A2 Y2)) :=
    CE.eqv [LInt (lineA k m (mq 1)) hU hD, LInt (lineA k m (mq (j + 1))) (lineA_loc k hm Y2).2 (lineA_tdecay k hm F2 A2 Y2)]
      (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
      (fun v => by cering) (fun v => by cering)
  refine R.le_trans (R.le_of_eqv (norm_respects e2)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_of_eqv (norm_zero_eqv e)) far) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const 0) (.const (mq 24576 * invSucc j)))
    (e2 := .add (.const 0) (.const (ofInt ((24576 : Nat) : Int) * invSucc j))) fun v => by qrc

/-- **`m ≤ 0`: `∫ ψ_{m,k}(u + i) du = −V_{m,k}`** (shift down across both poles). -/
theorem JA_neg (k : Nat) {m : R} {Bm : Nat} (hm : R.Le (R.abs m) (R.ofQ (mq Bm))) (hm0 : R.Le m (R.ofQ 0))
    {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC (lineA k m (mq 1)) ω) (hD : TDecay (lineA k m (mq 1)) K) :
    Eqv (LInt (lineA k m (mq 1)) hU hD) (-VAk k m) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 24576) fun j => ?_)
  have hL : Q.Le (-mq (j + 2 * k + 1 + 1)) (-mq (2 * k + 2)) := Q.neg_le_neg' (mq_le_of (by omega))
  have hyA : Q.Lt (-mq (j + 2 * k + 1 + 1)) (mq 1) := Q.lt_of_le_of_lt (Q.le_trans hL (pk_dn0 k)) (negmq_lt_mq 0)
  have b1 : Q.Le (Q.abs (-mq (j + 2 * k + 1 + 1))) (mq (j + 2 * k + 1 + 1)) := negmq_abs_le _
  have b2 : Q.Le (Q.abs (mq 1)) (mq (j + 2 * k + 1 + 1)) := Q.le_trans (mq_abs_le 1) (mq_le_of (by omega))
  have Y1 : R.Le (R.abs (R.ofQ (-mq (j + 2 * k + 1 + 1)))) (R.ofQ (mq (j + 2 * k + 1 + 1))) := R.abs_ofQ_le b1
  have F1 := far0_dn hL
  have A1 := farA_dn (k := k) hL
  have sA := pA_shift k hm hyA b1 b2 hL (Q.le_refl _) hU hD (lineA_loc k hm Y1).2 (lineA_tdecay k hm F1 A1 Y1)
  have hre : R.Le (-(m * R.ofQ (-mq (j + 2 * k + 1 + 1)))) (R.ofQ 0) := by
    have p : R.Le (R.ofQ 0) (-m * R.ofQ (mq (j + 2 * k + 1 + 1))) :=
      R.mul_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by
        simp only [RE.ev]; decide)) (R.neg_le_neg hm0)) (R.ofQ_le (ofInt_nonneg _))
    refine R.le_trans (R.le_of_eqv (RE.eqv [m] (e1 := .neg (.mul (.var 0) (.const (-mq (j + 2 * k + 1 + 1)))))
      (e2 := .neg (.mul (.neg (.var 0)) (.const (mq (j + 2 * k + 1 + 1))))) fun v => by qrc)) (R.le_trans (R.neg_le_neg p)
        (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide)))
  have far := pA_far k (Y' := j + 2 * k + 1) hre (absQ_ge_neg (j + 2 * k + 1 + 1)) A1 (lineA_loc k hm Y1).2
    (lineA_tdecay k hm F1 A1 Y1)
  have hjq : Q.Le (mq 24576 * invSucc (j + 2 * k + 1)) (mq 24576 * invSucc j) :=
    Q.mul_le_mul_left' (ofInt_nonneg _) (invSucc_anti (by omega))
  refine R.le_trans (R.le_of_eqv (norm_respects (lk_alg _ _ _ sA))) (R.le_trans far (R.le_trans (R.ofQ_le hjq)
    (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .const (mq 24576 * invSucc j))
    (e2 := .add (.const 0) (.const (ofInt ((24576 : Nat) : Int) * invSucc j))) fun v => by qrcN

end Cx

end TDLean.Constructive
