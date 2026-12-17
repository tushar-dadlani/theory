/-
  TDLean.Constructive.CxGaussReal -- **G1 (Hardy): the Gaussian under a real imaginary shift**.

  `∫_ℝ e^{−a(u + iy)²} du = ∫_ℝ e^{−au²} du` for every **real** `y` (`Cx.gauss_real`), extending
  `Cx.gauss_shift` (rational `y > 0`) by reflection (`y < 0`) and by Lipschitz continuity in `y`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGaussShift
import TDLean.Constructive.CxLineSeries
import TDLean.Constructive.CxNewmanG
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false


namespace Cx

/-! ### Close integrands on an interval -/

theorem gr_sub4 (A B C D : Cx) : Eqv ((A + -B) + -(C + -D)) ((A + -C) + -(B + -D)) :=
  ⟨RE.eqv [A.re, B.re, C.re, D.re] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 2) (.neg (.var 3)))))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 3))))) fun v => by qring,
    RE.eqv [A.im, B.im, C.im, D.im] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 2) (.neg (.var 3)))))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 3))))) fun v => by qring⟩

theorem half_k (k : Nat) : R.Eqv (R.ofQ (invSucc (2 * k + 1)) + R.ofQ (invSucc (2 * k + 1))) (R.ofQ (invSucc k)) :=
  RE.eqv [] (e1 := .add (.const (invSucc (2 * k + 1))) (.const (invSucc (2 * k + 1)))) (e2 := .const (invSucc k))
    fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den]; first | iring | (push_cast; iring)

theorem uci_sub {g1 g2 : R → Cx} {M : Nat} {ω1 ω2 : Nat → Nat} (h1 : UCI g1 M ω1) (h2 : UCI g2 M ω2) :
    UCI (fun x => g1 x + -g2 x) M (fun k => ω1 (2 * k + 1) + ω2 (2 * k + 1)) := fun k x y hx hy hxy => by
  have e1 := h1 (2 * k + 1) x y hx hy (R.le_trans hxy (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
  have e2 := h2 (2 * k + 1) x y hx hy (R.le_trans hxy (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))
  exact R.le_of_eqv_of_le (norm_respects (gr_sub4 _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add e1 (R.le_of_eqv_of_le (norm_neg _) e2)) (R.le_of_eqv (half_k k))))

/-- **Close integrands, close integrals** on `[a, b]`. -/
theorem intI_close {g1 g2 : R → Cx} {M : Nat} {ω1 ω2 : Nat → Nat} (h1 : UCI g1 M ω1) (h2 : UCI g2 M ω2)
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) {c : Q} (hc : Q.Le 0 c)
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq M)) → R.Le (norm (g1 y + -g2 y)) (R.ofQ c)) :
    R.Le (norm (intI g1 h1 ha hb + -intI g2 h2 ha hb)) (R.ofQ (c * Q.abs (b - a) + c * Q.abs (b - a))) := by
  have hs := uci_sub h1 h2
  have hn : UCI (fun x => -g2 x) M ω2 := fun k x y hx hy hxy =>
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects (nn_sub_alg (g2 x) (g2 y))) (norm_neg _)) (h2 k x y hx hy hxy)
  have e := intI_add h1 hn hs ha hb
  have e2 := intI_neg h2 hn ha hb
  exact R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans e (add_respects (eqv_refl _) e2))))
    (intI_bound hs ha hb hc hB)

/-! ### The Gaussian on a horizontal line at real height -/

/-- The line `u ↦ e^{−a(u + iy)²}` at real height `y`. -/
abbrev gHr (a y : R) (u : R) : Cx := gF a ⟨u, y⟩

theorem rabs_self_sub (y : R) : R.Eqv (R.abs (y + -y)) (R.ofQ 0) :=
  R.eqv_trans (R.abs_respects (RE.eqv [y] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by
    simp only [RE.ev]; exact Q.add_neg_self _)) (R.abs_of_nonneg (R.le_refl _))

theorem gHr_locuc {a : R} {A : Nat} (ha : R.Le (norm (ofR a)) (R.ofQ (mq A))) {y : R} {Y : Nat}
    (hy : R.Le (R.abs y) (R.ofQ (mq Y))) : LocUC (gHr a y) (fun A' k => gLip A (A' + Y) * (k + 1)) := by
  intro A' k u v hu hv h
  have nb : ∀ w, R.Le (R.abs w) (R.ofQ (mq A')) →
      R.Le (norm (⟨w, y⟩ : Cx)) (R.ofQ (mq (A' + Y))) := fun w hw =>
    R.le_trans (R.add_le_add hw hy) (R.le_of_eqv (mq_add _ _))
  have hd : R.Eqv (norm ((⟨u, y⟩ : Cx) + -⟨v, y⟩)) (R.abs (u + -v)) := by
    change R.Eqv (R.abs (u + -v) + R.abs (y + -y)) _
    exact R.eqv_trans (R.add_respects (R.eqv_refl _) (rabs_self_sub y)) (RE.eqv [R.abs (u + -v)]
      (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qr2)
  refine R.le_trans (gF_lip ha (nb u hu) (nb v hv)) (R.le_trans (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv_of_le hd h)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (gLip A (A' + Y)))) (.const (invSucc (gLip A (A' + Y) * (k + 1)))))
      (e2 := .const (ofInt ((gLip A (A' + Y) : Nat) : Int) * invSucc (gLip A (A' + Y) * (k + 1))))
      fun _ => Q.eqv_refl _)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))

theorem gHr_tdecay {a : R} {A J : Nat} (ha0 : R.Le (R.ofQ (invSucc J)) a)
    (haA : R.Le (norm (ofR a)) (R.ofQ (mq A))) {y : R} {Y : Nat} (hy : R.Le (R.abs y) (R.ofQ (mq Y))) :
    TDecay (gHr a y) (gHK A Y J) := by
  intro n u hu
  have ha0' : R.Le (R.ofQ 0) a := R.le_trans (R.ofQ_le (invSucc_nonneg _)) ha0
  have hA := a_le_A haA
  have hyy : R.Le (y * y) (R.ofQ (mq (Y * Y))) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_of_nonneg (R.mul_self_nonneg _)))
      (R.abs_mul_eqv _ _))) (R.le_trans (rmul_le2 hy hy (R.ofQ_le (ofInt_nonneg _))
        (R.abs_nonneg _)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq Y)) (.const (mq Y)))
          (e2 := .const (mq (Y * Y))) fun v => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]
            first | iring | (push_cast; iring))))
  have hX : R.Le (a * (y * y) + -(a * (u * u)))
      (R.ofQ (mq (A * (Y * Y + 1))) + -R.ofQ (invSucc J * mq n)) := by
    have s1 : R.Le (-(a * (u * u))) (-(a * (R.abs u + -R.ofQ (invSucc 3)))) :=
      R.neg_le_neg (R.mul_le_mul_left' ha0' (sq_ge_abs u))
    have s2 : R.Le (R.ofQ (invSucc J * mq n)) (a * R.abs u) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc J * mq n))
        (e2 := .mul (.const (invSucc J)) (.const (mq n))) fun _ => Q.eqv_refl _))
        (rmul_le2 ha0 hu ha0' (R.ofQ_le (ofInt_nonneg _)))
    refine R.le_trans (R.add_le_add (R.le_refl _) s1) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [a, y * y, R.abs u]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.add (.var 2)
        (.neg (.const (invSucc 3)))))))
      (e2 := .add (.mul (.var 0) (.add (.var 1) (.const (invSucc 3)))) (.neg (.mul (.var 0) (.var 2))))
      fun v => by qring)) (R.add_le_add ?_ (R.neg_le_neg s2))
    refine R.le_trans (rmul_le2 hA (R.add_le_add hyy (R.ofQ_le (invSucc_le_one 3)))
      (R.ofQ_le (ofInt_nonneg _)) (R.add_nonneg' (R.mul_self_nonneg _) (R.ofQ_le (invSucc_nonneg _))))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq A)) (.add (.const (mq (Y * Y))) (.const 1)))
        (e2 := .const (mq (A * (Y * Y + 1)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den,
            show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul,
            Int.natCast_add]; first | iring | (push_cast; iring)))
  refine R.le_trans (gF_norm_le a u _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans (R.exp_mono hX) (R.le_trans (R.le_of_eqv (R.exp_add _ _)) (rmul_le2
      (rexp_le_eB' (R.le_refl _)) (exp_neg_lin_le J n) (R.ofQ_le (ofInt_nonneg _))
      (R.exp_nonneg _))))) (R.le_of_eqv ?_))
  exact RE.eqv [r2 n] (e1 := .mul (.const (mq 2)) (.mul (.const (mq (eB (A * (Y * Y + 1)))))
      (.mul (.const (mq (6 * (J + 1) * (J + 1)))) (.var 0))))
    (e2 := .mul (.const (mq (gHK A Y J))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold gHK; generalize eB (A * (Y * Y + 1)) = E
      unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **Lipschitz in the height**: `‖e^{−a(u+iy)²} − e^{−a(u+iy′)²}‖ ≤ L |y − y′|`. -/
theorem gHr_lip {a : R} {A : Nat} (ha : R.Le (norm (ofR a)) (R.ofQ (mq A))) {y y' u : R} {B : Nat}
    (hy : R.Le (norm (⟨u, y⟩ : Cx)) (R.ofQ (mq B))) (hy' : R.Le (norm (⟨u, y'⟩ : Cx)) (R.ofQ (mq B))) :
    R.Le (norm (gHr a y u + -gHr a y' u)) (R.ofQ (mq (gLip A B)) * R.abs (y + -y')) := by
  have hd : R.Eqv (norm ((⟨u, y⟩ : Cx) + -⟨u, y'⟩)) (R.abs (y + -y')) := by
    change R.Eqv (R.abs (u + -u) + R.abs (y + -y')) _
    exact R.eqv_trans (R.add_respects (rabs_self_sub u) (R.eqv_refl _)) (RE.eqv [R.abs (y + -y')]
      (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qr2)
  exact R.le_trans (gF_lip ha hy hy') (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv hd))

/-! ### Rational heights -/

theorem tdecay_negF {f : R → Cx} {K : Nat} (hD : TDecay f K) : TDecay (fun u => f (-u)) K := fun n u hu =>
  hD n (-u) (R.le_trans hu (R.le_of_eqv (R.eqv_symm (R.abs_neg_eqv u))))

theorem gF_neg (a : R) (w : Cx) : Eqv (gF a (-w)) (gF a w) :=
  exp_respects (neg_respects (mul_respects (eqv_refl _)
    ⟨RE.eqv [w.re, w.im] (e1 := .add (.mul (.neg (.var 0)) (.neg (.var 0))) (.neg (.mul (.neg (.var 1)) (.neg (.var 1)))))
        (e2 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1)))) fun v => by qring,
      RE.eqv [w.re, w.im] (e1 := .add (.mul (.neg (.var 0)) (.neg (.var 1))) (.mul (.neg (.var 1)) (.neg (.var 0))))
        (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) fun v => by qring⟩))

theorem q_le_natAbs (q : Q) : Q.Le q (mq q.num.natAbs) := by
  unfold Q.Le mq ofInt
  have h1 : (1 : Int) ≤ (q.den : Int) := by have := q.den_pos_int; omega
  have h2 : q.num ≤ (q.num.natAbs : Int) := Int.le_natAbs
  have h3 : (q.num.natAbs : Int) * 1 ≤ (q.num.natAbs : Int) * (q.den : Int) :=
    Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg _)
  show q.num * 1 ≤ (q.num.natAbs : Int) * (q.den : Int)
  omega

/-- **Rational heights**: `∫_ℝ e^{−a(u+iq)²} du = ∫_ℝ e^{−au²} du`. -/
theorem gauss_ratq {a : R} {A J : Nat} (ha0 : R.Le (R.ofQ (invSucc J)) a)
    (haA : R.Le (norm (ofR a)) (R.ofQ (mq A))) (q : Q) {Y : Nat} (hq : R.Le (R.abs (R.ofQ q)) (R.ofQ (mq Y))) :
    Eqv (LInt (gHr a (R.ofQ q)) (gHr_locuc haA hq) (gHr_tdecay ha0 haA hq))
      (LInt (gHl a 0) (gHl_locuc haA (zero_abs_le 0)) (gHl_tdecay ha0 haA (zero_abs_le 0))) := by
  rcases Int.lt_trichotomy q.num 0 with hn | hz | hp
  · have hb : Q.Lt 0 (-q) := by unfold Q.Lt; simp only [neg_num, neg_den]; show 0 * (q.den : Int) < -q.num * 1; omega
    have hbB := q_le_natAbs (-q)
    refine eqv_trans (eqv_symm (LInt_neg (gHr_locuc haA hq) (gHr_tdecay ha0 haA hq) (locuc_neg (gHr_locuc haA hq))
      (tdecay_negF (gHr_tdecay ha0 haA hq)))) (eqv_trans (LInt_congr _ _ (gHl_locuc haA (b_abs hb hbB))
        (gHl_tdecay ha0 haA (b_abs hb hbB)) (fun u => ?_)) (gauss_shift ha0 haA hb hbB))
    refine eqv_trans (gF_respects a (show Eqv (⟨-u, R.ofQ q⟩ : Cx) (-⟨u, R.ofQ (-q)⟩) from
      ⟨R.eqv_refl _, RE.eqv [] (e1 := .const q) (e2 := .neg (.const (-q))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring⟩)) (gF_neg a _)
  · refine LInt_congr _ _ _ _ (fun u => gF_respects a ⟨R.eqv_refl _, R.ofQ_eqv ?_⟩)
    unfold Q.Eqv; rw [hz]; show (0 : Int) * 1 = 0 * (q.den : Int); simp
  · have hb : Q.Lt 0 q := by unfold Q.Lt; show 0 * (q.den : Int) < q.num * 1; omega
    exact eqv_trans (LInt_congr _ _ (gHl_locuc haA (b_abs hb (q_le_natAbs q)))
      (gHl_tdecay ha0 haA (b_abs hb (q_le_natAbs q))) (fun u => eqv_refl _)) (gauss_shift ha0 haA hb (q_le_natAbs q))

theorem gr_q (N L k : Nat) :
    Q.Le (mq L * invSucc (4 * (N + 1) * L * (k + 1)) * Q.abs (mq (N + 1) - -mq (N + 1)) +
      mq L * invSucc (4 * (N + 1) * L * (k + 1)) * Q.abs (mq (N + 1) - -mq (N + 1))) (invSucc k) := by
  have e : Q.Eqv (Q.abs (mq (N + 1) - -mq (N + 1))) (mq (2 * (N + 1))) := by
    unfold Q.Eqv Q.abs; show ((mq (N + 1) + -(-mq (N + 1))).num.natAbs : Int) * (mq (2 * (N + 1))).den =
      (mq (2 * (N + 1))).num * (mq (N + 1) + -(-mq (N + 1))).den
    unfold mq ofInt; simp only [add_num, add_den, neg_num, neg_den]
    have h : ((N + 1 : Nat) : Int) * ((1 : Nat) : Int) + - -((N + 1 : Nat) : Int) * ((1 : Nat) : Int) =
        ((2 * (N + 1) : Nat) : Int) := by push_cast; iring
    rw [h, Int.natAbs_natCast]
  refine Q.le_of_eqv_of_le (Q.eqv_symm (Q.add_respects (Q.mul_respects (Q.eqv_refl _) e) (Q.mul_respects (Q.eqv_refl _) e))) ?_
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast
  iring_nf
  have p1 : (0 : Int) ≤ (L : Int) * (N : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have p2 : (0 : Int) ≤ (L : Int) * (N : Int) * (k : Int) := Int.mul_nonneg p1 (Int.natCast_nonneg _)
  have p3 : (0 : Int) ≤ (L : Int) * (k : Int) := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  omega

theorem gr_split3 (X Iy Iq Lq : Cx) : Eqv (X + -Lq) ((X + -Iy) + ((Iy + -Iq) + -(Lq + -Iq))) :=
  ⟨RE.eqv [X.re, Iy.re, Iq.re, Lq.re] (e1 := .add (.var 0) (.neg (.var 3)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.add (.var 1) (.neg (.var 2))) (.neg (.add (.var 3) (.neg (.var 2))))))
      fun v => by qring,
    RE.eqv [X.im, Iy.im, Iq.im, Lq.im] (e1 := .add (.var 0) (.neg (.var 3)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.add (.var 1) (.neg (.var 2))) (.neg (.add (.var 3) (.neg (.var 2))))))
      fun v => by qring⟩

/-- **The Gaussian under a real imaginary shift**: `∫_ℝ e^{−a(u + iy)²} du = ∫_ℝ e^{−au²} du`. -/
theorem gauss_real {a : R} {A J : Nat} (ha0 : R.Le (R.ofQ (invSucc J)) a)
    (haA : R.Le (norm (ofR a)) (R.ofQ (mq A))) {y : R} {Y : Nat} (hy : R.Le (R.abs y) (R.ofQ (mq Y))) :
    Eqv (LInt (gHr a y) (gHr_locuc haA hy) (gHr_tdecay ha0 haA hy))
      (LInt (gHl a 0) (gHl_locuc haA (zero_abs_le 0)) (gHl_tdecay ha0 haA (zero_abs_le 0))) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 9) fun k => ?_)
  obtain ⟨N, hN⟩ : ∃ N, N = dμ (2 * gHK A Y J) 0 k + dμ (2 * gHK A (Y + 1) J) 0 k := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 4 * (N + 1) * gLip A (N + 1 + (Y + 1)) * (k + 1) := ⟨_, rfl⟩
  have hqy : R.Le (R.abs (y + -R.ofQ (y.seq P))) (R.ofQ (invSucc P)) := R.abs_sub_seq y P
  have hq : R.Le (R.abs (R.ofQ (y.seq P))) (R.ofQ (mq (Y + 1))) := by
    refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [y, R.ofQ (y.seq P)] (e1 := .var 1)
      (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qring)))
      (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hy (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _))
        (R.le_trans hqy (R.ofQ_le (invSucc_le_one P))))) (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.const (mq Y)) (.const 1)) (e2 := .const (mq (Y + 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  have tb1 := LInt_trunc (gHr_locuc haA hy) (gHr_tdecay ha0 haA hy) k N (by omega)
  have tb2 := LInt_trunc (gHr_locuc haA hq) (gHr_tdecay ha0 haA hq) k N (by omega)
  have rq := gauss_ratq ha0 haA (y.seq P) hq
  have hB : ∀ u, R.Le (R.abs u) (R.ofQ (mq (N + 1))) → R.Le (norm (gHr a y u + -gHr a (R.ofQ (y.seq P)) u))
      (R.ofQ (mq (gLip A (N + 1 + (Y + 1))) * invSucc P)) := fun u hu => by
    have n1 : R.Le (norm (⟨u, y⟩ : Cx)) (R.ofQ (mq (N + 1 + (Y + 1)))) :=
      R.le_trans (R.add_le_add hu (R.le_trans hy (R.ofQ_le (by unfold Q.Le mq ofInt; simp only; push_cast; omega)))) (R.le_of_eqv (mq_add _ _))
    have n2 : R.Le (norm (⟨u, R.ofQ (y.seq P)⟩ : Cx)) (R.ofQ (mq (N + 1 + (Y + 1)))) :=
      R.le_trans (R.add_le_add hu hq) (R.le_of_eqv (mq_add _ _))
    exact R.le_trans (gHr_lip haA n1 n2) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hqy)
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (gLip A (N + 1 + (Y + 1))))) (.const (invSucc P)))
        (e2 := .const (mq (gLip A (N + 1 + (Y + 1))) * invSucc P)) fun _ => Q.eqv_refl _)))
  have mid := intI_close (gHr_locuc haA hy (N + 1)) (gHr_locuc haA hq (N + 1)) (negmq_abs_le (N + 1))
    (mq_abs_le (N + 1)) (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) hB
  have hm : R.Le (norm (intI _ (gHr_locuc haA hy (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)) +
      -intI _ (gHr_locuc haA hq (N + 1)) (negmq_abs_le (N + 1)) (mq_abs_le (N + 1)))) (R.ofQ (invSucc k)) := by
    refine R.le_trans mid (R.ofQ_le ?_)
    rw [hP]; exact gr_q N (gLip A (N + 1 + (Y + 1))) k
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm rq)))
    (gr_split3 _ _ _ _))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add tb1 (R.le_trans (norm_add_le _ _)
      (R.add_le_add hm (R.le_of_eqv_of_le (norm_neg _) tb2)))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (ofInt ((4 : Nat) : Int) * invSucc k)) (.add (.const (invSucc k))
      (.const (ofInt ((4 : Nat) : Int) * invSucc k)))) (e2 := .add (.const 0) (.const (ofInt ((9 : Nat) : Int) * invSucc k)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

theorem gftR_pt (a y u : R) :
    Eqv (ofR (R.exp (-(a * (y * y)))) * gHr a y u) (gHr a (R.ofQ 0) u * exp ⟨R.ofQ 0, -(R.ofQ 2 * a * y * u)⟩) := by
  refine eqv_trans (mul_respects (eqv_symm (exp_ofR _)) (eqv_refl _)) (eqv_trans (eqv_symm (exp_add _ _))
    (eqv_trans (exp_respects ?_) (exp_add _ _)))
  exact ⟨RE.eqv [a, y, u]
      (e1 := .add (.neg (.mul (.var 0) (.mul (.var 1) (.var 1)))) (.neg (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 2))
        (.neg (.mul (.var 1) (.var 1))))) (.neg (.mul (.const 0) (.add (.mul (.var 2) (.var 1)) (.mul (.var 1) (.var 2))))))))
      (e2 := .add (.neg (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.const 0) (.const 0)))))
        (.neg (.mul (.const 0) (.add (.mul (.var 2) (.const 0)) (.mul (.const 0) (.var 2))))))) (.const 0))
      fun v => by qr2,
    RE.eqv [a, y, u]
      (e1 := .add (.neg (.const 0)) (.neg (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 1)) (.mul (.var 1) (.var 2))))
        (.mul (.const 0) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 1) (.var 1))))))))
      (e2 := .add (.neg (.add (.mul (.var 0) (.add (.mul (.var 2) (.const 0)) (.mul (.const 0) (.var 2))))
        (.mul (.const 0) (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.const 0) (.const 0)))))))
        (.neg (.mul (.mul (.mul (.const 2) (.var 0)) (.var 1)) (.var 2))))
      fun v => by qr2⟩

/-- **The Gaussian Fourier transform at real frequency**:
  `∫_ℝ e^{−au²} e^{−2iayu} du = e^{−ay²} ∫_ℝ e^{−au²} du` for every real `y`. -/
theorem gauss_ft_real {a : R} {A J : Nat} (ha0 : R.Le (R.ofQ (invSucc J)) a)
    (haA : R.Le (norm (ofR a)) (R.ofQ (mq A))) {y : R} {Y : Nat} (hy : R.Le (R.abs y) (R.ofQ (mq Y)))
    {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC (fun u => gHr a (R.ofQ 0) u * exp ⟨R.ofQ 0, -(R.ofQ 2 * a * y * u)⟩) ω)
    (hD : TDecay (fun u => gHr a (R.ofQ 0) u * exp ⟨R.ofQ 0, -(R.ofQ 2 * a * y * u)⟩) K) :
    Eqv (LInt _ hU hD) (ofR (R.exp (-(a * (y * y)))) *
      LInt (gHl a 0) (gHl_locuc haA (zero_abs_le 0)) (gHl_tdecay ha0 haA (zero_abs_le 0))) := by
  have hU' : LocUC (fun u => ofR (R.exp (-(a * (y * y)))) * gHr a y u) ω := fun A' k x z hx hz h =>
    R.le_of_eqv_of_le (norm_respects (add_respects (gftR_pt a y x) (neg_respects (gftR_pt a y z)))) (hU A' k x z hx hz h)
  have hD' : TDecay (fun u => ofR (R.exp (-(a * (y * y)))) * gHr a y u) K := fun n u hu =>
    R.le_of_eqv_of_le (norm_respects (gftR_pt a y u)) (hD n u hu)
  exact eqv_trans (LInt_congr _ _ hU' hD' (fun u => eqv_symm (gftR_pt a y u)))
    (eqv_trans (LInt_cmul _ (gHr_locuc haA hy) (gHr_tdecay ha0 haA hy) hU' hD')
      (mul_respects (eqv_refl _) (gauss_real ha0 haA hy)))

end Cx

end TDLean.Constructive
