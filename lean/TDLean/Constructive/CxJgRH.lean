/-
  TDLean.Constructive.CxJgRH -- **W1074: real-rooted Jensen polynomials give the monotonicity form of RH** (move 15, P2).

  Assembly of the cheap direction of Pólya's criterion (plan §4c), with no zeros of `ξ`, no Hurwitz, no Rouché:
  if every `J^{d,0}` (`d ≥ 1`) has only real zeros (`Cx.JHyp d 0`) and the coefficients are positive
  (`γ(j) ≥ 0`, `γ(0) ≥ 1/(c+1)`, every `γ(d)` bounded below), then for `h = a + ib`, `h' = a' + ib`, `a'² ≤ a²`:

  * `J^{d,0}(x) = γ(d)Π(x + s_k)`, `s_k ≥ 0` (`Cx.jg_factor`), so `|J^{d,0}(4h'²/d)| ≤ |J^{d,0}(4h²/d)|`
    (`Cx.jg_prod_mono`), i.e. `|Q_d(h'²)| ≤ |Q_d(h²)|` (`Cx.jg_link`; **`Cx.jg_Qmono`**);
  * `Q_d(h²) → Xi(1/4 + h)` with rate `C/d` (`Cx.jg_polya`), so `|Xi(1/4 + h')| ≤ |Xi(1/4 + h)|` in the limit;
  * with `h = w − 1/4`, `h' = w − γ − 1/4` this is **`Cx.XiMono`** (`Cx.jg_mono_of`), and `Cx.mono_rh` (W799) gives
    **`Cx.jensen_rh_of`**: `(∀ d ≥ 1, JHyp d 0) → RiemannHypothesis` under the positivity hypotheses, which
    `TDLean.Constructive.CxJgPos` discharges.

  A reformulation (one direction of Pólya's criterion). RH is open; nothing here proves it.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgLim
import TDLean.Constructive.CxMonoConv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem jgPL_one (κ : R) (x : Cx) : ∀ ss : List R, Eqv (jgPL (R.ofQ 1) ss (ofR κ * x)) (jgPL κ ss x)
  | [] => eqv_refl _
  | s :: ss => mul_respects (add_respects (CE.eqv [ofR κ * x] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
      (fun v => by cering) (fun v => by cering)) (eqv_refl _)) (jgPL_one κ x ss)

theorem jg_nsq8 (z : Cx) : R.Eqv (normSq (ofR (R.ofQ (mq 8)) * z)) (R.ofQ (mq 64) * normSq z) :=
  R.eqv_trans (normSq_mul _ _) (R.mul_respects (RE.eqv [] (e1 := .add (.mul (.const (mq 8)) (.const (mq 8)))
    (.mul (.const 0) (.const 0))) (e2 := .const (mq 64)) fun v => by simp only [RE.ev]; decide) (R.eqv_refl _))

theorem jg_cancel64 {a b : R} (h : R.Le (R.ofQ (mq 64) * a) (R.ofQ (mq 64) * b)) : R.Le a b := by
  have h2 := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 63)) h
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h2 (R.le_of_eqv ?_))
  · exact RE.eqv [a] (e1 := .var 0) (e2 := .mul (.const (invSucc 63)) (.mul (.const (mq 64)) (.var 0))) fun v => by qrc
  · exact RE.eqv [b] (e1 := .mul (.const (invSucc 63)) (.mul (.const (mq 64)) (.var 0))) (e2 := .var 0) fun v => by qrc

/-- **Monotonicity of `|Q_d|`** for real-rooted `J^{d,0}` with positive coefficients. -/
theorem jg_Qmono (hg : ∀ j, R.Le (R.ofQ 0) (jgam j)) {c : Nat} (hg0 : R.Le (R.ofQ (invSucc c)) (jgam 0))
    (D : Nat) (hJ : JHyp (D + 1) 0) (hP : R.PosBound (jgam (D + 1))) {h h' : Cx}
    (him : R.Eqv h'.im h.im) (hre : R.Le (h'.re * h'.re) (h.re * h.re)) :
    R.Le (normSq (jgQd D (h' * h'))) (normSq (jgQd D (h * h))) := by
  obtain ⟨ss, hss, hfac⟩ := jg_factor hJ hg hg0 hP
  have hκ : R.Le (R.ofQ 0) (R.ofQ (mq 4 * invSucc D)) := R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg D))
  have key : ∀ x, R.Eqv (R.ofQ (mq 64) * normSq (jgQd D x))
      (normSq (ofR (jgam (D + 1))) * normSq (jgPL (R.ofQ (mq 4 * invSucc D)) ss x)) := fun x =>
    R.eqv_trans (R.eqv_symm (jg_nsq8 _)) (R.eqv_trans (normSq_respects (eqv_symm (jg_link D x)))
      (R.eqv_trans (normSq_respects (eqv_trans (hfac _) (mul_respects (eqv_refl _) (jgPL_one _ x ss)))) (normSq_mul _ _)))
  have hm := jg_prod_mono hκ him hre ss hss
  refine jg_cancel64 (R.le_of_eqv_of_le (key _) (R.le_trans (R.mul_le_mul_left' (normSq_nonneg _) hm)
    (R.le_of_eqv (R.eqv_symm (key _)))))

/-- The constant of the Pólya rate on `‖h‖ ≤ U`. -/
abbrev jgE (U : Nat) : Nat := 2 * jbA (3 * U) + 8 * (2 * (U * U) + 3) * jK U

theorem jg_qE (A K U : Nat) (i : Q) :
    Q.Eqv (mq (2 * A) * i + mq (8 * (2 * (U * U) + 3) * K) * i) (mq (2 * A + 8 * (2 * (U * U) + 3) * K) * i) := by
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]; push_cast; iring

theorem jg_polyaE (D : Nat) (h : Cx) {U : Nat} (hU : R.Le (norm h) (R.ofQ (mq U))) :
    R.Le (norm (jgQd D (h * h) + -Xi (jq + h))) (R.ofQ (mq (jgE U) * invSucc D)) :=
  R.le_trans (jg_polya D h hU) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (jg_qE (jbA (3 * U)) (jK U) U (invSucc D)))))

theorem jg_nsq_diff (a b : Cx) :
    R.Eqv (normSq a + -normSq b) ((a.re + -b.re) * (a.re + b.re) + (a.im + -b.im) * (a.im + b.im)) :=
  RE.eqv [a.re, a.im, b.re, b.im] (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (.neg (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3)))))
    (e2 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.var 2)))
      (.mul (.add (.var 1) (.neg (.var 3))) (.add (.var 1) (.var 3)))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv
    simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; iring

/-- `|K(a) − K(b)| ≤ 2B ‖a − b‖` for `‖a‖, ‖b‖ ≤ B` (a copy of `Cx.normSq_lip`). -/
theorem jg_nsq_lip {a b : Cx} {B : Nat} (ha : R.Le (norm a) (R.ofQ (mq B))) (hb : R.Le (norm b) (R.ofQ (mq B))) :
    R.Le (R.abs (normSq a + -normSq b)) (R.ofQ (mq (2 * B)) * norm (a + -b)) := by
  have hs1 : R.Le (R.abs (a.re + b.re)) (R.ofQ (mq (2 * B))) :=
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (abs_re_le a) ha) (R.le_trans (abs_re_le b) hb))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt]; push_cast; iring)))))
  have hs2 : R.Le (R.abs (a.im + b.im)) (R.ofQ (mq (2 * B))) :=
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (abs_im_le a) ha) (R.le_trans (abs_im_le b) hb))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt]; push_cast; iring)))))
  refine R.le_of_eqv_of_le (R.abs_respects (jg_nsq_diff a b)) (R.le_trans (R.abs_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_respects (R.mul_comm _ _)) (R.abs_mul_le_of (ofInt_nonneg _) hs1))
    (R.le_of_eqv_of_le (R.abs_respects (R.mul_comm _ _)) (R.abs_mul_le_of (ofInt_nonneg _) hs2))) ?_
  exact R.le_of_eqv (RE.eqv [R.abs (a.re + -b.re), R.abs (a.im + -b.im)]
    (e1 := .add (.mul (.const (mq (2 * B))) (.var 0)) (.mul (.const (mq (2 * B))) (.var 1)))
    (e2 := .mul (.const (mq (2 * B))) (.add (.var 0) (.var 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring)

theorem jg_inv_le1 (D : Nat) : Q.Le (invSucc D) 1 := by
  unfold Q.Le invSucc; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem jg_eps_le (E D : Nat) : R.Le (R.ofQ (mq E * invSucc D)) (R.ofQ (mq E)) :=
  R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.ofQ_le (jg_inv_le1 D))) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq E)) (.const 1)) (e2 := .const (mq E))
      fun v => by qrc)))

/-- `|K(Q)| close to `|K(Xi)|`: `normSq Q ≤ normSq X + 2B·ε` and back, for `‖X‖ ≤ B₀`, `‖Q − X‖ ≤ ε ≤ E`. -/
theorem jg_nsq_close {Qv X : Cx} {B0 E : Nat} {ε : R} (hX : R.Le (norm X) (R.ofQ (mq B0)))
    (hd : R.Le (norm (Qv + -X)) ε) (hε : R.Le ε (R.ofQ (mq E))) :
    R.Le (R.abs (normSq Qv + -normSq X)) (R.ofQ (mq (2 * (B0 + E))) * ε) := by
  have hQ : R.Le (norm Qv) (R.ofQ (mq (B0 + E))) := by
    have e : Eqv Qv ((Qv + -X) + X) := CE.eqv [Qv, X] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
      (fun v => by cering) (fun v => by cering)
    exact R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans hd hε) hX)
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt]; push_cast; iring))))))
  have hX' : R.Le (norm X) (R.ofQ (mq (B0 + E))) := R.le_trans hX (R.ofQ_le (jg_mq_nat_le (Nat.le_add_right _ _)))
  exact R.le_trans (jg_nsq_lip hQ hX') (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hd)

theorem jg_abs_le1 {x y z : R} (h : R.Le (R.abs (x + -y)) z) : R.Le x (y + z) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x, y] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qrc))
    (R.add_le_add (R.le_refl y) (R.le_trans (R.le_abs_self' _) h))

theorem jg_abs_le2 {x y z : R} (h : R.Le (R.abs (x + -y)) z) : R.Le y (x + z) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x, y] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qrc))
    (R.add_le_add (R.le_refl x) (R.le_trans (R.le_of_le_of_eqv (R.le_abs_self' _) (R.abs_neg_eqv _)) h))

/-- **The limit step**: monotone `|Q_d|` for every `d` gives monotone `|Xi(1/4 + ·)|`. -/
theorem jg_mono_lim {h h' : Cx} (hQ : ∀ D, R.Le (normSq (jgQd D (h' * h'))) (normSq (jgQd D (h * h)))) :
    R.Le (normSq (Xi (jq + h'))) (normSq (Xi (jq + h))) := by
  have hU1 : R.Le (norm h) (R.ofQ (mq (cxM h + cxM h'))) := R.le_trans (norm_le_cxM h) (R.ofQ_le (jg_mq_nat_le (Nat.le_add_right _ _)))
  have hU2 : R.Le (norm h') (R.ofQ (mq (cxM h + cxM h'))) := R.le_trans (norm_le_cxM h') (R.ofQ_le (jg_mq_nat_le (Nat.le_add_left _ _)))
  generalize cxM h + cxM h' = U at hU1 hU2
  have hX1 := norm_le_cxM (Xi (jq + h))
  have hX2 := norm_le_cxM (Xi (jq + h'))
  generalize cxM (Xi (jq + h)) = B1 at hX1
  generalize cxM (Xi (jq + h')) = B2 at hX2
  generalize hE : jgE U = E
  refine R.le_of_le_add_small (c := 4 * (B1 + B2 + E) * E) fun n => ?_
  have p1 := jg_polyaE n h hU1
  have p2 := jg_polyaE n h' hU2
  rw [hE] at p1 p2
  have hX1' : R.Le (norm (Xi (jq + h))) (R.ofQ (mq (B1 + B2))) := R.le_trans hX1 (R.ofQ_le (jg_mq_nat_le (Nat.le_add_right _ _)))
  have hX2' : R.Le (norm (Xi (jq + h'))) (R.ofQ (mq (B1 + B2))) := R.le_trans hX2 (R.ofQ_le (jg_mq_nat_le (Nat.le_add_left _ _)))
  have c1 := jg_nsq_close hX1' p1 (jg_eps_le E n)
  have c2 := jg_nsq_close hX2' p2 (jg_eps_le E n)
  refine R.le_trans (jg_abs_le2 c2) (R.le_trans (R.add_le_add (R.le_trans (hQ n) (jg_abs_le1 c1)) (R.le_refl _))
    (R.le_of_eqv ?_))
  refine RE.eqv [normSq (Xi (jq + h))] (e1 := .add (.add (.var 0) (.mul (.const (mq (2 * (B1 + B2 + E)))) (.const (mq E * invSucc n))))
      (.mul (.const (mq (2 * (B1 + B2 + E)))) (.const (mq E * invSucc n))))
    (e2 := .add (.var 0) (.const (ofInt ((4 * (B1 + B2 + E) * E : Nat) : Int) * invSucc n))) fun v => ?_
  simp only [RE.ev]; generalize v 0 = x; generalize invSucc n = i
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]; push_cast; iring

theorem jg_re_sq (X γ : R) (hγ : R.Le (R.ofQ 0) γ) (hw : R.Le (R.ofQ (invSucc 3) + γ * R.ofQ (invSucc 1)) X) :
    R.Le (((X + -γ) + -R.ofQ (invSucc 3)) * ((X + -γ) + -R.ofQ (invSucc 3)))
      ((X + -R.ofQ (invSucc 3)) * (X + -R.ofQ (invSucc 3))) := by
  have h1 := R.sub_nonneg hw
  have h2 : R.Le (R.ofQ 0) (γ * (R.ofQ (mq 2) * (X + -(R.ofQ (invSucc 3) + γ * R.ofQ (invSucc 1))))) :=
    R.mul_nonneg hγ (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) h1)
  refine R.le_trans (R.le_of_eqv (RE.eqv [X, γ] (e1 := .mul (.add (.add (.var 0) (.neg (.var 1))) (.neg (.const (invSucc 3))))
      (.add (.add (.var 0) (.neg (.var 1))) (.neg (.const (invSucc 3)))))
    (e2 := .add (.mul (.add (.add (.var 0) (.neg (.var 1))) (.neg (.const (invSucc 3))))
      (.add (.add (.var 0) (.neg (.var 1))) (.neg (.const (invSucc 3))))) (.const 0)) fun v => by qrc))
    (R.le_trans (R.add_le_add (R.le_refl _) h2) (R.le_of_eqv ?_))
  exact RE.eqv [X, γ] (e1 := .add (.mul (.add (.add (.var 0) (.neg (.var 1))) (.neg (.const (invSucc 3))))
      (.add (.add (.var 0) (.neg (.var 1))) (.neg (.const (invSucc 3)))))
      (.mul (.var 1) (.mul (.const (mq 2)) (.add (.var 0) (.neg (.add (.const (invSucc 3)) (.mul (.var 1) (.const (invSucc 1)))))))))
    (e2 := .mul (.add (.var 0) (.neg (.const (invSucc 3)))) (.add (.var 0) (.neg (.const (invSucc 3))))) fun v => by qrc

/-- **`XiMono` from real-rooted Jensen polynomials** (with the positivity hypotheses). -/
theorem jg_mono_of (hg : ∀ j, R.Le (R.ofQ 0) (jgam j)) {c : Nat} (hg0 : R.Le (R.ofQ (invSucc c)) (jgam 0))
    (hgd : ∀ d, ∃ e, R.Le (R.ofQ (invSucc e)) (jgam d)) (hJ : ∀ d, 1 ≤ d → JHyp d 0) : XiMono := by
  intro γ hγ w hw
  have hγ0 : R.Le (R.ofQ 0) (R.ofQ γ) := R.ofQ_le (Q.le_of_lt hγ)
  have e1 : Eqv w (jq + (w + -jq)) := CE.eqv [w] (e1 := .var 0) (e2 := .add (.const (invSucc 3)) (.add (.var 0) (.neg (.const (invSucc 3)))))
    (fun v => by cering) (fun v => by cering)
  have e2 : Eqv (w + -ofR (R.ofQ γ)) (jq + ((w + -ofR (R.ofQ γ)) + -jq)) :=
    CE.eqv [w] (e1 := .add (.var 0) (.neg (.const γ))) (e2 := .add (.const (invSucc 3)) (.add (.add (.var 0) (.neg (.const γ)))
      (.neg (.const (invSucc 3))))) (fun v => by cering) (fun v => by cering)
  refine R.le_of_eqv_of_le (normSq_respects (Xi_respects e2)) (R.le_of_le_of_eqv ?_ (R.eqv_symm (normSq_respects (Xi_respects e1))))
  have him : R.Eqv ((w + -ofR (R.ofQ γ)) + -jq).im (w + -jq).im :=
    RE.eqv [w.im] (e1 := .add (.add (.var 0) (.neg (.const 0))) (.neg (.const 0))) (e2 := .add (.var 0) (.neg (.const 0)))
      fun v => by qrc
  have hre : R.Le (((w + -ofR (R.ofQ γ)) + -jq).re * ((w + -ofR (R.ofQ γ)) + -jq).re) ((w + -jq).re * (w + -jq).re) :=
    jg_re_sq w.re (R.ofQ γ) hγ0 (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 3)) (.mul (.const γ) (.const (invSucc 1))))
      (e2 := .const (invSucc 3 + γ * invSucc 1)) fun v => by simp only [RE.ev]; exact Q.eqv_refl _)) hw)
  refine jg_mono_lim fun D => ?_
  obtain ⟨e, he⟩ := hgd (D + 1)
  exact jg_Qmono hg hg0 D (hJ (D + 1) (Nat.le_add_left 1 D)) (R.posBound_of_ge e he) him hre

/-- **`jensen_rh_of`**: if every `J^{d,0}`, `d ≥ 1`, has only real zeros, RH holds — given positivity of the `γ(n)`
(discharged in `TDLean.Constructive.CxJgPos`). A reformulation (one direction of Pólya's criterion); RH is open. -/
theorem jensen_rh_of (hg : ∀ j, R.Le (R.ofQ 0) (jgam j)) {c : Nat} (hg0 : R.Le (R.ofQ (invSucc c)) (jgam 0))
    (hgd : ∀ d, ∃ e, R.Le (R.ofQ (invSucc e)) (jgam d)) (hJ : ∀ d, 1 ≤ d → JHyp d 0) : RiemannHypothesis :=
  mono_rh (jg_mono_of hg hg0 hgd hJ)

end Cx

end TDLean.Constructive
