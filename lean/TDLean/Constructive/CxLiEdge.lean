/-
  TDLean.Constructive.CxLiEdge -- **W1062: the bottom side and the far right edge of the damped Li contour**
  (move 14, L4).

  With `Φ = W_n·φ_C·ξ′/ξ` and its odd part `Φ_odd(w) = Φ(w) − Φ(1/2 − w) = (W_n(w) + W_n(1/2 − w))·φ_C(w)·ξ′/ξ(w)`
  (`Cx.le_odd_eqv`), pointwise bounds on the two sides that survive the half-turn:

  * **`Cx.le_bot_pt`** (`Im w = −y`, `1/2 − X ≤ Re w ≤ X`): `‖Φ_odd‖ ≤ 2^{n+1}·2e^{c(X² − y²)}·(K_g(k+1)² + L_F)`:
    `‖W_n‖ ≤ 2^n` for `|Im w| ≥ 1` (`Cx.le_Wb`), `‖φ_C‖ ≤ 2e^{Re c(w−1/4)²}`, and `ξ′/ξ` from `WSide.ld` on
    `[−1/4, 3/4]` and from `Cx.lf_bd` (with the half-turn on the left) outside — a constructive case split `Cx.R.dichQ`;
  * **`Cx.le_right_pt`** (`Re w = a + 2`): `‖Φ_odd‖ ≤ (2n/(a+1))²·2e^{c(a+2)²}·L_F` (`Cx.lw_H_bd`).

  The lower bounds of `|ξ|` off the line are hypotheses (under RH they come from `Cx.rh_xi_off`).
  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiBox1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The damped Li integrand `W_n·φ_C·ξ′/ξ` (kernel index `mk`). -/
abbrev liPhi (n E0 C mk : Nat) (z : Cx) : Cx := lbW n E0 z * dpPhi C z * wF Xi Xid mk z

/-- Its odd part about `w = 1/4`. -/
abbrev liOdd (n E0 C mk : Nat) (z : Cx) : Cx := liPhi n E0 C mk z + -liPhi n E0 C mk (hf + -z)

theorem le_odd_alg (W1 W2 P F : Cx) : Eqv (W1 * P * F + -(W2 * P * -F)) ((W1 + W2) * P * F) :=
  CE.eqv [W1, W2, P, F] (e1 := .add (.mul (.mul (.var 0) (.var 2)) (.var 3)) (.neg (.mul (.mul (.var 1) (.var 2)) (.neg (.var 3)))))
    (e2 := .mul (.mul (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (fun v => by cering) (fun v => by cering)

theorem le_odd_eqv (n E0 C mk : Nat) (z : Cx) :
    Eqv (liOdd n E0 C mk z) ((lbW n E0 z + lbW n E0 (hf + -z)) * dpPhi C z * wF Xi Xid mk z) :=
  eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects (mul_respects (eqv_refl _) (dpPhi_symm C z))
    (wF_odd mk z)))) (le_odd_alg _ _ _ _)

/-- `exp(−x) ≤ 1/(P+1)` from `exp x ≥ P + 1`. -/
theorem le_expneg {x : R} {P : Nat} (h : R.Le (R.ofQ (mq (P + 1))) (R.exp x)) : R.Le (R.exp (-x)) (R.ofQ (invSucc P)) := by
  have he0 := R.exp_nonneg (-x)
  have h1 : R.Le (R.ofQ 1) (R.exp x * R.ofQ (invSucc P)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const (mq (P + 1))) (.const (invSucc P)))
      fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring))
      (R.mul_le_mul_nonneg h (R.ofQ_le (invSucc_nonneg _)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-x)] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
    fun v => by qrc)) (R.le_trans (R.mul_le_mul_left' he0 h1) (R.le_of_eqv ?_))
  refine R.eqv_trans (RE.eqv [R.exp (-x), R.exp x] (e1 := .mul (.var 0) (.mul (.var 1) (.const (invSucc P))))
    (e2 := .mul (.mul (.var 1) (.var 0)) (.const (invSucc P))) fun v => by qrc)
    (R.eqv_trans (R.mul_respects (R.exp_mul_exp_neg x) (R.eqv_refl _)) ?_)
  exact RE.eqv [] (e1 := .mul (.const 1) (.const (invSucc P))) (e2 := .const (invSucc P)) fun v => by qrc

/-! ## `W_n` away from the real axis -/

theorem le_box {S : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (mq S))) : PBox (invSucc 1) 0 (S + 1) z := by
  refine ⟨R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (abs_re_le z) hz)
    (R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.abs_ofQ_le (c := 1) (by decide)))) (R.le_of_eqv ?_)),
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [z.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
      fun v => by qrc))) (R.le_trans (abs_im_le z) (R.le_trans hz (mq_cast_le (Nat.le_succ S))))⟩
  exact RE.eqv [] (e1 := .add (.const (mq S)) (.const 1)) (e2 := .const (mq (S + 1))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem le_nsq_im {v : Cx} (h : R.Le (R.ofQ 1) (R.abs v.im)) : R.Le (R.ofQ (mq (0 + 1) * mq (0 + 1))) (normSq v) := by
  show R.Le _ (v.re * v.re + v.im * v.im)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (0 + 1) * mq (0 + 1)))
    (e2 := .add (.const 0) (.const (1 * 1))) fun v => by simp only [RE.ev]; decide))
    (R.add_le_add (R.mul_self_nonneg _) (lr_sq_ge (by decide) h))

/-- **`‖W_n(w)‖ ≤ 2^n` for `|Im w| ≥ 1`.** -/
theorem le_Wb {S E0 : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (mq S))) (him : R.Le (R.ofQ 1) (R.abs z.im))
    (n : Nat) : R.Le (norm (lbW n E0 z)) (R.ofQ (mq (2 ^ n))) := by
  have hF : Far (invSucc 1) 0 E0 z := Or.inr (R.le_trans (R.ofQ_le (invSucc_le_one E0)) (R.le_trans him
    (R.le_of_eqv (R.abs_respects (RE.eqv [z.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qrc)))))
  have hK := roK_mul (B := S + 1) ⟨hF, le_box hz⟩
  have hv : R.Le (R.ofQ 1) (R.abs (roU (invSucc 1) 0 z).im) :=
    R.le_trans him (R.le_of_eqv (R.abs_respects (RE.eqv [z.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0)))
      fun v => by qrc)))
  have hu := lw_K_le hK (le_nsq_im hv)
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects (lr_W n E0 z)) (lw_negsub _)) (lw_W_crude hu n)

theorem le_hfz_norm {S : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (mq S))) : R.Le (norm (hf + -z)) (R.ofQ (mq (S + 1))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add norm_hf_le (R.le_of_eqv_of_le (norm_neg _) hz))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring)))))

theorem le_hfz_im (z : Cx) : R.Eqv (R.abs (hf + -z).im) (R.abs z.im) :=
  R.eqv_trans (R.abs_respects (RE.eqv [z.im] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0)) fun v => by qrc))
    (R.abs_neg_eqv _)

/-- **`‖W_n(w) + W_n(1/2 − w)‖ ≤ 2^n + 2^n` for `|Im w| ≥ 1`.** -/
theorem le_H_crude {S E0 : Nat} {z : Cx} (hz : R.Le (norm z) (R.ofQ (mq S))) (him : R.Le (R.ofQ 1) (R.abs z.im))
    (n : Nat) : R.Le (norm (lbW n E0 z + lbW n E0 (hf + -z))) (R.ofQ (mq (2 ^ n + 2 ^ n))) :=
  bd_add (le_Wb hz him n) (le_Wb (le_hfz_norm hz) (R.le_trans him (R.le_of_eqv (R.eqv_symm (le_hfz_im z)))) n)

/-! ## `ξ′/ξ` on the bottom side -/

theorem le_nn {x y : R} (hx : R.Le (R.ofQ 0) x) (hy : R.Le (R.ofQ 0) y) : R.Le (R.ofQ 0) (x + y) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
    simp only [RE.ev]; decide)) (R.add_le_add hx hy)

theorem le_qnn {q : Q} (h : Q.Le 0 q) : R.Le (R.ofQ 0) (R.ofQ q) := R.ofQ_le h

theorem lfB_nonneg (S : Nat) : R.Le (R.ofQ 0) (lfB S) := by
  have c0 : ∀ a : Nat, R.Le (R.ofQ 0) (R.ofQ (mq a)) := fun a => le_qnn (ofInt_nonneg a)
  refine le_nn (c0 _) (le_nn (le_nn (c0 _) ?_) (c0 _))
  refine le_nn (le_nn (le_nn (le_qnn (Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))
    (invSucc_nonneg 0)) (ofInt_nonneg _))) ?_) (c0 _)) (c0 _)
  exact le_nn (le_nn (le_nn (le_nn (R.lnat_nonneg _) (R.lnat_nonneg _)) (le_qnn (by decide))) (le_nn (c0 _) (c0 _))) (c0 _)

theorem le_addL' {a b : R} (ha : R.Le (R.ofQ 0) a) : R.Le b (a + b) :=
  R.le_trans (R.le_of_eqv (RE.eqv [b] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qrc))
    (R.add_le_add ha (R.le_refl b))

theorem le_addR' {a b : R} (hb : R.Le (R.ofQ 0) b) : R.Le a (a + b) :=
  R.le_trans (R.le_of_eqv (RE.eqv [a] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc))
    (R.add_le_add (R.le_refl a) hb)

theorem wF_respects (m : Nat) {a b : Cx} (e : Eqv a b) : Eqv (wF Xi Xid m a) (wF Xi Xid m b) :=
  mul_respects (Xid_respects e) (kern_respects 0 0 m (Xi_respects e))

theorem le_far_re {x : R} (h : R.Le (R.ofQ lq58) x) : R.Le (R.ofQ (invSucc 2)) (R.abs (x + -R.ofQ (invSucc 3))) :=
  R.le_trans (R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 2) (lq58 + -invSucc 3)))
    (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add h (R.le_refl _)))) (R.le_abs_self' _)

section Bot
variable {k Kg : Nat} (G : WSide k Kg) {S cF kg : Nat}
  (hoff : ∀ w : Cx, R.Le (norm w) (R.ofQ (mq (S + 1))) →
    R.Le (R.ofQ (invSucc 2)) (R.abs (w.re + -R.ofQ (invSucc 3))) → R.Le (R.ofQ (invSucc cF)) (norm (Xi w)))
  (hkg1 : 2 * (2 * G.c + 1) + 1 ≤ 2 * kg + 1) (hkg2 : 2 * (2 * cF + 1) + 1 ≤ 2 * kg + 1)

include hoff hkg1 hkg2 in
/-- **`‖ξ′/ξ‖` on the bottom side of the wide rectangle.** -/
theorem le_F_bot {x : R} (hS : R.Le (norm (⟨x, R.ofQ (-G.y)⟩ : Cx)) (R.ofQ (mq S))) :
    R.Le (norm (wF Xi Xid (2 * kg + 1 + 1) ⟨x, R.ofQ (-G.y)⟩))
      (R.ofQ (mq (Kg * (k + 1) * (k + 1))) + lfB (S + 1 + 1)) := by
  have hS1 : R.Le (norm (⟨x, R.ofQ (-G.y)⟩ : Cx)) (R.ofQ (mq (S + 1))) := R.le_trans hS (mq_cast_le (Nat.le_succ S))
  rcases R.dichQ x lq58 15 with h | h
  · rcases R.dichQ x (-invSucc 3) 15 with h' | h'
    · -- the left part, by the half-turn
      have hre : R.Le (R.ofQ lq58) (hf + -(⟨x, R.ofQ (-G.y)⟩ : Cx)).re := by
        show R.Le _ (R.ofQ (invSucc 1) + -x)
        refine R.le_trans ?_ (R.add_le_add (R.le_refl _) (R.neg_le_neg h'))
        exact R.le_of_eqv (RE.eqv [] (e1 := .const lq58)
          (e2 := .add (.const (invSucc 1)) (.neg (.const (-invSucc 3 + invSucc 15 + invSucc 15)))) fun v => by
            simp only [RE.ev]; decide)
      have hn := le_hfz_norm hS
      have hb := lf_bd hkg2 hre hn (hoff _ hn (le_far_re hre))
      refine R.le_trans ?_ (le_addL' (le_qnn (ofInt_nonneg _)))
      refine R.le_of_eqv_of_le (R.eqv_trans (norm_respects (eqv_trans (wF_respects _ (eqv_symm (CE.eqv
        [(⟨x, R.ofQ (-G.y)⟩ : Cx)] (e1 := .add (.const (invSucc 1)) (.neg (.add (.const (invSucc 1)) (.neg (.var 0)))))
        (e2 := .var 0) (fun v => by cering) (fun v => by cering)))) (wF_odd _ _))) (norm_neg _)) hb
    · -- the strip part, `WSide.ld`
      have h2 : R.Le x (R.ofQ (invSucc 3 + invSucc 1)) := R.le_trans h (R.ofQ_le (by decide))
      have hl := G.low x h' h2
      have e : Eqv (wF Xi Xid (2 * kg + 1 + 1) ⟨x, R.ofQ (-G.y)⟩)
          (Xid ⟨x, R.ofQ (-G.y)⟩ * inv _ ⟨G.c, hl⟩) := mul_respects (eqv_refl _) (kern0_inv hkg1 hl)
      exact R.le_of_eqv_of_le (norm_respects e) (R.le_trans (G.ld x h' h2 ⟨G.c, hl⟩)
        (le_addR' (lfB_nonneg _)))
  · -- the right part
    have hb := lf_bd hkg2 h hS1 (hoff _ hS1 (le_far_re h))
    exact R.le_trans hb (le_addL' (le_qnn (ofInt_nonneg _)))

/-! ## The size of `φ_C` on the two sides -/

theorem le_sq {u : R} {X : Q} (hX : Q.Le 0 X) (h : R.Le (R.abs u) (R.ofQ X)) : R.Le (u * u) (R.ofQ (X * X)) :=
  R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.abs_mul_eqv u u))
    (R.le_trans (rmul_le2 h h (R.ofQ_le hX) (R.abs_nonneg u)) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))))

/-- **`‖φ_C(x − iy)‖ ≤ 2e^{c(X² − y²)}`** for `|x − 1/4| ≤ X`. -/
theorem le_phi_bot (C : Nat) {x : R} {y X : Q} (hX : Q.Le 0 X) (hx : R.Le (R.abs (x + -R.ofQ (invSucc 3))) (R.ofQ X)) :
    R.Le (norm (dpPhi C ⟨x, R.ofQ (-y)⟩))
      (R.ofQ (mq 2) * R.exp (R.ofQ (invSucc C * (X * X) + -(invSucc C * (y * y))))) := by
  refine R.le_trans (dpPhi_norm C _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.exp_mono ?_))
  refine R.le_trans (R.le_of_eqv (dpK_re C x (R.ofQ (-y)))) ?_
  have h1 : R.Le ((x + -R.ofQ (invSucc 3)) * (x + -R.ofQ (invSucc 3)) + -(R.ofQ (-y) * R.ofQ (-y)))
      (R.ofQ (X * X) + -R.ofQ (y * y)) :=
    R.add_le_add (le_sq hX hx) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.mul (.const (-y)) (.const (-y))))
      (e2 := .neg (.const (y * y))) fun v => by qrc))
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg C)) h1) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (invSucc C)) (.add (.const (X * X)) (.neg (.const (y * y)))))
    (e2 := .const (invSucc C * (X * X) + -(invSucc C * (y * y)))) fun v => by qrc

/-- **`‖φ_C(a + 2 + it)‖ ≤ 2e^{c(a+2)²}`.** -/
theorem le_phi_right (C a : Nat) (t : R) :
    R.Le (norm (dpPhi C ⟨R.ofQ (mq (a + 2)), t⟩)) (R.ofQ (mq 2) * R.exp (R.ofQ (invSucc C * (mq (a + 2) * mq (a + 2))))) := by
  refine R.le_trans (dpPhi_norm C _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.exp_mono ?_))
  refine R.le_trans (R.le_of_eqv (dpK_re C _ t)) ?_
  have hu : R.Le (R.abs (R.ofQ (mq (a + 2)) + -R.ofQ (invSucc 3))) (R.ofQ (mq (a + 2))) := by
    refine R.abs_le_of_both (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (invSucc_nonneg 3))))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (a + 2))) (.neg (.const 0))) (e2 := .const (mq (a + 2)))
        fun v => by qrc))) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.add (.const (mq (a + 2))) (.neg (.const (invSucc 3)))))
          (e2 := .const (-(mq (a + 2)) + invSucc 3)) fun v => by qrc)) (R.ofQ_le ?_))
    unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega
  have h1 : R.Le ((R.ofQ (mq (a + 2)) + -R.ofQ (invSucc 3)) * (R.ofQ (mq (a + 2)) + -R.ofQ (invSucc 3)) + -(t * t))
      (R.ofQ (mq (a + 2) * mq (a + 2)) + -R.ofQ 0) :=
    R.add_le_add (le_sq (ofInt_nonneg _) hu) (R.neg_le_neg (R.mul_self_nonneg t))
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg C)) h1) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (invSucc C)) (.add (.const (mq (a + 2) * mq (a + 2))) (.neg (.const 0))))
    (e2 := .const (invSucc C * (mq (a + 2) * mq (a + 2)))) fun v => by qrc

/-! ## Pointwise bounds of the odd integrand -/

theorem le_prod3 {H P F : Cx} {h p f : R} (hH : R.Le (norm H) h) (hP : R.Le (norm P) p) (hF : R.Le (norm F) f) :
    R.Le (norm (H * P * F)) (h * p * f) :=
  R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_trans (norm_mul_le _ _) (rmul_le2 hH hP (R.le_trans (norm_nonneg _) hH)
    (norm_nonneg _))) hF (R.le_trans (norm_nonneg _) (R.le_trans (norm_mul_le _ _) (rmul_le2 hH hP
      (R.le_trans (norm_nonneg _) hH) (norm_nonneg _)))) (norm_nonneg _))

include hoff hkg1 hkg2 in
/-- **The odd integrand on the bottom side.** -/
theorem le_bot_pt (n E0 C : Nat) {X : Q} (hX : Q.Le 0 X) {x : R}
    (hx : R.Le (R.abs (x + -R.ofQ (invSucc 3))) (R.ofQ X)) (hS : R.Le (norm (⟨x, R.ofQ (-G.y)⟩ : Cx)) (R.ofQ (mq S)))
    (hy : R.Le (R.ofQ 1) (R.abs (R.ofQ (-G.y)))) :
    R.Le (norm (liOdd n E0 C (2 * kg + 1 + 1) ⟨x, R.ofQ (-G.y)⟩))
      (R.ofQ (mq (2 ^ n + 2 ^ n)) * (R.ofQ (mq 2) * R.exp (R.ofQ (invSucc C * (X * X) + -(invSucc C * (G.y * G.y))))) *
        (R.ofQ (mq (Kg * (k + 1) * (k + 1))) + lfB (S + 1 + 1))) :=
  R.le_of_eqv_of_le (norm_respects (le_odd_eqv _ _ _ _ _)) (le_prod3 (le_H_crude hS hy n) (le_phi_bot C hX hx)
    (le_F_bot G hoff hkg1 hkg2 hS))

end Bot

theorem le_v1 (a : Nat) (t : R) :
    R.Le (R.ofQ (mq (a + 1) * mq (a + 1))) (normSq (roU (invSucc 1) 0 ⟨R.ofQ (mq (a + 2)), t⟩)) := by
  show R.Le _ ((R.ofQ (mq (a + 2)) + -R.ofQ (invSucc 1)) * (R.ofQ (mq (a + 2)) + -R.ofQ (invSucc 1)) +
    (t + -R.ofQ 0) * (t + -R.ofQ 0))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (a + 1) * mq (a + 1)))
    (e2 := .add (.const (mq (a + 1) * mq (a + 1))) (.const 0)) fun v => by qrc))
    (R.add_le_add (lr_sq_ge (ofInt_nonneg _) (R.le_trans (R.ofQ_le ?_) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (mq (a + 2) + -invSucc 1)) (e2 := .add (.const (mq (a + 2))) (.neg (.const (invSucc 1))))
      fun v => by qrc)) (R.le_abs_self' _)))) (R.mul_self_nonneg _))
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega

theorem le_v2 (a : Nat) (t : R) :
    R.Le (R.ofQ (mq (a + 1) * mq (a + 1))) (normSq (roU (invSucc 1) 0 (hf + -(⟨R.ofQ (mq (a + 2)), t⟩ : Cx)))) := by
  show R.Le _ ((R.ofQ (invSucc 1) + -R.ofQ (mq (a + 2)) + -R.ofQ (invSucc 1)) *
    (R.ofQ (invSucc 1) + -R.ofQ (mq (a + 2)) + -R.ofQ (invSucc 1)) + (R.ofQ 0 + -t + -R.ofQ 0) * (R.ofQ 0 + -t + -R.ofQ 0))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (a + 1) * mq (a + 1)))
    (e2 := .add (.const (mq (a + 1) * mq (a + 1))) (.const 0)) fun v => by qrc))
    (R.add_le_add (lr_sq_ge (ofInt_nonneg _) (R.le_trans (R.ofQ_le ?_) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (mq (a + 2))) (e2 := .neg (.add (.add (.const (invSucc 1)) (.neg (.const (mq (a + 2)))))
        (.neg (.const (invSucc 1))))) fun v => by qrc)) (R.neg_le_abs _)))) (R.mul_self_nonneg _))
  unfold Q.Le mq ofInt; simp only; push_cast; omega

theorem le_vsum (z : Cx) : Eqv (roU (invSucc 1) 0 z + roU (invSucc 1) 0 (hf + -z)) (-hf) :=
  CE.eqv [z] (e1 := .add (.add (.var 0) (.neg (.const (invSucc 1))))
      (.add (.add (.const (invSucc 1)) (.neg (.var 0))) (.neg (.const (invSucc 1)))))
    (e2 := .neg (.const (invSucc 1))) (fun v => by cering) (fun v => by cering)

theorem le_far1 {E0 : Nat} {z : Cx} {c : Q} (hc : Q.Le 1 c) (h : R.Le (R.ofQ c) (R.abs (z.re + -R.ofQ (invSucc 1)))) :
    Far (invSucc 1) 0 E0 z := Or.inl (R.le_trans (R.ofQ_le (Q.le_trans (invSucc_le_one E0) hc)) h)

/-- **The symmetric weight on the right edge `Re w = a + 2`.** -/
theorem le_H_right {S E0 a n : Nat} (hn : 2 * n ≤ a + 1) {t : R}
    (hS : R.Le (norm (⟨R.ofQ (mq (a + 2)), t⟩ : Cx)) (R.ofQ (mq S))) :
    R.Le (norm (lbW n E0 ⟨R.ofQ (mq (a + 2)), t⟩ + lbW n E0 (hf + -(⟨R.ofQ (mq (a + 2)), t⟩ : Cx))))
      (R.ofQ (mq (2 * n) * invSucc a * (mq (2 * n) * invSucc a))) := by
  have hr1 : R.Le (R.ofQ 1) (R.abs ((⟨R.ofQ (mq (a + 2)), t⟩ : Cx).re + -R.ofQ (invSucc 1))) := by
    refine R.le_trans (R.ofQ_le ?_) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (a + 2) + -invSucc 1))
      (e2 := .add (.const (mq (a + 2))) (.neg (.const (invSucc 1)))) fun v => by qrc)) (R.le_abs_self' _))
    unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  have hr2 : R.Le (R.ofQ 1) (R.abs ((hf + -(⟨R.ofQ (mq (a + 2)), t⟩ : Cx)).re + -R.ofQ (invSucc 1))) := by
    refine R.le_trans (R.ofQ_le ?_) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (a + 2)))
      (e2 := .neg (.add (.add (.const (invSucc 1)) (.neg (.const (mq (a + 2))))) (.neg (.const (invSucc 1)))))
      fun v => by qrc)) (R.neg_le_abs _))
    unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega
  have h1 := roK_mul (B := S + 1) ⟨le_far1 (E0 := E0) (Q.le_refl 1) hr1, le_box hS⟩
  have h2 := roK_mul (B := S + 1 + 1) ⟨le_far1 (E0 := E0) (Q.le_refl 1) hr2, le_box (le_hfz_norm hS)⟩
  have hb := lw_H_bd h1 h2 (le_vsum _) (le_v1 a t) (le_v2 a t) hn
  exact R.le_of_eqv_of_le (norm_respects (add_respects (lr_W n E0 _) (lr_W n E0 _))) hb

/-- **The odd integrand on the right edge `Re w = a + 2`.** -/
theorem le_right_pt {S cF kg : Nat} (hkg2 : 2 * (2 * cF + 1) + 1 ≤ 2 * kg + 1) (n E0 C a : Nat) (hn : 2 * n ≤ a + 1)
    {t : R} (hS : R.Le (norm (⟨R.ofQ (mq (a + 2)), t⟩ : Cx)) (R.ofQ (mq S)))
    (hX : R.Le (R.ofQ (invSucc cF)) (norm (Xi ⟨R.ofQ (mq (a + 2)), t⟩))) :
    R.Le (norm (liOdd n E0 C (2 * kg + 1 + 1) ⟨R.ofQ (mq (a + 2)), t⟩))
      (R.ofQ (mq (2 * n) * invSucc a * (mq (2 * n) * invSucc a)) *
        (R.ofQ (mq 2) * R.exp (R.ofQ (invSucc C * (mq (a + 2) * mq (a + 2))))) * lfB (S + 1)) := by
  have hre : R.Le (R.ofQ lq58) (⟨R.ofQ (mq (a + 2)), t⟩ : Cx).re := R.ofQ_le (by
    unfold Q.Le lq58 mq ofInt invSucc; simp only [add_num, add_den]; push_cast; omega)
  exact R.le_of_eqv_of_le (norm_respects (le_odd_eqv _ _ _ _ _)) (le_prod3 (le_H_right hn hS) (le_phi_right C a t)
    (lf_bd hkg2 hre hS hX))

end Cx

end TDLean.Constructive
