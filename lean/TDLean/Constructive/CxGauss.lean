/-
  TDLean.Constructive.CxGauss -- **Gauss's formula with a rate**:
  `‖Γ(w) − N^w N!/(w(w+1)⋯(w+N))‖ ≤ 4‖Γ(σ+2)‖/N` on `Re w > 0`.

  `N^{−w}Γ(w) = ∫_ℝ e^{wu − Ne^u} du` (`Cx.Gam_scale`) and `B_N(w) = ∫_0^∞ e^{−wt}(1 − e^{−t})^N dt`
  (`Cx.Bt_closed`). With `x = e^{−t}`, `a = 1 − x`, `b = e^{−x}`: `0 ≤ a ≤ b` and
  `b − a ≤ x² b`, so `b^N − a^N ≤ N x² b^N` (`R.pw_gap`); on `u ≥ 0` (where `B_N` has no mass)
  `e^{−Ne^u} ≤ N e^{2u} e^{−Ne^u}`. Both are dominated by `2N e^{(σ+2)u − Ne^u}`, whose integral
  is `2N · N^{−σ−2} Γ(σ+2)` (`Cx.HInt_dom`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxIntDom
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

theorem mq_succ_eqv' (a : Nat) : R.Eqv (R.ofQ (mq (a + 1))) (R.ofQ (mq a) + R.ofQ 1) :=
  RE.eqv [] (e1 := .const (mq (a + 1))) (e2 := .add (.const (mq a)) (.const 1)) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
    first | iring | (push_cast; iring)

theorem R.pw_mono {a b : R} (ha : R.Le (R.ofQ 0) a) (hab : R.Le a b) :
    ∀ N, R.Le (R.pw a N) (R.pw b N)
  | 0 => R.le_refl _
  | N + 1 => R.le_trans (R.mul_le_mul_nonneg (R.pw_mono ha hab N) ha)
      (R.mul_le_mul_left' (R.pw_nonneg (R.le_trans ha hab) N) hab)

/-- **`bᴺ − aᴺ ≤ N c bᴺ`** for `0 ≤ a ≤ b` and `b − a ≤ c b`. -/
theorem R.pw_gap {a b c : R} (ha : R.Le (R.ofQ 0) a) (hab : R.Le a b) (hc : R.Le (R.ofQ 0) c)
    (hd : R.Le (b + -a) (c * b)) :
    ∀ N, R.Le (R.pw b N + -R.pw a N) (R.ofQ (mq N) * (c * R.pw b N))
  | 0 => R.le_trans (R.le_of_eqv (R.add_neg_eqv _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 0))
      (R.mul_nonneg hc (R.pw_nonneg (R.le_trans ha hab) 0)))
  | N + 1 => by
    have hb0 : R.Le (R.ofQ 0) b := R.le_trans ha hab
    have ih := R.pw_gap ha hab hc hd N
    have i1 := R.mul_le_mul_nonneg ih hb0
    have i2 : R.Le (R.pw a N * (b + -a)) (R.pw b N * (c * b)) :=
      R.le_trans (R.mul_le_mul_nonneg (R.pw_mono ha hab N) (R.sub_nonneg hab))
        (R.mul_le_mul_left' (R.pw_nonneg hb0 N) hd)
    change R.Le (R.pw b N * b + -(R.pw a N * a)) (R.ofQ (mq (N + 1)) * (c * (R.pw b N * b)))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.pw b N, R.pw a N, b, a]
      (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
      (e2 := .add (.mul (.add (.var 0) (.neg (.var 1))) (.var 2))
        (.mul (.var 1) (.add (.var 2) (.neg (.var 3))))) fun v => by qring))
      (R.le_trans (R.add_le_add i1 i2) (R.le_trans (R.le_of_eqv (RE.eqv
        [R.ofQ (mq N), c, R.pw b N, b]
        (e1 := .add (.mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.var 3))
          (.mul (.var 2) (.mul (.var 1) (.var 3))))
        (e2 := .mul (.add (.var 0) (.const 1)) (.mul (.var 1) (.mul (.var 2) (.var 3))))
        fun v => by qringc)) (R.le_of_eqv (R.mul_respects (R.eqv_symm (mq_succ_eqv' N))
          (R.eqv_refl _)))))

/-- **`e^{−x} − (1 − x) ≤ x² e^{−x}`** for `0 ≤ x ≤ 1`. -/
theorem R.exp_gap {x : R} (h0 : R.Le (R.ofQ 0) x) (h1 : R.Le x (R.ofQ 1)) :
    R.Le (R.exp (-x) + -(R.ofQ 1 + -x)) ((x * x) * R.exp (-x)) := by
  have hb : R.Le (R.exp (-x) * (R.ofQ 1 + x)) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) (R.one_add_le_exp h0))
      (R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) (R.exp_mul_exp_neg x)))
  have hp := R.mul_le_mul_nonneg hb (R.sub_nonneg h1)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-x), x]
    (e1 := .add (.var 0) (.neg (.add (.const 1) (.neg (.var 1)))))
    (e2 := .add (.add (.mul (.mul (.var 0) (.add (.const 1) (.var 1))) (.add (.const 1) (.neg (.var 1))))
      (.neg (.add (.const 1) (.neg (.var 1))))) (.mul (.mul (.var 1) (.var 1)) (.var 0)))
    fun v => by qringc)) (R.le_trans (R.add_le_add (R.add_le_add hp (R.le_refl _)) (R.le_refl _))
      (R.le_of_eqv ?_))
  exact RE.eqv [R.exp (-x), x]
    (e1 := .add (.add (.mul (.const 1) (.add (.const 1) (.neg (.var 1))))
      (.neg (.add (.const 1) (.neg (.var 1))))) (.mul (.mul (.var 1) (.var 1)) (.var 0)))
    (e2 := .mul (.mul (.var 1) (.var 1)) (.var 0)) fun v => by qringc

/-- **`e^{−Nx} = (e^{−x})ᴺ`.** -/
theorem R.exp_neg_mq_mul (x : R) : ∀ N, R.Eqv (R.exp (-(R.ofQ (mq N) * x))) (R.pw (R.exp (-x)) N)
  | 0 => R.eqv_trans (R.exp_respects (RE.eqv [x] (e1 := .neg (.mul (.const (mq 0)) (.var 0)))
      (e2 := .const 0) fun v => by qringc)) R.exp_zero
  | N + 1 => by
    refine R.eqv_trans (R.exp_respects ?_) (R.eqv_trans (R.exp_add _ _) (R.mul_respects
      (R.exp_neg_mq_mul x N) (R.eqv_refl _)))
    refine R.eqv_trans (R.neg_respects (R.mul_respects (mq_succ_eqv' N) (R.eqv_refl x))) ?_
    exact RE.eqv [R.ofQ (mq N), x] (e1 := .neg (.mul (.add (.var 0) (.const 1)) (.var 1)))
      (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.var 1))) fun v => by qringc

/-- **The pointwise comparison**: `|e^{−Nx} − (1 − x)ᴺ| ≤ N x² e^{−Nx}` for `0 ≤ x ≤ 1`. -/
theorem R.gauss_pt {x : R} (h0 : R.Le (R.ofQ 0) x) (h1 : R.Le x (R.ofQ 1)) (N : Nat) :
    R.Le (R.abs (R.exp (-(R.ofQ (mq N) * x)) + -R.pw (R.ofQ 1 + -x) N))
      (R.ofQ (mq N) * ((x * x) * R.exp (-(R.ofQ (mq N) * x)))) := by
  have ha := R.sub_nonneg h1
  have hab := R.one_sub_le_exp_neg h0
  have g := R.pw_gap ha hab (R.mul_nonneg h0 h0) (R.exp_gap h0 h1) N
  have e := R.exp_neg_mq_mul x N
  have nn := R.sub_nonneg (R.pw_mono ha hab N)
  refine R.le_of_eqv_of_le (R.abs_respects (R.add_respects e (R.eqv_refl _)))
    (R.le_of_eqv_of_le (R.abs_of_nonneg nn) (R.le_trans g (R.le_of_eqv (R.mul_respects
      (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm e))))))

namespace Cx

/-- The `Γ`-scale integrand `e^{wu − e^L e^u}`. -/
abbrev gaG (w : Cx) (L u : R) : Cx := exp (w * ofR u + -ofR (R.exp L * R.exp u))

/-- The dominating function `2M e^{(σ+2)u − e^L e^u}`. -/
abbrev gaD (w : Cx) (L : R) (M : Nat) (u : R) : Cx :=
  ofR (R.ofQ (mq 2) * R.ofQ (mq M)) * gaG (ofR (w.re + R.ofQ (mq 2))) L u

theorem ga_rx_alg (r u E : R) : Eqv (ofR r * ofR u + -ofR E) (ofR (r * u + -E)) :=
  ⟨RE.eqv [r, u, E]
      (e1 := (.add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0)))) (.neg (.var 2))))
      (e2 := (.add (.mul (.var 0) (.var 1)) (.neg (.var 2)))) fun v => by qringc,
    RE.eqv [r, u, E]
      (e1 := (.add (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) (.neg (.const 0))))
      (e2 := (.const 0)) fun v => by qringc⟩

theorem gaG_real (r L u : R) : Eqv (gaG (ofR r) L u) (ofR (R.exp (r * u + -(R.exp L * R.exp u)))) :=
  eqv_trans (exp_respects (ga_rx_alg _ _ _)) (exp_ofR _)

theorem gaD_re (w : Cx) (L : R) (M : Nat) (u : R) :
    R.Eqv (gaD w L M u).re (R.ofQ (mq 2) * R.ofQ (mq M) *
      R.exp ((w.re + R.ofQ (mq 2)) * u + -(R.exp L * R.exp u))) :=
  (eqv_trans (mul_respects (eqv_refl _) (gaG_real _ _ _)) (eqv_symm (ofR_mul_real _ _))).1

theorem gaG_norm (w : Cx) (L u : R) :
    R.Le (norm (gaG w L u)) (R.ofQ (mq 2) * R.exp (w.re * u + -(R.exp L * R.exp u))) :=
  R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.le_of_eqv
    (R.exp_respects (RE.eqv [w.re, w.im, u, R.exp L * R.exp u]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 3)))
      (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.var 3))) fun v => by qringc))))

/-- **Right of `0`**: `‖e^{wu − Ne^u}‖ ≤ 2N e^{(σ+2)u − Ne^u}` for `u ≥ 0`, `N ≥ 1`. -/
theorem gauss_right (w : Cx) (L : R) {M : Nat} (hM : 1 ≤ M) {u : R} (hu : R.Le (R.ofQ 0) u) :
    R.Le (norm (gaG w L u)) (gaD w L M u).re := by
  refine R.le_trans (gaG_norm w L u) (R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (gaD_re w L M u))))
  have e : R.Eqv (R.exp ((w.re + R.ofQ (mq 2)) * u + -(R.exp L * R.exp u)))
      (R.exp (u + u) * R.exp (w.re * u + -(R.exp L * R.exp u))) :=
    R.eqv_trans (R.exp_respects (RE.eqv [w.re, u, R.exp L * R.exp u]
      (e1 := .add (.mul (.add (.var 0) (.const (mq 2))) (.var 1)) (.neg (.var 2)))
      (e2 := .add (.add (.var 1) (.var 1)) (.add (.mul (.var 0) (.var 1)) (.neg (.var 2))))
      fun v => by qrh2)) (R.exp_add _ _)
  have h1 : R.Le (R.ofQ 1) (R.exp (u + u)) := R.one_le_exp (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by qr2)) (R.add_le_add hu hu))
  have hm : R.Le (R.ofQ 1) (R.ofQ (mq M)) := R.ofQ_le (ofInt_le (Int.ofNat_le.2 hM))
  have X0 := R.exp_nonneg (w.re * u + -(R.exp L * R.exp u))
  generalize R.exp (w.re * u + -(R.exp L * R.exp u)) = X at e X0 ⊢
  refine R.le_trans ?_ (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm e)))
  have p1 : R.Le (R.ofQ 1 * R.ofQ 1) (R.ofQ (mq M) * R.exp (u + u)) :=
    R.le_trans (R.mul_le_mul_nonneg hm (R.ofQ_le (by unfold Q.Le; decide)))
      (R.mul_le_mul_left' (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hm) h1)
  refine R.le_trans (R.le_of_eqv (RE.eqv [X] (e1 := .mul (.const (mq 2)) (.var 0))
    (e2 := .mul (.mul (.const (mq 2)) (.mul (.const 1) (.const 1))) (.var 0)) fun v => by qrh2))
    (R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) p1) X0)
      (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ (mq M), R.exp (u + u), X]
    (e1 := .mul (.mul (.const (mq 2)) (.mul (.var 0) (.var 1))) (.var 2))
    (e2 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.var 1) (.var 2))) fun v => by qring

theorem ga_exl_alg (w : Cx) (t : R) (M : Nat) :
    Eqv (w * ofR (-t) + -ofR (R.ofQ (mq M) * R.exp (-t)))
      (-(w * ofR t) + ofR (-(R.ofQ (mq M) * R.exp (-t)))) :=
  ⟨RE.eqv [w.re, w.im, t, R.ofQ (mq M) * R.exp (-t)]
      (e1 := (.add (.add (.mul (.var 0) (.neg (.var 2))) (.neg (.mul (.var 1) (.const 0)))) (.neg (.var 3))))
      (e2 := (.add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))) (.neg (.var 3)))) fun v => by qringc,
    RE.eqv [w.re, w.im, t, R.ofQ (mq M) * R.exp (-t)]
      (e1 := (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.neg (.var 2)))) (.neg (.const 0))))
      (e2 := (.add (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2)))) (.const 0))) fun v => by qringc⟩

theorem ga_dif_alg (A : Cx) (p q : R) : Eqv (A * ofR p + -(A * ofR q)) (A * ofR (p + -q)) :=
  ⟨RE.eqv [A.re, A.im, p, q]
      (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) (.neg (.add (.mul (.var 0) (.var 3)) (.neg (.mul (.var 1) (.const 0)))))))
      (e2 := (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 3)))) (.neg (.mul (.var 1) (.const 0))))) fun v => by qringc,
    RE.eqv [A.re, A.im, p, q]
      (e1 := (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 3))))))
      (e2 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.add (.var 2) (.neg (.var 3)))))) fun v => by qringc⟩

/-- **Left of `0`**: `‖e^{−wt − Ne^{−t}} − e^{−wt}(1 − e^{−t})ᴺ‖ ≤ 2N e^{−(σ+2)t − Ne^{−t}}`
  for `t ≥ 0`. -/
theorem gauss_left (w : Cx) {L : R} {M : Nat} (hL : R.Eqv (R.exp L) (R.ofQ (mq M))) {t : R}
    (ht : R.Le (R.ofQ 0) t) :
    R.Le (norm (gaG w L (-t) + -bI w M t)) (gaD w L M (-t)).re := by
  have hx0 : R.Le (R.ofQ 0) (R.exp (-t)) := R.exp_nonneg _
  have hx1 : R.Le (R.exp (-t)) (R.ofQ 1) := R.le_of_le_of_eqv (R.exp_mono (R.le_trans
    (R.neg_le_neg ht) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
      fun v => by qr2)))) R.exp_zero
  have hE : R.Eqv (R.exp L * R.exp (-t)) (R.ofQ (mq M) * R.exp (-t)) :=
    R.mul_respects hL (R.eqv_refl _)
  have eG : Eqv (gaG w L (-t)) (eL w t * ofR (R.exp (-(R.ofQ (mq M) * R.exp (-t))))) :=
    eqv_trans (exp_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects (ofR_respects' hE)))
      (ga_exl_alg w t M))) (eqv_trans (exp_add _ _) (mul_respects (eqv_refl _) (exp_ofR _)))
  have eB : Eqv (bI w M t) (eL w t * ofR (R.pw (R.ofQ 1 + -R.exp (-t)) M)) :=
    mul_respects (exp_respects (neg_respects (mul_respects (eqv_refl _)
      (ofR_respects' (R.rpos_of_nonneg ht))))) (eqv_trans (pow_respects (ofR_respects'
        (R.add_respects (R.eqv_refl _) (R.neg_respects (R.exp_respects (R.neg_respects
          (R.rpos_of_nonneg ht)))))) M) (pow_ofR _ M))
  have gp := R.gauss_pt hx0 hx1 M
  refine R.le_of_eqv_of_le (norm_respects (add_respects eG (neg_respects eB)))
    (R.le_of_eqv_of_le (norm_respects (ga_dif_alg _ _ _)) (R.le_trans (norm_mul_le _ _)
      (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (norm_ofR _))) ?_)))
  refine R.le_trans (R.mul_le_mul_nonneg (norm_exp_le2 _) (R.abs_nonneg _)) (R.le_trans
    (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg _)) gp)
    (R.le_of_eqv (R.eqv_symm (R.eqv_trans (gaD_re w L M (-t)) ?_))))
  have e1 : R.Eqv (R.exp ((w.re + R.ofQ (mq 2)) * -t + -(R.exp L * R.exp (-t))))
      (((R.exp (-(w.re * t)) * R.exp (-t)) * R.exp (-t)) * R.exp (-(R.ofQ (mq M) * R.exp (-t)))) := by
    refine R.eqv_trans (R.exp_respects (R.eqv_trans (R.add_respects (R.eqv_refl _)
      (R.neg_respects hE)) (RE.eqv [w.re, t, R.ofQ (mq M) * R.exp (-t)]
      (e1 := .add (.mul (.add (.var 0) (.const (mq 2))) (.neg (.var 1))) (.neg (.var 2)))
      (e2 := .add (.add (.add (.neg (.mul (.var 0) (.var 1))) (.neg (.var 1))) (.neg (.var 1)))
        (.neg (.var 2))) fun v => by qrh2))) ?_
    exact R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_trans (R.exp_add _ _)
      (R.mul_respects (R.exp_add _ _) (R.eqv_refl _))) (R.eqv_refl _))
  have e2 : R.Eqv (-(w * ofR t)).re (-(w.re * t)) :=
    RE.eqv [w.re, w.im, t] (e1 := .neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by qringc
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) e1) ?_
  refine R.eqv_symm (R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.exp_respects e2))
    (R.eqv_refl _)) ?_)
  exact RE.eqv [R.exp (-(w.re * t)), R.exp (-t), R.exp (-(R.ofQ (mq M) * R.exp (-t))), R.ofQ (mq M)]
    (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.var 3) (.mul (.mul (.var 1) (.var 1)) (.var 2))))
    (e2 := .mul (.mul (.const (mq 2)) (.var 3)) (.mul (.mul (.mul (.var 0) (.var 1)) (.var 1)) (.var 2)))
    fun v => by qring

end Cx

namespace Cx

theorem n_lt_two_pow : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by have := n_lt_two_pow n; rw [Nat.pow_succ]; omega

theorem n_le_two_pow (n : Nat) : n ≤ 2 ^ n := Nat.le_of_lt (n_lt_two_pow n)

theorem lnat_le_pow (n : Nat) : R.Le (R.lnat n) (R.ofQ (mq (2 ^ n))) :=
  R.le_trans (R.lnat_le_nat n) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (n_le_two_pow n))))

theorem lnat_abs (n : Nat) : R.Le (R.abs (R.lnat n)) (R.ofQ (mq (2 ^ n))) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg (R.lnat_nonneg n)) (lnat_le_pow n)

/-- `e^{wu − e^L e^u} = e^{−wL} g_w(u + L)`. -/
theorem ga_shift (s : Cx) (L u : R) : Eqv (gaG s L u) (exp (-(s * ofR L)) * gu s (u + L)) := by
  refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) (gu_shift_eqv s L u)) ?_)
  refine eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_trans (mul_comm' _ _)
    (exp_mul_exp_neg' _)) (eqv_refl _)) (one_mul_eqv' _))

def gaU (s : Cx) (n : Nat) :=
  locuc_congr (fun u => eqv_symm (ga_shift s (R.lnat n) u))
    (locuc_cmul (exp (-(s * ofR (R.lnat n)))) (gu_locuc s (lnat_abs n)))

theorem gaT {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (n : Nat) :
    TDecay (gaG s (R.lnat n)) (cxM (exp (-(s * ofR (R.lnat n)))) * gK j S (2 ^ n)) :=
  decay_congr (fun u => eqv_symm (ga_shift s _ u))
    (decay_cmul _ (gu_tdecay hs hS (R.lnat_nonneg n) (lnat_le_pow n)))

theorem zs2 {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) :
    ZStrip (2 * j + 1) (ofR (w.re + R.ofQ (mq 2))) :=
  R.le_trans hd (R.le_trans (R.le_of_eqv (RE.eqv [w.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
    fun v => by qringc)) (R.add_le_add (R.le_refl _) (R.ofQ_le (ofInt_nonneg 2))))

theorem ns2 {S : Nat} {w : Cx} (hS : R.Le (norm w) (R.ofQ (mq S))) :
    R.Le (norm (ofR (w.re + R.ofQ (mq 2)))) (R.ofQ (mq (S + 2))) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (abs_re_le w) hS) (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg 2)))))
    (R.le_of_eqv (mq_add S 2))))

/-- **The comparison**: `‖∫_ℝ e^{wu − Ne^u} du − B_N(w)‖ ≤ Re ∫_ℝ 2N e^{(σ+2)u − Ne^u} du`
  for `N = n + 1`. -/
theorem ga_bound {j S : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) (n : Nat) :
    R.Le (norm (LInt (gaG w (R.lnat n)) (gaU w n) (gaT hd hS n) + -Bt w hd hS (n + 1)))
      (LInt (gaD w (R.lnat n) (n + 1)) (locuc_cmul _ (gaU _ n))
        (decay_cmul _ (gaT (zs2 hd) (ns2 hS) n))).re := by
  have hL := R.exp_lnat n
  have hUB := bI_locuc (re_nonneg_of hd) (n + 1)
  have hDB := bI_rdecay hd hS (n + 1)
  have hUD : LocUC (gaD w (R.lnat n) (n + 1)) _ :=
    locuc_cmul (ofR (R.ofQ (mq 2) * R.ofQ (mq (n + 1)))) (gaU (ofR (w.re + R.ofQ (mq 2))) n)
  have hDD : TDecay (gaD w (R.lnat n) (n + 1)) _ :=
    decay_cmul (ofR (R.ofQ (mq 2) * R.ofQ (mq (n + 1)))) (gaT (zs2 hd) (ns2 hS) n)
  have hG1 := HInt_dom (gaU w n) (rdecay_of (gaT hd hS n)) hUD (rdecay_of hDD)
    fun u hu => gauss_right w (R.lnat n) (M := n + 1) (by omega) hu
  have hUF : LocUC (fun t => gaG w (R.lnat n) (-t) + -bI w (n + 1) t) _ :=
    locuc_add (locuc_neg (gaU w n)) (locuc_negf hUB)
  have hDF : RDecay (fun t => gaG w (R.lnat n) (-t) + -bI w (n + 1) t) _ :=
    rdecay_add (rdecay_neg (gaT hd hS n)) (rdecay_negf hDB)
  have hUDn : LocUC (fun t => gaD w (R.lnat n) (n + 1) (-t)) _ := locuc_neg hUD
  have hDDn : RDecay (fun t => gaD w (R.lnat n) (n + 1) (-t)) _ := rdecay_neg hDD
  have hB2 : ∀ t, R.Le (R.ofQ 0) t → R.Le (norm (gaG w (R.lnat n) (-t) + -bI w (n + 1) t))
      (gaD w (R.lnat n) (n + 1) (-t)).re := fun t ht => gauss_left w hL ht
  have hG2 := HInt_dom hUF hDF hUDn hDDn hB2
  have eF := eqv_trans (HInt_add (locuc_neg (gaU w n)) (rdecay_neg (gaT hd hS n)) (locuc_negf hUB)
    (rdecay_negf hDB) hUF hDF) (add_respects (eqv_refl _) (HInt_neg hUB hDB (locuc_negf hUB)
      (rdecay_negf hDB)))
  unfold LInt Bt
  generalize HInt (fun t => gaG w (R.lnat n) (-t) + -bI w (n + 1) t) hUF hDF = F at hG2 eF
  generalize HInt (gaG w (R.lnat n)) (gaU w n) (rdecay_of (gaT hd hS n)) = A at hG1 ⊢
  generalize HInt (fun u => gaG w (R.lnat n) (-u)) (locuc_neg (gaU w n))
    (rdecay_neg (gaT hd hS n)) = B at eF ⊢
  generalize HInt (bI w (n + 1)) hUB hDB = C at eF ⊢
  refine R.le_trans (R.le_of_eqv (norm_respects (show Eqv (A + B + -C) (A + F) from
    eqv_trans ?_ (add_respects (eqv_refl _) (eqv_symm eF))))) (R.le_trans (norm_add_le _ _)
      (R.add_le_add hG1 hG2))
  exact ⟨RE.eqv [A.re, B.re, C.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2)))
      (e2 := .add (.var 0) (.add (.var 1) (.neg (.var 2)))) fun v => by qring,
    RE.eqv [A.im, B.im, C.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2)))
      (e2 := .add (.var 0) (.add (.var 1) (.neg (.var 2)))) fun v => by qring⟩

theorem ga_negr (r L : R) : Eqv (-(ofR r * ofR L)) (ofR (-(r * L))) :=
  ⟨RE.eqv [r, L] (e1 := .neg (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0)))))
      (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qringc,
    RE.eqv [r, L] (e1 := .neg (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))))
      (e2 := .const 0) fun v => by qringc⟩

theorem ga_solve (Y G : Cx) (z : Cx) (h : Eqv (exp z * Y) G) : Eqv Y (exp (-z) * G) := by
  refine eqv_trans (eqv_symm (one_mul_eqv' Y)) (eqv_trans (mul_respects (eqv_symm (eqv_trans
    (mul_comm' _ _) (exp_mul_exp_neg' z))) (eqv_refl _)) (eqv_trans (mul_assoc _ _ _)
      (mul_respects (eqv_refl _) h)))

theorem re_ofR_mul_le {a : R} (ha : R.Le (R.ofQ 0) a) (z : Cx) : R.Le (ofR a * z).re (a * norm z) :=
  R.le_trans (R.le_of_eqv (RE.eqv [a, z.re, z.im]
    (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))
    (e2 := .mul (.var 0) (.var 1)) fun v => by qringc))
    (R.mul_le_mul_left' ha (R.le_trans (R.le_abs_self' _) (abs_re_le z)))

/-- **The dominating integral**: `Re ∫_ℝ 2N e^{(σ+2)u − Ne^u} du ≤ 2N e^{−(σ+2)L} ‖Γ(σ+2)‖`. -/
theorem ga_dom {j S : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) (n : Nat) :
    R.Le (LInt (gaD w (R.lnat n) (n + 1)) (locuc_cmul _ (gaU _ n))
        (decay_cmul _ (gaT (zs2 hd) (ns2 hS) n))).re
      ((R.ofQ (mq 2) * R.ofQ (mq (n + 1))) * (R.exp (-((w.re + R.ofQ (mq 2)) * R.lnat n)) *
        norm (Gam (2 * j + 1) (S + 2) (ofR (w.re + R.ofQ (mq 2))) (zs2 hd) (ns2 hS)))) := by
  have eC := LInt_cmul (ofR (R.ofQ (mq 2) * R.ofQ (mq (n + 1)))) (gaU (ofR (w.re + R.ofQ (mq 2))) n)
    (gaT (zs2 hd) (ns2 hS) n) (locuc_cmul _ (gaU _ n)) (decay_cmul _ (gaT (zs2 hd) (ns2 hS) n))
  have eS := Gam_scale (zs2 hd) (ns2 hS) (R.lnat_nonneg n) (lnat_le_pow n)
    (gaU (ofR (w.re + R.ofQ (mq 2))) n) (gaT (zs2 hd) (ns2 hS) n)
  have eY := eqv_trans (ga_solve _ _ _ eS) (mul_respects (eqv_trans (exp_respects (ga_negr _ _))
    (exp_ofR _)) (eqv_refl _))
  have c0 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.ofQ (mq (n + 1))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.ofQ_le (ofInt_nonneg _))
  refine R.le_of_eqv_of_le (eqv_trans eC (mul_respects (eqv_refl _) eY)).1 ?_
  generalize Gam (2 * j + 1) (S + 2) (ofR (w.re + R.ofQ (mq 2))) (zs2 hd) (ns2 hS) = G
  refine R.le_trans (re_ofR_mul_le c0 _) (R.mul_le_mul_left' c0 ?_)
  exact R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg
    (R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.exp_nonneg _)))) (norm_nonneg _))

theorem ga_real (w : Cx) (n : Nat) (G : R) :
    R.Eqv ((R.ofQ (mq 2) * R.exp (w.re * R.lnat n)) * ((R.ofQ (mq 2) * R.ofQ (mq (n + 1))) *
      (R.exp (-((w.re + R.ofQ (mq 2)) * R.lnat n)) * G))) (R.ofQ (mq 4) * G * R.ofQ (invSucc n)) := by
  have e : R.Eqv (R.exp (w.re * R.lnat n) * R.exp (-((w.re + R.ofQ (mq 2)) * R.lnat n)))
      (R.ofQ (invSucc n) * R.ofQ (invSucc n)) :=
    R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects (RE.eqv [w.re, R.lnat n]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.add (.var 0) (.const (mq 2))) (.var 1))))
      (e2 := .add (.neg (.var 1)) (.neg (.var 1))) fun v => by qrh2)) (R.eqv_trans (R.exp_add _ _)
        (R.mul_respects (R.exp_neg_lnat n) (R.exp_neg_lnat n))))
  refine R.eqv_trans (RE.eqv [R.exp (w.re * R.lnat n), R.exp (-((w.re + R.ofQ (mq 2)) * R.lnat n)),
    G, R.ofQ (mq (n + 1))]
    (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.mul (.const (mq 2)) (.var 3))
      (.mul (.var 1) (.var 2))))
    (e2 := .mul (.mul (.mul (.mul (.const (mq 2)) (.const (mq 2))) (.var 3)) (.mul (.var 0) (.var 1)))
      (.var 2)) fun v => by qring) ?_
  refine R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) e) (R.eqv_refl _)) ?_
  exact RE.eqv [G] (e1 := .mul (.mul (.mul (.mul (.const (mq 2)) (.const (mq 2))) (.const (mq (n + 1))))
      (.mul (.const (invSucc n)) (.const (invSucc n)))) (.var 0))
    (e2 := .mul (.mul (.const (mq 4)) (.var 0)) (.const (invSucc n))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt invSucc
      simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **Gauss's formula with a rate**: `‖Γ(w) − Nʷ N!/(w(w+1)⋯(w+N))‖ ≤ 4‖Γ(σ+2)‖/N` for
  `N = n + 1`, `Nʷ = e^{w log N}`, on `Re w ≥ 1/(2j+2)`. -/
theorem gauss_rate {j S : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) (n : Nat) :
    R.Le (norm (Gam (2 * j + 1) S w hd hS + -(exp (w * ofR (R.lnat n)) * Pc w hd (n + 1))))
      (R.ofQ (mq 4) * norm (Gam (2 * j + 1) (S + 2) (ofR (w.re + R.ofQ (mq 2))) (zs2 hd) (ns2 hS)) *
        R.ofQ (invSucc n)) := by
  have eG := Gam_scale hd hS (R.lnat_nonneg n) (lnat_le_pow n) (gaU w n) (gaT hd hS n)
  have eB := Bt_closed (n + 1) hd hS
  have hb := ga_bound hd hS n
  have hdm := ga_dom hd hS n
  have hX : R.Le (norm (exp (w * ofR (R.lnat n)))) (R.ofQ (mq 2) * R.exp (w.re * R.lnat n)) :=
    R.le_trans (norm_exp_le2 _) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.exp_respects
      (RE.eqv [w.re, w.im, R.lnat n] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))
        (e2 := .mul (.var 0) (.var 2)) fun v => by qringc))))
  have hr := ga_real w n (norm (Gam (2 * j + 1) (S + 2) (ofR (w.re + R.ofQ (mq 2))) (zs2 hd) (ns2 hS)))
  generalize norm (Gam (2 * j + 1) (S + 2) (ofR (w.re + R.ofQ (mq 2))) (zs2 hd) (ns2 hS)) = G at hdm hr ⊢
  generalize LInt (gaG w (R.lnat n)) (gaU w n) (gaT hd hS n) = A at eG hb
  generalize Bt w hd hS (n + 1) = B at eB hb
  generalize LInt (gaD w (R.lnat n) (n + 1)) _ _ = Dv at hb hdm
  generalize Gam (2 * j + 1) S w hd hS = Γ1 at eG ⊢
  generalize exp (w * ofR (R.lnat n)) = X at eG hX ⊢
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm eG) (neg_respects (mul_respects
    (eqv_refl _) (eqv_symm eB))))) (R.le_of_eqv_of_le (norm_respects (ip_ps_alg _ _ _))
      (R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg hX (norm_nonneg _))
        (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg _))
          (R.le_trans hb hdm)) (R.le_of_eqv hr)))))

end Cx

end TDLean.Constructive
