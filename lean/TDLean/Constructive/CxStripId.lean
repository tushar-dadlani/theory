/-
  TDLean.Constructive.CxStripId -- **`π^{−w}Γ(w)ζ_C(2w) = Λ(w)` on the whole strip domain**: for
  every `w` with `Re w ≥ 1/(j+1)`, `‖w‖ ≤ S`, `‖w − 1/2‖ ≥ 1/(k+1)`, by spreading the zeros of
  `H = π^{−w}Γ(w)ζ_C(2w) − Λ(w)` from `Re w ≥ 3/4` along a two-leg chain of disks: horizontally at
  height `Im w ± 1`, then vertically towards `w` without crossing the real axis.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxStripH
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem abs_up (a b : R) : R.Le (R.abs a) (R.abs b + R.abs (a + -b)) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [a, b] (e1 := .var 0)
    (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qring))) (R.abs_add_le _ _)

theorem le_sub_of {x y z : R} (h : R.Le x (y + z)) : R.Le (x + -z) y :=
  R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv [y, z]
    (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by qring))

theorem abs_down (a b : R) : R.Le (R.abs b + -R.abs (a + -b)) (R.abs a) :=
  le_sub_of (R.le_trans (abs_up b a) (R.add_le_add (R.le_refl _) (R.le_of_eqv (R.abs_sub_comm' a b))))

/-- A **good centre** `(cx, cy)`: `cx ≥ 1/(j+1) − e`, `|cx| + |cy| ≤ S + 2 + e`,
`|cx − 1/2| + |cy| ≥ 1/(k+1) − e`. -/
abbrev GoodC (j S k : Nat) (e cx cy : Q) : Prop :=
  R.Le (R.ofQ (invSucc j + -e)) (R.ofQ cx) ∧
  R.Le (R.abs (R.ofQ cx) + R.abs (R.ofQ cy)) (R.ofQ (mq (S + 2) + e)) ∧
  R.Le (R.ofQ (invSucc k + -e)) (R.abs (R.ofQ cx + -R.ofQ (invSucc 1)) + R.abs (R.ofQ cy))

theorem ofQ_sub (a b : Q) : R.Eqv (R.ofQ (a + -b)) (R.ofQ a + -R.ofQ b) :=
  RE.eqv [] (e1 := .const (a + -b)) (e2 := .add (.const a) (.neg (.const b))) fun _ => Q.eqv_refl _

theorem ofQ_add' (a b : Q) : R.Eqv (R.ofQ (a + b)) (R.ofQ a + R.ofQ b) :=
  RE.eqv [] (e1 := .const (a + b)) (e2 := .add (.const a) (.const b)) fun _ => Q.eqv_refl _

/-- **The box around a good centre, shifted by `t ∈ [0, t_m]`, lies in `FD J S₂ K`.** -/
theorem box_FD {j S k J S2 K : Nat} {e cx cy wb tm : Q} (hG : GoodC j S k e cx cy) {s : Cx}
    (hb : Box cx cy wb s) {t : R} (ht0 : R.Le (R.ofQ 0) t) (ht1 : R.Le t (R.ofQ tm))
    (hJ : Q.Le (invSucc J) (invSucc j + -e + -wb))
    (hS : Q.Le (mq (S + 2) + e + (wb + tm) + wb) (mq S2))
    (hK : Q.Le (invSucc K) (invSucc k + -e + -(wb + tm) + -wb)) :
    FD J S2 K (s + ofR t) := by
  obtain ⟨g1, g2, g3⟩ := hG
  have ht := R.le_of_eqv_of_le (R.abs_of_nonneg ht0) ht1
  -- the real part, moved by `t`, is within `wb + tm` of `cx`
  have hre : R.Le (R.abs (s.re + t + -R.ofQ cx)) (R.ofQ (wb + tm)) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [s.re, t, R.ofQ cx]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1)) fun v => by qring)))
      (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hb.1 ht) (R.le_of_eqv (R.eqv_symm
        (ofQ_add' _ _)))))
  have him : R.Le (R.abs (s.im + R.ofQ 0 + -R.ofQ cy)) (R.ofQ wb) :=
    R.le_of_eqv_of_le (R.abs_respects (RE.eqv [s.im, R.ofQ cy]
      (e1 := .add (.add (.var 0) (.const 0)) (.neg (.var 1)))
      (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qringc)) hb.2
  refine ⟨?_, ?_, ?_⟩
  · -- `Re ≥ 1/(J+1)`
    show R.Le _ (s.re + t)
    have h1 : R.Le (R.ofQ cx + -s.re) (R.ofQ wb) :=
      R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.eqv_symm (R.abs_sub_comm' _ _)) hb.1)
    refine R.le_trans (R.ofQ_le hJ) (R.le_trans (R.le_of_eqv (ofQ_sub _ _)) (R.le_trans
      (R.add_le_add g1 (R.neg_le_neg h1)) ?_))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ cx, s.re] (e1 := .add (.var 0) (.neg (.add (.var 0)
      (.neg (.var 1))))) (e2 := .add (.var 1) (.const 0)) fun v => by qringc))
      (R.add_le_add (R.le_refl _) ht0)
  · -- `‖·‖ ≤ S₂`
    show R.Le (R.abs (s.re + t) + R.abs (s.im + R.ofQ 0)) _
    have a1 : R.Le (R.abs (s.re + t)) (R.abs (R.ofQ cx) + R.ofQ (wb + tm)) :=
      R.le_trans (abs_up _ (R.ofQ cx)) (R.add_le_add (R.le_refl _) hre)
    have a2 : R.Le (R.abs (s.im + R.ofQ 0)) (R.abs (R.ofQ cy) + R.ofQ wb) :=
      R.le_trans (abs_up _ (R.ofQ cy)) (R.add_le_add (R.le_refl _) him)
    refine R.le_trans (R.add_le_add a1 a2) (R.le_trans ?_ (R.ofQ_le hS))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs (R.ofQ cx), R.abs (R.ofQ cy)]
      (e1 := .add (.add (.var 0) (.const (wb + tm))) (.add (.var 1) (.const wb)))
      (e2 := .add (.add (.add (.var 0) (.var 1)) (.const (wb + tm))) (.const wb)) fun v => by qring))
      (R.le_trans (R.add_le_add (R.add_le_add g2 (R.le_refl _)) (R.le_refl _)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.add (.const (mq (S + 2) + e)) (.const (wb + tm))) (.const wb))
        (e2 := .const (mq (S + 2) + e + (wb + tm) + wb)) fun _ => Q.eqv_refl _)))
  · -- `‖· − 1/2‖ ≥ 1/(K+1)`
    show R.Le _ (R.abs (s.re + t + -R.ofQ (invSucc 1)) + R.abs (s.im + R.ofQ 0 + -R.ofQ 0))
    have b1 := abs_down (s.re + t + -R.ofQ (invSucc 1)) (R.ofQ cx + -R.ofQ (invSucc 1))
    have b2 := abs_down (s.im + R.ofQ 0 + -R.ofQ 0) (R.ofQ cy)
    have e1 : R.Eqv (R.abs (s.re + t + -R.ofQ (invSucc 1) + -(R.ofQ cx + -R.ofQ (invSucc 1))))
        (R.abs (s.re + t + -R.ofQ cx)) := R.abs_respects (RE.eqv [s.re, t, R.ofQ cx, R.ofQ (invSucc 1)]
      (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.var 3))) (.neg (.add (.var 2) (.neg (.var 3)))))
      (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 2))) fun v => by qring)
    have e2 : R.Eqv (R.abs (s.im + R.ofQ 0 + -R.ofQ 0 + -R.ofQ cy)) (R.abs (s.im + R.ofQ 0 + -R.ofQ cy)) :=
      R.abs_respects (RE.eqv [s.im, R.ofQ cy]
      (e1 := .add (.add (.add (.var 0) (.const 0)) (.neg (.const 0))) (.neg (.var 1)))
      (e2 := .add (.add (.var 0) (.const 0)) (.neg (.var 1))) fun v => by qringc)
    have c1 : R.Le (R.abs (R.ofQ cx + -R.ofQ (invSucc 1)) + -R.ofQ (wb + tm))
        (R.abs (s.re + t + -R.ofQ (invSucc 1))) :=
      R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_of_eqv_of_le e1 hre))) b1
    have c2 : R.Le (R.abs (R.ofQ cy) + -R.ofQ wb) (R.abs (s.im + R.ofQ 0 + -R.ofQ 0)) :=
      R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_of_eqv_of_le e2 him))) b2
    refine R.le_trans (R.ofQ_le hK) (R.le_trans ?_ (R.add_le_add c1 c2))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc k + -e + -(wb + tm) + -wb))
      (e2 := .add (.add (.const (invSucc k + -e)) (.neg (.const (wb + tm)))) (.neg (.const wb)))
        fun _ => Q.eqv_refl _)) (R.le_trans (R.add_le_add (R.add_le_add g3 (R.le_refl _)) (R.le_refl _))
      (R.le_of_eqv (RE.eqv [R.abs (R.ofQ cx + -R.ofQ (invSucc 1)), R.abs (R.ofQ cy)]
        (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.const (wb + tm)))) (.neg (.const wb)))
        (e2 := .add (.add (.var 0) (.neg (.const (wb + tm)))) (.add (.var 1) (.neg (.const wb))))
        fun v => by qring)))

/-- **`H` does not depend on the parameters of the domain.** -/
theorem Hd_param {j S k j' S' k' : Nat} {w : Cx} (h1 : FD j S k w) (h2 : FD j' S' k' w) :
    Eqv (Hd j S k w h1) (Hd j' S' k' w h2) := by
  unfold Hd LamC Pol zetaC
  refine add_respects (mul_respects (mul_respects (eqv_refl _) (Gam_resp (eqv_refl _) _ _ _ _))
    (add_respects (inv_resp (eqv_refl _) _ _) (eta_eqv _ _ _ _ (eqv_refl _))))
    (neg_respects (add_respects (eqv_trans (Lam0_eq _) (eqv_symm (Lam0_eq _)))
      (mul_respects (eqv_refl _) (add_respects (inv_resp (eqv_refl _) _ _)
        (neg_respects (inv_resp (eqv_refl _) _ _))))))

theorem FD_mono {j S k j' S' k' : Nat} (hj : j ≤ j') (hS : S ≤ S') (hk : k ≤ k') {w : Cx}
    (hw : FD j S k w) : FD j' S' k' w :=
  ⟨R.le_trans (R.ofQ_le (invSucc_anti hj)) hw.1, R.le_mq_up hw.2.1 hS,
    R.le_trans (R.ofQ_le (invSucc_anti hk)) hw.2.2⟩

/-! ## The ramp `r(c, i) = max(c − i d, 0)` -/

/-- The ramp. -/
abbrev rr (d c : Q) (i : Nat) : Q := Q.max (c + -(mq i * d)) 0

theorem rr_nonneg (d c : Q) (i : Nat) : Q.Le 0 (rr d c i) := Q.le_max_right _ _

theorem rr_ge (d c : Q) (i : Nat) : Q.Le (c + -(mq i * d)) (rr d c i) := Q.le_max_left _ _

theorem rr_zero {d c : Q} {i : Nat} (h : Q.Le (c + -(mq i * d)) 0) : rr d c i = 0 := by
  unfold rr Q.max; rw [if_pos h]

theorem rr_le {d c : Q} (hd : Q.Le 0 d) (hc : Q.Le 0 c) (i : Nat) : Q.Le (rr d c i) c := by
  unfold rr Q.max; split
  · exact hc
  · exact Q.le_trans (Q.add_le_add (Q.le_refl c) (Q.neg_le_neg' (Q.mul_nonneg (ofInt_nonneg i) hd)))
      (Q.le_of_eqv (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring))

theorem rr_step (d c : Q) (i : Nat) : Q.Le (Q.abs (rr d c (i + 1) - rr d c i)) (Q.abs d) := by
  refine Q.le_trans (Q.abs_max_sub_le _ _ _) (Q.le_of_eqv (Q.eqv_trans (Q.abs_respects ?_) (abs_neg d)))
  unfold Q.Eqv mq ofInt; simp only [sub_def, add_num, add_den, neg_num, neg_den, mul_num, mul_den]
  first | iring | (push_cast; iring)

/-! ## The constants, in units of `u = 1/(m+1)` -/

theorem q_mul (c m : Nat) : Q.Eqv (invSucc ((c + 1) * m + c)) (invSucc m * invSucc c) := by
  unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)

theorem q_L64 {L m : Nat} (hm : m = 64 * L + 63) : Q.Eqv (invSucc L) (invSucc m * mq 64) := by
  subst hm; unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)

theorem q_L16 {L m : Nat} (hm : m = 64 * L + 63) : Q.Eqv (invSucc (4 * L + 3)) (invSucc m * mq 16) := by
  subst hm; unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)

section
variable {L m : Nat} (hm : m = 64 * L + 63)

include hm in
theorem cJ : Q.Le (invSucc (4 * L + 3)) (invSucc L + -invSucc (16 * m + 15) + -(mq 4 * rho m)) := by
  refine Q.le_of_eqv_of_le (Q.eqv_symm (q_L16 hm)) (Q.le_of_le_of_eqv ?_ (Q.eqv_symm
    (Q.add_respects (Q.add_respects (q_L64 hm) (Q.neg_respects (q_mul 15 m))) (Q.eqv_refl _))))
  have hu : Q.Le 0 (invSucc m) := invSucc_nonneg m
  unfold rho; generalize invSucc m = u at hu ⊢
  refine Q.le_of_le_of_eqv (Q.mul_le_mul_left' hu (show Q.Le (mq 16) (mq 64 + -invSucc 15 + -mq 4) by
    unfold Q.Le; decide)) ?_
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; first | iring | (push_cast; iring)

include hm in
theorem cK : Q.Le (invSucc (4 * L + 3))
    (invSucc L + -invSucc (16 * m + 15) + -(mq 4 * rho m + rho m) + -(mq 4 * rho m)) := by
  refine Q.le_of_eqv_of_le (Q.eqv_symm (q_L16 hm)) (Q.le_of_le_of_eqv ?_ (Q.eqv_symm
    (Q.add_respects (Q.add_respects (Q.add_respects (q_L64 hm) (Q.neg_respects (q_mul 15 m)))
      (Q.eqv_refl _)) (Q.eqv_refl _))))
  have hu : Q.Le 0 (invSucc m) := invSucc_nonneg m
  unfold rho; generalize invSucc m = u at hu ⊢
  refine Q.le_of_le_of_eqv (Q.mul_le_mul_left' hu
    (show Q.Le (mq 16) (mq 64 + -invSucc 15 + -mq 5 + -mq 4) by unfold Q.Le; decide)) ?_
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; first | iring | (push_cast; iring)

include hm in
theorem cS (S : Nat) :
    Q.Le (mq (S + 2) + invSucc (16 * m + 15) + (mq 4 * rho m + rho m) + mq 4 * rho m) (mq (S + 3)) := by
  have hu : Q.Le (invSucc m) (invSucc 63) := invSucc_anti (by omega)
  refine Q.le_of_eqv_of_le (Q.eqv_symm (Q.add_respects (Q.add_respects (Q.add_respects (Q.eqv_refl _)
    (q_mul 15 m)) (Q.eqv_refl _)) (Q.eqv_refl _))) ?_
  unfold rho; generalize invSucc m = u at hu ⊢
  have e : Q.Eqv (mq (S + 2) + (mq 9 + invSucc 15) * u)
      (mq (S + 2) + u * invSucc 15 + (mq 4 * u + u) + mq 4 * u) := by
    unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]
    first | iring | (push_cast; iring)
  refine Q.le_of_eqv_of_le e (Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.le_trans
    (Q.mul_le_mul_left' (show Q.Le 0 (mq 9 + invSucc 15) by unfold Q.Le; decide) hu)
    (show Q.Le ((mq 9 + invSucc 15) * invSucc 63) 1 by unfold Q.Le; decide)))
    (show Q.Le (mq (S + 2) + 1) (mq (S + 3)) by
      unfold Q.Le mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; omega))

end

theorem cM (m : Nat) : Q.Le (rho (32 * m + 31) * mq 2 + (invSucc (16 * m + 15) + invSucc (16 * m + 15)))
    (invSucc (4 * m + 3)) := by
  refine Q.le_of_eqv_of_le (Q.eqv_symm (Q.add_respects (Q.mul_respects (q_mul 31 m) (Q.eqv_refl _))
    (Q.add_respects (q_mul 15 m) (q_mul 15 m)))) (Q.le_of_le_of_eqv ?_ (Q.eqv_symm (q_mul 3 m)))
  have hu : Q.Le 0 (invSucc m) := invSucc_nonneg m
  generalize invSucc m = u at hu ⊢
  refine Q.le_of_eqv_of_le (show Q.Eqv (u * (invSucc 31 * mq 2 + (invSucc 15 + invSucc 15))) _ from ?_)
    (Q.mul_le_mul_left' hu (by unfold Q.Le; decide))
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]
  first | iring | (push_cast; iring)

theorem c0 (m : Nat) : Q.Le (sigP 3 + invSucc (2 * 3 + 1)) (1 + -(rho (32 * m + 31) * mq 2)) := by
  have hu : Q.Le (rho (32 * m + 31)) (invSucc 31) := invSucc_anti (by omega)
  exact Q.le_trans (show Q.Le (sigP 3 + invSucc (2 * 3 + 1)) (1 + -(invSucc 31 * mq 2)) by
    unfold Q.Le; decide) (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (Q.le_of_le_of_eqv
      (Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.mul_le_mul_left' (ofInt_nonneg 2) hu)) (Q.mul_comm _ _))))

/-! ## The path -/

/-- The sign of `y` (`+1` for `y ≥ 0`). -/
abbrev sgn (y : Q) : Q := if Q.Le 0 y then ofInt 1 else ofInt (-1)

/-- **`|y + σr| = |y| + r`** for `r ≥ 0`, `σ` the sign of `y`. -/
theorem sgn_abs (y r : Q) (hr : Q.Le 0 r) :
    R.Eqv (R.abs (R.ofQ (y + sgn y * r))) (R.abs (R.ofQ y) + R.ofQ r) := by
  by_cases h : Q.Le 0 y
  · simp only [sgn, if_pos h]
    have e1 : R.Eqv (R.ofQ (y + ofInt 1 * r)) (R.ofQ y + R.ofQ r) :=
      RE.eqv [] (e1 := .const (y + ofInt 1 * r)) (e2 := .add (.const y) (.const r)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv ofInt; simp only [add_num, add_den, mul_num, mul_den]
        first | iring | (push_cast; iring)
    have h1 : R.Le (R.ofQ 0) (R.ofQ (y + ofInt 1 * r)) :=
      R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
        (e2 := .add (.const 0) (.const 0)) fun v => by qr2)) (R.add_le_add (R.ofQ_le h) (R.ofQ_le hr)))
        (R.eqv_symm e1)
    exact R.eqv_trans (R.abs_of_nonneg h1) (R.eqv_trans e1 (R.add_respects
      (R.eqv_symm (R.abs_of_nonneg (R.ofQ_le h))) (R.eqv_refl _)))
  · simp only [sgn, if_neg h]
    have hy : Q.Le y 0 := Q.le_of_lt (Q.lt_of_not_le h)
    have e1 : R.Eqv (R.ofQ (y + ofInt (-1) * r)) (R.ofQ y + -R.ofQ r) :=
      RE.eqv [] (e1 := .const (y + ofInt (-1) * r)) (e2 := .add (.const y) (.neg (.const r))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den]; first | iring | (push_cast; iring)
    have h1 : R.Le (R.ofQ (y + ofInt (-1) * r)) (R.ofQ 0) :=
      R.le_of_eqv_of_le e1 (R.le_trans (R.add_le_add (R.ofQ_le hy) (R.neg_le_neg
        (R.ofQ_le hr))) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0)))
          (e2 := .const 0) fun v => by qr2)))
    refine R.eqv_trans (abs_of_nonpos' h1) (R.eqv_trans (R.neg_respects e1) (R.eqv_trans
      (RE.eqv [R.ofQ y, R.ofQ r] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
        (e2 := .add (.neg (.var 0)) (.var 1)) fun v => by qring)
      (R.add_respects (R.eqv_symm (abs_of_nonpos' (R.ofQ_le hy))) (R.eqv_refl _))))

theorem sgn_mul_abs (y a : Q) : R.Eqv (R.abs (R.ofQ (sgn y * a))) (R.abs (R.ofQ a)) := by
  by_cases h : Q.Le 0 y
  · simp only [sgn, if_pos h]
    exact R.abs_respects (RE.eqv [] (e1 := .const (ofInt 1 * a)) (e2 := .const a) fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt; simp only [mul_num, mul_den]; first | iring | (push_cast; iring))
  · simp only [sgn, if_neg h]
    exact R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .const (ofInt (-1) * a)) (e2 := .neg (.const a))
      fun v => by simp only [RE.ev]; unfold Q.Eqv ofInt; simp only [mul_num, mul_den, neg_num, neg_den]
                  first | iring | (push_cast; iring))) (R.abs_neg_eqv _)

theorem rr_le1 {d c : Q} (hd : Q.Le 0 d) (hc : Q.Le c 1) (i : Nat) : Q.Le (rr d c i) 1 := by
  unfold rr Q.max; split
  · unfold Q.Le; decide
  · exact Q.le_trans (Q.le_trans (Q.add_le_add (Q.le_refl c) (Q.neg_le_neg' (Q.mul_nonneg (ofInt_nonneg i)
      hd))) (Q.le_of_eqv (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring))) hc

theorem rr_end {d c : Q} {I i : Nat} (hd : Q.Le 0 d) (hId : Q.Eqv (mq I * d) 1) (hc : Q.Le c 1)
    (hi : I ≤ i) : rr d c i = 0 := by
  refine rr_zero (Q.le_trans (Q.add_le_add hc (Q.neg_le_neg' (Q.le_trans (Q.le_of_eqv (Q.eqv_symm hId))
    (Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eqv (Q.mul_le_mul_left' hd
      (ofInt_le (Int.ofNat_le.2 hi))) (Q.mul_comm _ _)))))) (Q.le_of_eqv ?_))
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring

theorem rr_one0 (d : Q) : Q.Eqv (rr d 1 0) 1 := by
  unfold rr Q.max
  rw [if_neg (by
    intro h
    unfold Q.Le mq ofInt at h
    simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at h
    push_cast at h
    have := d.den_pos
    omega)]
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- **The path**: `(x + r(1 − x, i), y + σ r(1, i − I))`. -/
abbrev Pth (d x y : Q) (I i : Nat) : Q × Q := (x + rr d (1 + -x) i, y + sgn y * rr d 1 (i - I))

theorem one_minus_le {x : Q} (hx : Q.Le 0 x) : Q.Le (1 + -x) 1 :=
  Q.le_trans (Q.add_le_add (Q.le_refl 1) (Q.neg_le_neg' hx)) (Q.le_of_eqv (by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast))

theorem path_good {L S I : Nat} {e d x y : Q} (hd : Q.Le 0 d) (hId : Q.Eqv (mq I * d) 1)
    (hx0 : Q.Le 0 x) (he : Q.Le 0 e) (hL1 : Q.Le (invSucc L + -e) 1)
    (hx1 : R.Le (R.ofQ (invSucc L + -e)) (R.ofQ x))
    (hxy : R.Le (R.abs (R.ofQ x) + R.abs (R.ofQ y)) (R.ofQ (mq S + e)))
    (hh : R.Le (R.ofQ (invSucc L + -e)) (R.abs (R.ofQ x + -R.ofQ (invSucc 1)) + R.abs (R.ofQ y)))
    (i : Nat) : GoodC L S L e (Pth d x y I i).1 (Pth d x y I i).2 := by
  show GoodC L S L e (x + rr d (1 + -x) i) (y + sgn y * rr d 1 (i - I))
  have hr0 := rr_nonneg d (1 + -x) i
  have hr'0 := rr_nonneg d 1 (i - I)
  have hr1 := rr_le1 hd (one_minus_le hx0) i
  have hr'1 := rr_le1 hd (Q.le_refl 1) (i - I)
  have ecy := sgn_abs y _ hr'0
  have hend : I ≤ i → rr d (1 + -x) i = 0 := fun hi => rr_end hd hId (one_minus_le hx0) hi
  generalize rr d (1 + -x) i = r at hr0 hr1 hend ⊢
  have ecx : R.Eqv (R.ofQ (x + r)) (R.ofQ x + R.ofQ r) := ofQ_add' _ _
  refine ⟨?_, ?_, ?_⟩
  · refine R.le_trans hx1 (R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ x]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc)) (R.add_le_add (R.le_refl _)
        (R.ofQ_le hr0))) (R.eqv_symm ecx))
  · have a1 : R.Le (R.abs (R.ofQ (x + r))) (R.abs (R.ofQ x) + R.ofQ 1) :=
      R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm ecx) |> R.eqv_symm) (R.le_trans (R.abs_add_le _ _)
        (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le hr0)) (R.ofQ_le hr1))))
    have a2 : R.Le (R.abs (R.ofQ (y + sgn y * rr d 1 (i - I)))) (R.abs (R.ofQ y) + R.ofQ 1) :=
      R.le_of_eqv_of_le ecy (R.add_le_add (R.le_refl _) (R.ofQ_le hr'1))
    refine R.le_trans (R.add_le_add a1 a2) (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (R.ofQ x), R.abs (R.ofQ y)]
      (e1 := .add (.add (.var 0) (.const 1)) (.add (.var 1) (.const 1)))
      (e2 := .add (.add (.var 0) (.var 1)) (.const 2)) fun v => by qr2)) (R.le_trans
        (R.add_le_add hxy (R.le_refl _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq S + e)) (.const 2))
          (e2 := .const (mq (S + 2) + e)) fun v => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den,
              show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))))
  · by_cases hi : I ≤ i
    · have h0 := hend hi
      subst h0
      have ex : R.Eqv (R.abs (R.ofQ (x + 0) + -R.ofQ (invSucc 1))) (R.abs (R.ofQ x + -R.ofQ (invSucc 1))) :=
        R.abs_respects (R.add_respects (R.ofQ_eqv (by unfold Q.Eqv; simp only [add_num, add_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))) (R.eqv_refl _))
      have hy : R.Le (R.abs (R.ofQ y)) (R.abs (R.ofQ (y + sgn y * rr d 1 (i - I)))) :=
        R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (R.ofQ y)] (e1 := .var 0)
          (e2 := .add (.var 0) (.const 0)) fun v => by qringc)) (R.add_le_add (R.le_refl _)
            (R.ofQ_le hr'0))) (R.eqv_symm ecy)
      exact R.le_trans hh (R.add_le_add (R.le_of_eqv (R.eqv_symm ex)) hy)
    · have hz : i - I = 0 := by omega
      rw [hz] at ecy ⊢
      have h1 : R.Le (R.ofQ 1) (R.abs (R.ofQ y) + R.ofQ (rr d 1 0)) :=
        R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 0) (.const 1))
          fun v => by qr2)) (R.add_le_add (R.abs_nonneg _) (R.le_of_eqv (R.ofQ_eqv (Q.eqv_symm (rr_one0 d)))))
      have hcy := R.le_of_le_of_eqv h1 (R.eqv_symm ecy)
      exact R.le_trans (R.ofQ_le hL1) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
        (e2 := .add (.const 0) (.const 1)) fun v => by qr2)) (R.add_le_add (R.abs_nonneg _) hcy))

theorem absdiff (a b : Q) : R.Eqv (R.abs (R.ofQ a + -R.ofQ b)) (R.ofQ (Q.abs (a - b))) :=
  RE.eqv [] (e1 := .abs (.add (.const a) (.neg (.const b)))) (e2 := .const (Q.abs (a - b)))
    fun _ => Q.abs_respects (by simp only [RE.ev]; unfold Q.Eqv; simp only [sub_def])

theorem rr_step_R (d c : Q) (hd : Q.Le 0 d) (i : Nat) :
    R.Le (R.abs (R.ofQ (rr d c (i + 1)) + -R.ofQ (rr d c i))) (R.ofQ d) :=
  R.le_of_eqv_of_le (absdiff _ _) (R.le_trans (R.ofQ_le (rr_step d c i)) (R.le_of_eqv
    (R.eqv_trans (R.eqv_symm (RE.eqv [] (e1 := .abs (.const d)) (e2 := .const (Q.abs d))
      fun _ => Q.eqv_refl _)) (R.abs_of_nonneg (R.ofQ_le hd)))))

theorem path_step {d x y : Q} (hd : Q.Le 0 d) (I i : Nat) :
    R.Le (norm (ctr (Pth d x y I (i + 1)).1 (Pth d x y I (i + 1)).2 + -ctr (Pth d x y I i).1 (Pth d x y I i).2))
      (R.ofQ (d + d)) := by
  change R.Le (R.abs (R.ofQ (x + rr d (1 + -x) (i + 1)) + -R.ofQ (x + rr d (1 + -x) i)) +
    R.abs (R.ofQ (y + sgn y * rr d 1 (i + 1 - I)) + -R.ofQ (y + sgn y * rr d 1 (i - I)))) _
  have hx : R.Le (R.abs (R.ofQ (x + rr d (1 + -x) (i + 1)) + -R.ofQ (x + rr d (1 + -x) i))) (R.ofQ d) :=
    R.le_of_eqv_of_le (R.abs_respects (RE.eqv [] (e1 := .add (.const (x + rr d (1 + -x) (i + 1)))
      (.neg (.const (x + rr d (1 + -x) i)))) (e2 := .add (.const (rr d (1 + -x) (i + 1)))
        (.neg (.const (rr d (1 + -x) i)))) fun v => by
          simp only [RE.ev]; generalize rr d (1 + -x) (i + 1) = a; generalize rr d (1 + -x) i = b
          unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; first | iring | (push_cast; iring)))
      (rr_step_R d _ hd i)
  have hy : R.Le (R.abs (R.ofQ (y + sgn y * rr d 1 (i + 1 - I)) + -R.ofQ (y + sgn y * rr d 1 (i - I))))
      (R.ofQ d) := by
    by_cases hi : i + 1 ≤ I
    · rw [show i + 1 - I = 0 by omega, show i - I = 0 by omega]
      exact R.le_of_eqv_of_le (R.abs_respects (R.add_neg_eqv _) |> fun h => R.eqv_trans h R.abs_zero_eqv)
        (R.ofQ_le hd)
    · rw [show i + 1 - I = (i - I) + 1 by omega]
      generalize i - I = n
      have e : R.Eqv (R.ofQ (y + sgn y * rr d 1 (n + 1)) + -R.ofQ (y + sgn y * rr d 1 n))
          (R.ofQ (sgn y * (rr d 1 (n + 1) + -rr d 1 n))) :=
        RE.eqv [] (e1 := .add (.const (y + sgn y * rr d 1 (n + 1))) (.neg (.const (y + sgn y * rr d 1 n))))
          (e2 := .const (sgn y * (rr d 1 (n + 1) + -rr d 1 n))) fun v => by
            simp only [RE.ev]; generalize rr d 1 (n + 1) = a; generalize rr d 1 n = b
            generalize sgn y = σ; unfold Q.Eqv
            simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; first | iring | (push_cast; iring)
      refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects e) (R.eqv_trans (sgn_mul_abs y _)
        (R.abs_respects (RE.eqv [] (e1 := .const (rr d 1 (n + 1) + -rr d 1 n))
          (e2 := .add (.const (rr d 1 (n + 1))) (.neg (.const (rr d 1 n)))) fun _ => Q.eqv_refl _))))
        (rr_step_R d 1 hd n)
  exact R.le_trans (R.add_le_add hx hy) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))

/-! ## The approximations -/

theorem two_inv (n : Nat) : Q.Eqv (invSucc (2 * n + 1) + invSucc (2 * n + 1)) (invSucc n) := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den]; first | iring | (push_cast; iring)

theorem lo_of_abs {a : R} {q e : Q} (h : R.Le (R.abs (a + -R.ofQ q)) (R.ofQ e)) :
    R.Le (a + -R.ofQ e) (R.ofQ q) :=
  R.le_trans (R.add_le_add (R.le_refl a) (R.neg_le_neg (R.le_trans (R.le_abs_self' _) h)))
    (R.le_of_eqv (RE.eqv [a, R.ofQ q] (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
      (e2 := .var 1) fun v => by qring))

/-- The facts about the rational approximation `(x, y)` of `w ∈ FD j S k`. -/
theorem approx_facts {j S k : Nat} {w : Cx} (hw : FD j S k w) {L : Nat} (hL : j ≤ L) (hL' : k ≤ L)
    {x y δ e : Q} (ex : R.Le (R.abs (w.re + -R.ofQ x)) (R.ofQ δ))
    (ey : R.Le (R.abs (w.im + -R.ofQ y)) (R.ofQ δ)) (hδe : Q.Le (δ + δ) e) (hδ0 : Q.Le 0 δ) :
    R.Le (R.ofQ (invSucc L + -e)) (R.ofQ x) ∧
    R.Le (R.abs (R.ofQ x) + R.abs (R.ofQ y)) (R.ofQ (mq S + e)) ∧
    R.Le (R.ofQ (invSucc L + -e)) (R.abs (R.ofQ x + -R.ofQ (invSucc 1)) + R.abs (R.ofQ y)) := by
  have hδ : Q.Le δ e := Q.le_trans (le_add_of_nonneg_right hδ0) hδe
  refine ⟨?_, ?_, ?_⟩
  · refine R.le_trans (R.le_of_eqv (ofQ_sub _ _)) (R.le_trans (R.add_le_add (R.le_trans (R.ofQ_le
      (invSucc_anti hL)) hw.1) (R.neg_le_neg (R.ofQ_le hδ))) (lo_of_abs ex))
  · have a1 := R.le_trans (abs_up (R.ofQ x) w.re) (R.add_le_add (R.le_refl _)
      (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) ex))
    have a2 := R.le_trans (abs_up (R.ofQ y) w.im) (R.add_le_add (R.le_refl _)
      (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) ey))
    refine R.le_trans (R.add_le_add a1 a2) (R.le_trans (R.le_of_eqv (RE.eqv [R.abs w.re, R.abs w.im]
      (e1 := .add (.add (.var 0) (.const δ)) (.add (.var 1) (.const δ)))
      (e2 := .add (.add (.var 0) (.var 1)) (.const (δ + δ))) fun v => by qring))
      (R.le_trans (R.add_le_add hw.2.1 (R.ofQ_le hδe)) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))))
  · have b1 := abs_down (R.ofQ x + -R.ofQ (invSucc 1)) (w.re + -R.ofQ (invSucc 1))
    have b2 := abs_down (R.ofQ y) (w.im + -R.ofQ 0)
    have d1 : R.Eqv (R.abs (R.ofQ x + -R.ofQ (invSucc 1) + -(w.re + -R.ofQ (invSucc 1))))
        (R.abs (w.re + -R.ofQ x)) := R.eqv_trans (R.abs_respects (RE.eqv [R.ofQ x, w.re, R.ofQ (invSucc 1)]
      (e1 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2)))))
      (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qring)) (R.abs_neg_eqv _)
    have d2 : R.Eqv (R.abs (R.ofQ y + -(w.im + -R.ofQ 0))) (R.abs (w.im + -R.ofQ y)) :=
      R.eqv_trans (R.abs_respects (RE.eqv [R.ofQ y, w.im]
      (e1 := .add (.var 0) (.neg (.add (.var 1) (.neg (.const 0)))))
      (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qringc)) (R.abs_neg_eqv _)
    have c1 := R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_of_eqv_of_le d1 ex))) b1
    have c2 := R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_of_eqv_of_le d2 ey))) b2
    have hk : R.Le (R.ofQ (invSucc L)) (norm (w + -hf)) := R.le_trans (R.ofQ_le (invSucc_anti hL')) hw.2.2
    change R.Le (R.ofQ (invSucc L)) (R.abs (w.re + -R.ofQ (invSucc 1)) + R.abs (w.im + -R.ofQ 0)) at hk
    refine R.le_trans (R.le_trans (R.le_of_eqv (ofQ_sub _ _)) (R.add_le_add hk (R.neg_le_neg
      (R.ofQ_le hδe)))) (R.le_trans (R.le_of_eqv ?_) (R.add_le_add c1 c2))
    exact RE.eqv [R.abs (w.re + -R.ofQ (invSucc 1)), R.abs (w.im + -R.ofQ 0)]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.const (δ + δ))))
      (e2 := .add (.add (.var 0) (.neg (.const δ))) (.add (.var 1) (.neg (.const δ)))) fun v => by qring

theorem hi_of_abs {a : R} {q e : Q} (h : R.Le (R.abs (a + -R.ofQ q)) (R.ofQ e)) :
    R.Le (R.ofQ q + -R.ofQ e) a := by
  have h1 : R.Le (R.ofQ q + -a) (R.ofQ e) :=
    R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.abs_sub_comm' a (R.ofQ q)) h)
  exact R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)) (R.le_of_eqv (RE.eqv [a, R.ofQ q]
    (e1 := .add (.var 1) (.neg (.add (.var 1) (.neg (.var 0))))) (e2 := .var 0) fun v => by qring))

theorem start_one (d x : Q) : Q.Le 1 (x + rr d (1 + -x) 0) :=
  Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))
    (Q.add_le_add (Q.le_refl x) (rr_ge d (1 + -x) 0))

/-- **`H = 0` on the start circle** (`Re ≥ 1 − 2ε ≥ 3/4`). -/
theorem start_zero {J S2 K m : Nat} {d x y : Q} (I : Nat) (t : R)
    (ht : FD J S2 K (cpath (ctr (Pth d x y I 0).1 (Pth d x y I 0).2) (R.ofQ (rho (32 * m + 31))) t)) :
    Eqv (Hd J S2 K _ ht) (ofR (R.ofQ 0)) := by
  refine Hd_zero (j' := 3) ht ?_
  have hc := R.le_trans (abs_re_le _) (norm_cpath_sub (ctr (Pth d x y I 0).1 (Pth d x y I 0).2)
    (rho (32 * m + 31)) (invSucc_nonneg _) t)
  have lo := hi_of_abs hc
  refine R.le_trans (R.ofQ_le (Q.le_trans (c0 m) (Q.add_le_add (start_one d x) (Q.le_refl _))))
    (R.le_trans (R.le_of_eqv (ofQ_sub _ _)) lo)

/-- **The end of the path is within the quarter disk of `w`.** -/
theorem end_close {d x y δ q : Q} {I : Nat} (hd : Q.Le 0 d) (hId : Q.Eqv (mq I * d) 1)
    (hx0 : Q.Le 0 x) {w : Cx} (ex : R.Le (R.abs (w.re + -R.ofQ x)) (R.ofQ δ))
    (ey : R.Le (R.abs (w.im + -R.ofQ y)) (R.ofQ δ)) (hq : Q.Le (δ + δ) q) :
    R.Le (norm (w + -ctr (Pth d x y I (I + I)).1 (Pth d x y I (I + I)).2)) (R.ofQ q) := by
  show R.Le (R.abs (w.re + -R.ofQ (x + rr d (1 + -x) (I + I))) +
    R.abs (w.im + -R.ofQ (y + sgn y * rr d 1 (I + I - I)))) _
  rw [show I + I - I = I by omega, rr_end hd hId (one_minus_le hx0) (Nat.le_add_right I I),
    rr_end hd hId (Q.le_refl 1) (Nat.le_refl I)]
  have e1 : R.Eqv (R.ofQ (x + 0)) (R.ofQ x) := R.ofQ_eqv (by
    unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))
  have e2 : R.Eqv (R.ofQ (y + sgn y * 0)) (R.ofQ y) := R.ofQ_eqv (by
    generalize sgn y = σ
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))
  refine R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _)
    (R.neg_respects e1))) ex |> fun h => h) (R.le_of_eqv_of_le (R.abs_respects (R.add_respects
      (R.eqv_refl _) (R.neg_respects e2))) ey)) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))
        (R.ofQ_le hq))

/-! ## The identity on the strip -/

theorem cδ (m : Nat) : Q.Le (invSucc (64 * m + 63) + invSucc (64 * m + 63)) (invSucc (16 * m + 15)) :=
  Q.le_trans (Q.le_of_eqv (show Q.Eqv _ (invSucc (32 * m + 31)) by
    unfold Q.Eqv invSucc; simp only [add_num, add_den]; first | iring | (push_cast; iring))) (invSucc_anti (by omega))

theorem cδq (m : Nat) : Q.Le (invSucc (64 * m + 63) + invSucc (64 * m + 63)) (invSucc (4 * m + 3)) :=
  Q.le_trans (cδ m) (invSucc_anti (by omega))

theorem cId (m : Nat) : Q.Eqv (mq (16 * m + 16) * invSucc (16 * m + 15)) 1 := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- **`π^{−w}Γ(w)ζ_C(2w) = Λ(w)`** for every `w` with `Re w ≥ 1/(j+1)`, `‖w‖ ≤ S`,
`‖w − 1/2‖ ≥ 1/(k+1)`; that is, `π^{−s/2}Γ(s/2)ζ(s) = Λ(s)` on `Re s > 0`, `s ≠ 1`. -/
theorem strip_identity {j S k : Nat} {w : Cx} (hw : FD j S k w) : Eqv (Hd j S k w hw) (ofR (R.ofQ 0)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = 64 * (j + k) + 63 := ⟨_, rfl⟩
  have hwE : FD (4 * (j + k) + 3) (S + 3) (4 * (j + k) + 3) w := FD_mono (by omega) (by omega) (by omega) hw
  have ex := R.abs_sub_seq w.re (64 * m + 63)
  have ey := R.abs_sub_seq w.im (64 * m + 63)
  generalize w.re.seq (64 * m + 63) = x at ex
  generalize w.im.seq (64 * m + 63) = y at ey
  have hd : Q.Le 0 (invSucc (16 * m + 15)) := invSucc_nonneg _
  have he := hd
  have hId := cId m
  obtain ⟨hx1, hxy, hh⟩ := approx_facts hw (L := j + k) (by omega) (by omega) ex ey (cδ m) (invSucc_nonneg _)
  have hLe : Q.Le (invSucc (16 * m + 15)) (invSucc (j + k)) := invSucc_anti (by omega)
  have hx0 : Q.Le 0 x := Q.le_trans (Q.le_of_eqv_of_le (show Q.Eqv (invSucc (16 * m + 15) +
    -invSucc (16 * m + 15)) 0 by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))
    (Q.add_le_add hLe (Q.le_refl _))) (R.ofQ_le_reflect hx1)
  have hL1 : Q.Le (invSucc (j + k) + -invSucc (16 * m + 15)) 1 :=
    Q.le_trans (Q.add_le_add (invSucc_le_one _) (Q.neg_le_neg' hd)) (Q.le_of_eqv (by
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
      push_cast))
  have good := path_good (I := 16 * m + 16) hd hId hx0 he hL1 hx1 hxy hh
  have hwb : Q.Le 0 (mq 4 * rho m) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hbox : ∀ i s, Box (Pth (invSucc (16 * m + 15)) x y (16 * m + 16) i).1
      (Pth (invSucc (16 * m + 15)) x y (16 * m + 16) i).2 (mq 4 * rho m) s →
      FD (4 * (j + k) + 3) (S + 3) (4 * (j + k) + 3) s := fun i s hb =>
    FD_respects (eqv_symm (cz_eqv s)) (box_FD (good i) hb (t := R.ofQ 0) (R.le_refl _)
      (R.ofQ_le (invSucc_nonneg m)) (cJ hm) (cS hm S) (cK hm))
  have hsh : ∀ i s, Box (Pth (invSucc (16 * m + 15)) x y (16 * m + 16) i).1
      (Pth (invSucc (16 * m + 15)) x y (16 * m + 16) i).2 (mq 4 * rho m) s → ∀ M, m ≤ M →
      FD (4 * (j + k) + 3) (S + 3) (4 * (j + k) + 3) (s + ofR (R.ofQ (invSucc M))) := fun i s hb M hM =>
    box_FD (good i) hb (R.ofQ_le (invSucc_nonneg M)) (R.ofQ_le (invSucc_anti hM)) (cJ hm) (cS hm S) (cK hm)
  have ch := chain_spread (E := FD (4 * (j + k) + 3) (S + 3) (4 * (j + k) + 3))
    (fun h ha => FD_respects h ha) (Hd_resp _ _ _) (Hd_holo _ _ _)
    (Pth (invSucc (16 * m + 15)) x y (16 * m + 16)) hwb hbox hsh (m := m) (M := 32 * m + 31)
    (Q.le_refl _) (cM m) (add_nonneg hd hd) (fun i => path_step hd _ i)
    (fun t ht => start_zero (m := m) (16 * m + 16) t ht)
  have r := ch ((16 * m + 16) + (16 * m + 16)) w (end_close hd hId hx0 ex ey (cδq m)) hwE
  exact eqv_trans (Hd_param hw hwE) r

theorem eqv_of_sub_zero {A L : Cx} (h : Eqv (A + -L) (ofR (R.ofQ 0))) : Eqv A L :=
  eqv_trans (⟨RE.eqv [A.re, L.re] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
      fun v => by qring, RE.eqv [A.im, L.im] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring⟩ : Eqv A ((A + -L) + L))
    (eqv_trans (add_respects h (eqv_refl L)) (eqv_symm (eqv_trans (cz_eqv L) (add_comm' _ _))))

/-- **The completed zeta function on the strip**: `π^{−w}Γ(w)ζ_C(2w) = Λ(w)` for
`Re w ≥ 1/(j+1)`, `‖w‖ ≤ S`, `‖w − 1/2‖ ≥ 1/(k+1)` -- so the continuation `ζ_C` on `Re s > 0`
satisfies `π^{−s/2}Γ(s/2)ζ_C(s) = Λ(s)` with `Λ(1 − s) = Λ(s)`. -/
theorem zeta_strip {j S k : Nat} {w : Cx} (hw : FD j S k w) :
    Eqv ((exp (-(w * ofR R.lpi)) * Gam j S w (FD_gd hw).1 (FD_gd hw).2) *
        zetaC j (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩)
      (LamC w hw.2.1 ⟨j, FD_apart0 hw⟩ ⟨k, hw.2.2⟩) :=
  eqv_of_sub_zero (strip_identity hw)

end Cx

end TDLean.Constructive
