/-
  TDLean.PureReal.CStripId -- **H91: the first part of the strip identity, with no axioms at all** (the first part of
  `TDLean.Constructive.CxStripId` the RH chain uses): the two-leg chain of disks (`C.Pth`) along which the zeros of
  `H = π^{−w}Γ(w)ζ_C(2w) − Λ(w)` are spread from `Re w ≥ 3/4`, horizontally at height `Im w ± 1` and then vertically
  towards `w` without crossing the real axis, and its constants (`C.cM`, `C.c0`). The identity itself,
  `C.strip_identity` and `C.zeta_strip`, is completed in `CXi` (H96).

  Guards: `TDLean/Audit/PureRealWave131.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CStripH

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem abs_up (a b : R) : R.Le (R.abs a) (R.abs b + R.abs (a + -b)) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [a, b] (e1 := .var 0)
    (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by
      show Q.Eqv (v 0) (v 1 + (v 0 + -v 1))
      generalize v 0 = x; generalize v 1 = y; pring))) (R.abs_add_le _ _)

theorem le_sub_of {x y z : R} (h : R.Le x (y + z)) : R.Le (x + -z) y :=
  R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv [y, z]
    (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by
      show Q.Eqv (v 0 + v 1 + -v 1) (v 0)
      generalize v 0 = a; generalize v 1 = b; pring))

theorem abs_down (a b : R) : R.Le (R.abs b + -R.abs (a + -b)) (R.abs a) :=
  le_sub_of (R.le_trans (abs_up b a) (R.add_le_add (R.le_refl _) (R.le_of_eqv (R.abs_sub_comm' a b))))

/-- A **good centre** `(cx, cy)`: `cx ≥ 1/(j+1) − e`, `|cx| + |cy| ≤ S + 2 + e`,
`|cx − 1/2| + |cy| ≥ 1/(k+1) − e`. -/
abbrev GoodC (j S k : Nat) (e cx cy : Q) : Prop :=
  R.Le (R.ofQ (invSucc j + -e)) (R.ofQ cx) ∧
  R.Le (R.abs (R.ofQ cx) + R.abs (R.ofQ cy)) (R.ofQ (qn (S + 2) + e)) ∧
  R.Le (R.ofQ (invSucc k + -e)) (R.abs (R.ofQ cx + -R.ofQ (invSucc 1)) + R.abs (R.ofQ cy))

theorem ofQ_sub (a b : Q) : R.Eqv (R.ofQ (a + -b)) (R.ofQ a + -R.ofQ b) :=
  RE.eqv [] (e1 := .const (a + -b)) (e2 := .add (.const a) (.neg (.const b))) fun _ => Q.eqv_refl' _

theorem ofQ_add' (a b : Q) : R.Eqv (R.ofQ (a + b)) (R.ofQ a + R.ofQ b) :=
  RE.eqv [] (e1 := .const (a + b)) (e2 := .add (.const a) (.const b)) fun _ => Q.eqv_refl' _

theorem add_zero_sid (x : R) : R.Eqv x (x + R.ofQ 0) :=
  RE.eqv [x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by
    show Q.Eqv (v 0) (v 0 + 0)
    generalize v 0 = a; pring

/-- **The box around a good centre, shifted by `t ∈ [0, t_m]`, lies in `FD J S₂ K`.** -/
theorem box_FD {j S k J S2 K : Nat} {e cx cy wb tm : Q} (hG : GoodC j S k e cx cy) {s : C}
    (hb : Box cx cy wb s) {t : R} (ht0 : R.Le (R.ofQ 0) t) (ht1 : R.Le t (R.ofQ tm))
    (hJ : Q.Le (invSucc J) (invSucc j + -e + -wb))
    (hS : Q.Le (qn (S + 2) + e + (wb + tm) + wb) (qn S2))
    (hK : Q.Le (invSucc K) (invSucc k + -e + -(wb + tm) + -wb)) :
    FD J S2 K (s + ofR t) := by
  obtain ⟨g1, g2, g3⟩ := hG
  have ht := R.le_of_eqv_of_le (R.abs_of_nonneg' ht0) ht1
  have hre : R.Le (R.abs (s.re + t + -R.ofQ cx)) (R.ofQ (wb + tm)) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [s.re, t, R.ofQ cx]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1)) fun v => by
        show Q.Eqv (v 0 + v 1 + -v 2) (v 0 + -v 2 + v 1)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring)))
      (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hb.1 ht) (R.le_of_eqv (R.eqv_symm
        (ofQ_add' _ _)))))
  have him : R.Le (R.abs (s.im + R.ofQ 0 + -R.ofQ cy)) (R.ofQ wb) :=
    R.le_of_eqv_of_le (R.abs_respects (RE.eqv [s.im, R.ofQ cy]
      (e1 := .add (.add (.var 0) (.const 0)) (.neg (.var 1)))
      (e2 := .add (.var 0) (.neg (.var 1))) fun v => by
        show Q.Eqv (v 0 + 0 + -v 1) (v 0 + -v 1)
        generalize v 0 = a; generalize v 1 = b; pring)) hb.2
  refine ⟨?_, ?_, ?_⟩
  · show R.Le _ (s.re + t)
    have h1 : R.Le (R.ofQ cx + -s.re) (R.ofQ wb) :=
      R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.eqv_symm (R.abs_sub_comm' _ _)) hb.1)
    refine R.le_trans (R.ofQ_le hJ) (R.le_trans (R.le_of_eqv (ofQ_sub _ _)) (R.le_trans
      (R.add_le_add g1 (R.neg_le_neg h1)) ?_))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ cx, s.re] (e1 := .add (.var 0) (.neg (.add (.var 0)
      (.neg (.var 1))))) (e2 := .add (.var 1) (.const 0)) fun v => by
        show Q.Eqv (v 0 + -(v 0 + -v 1)) (v 1 + 0)
        generalize v 0 = a; generalize v 1 = b; pring))
      (R.add_le_add (R.le_refl _) ht0)
  · show R.Le (R.abs (s.re + t) + R.abs (s.im + R.ofQ 0)) _
    have a1 : R.Le (R.abs (s.re + t)) (R.abs (R.ofQ cx) + R.ofQ (wb + tm)) :=
      R.le_trans (abs_up _ (R.ofQ cx)) (R.add_le_add (R.le_refl _) hre)
    have a2 : R.Le (R.abs (s.im + R.ofQ 0)) (R.abs (R.ofQ cy) + R.ofQ wb) :=
      R.le_trans (abs_up _ (R.ofQ cy)) (R.add_le_add (R.le_refl _) him)
    refine R.le_trans (R.add_le_add a1 a2) (R.le_trans ?_ (R.ofQ_le hS))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs (R.ofQ cx), R.abs (R.ofQ cy)]
      (e1 := .add (.add (.var 0) (.const (wb + tm))) (.add (.var 1) (.const wb)))
      (e2 := .add (.add (.add (.var 0) (.var 1)) (.const (wb + tm))) (.const wb)) fun v => by
        show Q.Eqv (v 0 + (wb + tm) + (v 1 + wb)) (v 0 + v 1 + (wb + tm) + wb)
        generalize v 0 = a; generalize v 1 = b; generalize wb + tm = c; generalize wb = d; pring))
      (R.le_trans (R.add_le_add (R.add_le_add g2 (R.le_refl _)) (R.le_refl _)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.add (.const (qn (S + 2) + e)) (.const (wb + tm))) (.const wb))
        (e2 := .const (qn (S + 2) + e + (wb + tm) + wb)) fun _ => Q.eqv_refl' _)))
  · show R.Le _ (R.abs (s.re + t + -R.ofQ (invSucc 1)) + R.abs (s.im + R.ofQ 0 + -R.ofQ 0))
    have b1 := abs_down (s.re + t + -R.ofQ (invSucc 1)) (R.ofQ cx + -R.ofQ (invSucc 1))
    have b2 := abs_down (s.im + R.ofQ 0 + -R.ofQ 0) (R.ofQ cy)
    have e1 : R.Eqv (R.abs (s.re + t + -R.ofQ (invSucc 1) + -(R.ofQ cx + -R.ofQ (invSucc 1))))
        (R.abs (s.re + t + -R.ofQ cx)) := R.abs_respects (RE.eqv [s.re, t, R.ofQ cx, R.ofQ (invSucc 1)]
      (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.var 3))) (.neg (.add (.var 2) (.neg (.var 3)))))
      (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 2))) fun v => by
        show Q.Eqv (v 0 + v 1 + -v 3 + -(v 2 + -v 3)) (v 0 + v 1 + -v 2)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring)
    have e2 : R.Eqv (R.abs (s.im + R.ofQ 0 + -R.ofQ 0 + -R.ofQ cy)) (R.abs (s.im + R.ofQ 0 + -R.ofQ cy)) :=
      R.abs_respects (RE.eqv [s.im, R.ofQ cy]
      (e1 := .add (.add (.add (.var 0) (.const 0)) (.neg (.const 0))) (.neg (.var 1)))
      (e2 := .add (.add (.var 0) (.const 0)) (.neg (.var 1))) fun v => by
        show Q.Eqv (v 0 + 0 + -0 + -v 1) (v 0 + 0 + -v 1)
        generalize v 0 = a; generalize v 1 = b; pring)
    have c1 : R.Le (R.abs (R.ofQ cx + -R.ofQ (invSucc 1)) + -R.ofQ (wb + tm))
        (R.abs (s.re + t + -R.ofQ (invSucc 1))) :=
      R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_of_eqv_of_le e1 hre))) b1
    have c2 : R.Le (R.abs (R.ofQ cy) + -R.ofQ wb) (R.abs (s.im + R.ofQ 0 + -R.ofQ 0)) :=
      R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_of_eqv_of_le e2 him))) b2
    refine R.le_trans (R.ofQ_le hK) (R.le_trans ?_ (R.add_le_add c1 c2))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc k + -e + -(wb + tm) + -wb))
      (e2 := .add (.add (.const (invSucc k + -e)) (.neg (.const (wb + tm)))) (.neg (.const wb)))
        fun _ => Q.eqv_refl' _)) (R.le_trans (R.add_le_add (R.add_le_add g3 (R.le_refl _)) (R.le_refl _))
      (R.le_of_eqv (RE.eqv [R.abs (R.ofQ cx + -R.ofQ (invSucc 1)), R.abs (R.ofQ cy)]
        (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.const (wb + tm)))) (.neg (.const wb)))
        (e2 := .add (.add (.var 0) (.neg (.const (wb + tm)))) (.add (.var 1) (.neg (.const wb))))
        fun v => by
          show Q.Eqv (v 0 + v 1 + -(wb + tm) + -wb) (v 0 + -(wb + tm) + (v 1 + -wb))
          generalize v 0 = a; generalize v 1 = b; generalize wb + tm = c; generalize wb = d; pring)))

/-- **`H` does not depend on the parameters of the domain.** -/
theorem Hd_param {j S k j' S' k' : Nat} {w : C} (h1 : FD j S k w) (h2 : FD j' S' k' w) :
    Eqv (Hd j S k w h1) (Hd j' S' k' w h2) := by
  unfold Hd LamC Pol zetaC
  exact add_respects (mul_respects (mul_respects (eqv_refl _) (Gam_resp (eqv_refl _) _ _ _ _))
    (add_respects (inv_resp (eqv_refl _) _ _) (eta_eqv _ _ _ _ (eqv_refl _))))
    (neg_respects (add_respects (eqv_trans (Lam0_eq _) (eqv_symm (Lam0_eq _)))
      (mul_respects (eqv_refl _) (add_respects (inv_resp (eqv_refl _) _ _)
        (neg_respects (inv_resp (eqv_refl _) _ _))))))

theorem FD_mono {j S k j' S' k' : Nat} (hj : j ≤ j') (hS : S ≤ S') (hk : k ≤ k') {w : C}
    (hw : FD j S k w) : FD j' S' k' w :=
  ⟨R.le_trans (R.ofQ_le (Q.invSucc_anti hj)) hw.1, R.le_mq hw.2.1 hS,
    R.le_trans (R.ofQ_le (Q.invSucc_anti hk)) hw.2.2⟩

/-! ## The ramp `r(c, i) = max(c − i d, 0)` -/

/-- The ramp. -/
abbrev rr (d c : Q) (i : Nat) : Q := Q.max (c + -(qn i * d)) 0

theorem rr_nonneg (d c : Q) (i : Nat) : Q.Le 0 (rr d c i) := Q.le_max_right _ _

theorem rr_ge (d c : Q) (i : Nat) : Q.Le (c + -(qn i * d)) (rr d c i) := Q.le_max_left _ _

theorem rr_zero {d c : Q} {i : Nat} (h : Q.Le (c + -(qn i * d)) 0) : Q.Eqv (rr d c i) 0 := by
  unfold rr Q.max
  cases Q.decLe 0 (c + -(qn i * d)) with
  | isTrue h' => exact Q.le_antisymm h h'
  | isFalse _ => exact Q.eqv_refl' _

theorem rr_step (d c : Q) (i : Nat) : Q.Le (Q.abs (rr d c (i + 1) - rr d c i)) (Q.abs d) := by
  refine Q.le_trans (Q.abs_max_sub_le _ _ _) (Q.le_of_eqv (Q.eqv_trans' (Q.abs_respects ?_) (Q.abs_neg d)))
  show Q.Eqv (c + -(qn (i + 1) * d) + -(c + -(qn i * d))) (-d)
  generalize d = x; generalize c = y; pring

/-! ## The constants, in units of `u = 1/(m+1)` -/

theorem q_mul (c m : Nat) : Q.Eqv (invSucc ((c + 1) * m + c)) (invSucc m * invSucc c) := by pring

theorem q_L64 {L m : Nat} (hm : m = 64 * L + 63) : Q.Eqv (invSucc L) (invSucc m * qn 64) := by
  subst hm; pring

theorem q_L16 {L m : Nat} (hm : m = 64 * L + 63) : Q.Eqv (invSucc (4 * L + 3)) (invSucc m * qn 16) := by
  subst hm; pring

section
variable {L m : Nat} (hm : m = 64 * L + 63)

include hm in
theorem cJ : Q.Le (invSucc (4 * L + 3)) (invSucc L + -invSucc (16 * m + 15) + -(qn 4 * rho m)) := by
  refine Q.le_of_eqv_of_le (Q.eqv_symm' (q_L16 hm)) (Q.le_of_le_of_eqv ?_ (Q.eqv_symm'
    (Q.add_respects (Q.add_respects (q_L64 hm) (Q.neg_respects (q_mul 15 m))) (Q.eqv_refl' _))))
  have hu : Q.Le 0 (invSucc m) := Q.invSucc_nonneg m
  unfold rho; generalize invSucc m = u at hu ⊢
  refine Q.le_of_le_of_eqv (Q.mul_le_mul_left' hu (show Q.Le (qn 16) (qn 64 + -invSucc 15 + -qn 4) by
    decide)) ?_
  pring

include hm in
theorem cK : Q.Le (invSucc (4 * L + 3))
    (invSucc L + -invSucc (16 * m + 15) + -(qn 4 * rho m + rho m) + -(qn 4 * rho m)) := by
  refine Q.le_of_eqv_of_le (Q.eqv_symm' (q_L16 hm)) (Q.le_of_le_of_eqv ?_ (Q.eqv_symm'
    (Q.add_respects (Q.add_respects (Q.add_respects (q_L64 hm) (Q.neg_respects (q_mul 15 m)))
      (Q.eqv_refl' _)) (Q.eqv_refl' _))))
  have hu : Q.Le 0 (invSucc m) := Q.invSucc_nonneg m
  unfold rho; generalize invSucc m = u at hu ⊢
  refine Q.le_of_le_of_eqv (Q.mul_le_mul_left' hu
    (show Q.Le (qn 16) (qn 64 + -invSucc 15 + -qn 5 + -qn 4) by decide)) ?_
  pring

theorem le63 (L : Nat) : 63 ≤ 64 * L + 63 := Nat.le_add_left _ _

include hm in
theorem cS (S : Nat) :
    Q.Le (qn (S + 2) + invSucc (16 * m + 15) + (qn 4 * rho m + rho m) + qn 4 * rho m) (qn (S + 3)) := by
  have hu : Q.Le (invSucc m) (invSucc 63) := Q.invSucc_anti (hm ▸ le63 L)
  refine Q.le_of_eqv_of_le (Q.eqv_symm' (Q.add_respects (Q.add_respects (Q.add_respects (Q.eqv_refl' _)
    (q_mul 15 m)) (Q.eqv_refl' _)) (Q.eqv_refl' _))) ?_
  unfold rho; generalize invSucc m = u at hu ⊢
  have e : Q.Eqv (qn (S + 2) + (qn 9 + invSucc 15) * u)
      (qn (S + 2) + u * invSucc 15 + (qn 4 * u + u) + qn 4 * u) := by
    generalize qn (S + 2) = a; pring
  refine Q.le_of_eqv_of_le e (Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.le_trans
    (Q.mul_le_mul_left' (show Q.Le 0 (qn 9 + invSucc 15) by decide) hu)
    (show Q.Le ((qn 9 + invSucc 15) * invSucc 63) 1 by decide)))
    (Q.le_of_eqv (show Q.Eqv (qn (S + 2) + 1) (qn (S + 3)) by pring)))

end

theorem cM (m : Nat) : Q.Le (rho (32 * m + 31) * qn 2 + (invSucc (16 * m + 15) + invSucc (16 * m + 15)))
    (invSucc (4 * m + 3)) := by
  refine Q.le_of_eqv_of_le (Q.eqv_symm' (Q.add_respects (Q.mul_respects (q_mul 31 m) (Q.eqv_refl' _))
    (Q.add_respects (q_mul 15 m) (q_mul 15 m)))) (Q.le_of_le_of_eqv ?_ (Q.eqv_symm' (q_mul 3 m)))
  have hu : Q.Le 0 (invSucc m) := Q.invSucc_nonneg m
  generalize invSucc m = u at hu ⊢
  refine Q.le_of_eqv_of_le (show Q.Eqv (u * (invSucc 31 * qn 2 + (invSucc 15 + invSucc 15))) _ by pring)
    (Q.le_of_le_of_eqv (Q.mul_le_mul_left' hu (show Q.Le (invSucc 31 * qn 2 + (invSucc 15 + invSucc 15)) (invSucc 3)
      by decide)) (show Q.Eqv (u * invSucc 3) (u * invSucc 3) from Q.eqv_refl' _))

theorem le31 (m : Nat) : 31 ≤ 32 * m + 31 := Nat.le_add_left _ _

theorem c0 (m : Nat) : Q.Le (sigP 3 + invSucc (2 * 3 + 1)) (1 + -(rho (32 * m + 31) * qn 2)) := by
  have hu : Q.Le (rho (32 * m + 31)) (invSucc 31) := Q.invSucc_anti (le31 m)
  exact Q.le_trans (show Q.Le (sigP 3 + invSucc (2 * 3 + 1)) (1 + -(invSucc 31 * qn 2)) by
    decide) (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (Q.le_of_le_of_eqv
      (Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.mul_le_mul_left' (Q.ofNat_nonneg 2) hu)) (Q.mul_comm _ _))))
