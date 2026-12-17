/-
  TDLean.Constructive.CxXiIVT -- **a sign change of Hardy's `Z` gives points of the critical line
  where `ζ` is arbitrarily small**: `Ξ(t) = ξ(1/2 + it)` is uniformly continuous on `[−T, T]` with an
  explicit modulus (`Cx.RXi_uc`, from `Cx.Xi_ucs`), `|P(t)|²` is bounded below uniformly there
  (`Cx.lowP_S`), and `Ξ = −Z·|P|` (`Cx.RXi_HZ`). So if `Z(a)` and `Z(b)` have opposite signs, the grid
  search of `Cx.uc_ivt` returns, for every `k`, a rational `t ∈ [a, b]` with
  `|ζ(1/2 + it)|² ≤ 1/(k+1)` (`Cx.zeta_line_small`). The point is data.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxHardyZ
import TDLean.Constructive.CxGridIVT
import TDLean.Constructive.CxXiData
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `Ξ` is uniformly continuous on `[−T, T]` -/

theorem abs_half_le (u : R) : R.Le (R.abs (R.ofQ (invSucc 1) * u)) (R.abs u) := by
  refine R.abs_le_of_both ?_ ?_
  · refine R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg 1) (R.le_abs_self' u)) ?_
    exact R.le_trans (R.le_of_eqv (RE.eqv [R.abs u] (e1 := .mul (.const (invSucc 1)) (.var 0))
      (e2 := .add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 0)))) fun v => by qrh2))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1))
        (R.abs_nonneg u)))) (R.le_of_eqv (RE.eqv [R.abs u] (e1 := .add (.var 0) (.neg (.const 0)))
          (e2 := .var 0) fun v => by qrh2)))
  · have h := R.mul_le_mul_ofQ (invSucc_nonneg 1) (R.le_trans (R.le_abs_self' (-u)) (R.le_of_eqv (R.abs_neg_eqv u)))
    refine R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .neg (.mul (.const (invSucc 1)) (.var 0)))
      (e2 := .mul (.const (invSucc 1)) (.neg (.var 0))) fun v => by qrh2)) (R.le_trans h ?_)
    exact R.le_trans (R.le_of_eqv (RE.eqv [R.abs u] (e1 := .mul (.const (invSucc 1)) (.var 0))
      (e2 := .add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 0)))) fun v => by qrh2))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1))
        (R.abs_nonneg u)))) (R.le_of_eqv (RE.eqv [R.abs u] (e1 := .add (.var 0) (.neg (.const 0)))
          (e2 := .var 0) fun v => by qrh2)))

/-- `‖w(x) − w(y)‖ ≤ |x − y|`. -/
theorem wLine_sub_le (x y : R) : R.Le (norm (wLine x + -wLine y)) (R.abs (x + -y)) := by
  show R.Le (R.abs (R.ofQ (invSucc 3) + -R.ofQ (invSucc 3)) + R.abs (R.ofQ (invSucc 1) * x + -(R.ofQ (invSucc 1) * y))) _
  refine R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects (R.add_neg_eqv _)) R.abs_zero_eqv))
    (R.le_of_eqv (R.abs_respects (RE.eqv [x, y] (e1 := .add (.mul (.const (invSucc 1)) (.var 0))
      (.neg (.mul (.const (invSucc 1)) (.var 1)))) (e2 := .mul (.const (invSucc 1)) (.add (.var 0) (.neg (.var 1))))
        fun v => by qrh2)))) ?_
  exact R.le_trans (R.add_le_add (R.le_refl _) (abs_half_le _)) (R.le_of_eqv (RE.eqv [R.abs (x + -y)]
    (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qrh2))

/-- `‖w(t)‖ ≤ T + 1` for `|t| ≤ T`. -/
theorem wLine_ball {T : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq T))) : Ball (T + 1) (wLine t) := by
  show R.Le (R.abs (R.ofQ (invSucc 3)) + R.abs (R.ofQ (invSucc 1) * t)) _
  refine R.le_trans (R.add_le_add (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 3))))
    (R.le_trans (abs_half_le t) ht)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc 3)) (.const (mq T))) (e2 := .const (invSucc 3 + mq T)) fun _ => Q.eqv_refl _))
      (R.ofQ_le ?_))
  unfold Q.Le invSucc mq ofInt; simp only [add_num, add_den]; push_cast; omega

/-- The modulus of `Ξ` on `[−T, T]`. -/
abbrev xiω (T : Nat) : Nat → Nat := fun k => (Xi_hasDeriv (T + 1)).1 0 + (XB' (T + 1) + 1) * (k + 1)

/-- **`Ξ` is uniformly continuous on `[−T, T]`.** -/
theorem RXi_uc {T : Nat} (k : Nat) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq T)))
    (hy : R.Le (R.abs y) (R.ofQ (mq T))) (h : R.Le (R.abs (x + -y)) (R.ofQ (invSucc (xiω T k)))) :
    R.Le (R.abs (RXi x + -RXi y)) (R.ofQ (invSucc k)) := by
  have hu := Xi_ucs (T + 1) k (wLine x) (wLine y) (wLine_ball hx) (wLine_ball hy)
    (R.le_trans (wLine_sub_le x y) h)
  have hr : R.Le (R.abs (Xi (wLine x) + -Xi (wLine y)).re) (norm (Xi (wLine x) + -Xi (wLine y))) :=
    abs_re_le _
  show R.Le (R.abs ((Xi (wLine x)).re + -(Xi (wLine y)).re)) _
  exact R.le_trans hr hu

/-! ## `|P(t)|` uniformly bounded below, and `Ξ = −Z·|P|` -/

/-- The constant of `|P|² ≥ 1/(K+1)` on `‖w‖ ≤ S`. -/
abbrev KpS (S : Nat) : Nat := 64 * ((E1 ^ (8 * 1) - 1) * KG 1 S + (E1 ^ (8 * 1) - 1) + KG 1 S) + 63

/-- **`|P(t)|² ≥ 1/(KpS S + 1)`** whenever `‖w(t)‖ ≤ S`. -/
theorem lowP_S (t : R) {S : Nat} (hS : R.Le (norm (wLine t)) (R.ofQ (mq S))) :
    R.Le (R.ofQ (invSucc (KpS S))) (normSq (zPf t)) := by
  have hE := exp_lpi_low (K := 1) (w := wLine t) (R.ofQ_le (invSucc_nonneg 3))
    (R.ofQ_le (by unfold Q.Le invSucc mq ofInt; decide))
  have hΓ0 := gam_shift_low (j := 1) (w := wLine t) (R.le_refl _) hS
  have hΓ : R.Le (R.ofQ (invSucc (KG 1 S)))
      (normSq (Gam 3 (cxM (wLine t)) (wLine t) (FD_gd (wFD t)).1 (FD_gd (wFD t)).2)) :=
    R.le_of_le_of_eqv hΓ0 (normSq_respects (Gam_resp (eqv_refl _) _ _ _ _))
  have hG : R.Le (R.ofQ (invSucc (E1 ^ (8 * 1) - 1) * invSucc (KG 1 S))) (normSq (zGam t)) :=
    R.le_of_le_of_eqv (lowmul hE hΓ (invSucc_nonneg _) (invSucc_nonneg _)) (R.eqv_symm (normSq_mul _ _))
  have hp := lowmul (pT_ge t) (pT_ge t) (invSucc_nonneg _) (invSucc_nonneg _)
  have h := lowmul hp hG (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
    (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
  exact R.le_trans (R.ofQ_le (Q.le_of_eqv (q_prod (E1 ^ (8 * 1) - 1) (KG 1 S))))
    (R.le_of_le_of_eqv h (R.eqv_symm (normSq_ofR_mul _ _)))

/-- **`Ξ(t) = −Z(t)·|P(t)|`.** -/
theorem RXi_HZ (t : R) : R.Eqv (RXi t) (-(HZ t * R.sqrtP (normSq (zPf t)) (pbP t))) := by
  have hi : R.Eqv (R.sqrtP (normSq (zPf t)) (pbP t) * hzc t) (R.ofQ 1) := R.mul_inv _ _
  show R.Eqv (RXi t) (-(-(RXi t) * hzc t * R.sqrtP (normSq (zPf t)) (pbP t)))
  have key : ∀ (X i s : R), R.Eqv (s * i) (R.ofQ 1) → R.Eqv X (-(-X * i * s)) := fun X i s h =>
    R.eqv_trans (RE.eqv [X] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qringc)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm h)) (RE.eqv [X, i, s]
        (e1 := .mul (.var 0) (.mul (.var 2) (.var 1))) (e2 := .neg (.mul (.mul (.neg (.var 0)) (.var 1)) (.var 2)))
        fun v => by qringc))
  exact key _ _ _ hi

/-- `1/|P|² ≤ K + 1`. -/
theorem inv_sq_le {i s nP : R} {K : Nat} (hs : R.Eqv (s * s) nP) (hK : R.Le (R.ofQ (invSucc K)) nP)
    (hi : R.Eqv (s * i) (R.ofQ 1)) : R.Le (i * i) (R.ofQ (mq (K + 1))) := by
  have h1 : R.Eqv (i * i * nP) (R.ofQ 1) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm hs)) (R.eqv_trans (RE.eqv [i, s]
      (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (e2 := .mul (.mul (.var 1) (.var 0)) (.mul (.var 1) (.var 0))) fun v => by qringc)
      (R.eqv_trans (R.mul_respects hi hi) (RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1)
        fun v => by qrh2)))
  have h0 : R.Le (R.ofQ 0) (i * i) := R.mul_self_nonneg i
  refine R.le_trans (R.le_of_eqv (RE.eqv [i * i] (e1 := .var 0)
    (e2 := .mul (.mul (.var 0) (.const (invSucc K))) (.const (mq (K + 1)))) fun v => by qrh2))
    (R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' h0 hK) (R.ofQ_le (ofInt_nonneg _)))
      (R.le_of_eqv (R.eqv_trans (R.mul_respects h1 (R.eqv_refl _)) (RE.eqv []
        (e1 := .mul (.const 1) (.const (mq (K + 1)))) (e2 := .const (mq (K + 1))) fun v => by qrh2))))

theorem sq_small {x : R} {c : Q} (h : R.Le (R.abs x) (R.ofQ c)) (hc1 : Q.Le c 1) : R.Le (x * x) (R.ofQ c) := by
  have hc0 : R.Le (R.ofQ 0) (R.ofQ c) := R.le_trans (R.abs_nonneg _) h
  have e : R.Le (x * x) (R.abs x * R.abs x) :=
    R.le_of_eqv_of_le (R.eqv_symm (normSq_ofR x)) (R.le_trans (normSq_le_sq _)
      (R.le_of_eqv (R.mul_respects (norm_ofR x) (norm_ofR x))))
  refine R.le_trans e (R.le_trans (R.mul_le_mul_nonneg h (R.abs_nonneg _)) (R.le_trans
    (R.mul_le_mul_left' hc0 (R.le_trans h (R.ofQ_le hc1))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const c) (.const 1)) (e2 := .const c) fun v => by qrh2))))

theorem qK (k K : Nat) : Q.Eqv (invSucc (k * (K + 1) + K) * mq (K + 1)) (invSucc k) := by
  unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- **`|Ξ(t)|` small ⇒ `|ζ(1/2 + it)|²` small**, uniformly for `|t| ≤ T`. -/
theorem small_of_xi {T k : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq T)))
    (h : R.Le (R.abs (RXi t)) (R.ofQ (invSucc (k * (KpS (T + 1) + 1) + KpS (T + 1))))) :
    R.Le (normSq (zLine t)) (R.ofQ (invSucc k)) := by
  have hs := R.sqrtP_sq (normSq (zPf t)) (pbP t)
  have hi : R.Eqv (R.sqrtP (normSq (zPf t)) (pbP t) * hzc t) (R.ofQ 1) := R.mul_inv _ _
  have hK := inv_sq_le hs (lowP_S t (wLine_ball ht)) hi
  have hX := sq_small h (invSucc_le_one _)
  have e : R.Eqv (normSq (zLine t)) (RXi t * RXi t * (hzc t * hzc t)) :=
    R.eqv_trans (R.eqv_symm (HZ_sq t)) (RE.eqv [RXi t, hzc t]
      (e1 := .mul (.mul (.neg (.var 0)) (.var 1)) (.mul (.neg (.var 0)) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qringc)
  refine R.le_of_eqv_of_le e (R.le_trans (R.mul_le_mul_left' (R.mul_self_nonneg _) hK)
    (R.le_trans (R.mul_le_mul_nonneg hX (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv ?_)))
  exact R.eqv_trans (RE.eqv [] (e1 := .mul (.const (invSucc (k * (KpS (T + 1) + 1) + KpS (T + 1))))
    (.const (mq (KpS (T + 1) + 1)))) (e2 := .const (invSucc (k * (KpS (T + 1) + 1) + KpS (T + 1)) *
      mq (KpS (T + 1) + 1))) fun _ => Q.eqv_refl _) (R.ofQ_eqv (qK k (KpS (T + 1))))

/-! ## The sign change -/

theorem absQ_le {T : Nat} {a b x : Q} (hTa : Q.Le (-(mq T)) a) (hTb : Q.Le b (mq T)) (hx1 : Q.Le a x)
    (hx2 : Q.Le x b) : R.Le (R.abs (R.ofQ x)) (R.ofQ (mq T)) :=
  R.abs_le_of_both (R.ofQ_le (Q.le_trans hx2 hTb)) (R.le_trans (R.neg_le_neg (R.ofQ_le (Q.le_trans hTa hx1)))
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-(mq T)))) (e2 := .const (mq T)) fun v => by qrh2)))

theorem RXi_nonpos_of {t : R} (h : R.Le (R.ofQ 0) (HZ t)) : R.Le (RXi t) (R.ofQ 0) :=
  R.le_of_eqv_of_le (RXi_HZ t) (R.le_trans (R.neg_le_neg (R.mul_nonneg h (R.exp_nonneg _)))
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qrh2)))

theorem RXi_nonneg_of {t : R} (h : R.Le (HZ t) (R.ofQ 0)) : R.Le (R.ofQ 0) (RXi t) := by
  have h1 : R.Le (HZ t * R.sqrtP (normSq (zPf t)) (pbP t)) (R.ofQ 0) :=
    R.le_trans (R.mul_le_mul_nonneg h (R.exp_nonneg _)) (R.le_of_eqv (RE.eqv [R.sqrtP (normSq (zPf t)) (pbP t)]
      (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun v => by qringc))
  exact R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0))
    fun v => by qrh2)) (R.neg_le_neg h1)) (R.eqv_symm (RXi_HZ t))

/-- The point for `Z(a) ≥ 0 ≥ Z(b)`. -/
def zPt (T L : Nat) (a b : Q) (k : Nat) : Q := ivtPt RXi a b L (xiω T) (k * (KpS (T + 1) + 1) + KpS (T + 1))

/-- The point for `Z(a) ≤ 0 ≤ Z(b)`. -/
def zPt' (T L : Nat) (a b : Q) (k : Nat) : Q :=
  ivtPt (fun t => -RXi t) a b L (xiω T) (k * (KpS (T + 1) + 1) + KpS (T + 1))

/-- **A sign change of Hardy's `Z` on `[a, b] ⊆ [−T, T]` gives, for every `k`, an explicit rational
`t ∈ [a, b]` with `|ζ(1/2 + it)|² ≤ 1/(k+1)`** (here `Z(a) ≥ 0 ≥ Z(b)`). -/
theorem zeta_line_small {T L : Nat} {a b : Q} (hab : Q.Le a b) (hTa : Q.Le (-(mq T)) a)
    (hTb : Q.Le b (mq T)) (hL : Q.Le (b + -a) (mq (L + 1)))
    (hZa : R.Le (R.ofQ 0) (HZ (R.ofQ a))) (hZb : R.Le (HZ (R.ofQ b)) (R.ofQ 0)) (k : Nat) :
    Q.Le a (zPt T L a b k) ∧ Q.Le (zPt T L a b k) b ∧
      R.Le (normSq (zLine (R.ofQ (zPt T L a b k)))) (R.ofQ (invSucc k)) := by
  obtain ⟨h1, h2, h3⟩ := uc_ivt RXi (fun _ _ h => RXi_respects h) hab hL (xiω T)
    (fun k x y hx1 hx2 hy1 hy2 h => RXi_uc k (absQ_le hTa hTb hx1 hx2) (absQ_le hTa hTb hy1 hy2) h)
    (RXi_nonpos_of hZa) (RXi_nonneg_of hZb) (k * (KpS (T + 1) + 1) + KpS (T + 1))
  exact ⟨h1, h2, small_of_xi (absQ_le hTa hTb h1 h2) h3⟩

/-- **The same for `Z(a) ≤ 0 ≤ Z(b)`.** -/
theorem zeta_line_small' {T L : Nat} {a b : Q} (hab : Q.Le a b) (hTa : Q.Le (-(mq T)) a)
    (hTb : Q.Le b (mq T)) (hL : Q.Le (b + -a) (mq (L + 1)))
    (hZa : R.Le (HZ (R.ofQ a)) (R.ofQ 0)) (hZb : R.Le (R.ofQ 0) (HZ (R.ofQ b))) (k : Nat) :
    Q.Le a (zPt' T L a b k) ∧ Q.Le (zPt' T L a b k) b ∧
      R.Le (normSq (zLine (R.ofQ (zPt' T L a b k)))) (R.ofQ (invSucc k)) := by
  have hneg : ∀ u v : R, R.Eqv (R.abs (-u + -(-v))) (R.abs (u + -v)) := fun u v =>
    R.eqv_trans (R.abs_respects (RE.eqv [u, v] (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qringc)) (R.abs_neg_eqv _)
  obtain ⟨h1, h2, h3⟩ := uc_ivt (fun t => -RXi t) (fun _ _ h => R.neg_respects (RXi_respects h)) hab hL (xiω T)
    (fun k x y hx1 hx2 hy1 hy2 h => R.le_of_eqv_of_le (hneg _ _)
      (RXi_uc k (absQ_le hTa hTb hx1 hx2) (absQ_le hTa hTb hy1 hy2) h))
    (R.le_trans (R.neg_le_neg (RXi_nonneg_of hZa)) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0))
      (e2 := .const 0) fun v => by qrh2)))
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qrh2))
      (R.neg_le_neg (RXi_nonpos_of hZb))) (k * (KpS (T + 1) + 1) + KpS (T + 1))
  exact ⟨h1, h2, small_of_xi (absQ_le hTa hTb h1 h2) (R.le_of_eqv_of_le (R.eqv_symm (R.abs_neg_eqv _)) h3)⟩

end Cx

end TDLean.Constructive
