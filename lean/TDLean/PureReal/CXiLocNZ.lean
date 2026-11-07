/-
  TDLean.PureReal.CXiLocNZ -- **H108: `Ξ` is locally non-vanishing, so every sign change of Hardy's `Z` gives an exact
  zero of `ζ` on the critical line, and `Ξ` in closed form, with no axioms at all** (the parts of
  `TDLean.Constructive.CxXiLocNZ`, `CxXiReal` the RH chain uses):
  * the last step of the chain moves up the line (`C.wline_step`) and lands at the explicit rational `C.xiPt0` with
    `|Ξ(xiPt0)| ≥ 1/(xiLev0 + 1)` (`C.xi_final`);
  * so **`Ξ` and `−Ξ` are locally non-vanishing** on every `[a, b] ⊆ [−T, T]` (`C.xiLocNZ`, `C.xiLocNZ'`), and a sign
    change `Z(a) ≤ 0 ≤ Z(b)` gives a real `t ∈ [a, b]` with `Ξ(t) = 0` and `ζ(1/2 + it) = 0`
    (**`C.zeta_line_zero_uc'`**, no further hypotheses);
  * **`Ξ(t) = 1/2 − (t² + 1/4)·Re I(1/4 + it/2)`** (`C.RXi_real`).
  Changed from the original: the level of an interval of positive length `x` is `|den x|` (`C.posIdx`; the tower's
  denominators are integers), with `1/(|den x| + 1) ≤ x` (`C.pos_den_le`).

  Guards: `TDLean/Audit/PureRealWave148.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CXiChain

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## The last step lands on the line -/

theorem wline_re (k : Nat) (h : Q) : Q.Eqv (invSucc 3 + (qn k * (h * (invSucc 1 * 0 + -(0 * 1)) + -(0 * (invSucc 1 * 1 + 0 * 0))) +
    -(0 * (h * (invSucc 1 * 1 + 0 * 0) + 0 * (invSucc 1 * 0 + -(0 * 1)))))) (invSucc 3) := by
  generalize qn k = K; pring

theorem wline_im (k : Nat) (tc h : Q) : Q.Eqv (invSucc 1 * tc + (qn k * (h * (invSucc 1 * 1 + 0 * 0) + 0 * (invSucc 1 * 0 + -(0 * 1))) +
    0 * (h * (invSucc 1 * 0 + -(0 * 1)) + -(0 * (invSucc 1 * 1 + 0 * 0))))) (invSucc 1 * (tc + qn k * h)) := by
  generalize qn k = K; pring

/-- `w₀ + k·(h·i/2) = 1/4 + i(t_c + kh)/2`. -/
theorem wline_step (tc h : Q) (k : Nat) :
    Eqv (wLine (R.ofQ tc) + kN k * (ofR (R.ofQ h) * dirU)) (wLine (R.ofQ (tc + qn k * h))) :=
  ⟨RE.eqv [] (e1 := .add (.const (invSucc 3)) (.add (.mul (.const (qn k)) (.add (.mul (.const h)
      (.add (.mul (.const (invSucc 1)) (.const 0)) (.neg (.mul (.const 0) (.const 1)))))
      (.neg (.mul (.const 0) (.add (.mul (.const (invSucc 1)) (.const 1)) (.mul (.const 0) (.const 0)))))))
      (.neg (.mul (.const 0) (.add (.mul (.const h) (.add (.mul (.const (invSucc 1)) (.const 1)) (.mul (.const 0) (.const 0))))
        (.mul (.const 0) (.add (.mul (.const (invSucc 1)) (.const 0)) (.neg (.mul (.const 0) (.const 1))))))))))
      (e2 := .const (invSucc 3)) fun _ => wline_re k h,
   RE.eqv [] (e1 := .add (.mul (.const (invSucc 1)) (.const tc)) (.add (.mul (.const (qn k)) (.add (.mul (.const h)
      (.add (.mul (.const (invSucc 1)) (.const 1)) (.mul (.const 0) (.const 0))))
      (.mul (.const 0) (.add (.mul (.const (invSucc 1)) (.const 0)) (.neg (.mul (.const 0) (.const 1)))))))
      (.mul (.const 0) (.add (.mul (.const h) (.add (.mul (.const (invSucc 1)) (.const 0)) (.neg (.mul (.const 0) (.const 1)))))
        (.neg (.mul (.const 0) (.add (.mul (.const (invSucc 1)) (.const 1)) (.mul (.const 0) (.const 0)))))))))
      (e2 := .mul (.const (invSucc 1)) (.const (tc + qn k * h))) fun _ => wline_im k tc h⟩

theorem w0_ball {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (qn T))) : Ball (T + 3) (wLine (R.ofQ tc)) :=
  R.le_mq (wLine_ball hT) (Nat.add_le_add_left (show 1 ≤ 3 by decide) T)

theorem zc10 (tc : Q) : Eqv (zc tc 10) (wLine (R.ofQ tc)) :=
  eqv_trans (add_respects (eqv_refl _) (⟨RE.eqv [] (e1 := .const (qn (10 - 10) * invSucc 7)) (e2 := .const 0)
    fun _ => show Q.Eqv (qn (10 - 10) * invSucc 7) 0 by decide, R.eqv_refl _⟩ :
      Eqv (ofR (R.ofQ (qn (10 - 10) * invSucc 7))) (ofR (R.ofQ 0))))
    (eqv_symm (cz_eqv _))

abbrev xK {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (qn T))) : Nat := (chPt hT 10).2
abbrev xX (T K L : Nat) : Nat := sD (T + 3) K * (2 * L + 2)
abbrev xN {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (qn T))) : Nat :=
  sN (T + 3) (wLine (R.ofQ tc)) (w0_ball hT) (xK hT)
abbrev xk {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (qn T))) (L : Nat) : Nat :=
  sKx (T + 3) (wLine (R.ofQ tc)) (w0_ball hT) (xK hT) dirU 1 (xX T (xK hT) L)
abbrev xHh {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (qn T))) (L : Nat) : Nat :=
  sHh (T + 3) (xK hT) (xN hT) (xX T (xK hT) L)

/-- **The point on the line**: `t_c + k/(Hh+1)`. -/
def xiPt0 {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (qn T))) (L : Nat) : Q :=
  tc + qn (xk hT L) * invSucc (xHh hT L)

/-- **Its level.** -/
def xiLev0 {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (qn T))) (L : Nat) : Nat :=
  sLev (T + 3) (wLine (R.ofQ tc)) (w0_ball hT) (xK hT) 1 (xX T (xK hT) L)

/-- **The last step**: `|Ξ(xiPt0)| ≥ 1/(xiLev0 + 1)` and `xiPt0 − t_c ≤ 1/(2L+2)`. -/
theorem xi_final {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (qn T))) (L : Nat) :
    R.Le (R.ofQ (invSucc (xiLev0 hT L))) (R.abs (RXi (R.ofQ (xiPt0 hT L)))) ∧
      Q.Le (qn (xk hT L) * invSucc (xHh hT L)) (invSucc (2 * L + 1)) := by
  obtain ⟨hp0, hK⟩ := chain_inv hT 10 (Nat.le_refl _)
  have hp : R.Le (n1 ((chPt hT 10).1 + -wLine (R.ofQ tc))) (R.ofQ (invSucc 3)) :=
    R.le_of_eqv_of_le (n1_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm (zc10 tc))))) hp0
  obtain ⟨hk, _, hv⟩ := xi_step (T + 3) (wLine (R.ofQ tc)) (w0_ball hT) hp hK dirU 1 (xX T (xK hT) L) norm_dirU axis_dirU
  refine ⟨?_, frac_leN ?_⟩
  · have e : Eqv (sPt (T + 3) (wLine (R.ofQ tc)) (w0_ball hT) (xK hT) dirU 1 (xX T (xK hT) L))
        (wLine (R.ofQ (xiPt0 hT L))) := wline_step tc _ _
    exact R.le_trans hv (R.le_of_eqv (R.eqv_trans (n1_respects (Xi_respects e))
      (R.eqv_trans (n1_respects (Xi_line _)) (n1_ofR _))))
  · -- `k(2L+2) ≤ D(2L+2) ≤ X ≤ Hh`
    have h1 : xk hT L * (2 * L + 1 + 1) ≤ sD (T + 3) (xK hT) * (2 * L + 2) := Nat.mul_le_mul_right _ hk
    exact Nat.le_succ_of_le (Nat.le_trans h1 (sHh_ge_X _ _ _ _))

/-! ## Local non-vanishing -/

/-- The level of a positive rational: `|den|`. -/
def posIdx (x : Q) : Nat := Z.natAbs x.den

theorem pos_den_le {x : Q} (h : Q.Lt 0 x) : Q.Le (invSucc (posIdx x)) x := by
  have hn : Z.Lt 0 x.num := Z.lt_respects (by pring) (by pring) h
  have h1 : Z.Le 1 x.num := Q.one_le_of_pos hn
  have hJ : Z.Eqv (Z.ofNat (Z.natAbs x.den + 1)) (x.den + 1) :=
    Z.eqv_trans (show Z.Eqv (Z.ofNat (Z.natAbs x.den + 1)) (Z.ofNat (Z.natAbs x.den) + 1) by pring)
      (Z.add_respects (Z.absZ_of_nonneg x.dnn) (Z.eqv_refl _))
  have hd1 : Z.Le 0 (x.den + 1) := Z.le_trans x.dnn (Z.le_of_sum (A := 0) (B := 1) (Z.ofNat_nonneg 1) (by pring))
  have h0 : Z.Le 0 ((x.num - 1) * (x.den + 1) + 1) :=
    Z.le_trans (Z.le_of_eqv (show Z.Eqv 0 (0 + 0) by pring)) (Z.add_le_add (Z.mul_nonneg (Z.nonneg_sub h1) hd1)
      (Z.ofNat_nonneg 1))
  show Z.Le (1 * x.den) (x.num * Z.ofNat (Z.natAbs x.den + 1))
  refine Z.le_respects (Z.eqv_refl _) (Z.mul_respects (Z.eqv_refl _) (Z.eqv_symm hJ)) ?_
  exact Z.le_of_sum (A := 0) (B := (x.num - 1) * (x.den + 1) + 1) h0 (by pring)

/-- The side conditions. -/
abbrev xC (a b a' b' : Q) : Prop := Q.Le a a' ∧ Q.Le b' b ∧ Q.Lt 0 (b' + -a')

theorem quarter_split (a' b' : Q) :
    Q.Eqv ((b' + -a') * invSucc 3 + (b' + -a') * (qn 3 * invSucc 3)) (b' + -a') := by pring

theorem tc_bounds {a b a' b' : Q} (h : xC a b a' b') :
    Q.Le a (a' + (b' + -a') * invSucc 3) ∧ Q.Le (a' + (b' + -a') * invSucc 3) b := by
  obtain ⟨h1, h2, h3⟩ := h
  have hq := Q.le_of_lt (quarter_pos h3)
  refine ⟨Q.le_trans h1 (Q.le_trans (Q.le_of_eqv (e_a0 a')) (Q.add_le_add (Q.le_refl _) hq)), Q.le_trans ?_ h2⟩
  have hl : Q.Le ((b' + -a') * invSucc 3) (b' + -a') :=
    Q.le_trans (Q.le_add_of_nonneg_right (Q.mul_nonneg (Q.le_of_lt h3) (Q.mul_nonneg (Q.ofNat_nonneg 3) (Q.invSucc_nonneg 3))))
      (Q.le_of_eqv (quarter_split a' b'))
  exact Q.le_trans (Q.add_le_add (Q.le_refl a') hl) (Q.le_of_eqv (e_ay a' b'))

theorem half_le_of {L : Nat} {l : Q} (h : Q.Le (invSucc L) l) : Q.Le (invSucc (2 * L + 1)) (l * invSucc 1) :=
  Q.le_trans (Q.le_of_eqv (show Q.Eqv (invSucc (2 * L + 1)) (invSucc L * invSucc 1) by pring))
    (Q.mul_le_mul (Q.invSucc_nonneg _) h (Q.invSucc_nonneg 1) (Q.le_refl _))

theorem hi_split (a' b' : Q) :
    Q.Eqv (a' + (b' + -a') * invSucc 3 + (b' + -a') * invSucc 1) (b' + -((b' + -a') * invSucc 3)) := by pring

/-- **`Ξ` is locally non-vanishing on `[a, b] ⊆ [−T, T]`**, with explicit points and levels. -/
def xiLocNZ {T : Nat} {a b : Q} (hTa : Q.Le (-(qn T)) a) (hTb : Q.Le b (qn T)) : LocNZ RXi a b where
  pt a' b' := if h : xC a b a' b' then xiPt0 (absQ_le' hTa hTb (tc_bounds h).1 (tc_bounds h).2) (posIdx (b' + -a')) else a'
  lev a' b' := if h : xC a b a' b' then xiLev0 (absQ_le' hTa hTb (tc_bounds h).1 (tc_bounds h).2) (posIdx (b' + -a')) else 0
  lo a' b' h1 h2 h3 := by
    rw [dif_pos ⟨h1, h2, h3⟩]
    exact Q.le_add_of_nonneg_right (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _))
  hi a' b' h1 h2 h3 := by
    rw [dif_pos ⟨h1, h2, h3⟩]
    have hT := absQ_le' hTa hTb (tc_bounds (a := a) (b := b) ⟨h1, h2, h3⟩).1 (tc_bounds (a := a) (b := b) ⟨h1, h2, h3⟩).2
    have hk := (xi_final hT (posIdx (b' + -a'))).2
    exact Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.le_trans hk (half_le_of (pos_den_le h3)))) (Q.le_of_eqv (hi_split a' b'))
  apart a' b' h1 h2 h3 := by
    rw [dif_pos ⟨h1, h2, h3⟩, dif_pos ⟨h1, h2, h3⟩]
    exact (xi_final _ _).1

/-- The same for `−Ξ`. -/
def xiLocNZ' {T : Nat} {a b : Q} (hTa : Q.Le (-(qn T)) a) (hTb : Q.Le b (qn T)) : LocNZ (fun t => -RXi t) a b where
  pt a' b' := if h : xC a b a' b' then xiPt0 (absQ_le' hTa hTb (tc_bounds h).1 (tc_bounds h).2) (posIdx (b' + -a')) else a'
  lev a' b' := if h : xC a b a' b' then xiLev0 (absQ_le' hTa hTb (tc_bounds h).1 (tc_bounds h).2) (posIdx (b' + -a')) else 0
  lo a' b' h1 h2 h3 := by
    rw [dif_pos ⟨h1, h2, h3⟩]
    exact Q.le_add_of_nonneg_right (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _))
  hi a' b' h1 h2 h3 := by
    rw [dif_pos ⟨h1, h2, h3⟩]
    have hT := absQ_le' hTa hTb (tc_bounds (a := a) (b := b) ⟨h1, h2, h3⟩).1 (tc_bounds (a := a) (b := b) ⟨h1, h2, h3⟩).2
    have hk := (xi_final hT (posIdx (b' + -a'))).2
    exact Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.le_trans hk (half_le_of (pos_den_le h3)))) (Q.le_of_eqv (hi_split a' b'))
  apart a' b' h1 h2 h3 := by
    rw [dif_pos ⟨h1, h2, h3⟩, dif_pos ⟨h1, h2, h3⟩]
    have hT := absQ_le' hTa hTb (tc_bounds (a := a) (b := b) ⟨h1, h2, h3⟩).1 (tc_bounds (a := a) (b := b) ⟨h1, h2, h3⟩).2
    have h := (xi_final hT (posIdx (b' + -a'))).1
    exact R.le_of_le_of_eqv h (R.eqv_symm (R.abs_neg_eqv (RXi (R.ofQ (xiPt0 hT (posIdx (b' + -a')))))))

/-- **A sign change `Z(a) ≤ 0 ≤ Z(b)` of Hardy's `Z` gives an exact zero of `ζ` on the critical line**: a real
`t ∈ [a, b]` (computed by bisection) with `Ξ(t) = 0` and `ζ(1/2 + it) = 0`. No further hypotheses. -/
theorem zeta_line_zero_uc' {T L : Nat} {a b : Q} (hab : Q.Lt 0 (b + -a)) (hTa : Q.Le (-(qn T)) a)
    (hTb : Q.Le b (qn T)) (hL : Q.Le (b + -a) (qn (L + 1)))
    (hZa : R.Le (HZ (R.ofQ a)) (R.ofQ 0)) (hZb : R.Le (R.ofQ 0) (HZ (R.ofQ b))) :
    R.Eqv (RXi (zZero' hab hZa hZb (xiLocNZ' hTa hTb) hL)) (R.ofQ 0) ∧
      Eqv (zLine (zZero' hab hZa hZb (xiLocNZ' hTa hTb) hL)) (ofR (R.ofQ 0)) ∧
      R.Le (R.ofQ a) (zZero' hab hZa hZb (xiLocNZ' hTa hTb) hL) ∧ R.Le (zZero' hab hZa hZb (xiLocNZ' hTa hTb) hL) (R.ofQ b) :=
  zeta_line_zero' hab hTa hTb hL hZa hZb (xiLocNZ' hTa hTb)

/-! ## `Ξ` in closed form (`CxXiReal`) -/

/-- `Re Λ₀(w) = 2 Re I(w)` on the line. -/
theorem lz_re_two (t : R) : R.Eqv (Lz (wLine t)).re ((Iw (wLine t)).re + (Iw (wLine t)).re) := by
  have e : Eqv (Iw (hf + -wLine t)) (conj (Iw (wLine t))) :=
    eqv_trans (Iw_respects (eqv_symm (wLine_conj t))) (eqv_symm (cj_Iw _))
  have h1 : R.Eqv (Iw (hf + -wLine t)).re (conj (Iw (wLine t))).re := e.1
  show R.Eqv ((Iw (wLine t)).re + (Iw (hf + -wLine t)).re) _
  exact R.add_respects (R.eqv_refl _) h1

/-- **`Ξ(t) = 1/2 − (t² + 1/4)·Re I(1/4 + it/2)`.** -/
theorem RXi_real (t : R) :
    R.Eqv (RXi t) (R.ofQ (invSucc 1) + -((R.ofQ (invSucc 3) + t * t) * (Iw (wLine t)).re)) := by
  have hX : Eqv (Xi (wLine t)) (ofR (-pT t) * Lz (wLine t) + hf) :=
    add_respects (mul_respects (xi_poly_line t) (eqv_refl _)) (eqv_refl _)
  have h1 : R.Eqv (RXi t) (-pT t * (Lz (wLine t)).re + -(R.ofQ 0 * (Lz (wLine t)).im) + R.ofQ (invSucc 1)) := hX.1
  refine R.eqv_trans h1 (R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) (lz_re_two t))
    (R.eqv_refl _)) (R.eqv_refl _)) ?_)
  exact RE.eqv [t, (Iw (wLine t)).re, (Lz (wLine t)).im]
    (e1 := .add (.add (.mul (.neg (.add (.const (invSucc 7)) (.mul (.const (invSucc 1)) (.mul (.var 0) (.var 0)))))
      (.add (.var 1) (.var 1))) (.neg (.mul (.const 0) (.var 2)))) (.const (invSucc 1)))
    (e2 := .add (.const (invSucc 1)) (.neg (.mul (.add (.const (invSucc 3)) (.mul (.var 0) (.var 0))) (.var 1))))
    fun v => by
      show Q.Eqv (-(invSucc 7 + invSucc 1 * (v 0 * v 0)) * (v 1 + v 1) + -(0 * v 2) + invSucc 1)
        (invSucc 1 + -((invSucc 3 + v 0 * v 0) * v 1))
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring

end C

end TDLean.PureReal
