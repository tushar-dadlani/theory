/-
  TDLean.Constructive.CxXiLocNZ -- **`Ξ` is locally non-vanishing, and a sign change of Hardy's `Z`
  gives an exact zero of `ζ` on the critical line**: after the chain of `Cx.chain_inv`, a last step of
  `Cx.xi_step` along the line (direction `i/2`, step small against the interval length) gives, in the
  middle half of every subinterval `[a', b'] ⊆ [a, b] ⊆ [−T, T]`, an explicit rational `t` with
  `|Ξ(t)| ≥ 1/(L+1)`, `L` explicit (`Cx.xiLocNZ`). With `Cx.zeta_line_zero` this removes the
  hypothesis: **if `Z(a)`, `Z(b)` have opposite signs, there is a real `t ∈ [a, b]` with
  `ζ(1/2 + it) = 0`** (`Cx.zeta_line_zero_uc`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiChain
import TDLean.Constructive.CxZetaLineZero
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The last step lands on the line -/

/-- `w₀ + k·(h·i/2) = 1/4 + i(t_c + kh)/2`. -/
theorem wline_step (tc h : Q) (k : Nat) :
    Eqv (wLine (R.ofQ tc) + kN k * (ofR (R.ofQ h) * dirU)) (wLine (R.ofQ (tc + mq k * h))) :=
  ⟨RE.eqv [] (e1 := .add (.const (invSucc 3)) (.add (.mul (.const (mq k)) (.add (.mul (.const h)
      (.add (.mul (.const (invSucc 1)) (.const 0)) (.neg (.mul (.const 0) (.const 1)))))
      (.neg (.mul (.const 0) (.add (.mul (.const (invSucc 1)) (.const 1)) (.mul (.const 0) (.const 0)))))))
      (.neg (.mul (.const 0) (.add (.mul (.const h) (.add (.mul (.const (invSucc 1)) (.const 1)) (.mul (.const 0) (.const 0))))
        (.mul (.const 0) (.add (.mul (.const (invSucc 1)) (.const 0)) (.neg (.mul (.const 0) (.const 1))))))))))
      (e2 := .const (invSucc 3)) fun v => by qrh2,
   RE.eqv [] (e1 := .add (.mul (.const (invSucc 1)) (.const tc)) (.add (.mul (.const (mq k)) (.add (.mul (.const h)
      (.add (.mul (.const (invSucc 1)) (.const 1)) (.mul (.const 0) (.const 0))))
      (.mul (.const 0) (.add (.mul (.const (invSucc 1)) (.const 0)) (.neg (.mul (.const 0) (.const 1)))))))
      (.mul (.const 0) (.add (.mul (.const h) (.add (.mul (.const (invSucc 1)) (.const 0)) (.neg (.mul (.const 0) (.const 1)))))
        (.neg (.mul (.const 0) (.add (.mul (.const (invSucc 1)) (.const 1)) (.mul (.const 0) (.const 0)))))))))
      (e2 := .mul (.const (invSucc 1)) (.const (tc + mq k * h))) fun v => by
        simp only [RE.ev]; generalize mq k = K'; unfold Q.Eqv invSucc
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
        push_cast; iring⟩

/-! ## The last step -/

theorem w0_ball {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (mq T))) : Ball (T + 3) (wLine (R.ofQ tc)) :=
  R.le_mq_up (wLine_ball hT) (by omega)

theorem zc10 (tc : Q) : Eqv (zc tc 10) (wLine (R.ofQ tc)) :=
  eqv_trans (add_respects (eqv_refl _) (⟨RE.eqv [] (e1 := .const (mq (10 - 10) * invSucc 7)) (e2 := .const 0)
    fun v => by qrh2, R.eqv_refl _⟩ : Eqv (ofR (R.ofQ (mq (10 - 10) * invSucc 7))) (ofR (R.ofQ 0))))
    (eqv_symm (cz_eqv _))

abbrev xK {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (mq T))) : Nat := (chPt hT 10).2
abbrev xX (T K L : Nat) : Nat := sD (T + 3) K * (2 * L + 2)
abbrev xN {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (mq T))) : Nat :=
  sN (T + 3) (wLine (R.ofQ tc)) (w0_ball hT) (xK hT)
abbrev xk {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (mq T))) (L : Nat) : Nat :=
  sKx (T + 3) (wLine (R.ofQ tc)) (w0_ball hT) (xK hT) dirU 1 (xX T (xK hT) L)
abbrev xHh {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (mq T))) (L : Nat) : Nat :=
  sHh (T + 3) (xK hT) (xN hT) (xX T (xK hT) L)

/-- **The point on the line**: `t_c + k/(Hh+1)`. -/
def xiPt0 {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (mq T))) (L : Nat) : Q :=
  tc + mq (xk hT L) * invSucc (xHh hT L)

/-- **Its level.** -/
def xiLev0 {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (mq T))) (L : Nat) : Nat :=
  sLev (T + 3) (wLine (R.ofQ tc)) (w0_ball hT) (xK hT) 1 (xX T (xK hT) L)

/-- **The last step**: `|Ξ(xiPt0)| ≥ 1/(xiLev0 + 1)` and `xiPt0 − t_c ≤ 1/(2L+2)`. -/
theorem xi_final {T : Nat} {tc : Q} (hT : R.Le (R.abs (R.ofQ tc)) (R.ofQ (mq T))) (L : Nat) :
    R.Le (R.ofQ (invSucc (xiLev0 hT L))) (R.abs (RXi (R.ofQ (xiPt0 hT L)))) ∧
      Q.Le (mq (xk hT L) * invSucc (xHh hT L)) (invSucc (2 * L + 1)) := by
  obtain ⟨hp0, hK⟩ := chain_inv hT 10 (Nat.le_refl _)
  have hp : R.Le (norm ((chPt hT 10).1 + -wLine (R.ofQ tc))) (R.ofQ (invSucc 3)) :=
    R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm (zc10 tc))))) hp0
  obtain ⟨hk, _, hv⟩ := xi_step (T + 3) (wLine (R.ofQ tc)) (w0_ball hT) hp hK dirU 1 (xX T (xK hT) L) norm_dirU axis_dirU
  refine ⟨?_, frac_leN ?_⟩
  · have e : Eqv (sPt (T + 3) (wLine (R.ofQ tc)) (w0_ball hT) (xK hT) dirU 1 (xX T (xK hT) L))
        (wLine (R.ofQ (xiPt0 hT L))) := wline_step tc _ _
    refine R.le_trans hv (R.le_of_eqv (R.eqv_trans (norm_respects (Xi_respects e))
      (R.eqv_trans (norm_respects (Xi_line _)) (norm_ofR _))))
  · -- `k(2L+2) ≤ D(2L+2) ≤ X ≤ Hh`
    have h1 : xk hT L * (2 * L + 1 + 1) ≤ sD (T + 3) (xK hT) * (2 * L + 2) := Nat.mul_le_mul_right _ hk
    exact Nat.le_succ_of_le (Nat.le_trans h1 (sHh_ge_X _ _ _ _))

/-! ## Local non-vanishing -/

theorem pos_den_le {x : Q} (h : Q.Lt 0 x) : Q.Le (invSucc x.den) x := by
  unfold Q.Lt at h; unfold Q.Le invSucc
  simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at h ⊢
  have h1 : 1 ≤ x.num := by push_cast at h; omega
  have key := Int.mul_le_mul_of_nonneg_right h1 (show (0 : Int) ≤ ((x.den + 1 : Nat) : Int) by omega)
  generalize x.num * ((x.den + 1 : Nat) : Int) = P at key ⊢
  push_cast at key ⊢; omega

/-- The side conditions. -/
abbrev xC (a b a' b' : Q) : Prop := Q.Le a a' ∧ Q.Le b' b ∧ Q.Lt 0 (b' + -a')

theorem quarter_split (a' b' : Q) :
    Q.Eqv ((b' + -a') * invSucc 3 + (b' + -a') * (mq 3 * invSucc 3)) (b' + -a') := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den]; push_cast; iring

theorem tc_bounds {a b a' b' : Q} (h : xC a b a' b') :
    Q.Le a (a' + (b' + -a') * invSucc 3) ∧ Q.Le (a' + (b' + -a') * invSucc 3) b := by
  obtain ⟨h1, h2, h3⟩ := h
  have hq := Q.le_of_lt (quarter_pos h3)
  refine ⟨Q.le_trans h1 (Q.le_trans (Q.le_of_eqv (e_a0 a')) (Q.add_le_add (Q.le_refl _) hq)), Q.le_trans ?_ h2⟩
  have hl : Q.Le ((b' + -a') * invSucc 3) (b' + -a') :=
    Q.le_trans (le_add_of_nonneg_right (Q.mul_nonneg (Q.le_of_lt h3) (Q.mul_nonneg (ofInt_nonneg 3) (invSucc_nonneg 3))))
      (Q.le_of_eqv (quarter_split a' b'))
  exact Q.le_trans (Q.add_le_add (Q.le_refl a') hl) (Q.le_of_eqv (e_ay a' b'))

theorem half_le_of {L : Nat} {l : Q} (h : Q.Le (invSucc L) l) : Q.Le (invSucc (2 * L + 1)) (l * invSucc 1) :=
  Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring :
    Q.Eqv (invSucc (2 * L + 1)) (invSucc L * invSucc 1))) (Q.le_of_le_of_eqv (Q.mul_le_mul_left' (invSucc_nonneg 1) h
      |> fun h' => Q.le_of_eqv_of_le (Q.mul_comm _ _) h') (Q.mul_comm _ _))

theorem hi_split (a' b' : Q) :
    Q.Eqv (a' + (b' + -a') * invSucc 3 + (b' + -a') * invSucc 1) (b' + -((b' + -a') * invSucc 3)) := by
  unfold Q.Eqv invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den]; push_cast; iring

/-- **`Ξ` is locally non-vanishing on `[a, b] ⊆ [−T, T]`**, with explicit points and levels. -/
def xiLocNZ {T : Nat} {a b : Q} (hTa : Q.Le (-(mq T)) a) (hTb : Q.Le b (mq T)) : LocNZ RXi a b where
  pt a' b' := if h : xC a b a' b' then xiPt0 (absQ_le' hTa hTb (tc_bounds h).1 (tc_bounds h).2) (b' + -a').den else a'
  lev a' b' := if h : xC a b a' b' then xiLev0 (absQ_le' hTa hTb (tc_bounds h).1 (tc_bounds h).2) (b' + -a').den else 0
  lo a' b' h1 h2 h3 := by
    rw [dif_pos ⟨h1, h2, h3⟩]
    exact le_add_of_nonneg_right (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  hi a' b' h1 h2 h3 := by
    rw [dif_pos ⟨h1, h2, h3⟩]
    have hT := absQ_le' hTa hTb (tc_bounds (a := a) (b := b) ⟨h1, h2, h3⟩).1 (tc_bounds (a := a) (b := b) ⟨h1, h2, h3⟩).2
    have hk := (xi_final hT (b' + -a').den).2
    refine Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.le_trans hk (half_le_of (pos_den_le h3)))) (Q.le_of_eqv (hi_split a' b'))
  apart a' b' h1 h2 h3 := by
    rw [dif_pos ⟨h1, h2, h3⟩, dif_pos ⟨h1, h2, h3⟩]
    exact (xi_final _ _).1

/-- The same for `−Ξ`. -/
def xiLocNZ' {T : Nat} {a b : Q} (hTa : Q.Le (-(mq T)) a) (hTb : Q.Le b (mq T)) : LocNZ (fun t => -RXi t) a b where
  pt := (xiLocNZ hTa hTb).pt
  lev := (xiLocNZ hTa hTb).lev
  lo := (xiLocNZ hTa hTb).lo
  hi := (xiLocNZ hTa hTb).hi
  apart a' b' h1 h2 h3 := R.le_of_le_of_eqv ((xiLocNZ hTa hTb).apart a' b' h1 h2 h3) (R.eqv_symm (R.abs_neg_eqv _))

/-! ## Exact zeros on the critical line -/

/-- **A sign change of Hardy's `Z` gives an exact zero of `ζ` on the critical line**: for
`[a, b] ⊆ [−T, T]` with `Z(a) ≥ 0 ≥ Z(b)` there is a real `t ∈ [a, b]` (computed by bisection) with
`Ξ(t) = 0` and `ζ(1/2 + it) = 0`. No further hypotheses. -/
theorem zeta_line_zero_uc {T L : Nat} {a b : Q} (hab : Q.Lt 0 (b + -a)) (hTa : Q.Le (-(mq T)) a)
    (hTb : Q.Le b (mq T)) (hL : Q.Le (b + -a) (mq (L + 1)))
    (hZa : R.Le (R.ofQ 0) (HZ (R.ofQ a))) (hZb : R.Le (HZ (R.ofQ b)) (R.ofQ 0)) :
    R.Eqv (RXi (zZero hab hZa hZb (xiLocNZ hTa hTb) hL)) (R.ofQ 0) ∧
      Eqv (zLine (zZero hab hZa hZb (xiLocNZ hTa hTb) hL)) (ofR (R.ofQ 0)) ∧
      R.Le (R.ofQ a) (zZero hab hZa hZb (xiLocNZ hTa hTb) hL) ∧ R.Le (zZero hab hZa hZb (xiLocNZ hTa hTb) hL) (R.ofQ b) :=
  zeta_line_zero hab hTa hTb hL hZa hZb (xiLocNZ hTa hTb)

/-- **The same for `Z(a) ≤ 0 ≤ Z(b)`.** -/
theorem zeta_line_zero_uc' {T L : Nat} {a b : Q} (hab : Q.Lt 0 (b + -a)) (hTa : Q.Le (-(mq T)) a)
    (hTb : Q.Le b (mq T)) (hL : Q.Le (b + -a) (mq (L + 1)))
    (hZa : R.Le (HZ (R.ofQ a)) (R.ofQ 0)) (hZb : R.Le (R.ofQ 0) (HZ (R.ofQ b))) :
    R.Eqv (RXi (zZero' hab hZa hZb (xiLocNZ' hTa hTb) hL)) (R.ofQ 0) ∧
      Eqv (zLine (zZero' hab hZa hZb (xiLocNZ' hTa hTb) hL)) (ofR (R.ofQ 0)) ∧
      R.Le (R.ofQ a) (zZero' hab hZa hZb (xiLocNZ' hTa hTb) hL) ∧ R.Le (zZero' hab hZa hZb (xiLocNZ' hTa hTb) hL) (R.ofQ b) :=
  zeta_line_zero' hab hTa hTb hL hZa hZb (xiLocNZ' hTa hTb)

end Cx

end TDLean.Constructive
