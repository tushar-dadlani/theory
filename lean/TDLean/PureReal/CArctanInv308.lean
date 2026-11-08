/-
  TDLean.PureReal.CArctanInv308 -- **H183: `arctan (tan y) = y`, with no axioms at all** (the parts of
  `TDLean.Constructive.ArctanInv` the height-308 chain uses).

  * **`|sin q| ≥ |q|/3`** at rational `q ∈ [−2, 2]` (`R.abs_sin_ofQ_ge`), from `sin q ≥ q − q³/6`;
  * **`sin e = 0`, `|e| ≤ 2` give `e = 0`** (`R.eqv_zero_of_sin`), by comparing `e` with the clamped readings
    `clampK 2 (eₙ)` (`R.nearK`) and the Lipschitz bound of `sin`;
  * **`sin d = 0`, `cos d ≥ 0`, `|d| ≤ 4` give `d = 0`** (`R.eqv_zero_of_sin_cos`), through `e = d/2`;
  * `tan y = sin y / cos y` (`R.tan`, `R.tan_mul_cos`) and **`arctan (tan y) = y`** for `cos y > 0`, `|y| ≤ 2`
    (`R.arctan_tan`).
  The constructive proof's Lipschitz constant `Cbd 4` becomes `1` (`R.sin_lip1`).

  Guards: `TDLean/Audit/PureRealWave223.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CArctanInv
import TDLean.PureReal.TrigBox
import TDLean.PureReal.RotAdd
import TDLean.PureReal.CDirichlet
import TDLean.PureReal.Rotation
import TDLean.PureReal.CUC

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Clamped readings -/

theorem Q.clampK_close {K : Nat} {c e : Q} (he : Q.Le 0 e) (h1 : Q.Le (-(qn K)) (c + e)) (h2 : Q.Le c (qn K + e)) :
    Q.Le (Q.abs (Q.clampK K c - c)) e := by
  unfold Q.clampK Q.min
  cases Q.decLe c (qn K) with
  | isTrue _ =>
    show Q.Le (Q.abs (Q.max c (-(qn K)) - c)) e
    unfold Q.max
    cases Q.decLe (-(qn K)) c with
    | isTrue _ => exact Q.abs_sub_self_le he
    | isFalse hn => exact Q.abs_sub_le_of h1 (Q.le_trans (Q.le_of_not_le hn) (Q.le_add_of_nonneg_right he))
  | isFalse hc =>
    show Q.Le (Q.abs (Q.max (qn K) (-(qn K)) - c)) e
    unfold Q.max
    cases Q.decLe (-(qn K)) (qn K) with
    | isTrue _ => exact Q.abs_sub_le_of (Q.le_trans (Q.le_of_not_le hc) (Q.le_add_of_nonneg_right he)) h2
    | isFalse hn => exact absurd (Q.neg_qn_le K) hn

theorem Q.neg_swap {a c e : Q} (h : Q.Le (-a) (c + e)) : Q.Le (-c) (a + e) :=
  Q.le_of_eqv_of_le (show Q.Eqv (-a + (a + -c)) (-c) by pring)
    (Q.le_of_le_of_eqv (Q.add_le_add h (Q.le_refl (a + -c))) (show Q.Eqv (c + e + (a + -c)) (a + e) by pring))

theorem R.nearK {t : R} {K : Nat} (h : R.Le (R.abs t) (R.ofQ (qn K))) (n : Nat) :
    R.Le (R.abs (t + -R.ofQ (Q.clampK K (t.seq n)))) (R.ofQ (invSucc n + (invSucc n + invSucc n))) := by
  have hn : Q.Le (Q.abs (t.seq n)) (qn K + (invSucc n + invSucc n)) := h n
  have c := Q.clampK_close (Q.two_inv_nonneg n)
    (Q.neg_swap (Q.le_trans (Q.le_of_le_of_eqv (Q.le_abs_self _) (Q.abs_neg (t.seq n))) hn))
    (Q.le_trans (Q.le_abs_self _) hn)
  refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [t] (e1 := .add (.var 0) (.neg (.const (Q.clampK K (t.seq n)))))
    (e2 := .add (.add (.var 0) (.neg (.const (t.seq n)))) (.const (t.seq n + -Q.clampK K (t.seq n)))) fun v => by
      show Q.Eqv (v 0 + -Q.clampK K (t.seq n)) (v 0 + -t.seq n + (t.seq n + -Q.clampK K (t.seq n)))
      generalize v 0 = a; generalize t.seq n = b; generalize Q.clampK K (t.seq n) = d; pring)) ?_
  refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.abs_sub_reading t n)
    (R.abs_ofQ_le (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) c))) (R.le_of_eqv R.ofQ_add))

/-! ### The zeros of `sin` near `0` -/

theorem R.sin_ofQ_ge_third_mul {q : Q} (h0 : Q.Le 0 q) (h2 : Q.Le q 2) :
    R.Le (R.ofQ (q * invSucc 2)) (R.abs (R.sin (R.ofQ q))) := by
  have hc : Q.Le (q * q) (qn 4) := Q.le_of_le_of_eqv (Q.mul_le_mul h0 h2 h0 h2) (by decide)
  have h4 : Q.Le 0 (qn 4 + -(q * q)) :=
    Q.le_of_eqv_of_le (show Q.Eqv (q * q + -(q * q)) 0 by pring) (Q.add_le_add hc (Q.le_refl _))
  have H : Q.Le (q * invSucc 2) (q - tm q 3) :=
    Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (Q.mul_nonneg (Q.mul_nonneg h0 h4) (Q.invSucc_nonneg 5)))
      (show Q.Eqv (q * invSucc 2 + q * (qn 4 + -(q * q)) * invSucc 5) (q - 1 * q * invSucc 0 * q * invSucc 1 * q * invSucc 2) by pring)
  exact R.le_trans (R.ofQ_le H) (R.le_trans (R.sin_ge_cubic h0 h2) (R.le_abs_self' _))

theorem Q.nonneg_neg_of_le {q : Q} (h : Q.Le q 0) : Q.Le 0 (-q) :=
  Q.le_of_eqv_of_le (show Q.Eqv (q + -q) 0 by pring) (Q.le_of_le_of_eqv (Q.add_le_add h (Q.le_refl (-q))) (show Q.Eqv (0 + -q) (-q) by pring))

/-- **`|sin q| ≥ |q|/3`** at rational `q ∈ [−2, 2]`. -/
theorem R.abs_sin_ofQ_ge {q : Q} (hq : Q.Le (Q.abs q) (qn 2)) :
    R.Le (R.ofQ (Q.abs q * invSucc 2)) (R.abs (R.sin (R.ofQ q))) := by
  have hq2 : Q.Le (Q.abs q) 2 := Q.le_trans hq (by decide)
  cases Q.decLe 0 q with
  | isTrue h =>
    exact R.le_of_eqv_of_le (R.ofQ_eqv (Q.mul_respects (Q.abs_of_nonneg h) (Q.eqv_refl' _)))
      (R.sin_ofQ_ge_third_mul h (Q.le_trans (Q.le_abs_self q) hq2))
  | isFalse h =>
    have hn := Q.nonneg_neg_of_le (Q.le_of_not_le h)
    have k := R.sin_ofQ_ge_third_mul hn (Q.le_trans (Q.le_abs_self _) (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_neg q)) hq2))
    refine R.le_of_eqv_of_le (R.ofQ_eqv (Q.mul_respects (Q.eqv_trans' (Q.eqv_symm' (Q.abs_neg q)) (Q.abs_of_nonneg hn))
      (Q.eqv_refl' _))) (R.le_of_le_of_eqv k ?_)
    exact R.eqv_trans (R.abs_respects (R.eqv_trans (R.sin_respects (RE.eqv [] (e1 := .const (-q)) (e2 := .neg (.const q))
      fun _ => Q.eqv_refl' _)) (R.sin_neg _))) (R.abs_neg_eqv _)

/-- **`sin e = 0` and `|e| ≤ 2` give `e = 0`.** -/
theorem R.eqv_zero_of_sin {e : R} (he : R.Le (R.abs e) (R.ofQ (qn 2))) (hs : R.Eqv (R.sin e) (R.ofQ 0)) :
    R.Eqv e (R.ofQ 0) := by
  refine R.eqv_zero_of_abs_le (R.le_of_le_add_small (c := 12) fun n => ?_)
  have hq := Q.abs_clampK_le 2 (e.seq n)
  have near := R.nearK he n
  have lip := R.sin_lip1 (M := 2) (by decide) he (R.abs_ofQ_le hq)
  have lo := R.abs_sin_ofQ_ge hq
  generalize Q.clampK 2 (e.seq n) = q at hq near lip lo
  have E : R.Eqv (R.sin (R.ofQ q)) (R.sin (R.ofQ q) + -R.sin e) :=
    R.eqv_trans (RE.eqv [R.sin (R.ofQ q)] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by
      show Q.Eqv (v 0) (v 0 + -0); generalize v 0 = a; pring)
      (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm hs)))
  have hse : R.Le (R.abs (R.sin (R.ofQ q))) (R.ofQ (invSucc n + (invSucc n + invSucc n))) :=
    R.le_trans (R.le_of_eqv (R.abs_respects E)) (R.le_trans lip (R.le_trans (R.le_of_eqv (R.eqv_trans
      (RE.eqv [R.abs (R.ofQ q + -e)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
        show Q.Eqv (1 * v 0) (v 0); generalize v 0 = a; pring)
      (C.R.abs_sub_comm' e (R.ofQ q)))) near))
  have hq3 : R.Le (R.ofQ (Q.abs q)) (R.ofQ (qn 3) * R.ofQ (invSucc n + (invSucc n + invSucc n))) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (show Q.Eqv (Q.abs q) (qn 3 * (Q.abs q * invSucc 2)) by
      generalize Q.abs q = a; pring)) (R.eqv_symm (R.ofQ_mulE _ _))))
      (R.mul_le_mul_ofQ (Q.ofNat_nonneg 3) (R.le_trans lo hse))
  refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [e] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.const q))) (.const q))
    fun v => by show Q.Eqv (v 0) (v 0 + -q + q); generalize v 0 = a; pring)))
    (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add near (R.le_trans (R.abs_ofQ_le (Q.le_refl _)) hq3)) ?_))
  exact R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc n + (invSucc n + invSucc n)))
    (.mul (.const (qn 3)) (.const (invSucc n + (invSucc n + invSucc n)))))
    (e2 := .add (.const 0) (.const (qn 12 * invSucc n))) fun _ => by
      show Q.Eqv (invSucc n + (invSucc n + invSucc n) + qn 3 * (invSucc n + (invSucc n + invSucc n))) (0 + qn 12 * invSucc n)
      generalize invSucc n = i; pring)

/-- `sin (e + e) = 2 sin e cos e` as `sin e cos e + cos e sin e`, and `cos (e + e) = cos² e − sin² e`. -/
theorem R.sin_cos_ofQ_half (d : R) : R.Eqv d (R.ofQ (invSucc 1) * d + R.ofQ (invSucc 1) * d) :=
  RE.eqv [d] (e1 := .var 0) (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0))) fun v => by
    show Q.Eqv (v 0) (invSucc 1 * v 0 + invSucc 1 * v 0); generalize v 0 = a; pring

/-- **`sin d = 0`, `cos d ≥ 0` and `|d| ≤ 4` give `d = 0`**, through `e = d/2`. -/
theorem R.eqv_zero_of_sin_cos {d : R} (hd : R.Le (R.abs d) (R.ofQ (qn 4))) (hs : R.Eqv (R.sin d) (R.ofQ 0))
    (hc : R.Le (R.ofQ 0) (R.cos d)) : R.Eqv d (R.ofQ 0) := by
  have de := R.sin_cos_ofQ_half d
  have he : R.Le (R.abs (R.ofQ (invSucc 1) * d)) (R.ofQ (qn 2)) :=
    R.le_trans (R.abs_ofQ_mul_le (Q.invSucc_nonneg 1) hd) (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _)
      (R.ofQ_eqv (show Q.Eqv (invSucc 1 * qn 4) (qn 2) by pring))))
  have s2 := R.eqv_trans (R.eqv_symm (R.sin_add _ _)) (R.eqv_trans (R.eqv_symm (R.sin_respects de)) hs)
  have c2 := R.le_of_le_of_eqv hc (R.eqv_trans (R.cos_respects de) (R.cos_add _ _))
  have pyth := R.cos_sq_add_sin_sq (R.ofQ (invSucc 1) * d)
  generalize R.ofQ (invSucc 1) * d = e at de he s2 c2 pyth
  generalize hS : R.sin e = s at s2 c2 pyth
  generalize hC : R.cos e = c at s2 c2 pyth
  have sc0 : R.Eqv (s * c) (R.ofQ 0) :=
    R.eqv_trans (RE.eqv [s, c] (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.const (invSucc 1)) (.add (.mul (.var 0) (.var 1))
      (.mul (.var 1) (.var 0)))) fun v => by
        show Q.Eqv (v 0 * v 1) (invSucc 1 * (v 0 * v 1 + v 1 * v 0)); generalize v 0 = a; generalize v 1 = b; pring)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) s2) (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const 0)) (e2 := .const 0)
        fun _ => by show Q.Eqv (invSucc 1 * 0) 0; pring))
  -- `c² ≥ 1/2 ≥ 1/4`
  have cc : R.Le (R.ofQ (invSucc 1 * invSucc 1)) (R.abs c * R.abs c) := by
    have k := R.mul_le_mul_ofQ (Q.invSucc_nonneg 1) (R.add_le_add c2 (R.le_of_eqv (R.eqv_symm pyth)))
    refine R.le_trans (R.ofQ_le (show Q.Le (invSucc 1 * invSucc 1) (invSucc 1 * (0 + 1)) by decide)) (R.le_trans
      (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1 * (0 + 1))) (e2 := .mul (.const (invSucc 1)) (.add (.const 0) (.const 1)))
        fun _ => Q.eqv_refl' _)) (R.le_trans k (R.le_of_eqv ?_)))
    refine R.eqv_trans (RE.eqv [s, c] (e1 := .mul (.const (invSucc 1)) (.add (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 0) (.var 0))))
      (.add (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0))))) (e2 := .mul (.var 1) (.var 1)) fun v => by
        show Q.Eqv (invSucc 1 * ((v 1 * v 1 + -(v 0 * v 0)) + (v 1 * v 1 + v 0 * v 0))) (v 1 * v 1)
        generalize v 0 = a; generalize v 1 = b; pring)
      (R.eqv_trans (R.eqv_symm (R.abs_of_nonneg' (R.mul_self_nonneg c))) (R.abs_mul_eqv c c))
  have hce := R.ge_of_sq (R.abs_nonneg _) cc
  -- `|s|/2 ≤ |c| |s| = |s c| = 0`
  have p := R.mul_le_mul_right_r hce (R.abs_nonneg s)
  have z : R.Eqv (R.abs c * R.abs s) (R.ofQ 0) :=
    R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.eqv_trans (R.abs_respects (R.eqv_trans (R.mul_comm _ _) sc0)) R.abs_zero_eqv)
  have s0 : R.Le (R.abs s) (R.ofQ 0) :=
    R.le_of_eqv_of_le (RE.eqv [R.abs s] (e1 := .var 0) (e2 := .mul (.const 2) (.mul (.const (invSucc 1)) (.var 0))) fun v => by
        show Q.Eqv (v 0) (2 * (invSucc 1 * v 0)); generalize v 0 = a; pring)
      (R.le_of_le_of_eqv (R.mul_le_mul_ofQ (by decide) (R.le_of_le_of_eqv p z))
        (RE.eqv [] (e1 := .mul (.const 2) (.const 0)) (e2 := .const 0) fun _ => by show Q.Eqv (2 * 0) 0; pring))
  have e0 := R.eqv_zero_of_sin he (hS ▸ R.eqv_zero_of_abs_le s0)
  exact R.eqv_trans de (R.eqv_trans (R.add_respects e0 e0) (RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0)
    fun _ => by show Q.Eqv (0 + 0) 0; pring))

/-! ### `arctan (tan y) = y` -/

/-- `tan y = sin y / cos y`, for `cos y > 0`. -/
def R.tan (y : R) (hc : R.PosBound (R.cos y)) : R := R.sin y * R.inv (R.cos y) hc

theorem R.tan_mul_cos (y : R) (hc : R.PosBound (R.cos y)) : R.Eqv (R.tan y hc * R.cos y) (R.sin y) :=
  R.eqv_trans (R.mul_comm _ _) (R.mul_div_cancel hc (R.sin y))

theorem R.sin_sub (a y : R) : R.Eqv (R.sin (a + -y)) (R.sin a * R.cos y + -(R.cos a * R.sin y)) :=
  R.eqv_trans (R.sin_add a (-y)) (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.cos_neg y))
    (R.mul_respects (R.eqv_refl _) (R.sin_neg y))) (RE.eqv [R.sin a, R.cos y, R.cos a, R.sin y]
      (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.neg (.var 3))))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 2) (.var 3)))) fun v => by
        show Q.Eqv (v 0 * v 1 + v 2 * -v 3) (v 0 * v 1 + -(v 2 * v 3))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring))

theorem R.cos_sub (a y : R) : R.Eqv (R.cos (a + -y)) (R.cos a * R.cos y + R.sin a * R.sin y) :=
  R.eqv_trans (R.cos_add a (-y)) (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.cos_neg y))
    (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.sin_neg y)))) (RE.eqv [R.cos a, R.cos y, R.sin a, R.sin y]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 2) (.neg (.var 3)))))
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) fun v => by
        show Q.Eqv (v 0 * v 1 + -(v 2 * -v 3)) (v 0 * v 1 + v 2 * v 3)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring))

/-- **`arctan (tan y) = y`** for `cos y > 0` and `|y| ≤ 2`. -/
theorem R.arctan_tan {y : R} (hy : R.Le (R.abs y) (R.ofQ (qn 2))) (hc : R.PosBound (R.cos y)) :
    R.Eqv (R.arctan (R.tan y hc)) y := by
  have hts := R.tan_mul_cos y hc
  have sa := R.sin_arctan (R.tan y hc)
  have ca0 := R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) (R.cos_arctan_ge (R.tan y hc))
  have cy0 := hc.nonneg
  have ha := R.abs_arctan_le_piHalf (R.tan y hc)
  have sd := R.sin_sub (R.arctan (R.tan y hc)) y
  have cd := R.cos_sub (R.arctan (R.tan y hc)) y
  generalize R.arctan (R.tan y hc) = a at sa ca0 ha sd cd ⊢
  generalize R.tan y hc = t at hts sa
  generalize R.sin a = sa' at sa sd cd
  generalize R.cos a = ca at sa ca0 sd cd
  generalize R.sin y = sy at hts sd cd
  generalize R.cos y = cy at hts cy0 sd cd
  have s0 : R.Eqv (R.sin (a + -y)) (R.ofQ 0) := by
    refine R.eqv_trans sd (R.eqv_trans (R.add_respects (R.mul_respects sa (R.eqv_refl _))
      (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm hts)))) ?_)
    exact RE.eqv [t, ca, cy] (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.neg (.mul (.var 1) (.mul (.var 0) (.var 2)))))
      (e2 := .const 0) fun v => by
        show Q.Eqv (v 0 * v 1 * v 2 + -(v 1 * (v 0 * v 2))) 0
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring
  have c0 : R.Le (R.ofQ 0) (R.cos (a + -y)) := by
    refine R.le_of_le_of_eqv (R.mul_nonneg (R.mul_nonneg ca0 cy0)
      (R.le_trans (R.ofQ_le (by decide : Q.Le 0 1)) (R.le_of_eqv_of_le
        (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 1) (.const 0)) fun _ => by show Q.Eqv 1 (1 + 0); pring)
        (R.add_le_add (R.le_refl _) (R.mul_self_nonneg t))))) (R.eqv_symm ?_)
    refine R.eqv_trans cd (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects sa (R.eqv_symm hts))) ?_)
    exact RE.eqv [t, ca, cy] (e1 := .add (.mul (.var 1) (.var 2)) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))))
      (e2 := .mul (.mul (.var 1) (.var 2)) (.add (.const 1) (.mul (.var 0) (.var 0)))) fun v => by
        show Q.Eqv (v 1 * v 2 + v 0 * v 1 * (v 0 * v 2)) (v 1 * v 2 * (1 + v 0 * v 0))
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; pring
  have hd : R.Le (R.abs (a + -y)) (R.ofQ (qn 4)) :=
    R.abs_add_mq (M := 2) (R.le_trans ha (R.le_trans R.piHalf_le_two (R.ofQ_le (by decide)))) (R.abs_neg_mq hy)
  have d0 := R.eqv_zero_of_sin_cos hd s0 c0
  exact R.eqv_trans (RE.eqv [a, y] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by
      show Q.Eqv (v 0) (v 0 + -v 1 + v 1); generalize v 0 = a; generalize v 1 = b; pring)
    (R.eqv_trans (R.add_respects d0 (R.eqv_refl _)) (RE.eqv [y] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
      show Q.Eqv (0 + v 0) (v 0); generalize v 0 = a; pring))

end TDLean.PureReal
