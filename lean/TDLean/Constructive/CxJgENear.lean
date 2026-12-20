/-
  TDLean.Constructive.CxJgENear -- **W1092: `E_M(t) ≥ 0` near `t = 0` from a third-derivative certificate** (move 15, P4).

  With `G_j(t) = ∂ᵗʲ E_M(t)` (the formal derivatives `Cx.jeGDn j Cx.jeE`) the generic Taylor bound `Cx.je_taylor`
  (CxJgEDer) at `x = 0`, `r = 2` gives `E(t) ≥ E(0) + E′(0)t + E″(0)t²/2 + μt³/6` once `E‴ ≥ μ = 1/4` on `[0, 1/16]`.
  At `t = 0` only the entries with `s = 0` survive (`Cx.jz_G0`):
  `E(0) = P P′`, `E′(0) = 2P′²`, `E″(0) = 5P′P″ − P P‴` (`P^{(k)} = P_M^{(k)}(0) = Cx.jdP k M 0 = P̂_M^{(k)}(0)`).
  With `x = P′(0) ≥ 0` (`Cx.jdP1_zero_nonneg`, from `Cx.jn0_P1_nonneg`), `|P‴(0)| ≤ Z_M` and `6Z_M³ ≤ x`
  (`Cx.jn0_P3_abs`, `Cx.jn0_xZ`, CxJgENear0) the cubic is a sum of eight nonnegative terms (`Cx.jz_core`), the last
  one `(t − 2Z)²(t + Z)/24`.

  * **`Cx.je_near`**: for `M ≥ 3`, given `P(0) ∈ [1/5, 1/4]`, `|P″(0)| ≤ 2` and `E‴ ≥ 1/4` on `[0, 1/16]` (a separate
    certificate), `E_M(t) ≥ 0` on `[0, 1/16]`.

  The Turán inequalities for the Taylor coefficients of `Ξ` are an unconditional family in the literature
  (Csordas–Norfolk–Varga 1986); they do not bear on RH, which is open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgENear0
import TDLean.Constructive.CxJgEDer

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "joqrN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
    invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; (try iring)))


/-! ## Quadratic forms at `t = 0` -/

/-- `Σ_{s = 0} c·P_i P_j` (the value of a form at `t = 0`). -/
def jz_ev0 (P : Nat → R) : JeQ → R
  | [] => R.ofQ 0
  | (c, 0, i, j) :: L => R.ofQ c * (P i * P j) + jz_ev0 P L
  | (_, _ + 1, _, _) :: L => jz_ev0 P L

theorem jz_e0_alg (c a : R) : R.Eqv (c * (R.ofQ 1 * a)) (c * a) :=
  RE.eqv [c, a] (e1 := .mul (.var 0) (.mul (.const 1) (.var 1))) (e2 := .mul (.var 0) (.var 1)) fun v => by joqr

theorem jz_es_alg (c w a b : R) : R.Eqv (c * ((w * R.ofQ 0) * a) + b) b :=
  RE.eqv [c, w, a, b] (e1 := .add (.mul (.var 0) (.mul (.mul (.var 1) (.const 0)) (.var 2))) (.var 3)) (e2 := .var 3)
    fun v => by joqr

theorem jz_G0 (M : Nat) : ∀ L : JeQ, R.Eqv (jeG M (R.ofQ 0) L) (jz_ev0 (fun i => jdP i M (R.ofQ 0)) L)
  | [] => R.eqv_refl _
  | (_, 0, _, _) :: L => R.add_respects (jz_e0_alg _ _) (jz_G0 M L)
  | (_, _ + 1, _, _) :: L => R.eqv_trans (jz_es_alg _ _ _ _) (jz_G0 M L)

theorem jz_E0 (P : Nat → R) : R.Eqv (jz_ev0 P jeE) (P 0 * P 1) :=
  RE.eqv [P 0, P 1, P 2, P 3] (e1 := .add (.mul (.const (1)) (.mul (.var 0) (.var 1))) (.const 0))
    (e2 := .mul (.var 0) (.var 1)) fun v => by joqr

theorem jz_E1 (P : Nat → R) : R.Eqv (jz_ev0 P (jeGDn 1 jeE)) (R.ofQ (mq 2) * (P 1 * P 1)) :=
  RE.eqv [P 0, P 1, P 2, P 3]
    (e1 := .add (.mul (.const (1)) (.mul (.var 1) (.var 1))) (.add (.mul (.const (1)) (.mul (.var 0) (.var 2))) (.add (.mul (.const (1 * mq (0 + 1))) (.mul (.var 1) (.var 1))) (.add (.mul (.const (-1 * mq (0 + 1))) (.mul (.var 0) (.var 2))) (.const 0)))))
    (e2 := .mul (.const (mq 2)) (.mul (.var 1) (.var 1))) fun v => by joqr

theorem jz_E2 (P : Nat → R) :
    R.Eqv (jz_ev0 P (jeGDn 2 jeE)) (R.ofQ (mq 5) * (P 1 * P 2) + -(P 0 * P 3)) :=
  RE.eqv [P 0, P 1, P 2, P 3]
    (e1 := .add (.mul (.const (1)) (.mul (.var 2) (.var 1))) (.add (.mul (.const (1)) (.mul (.var 1) (.var 2))) (.add (.mul (.const (1)) (.mul (.var 1) (.var 2))) (.add (.mul (.const (1)) (.mul (.var 0) (.var 3))) (.add (.mul (.const (1 * mq (0 + 1))) (.mul (.var 2) (.var 1))) (.add (.mul (.const (1 * mq (0 + 1))) (.mul (.var 1) (.var 2))) (.add (.mul (.const (1 * mq (0 + 1))) (.mul (.var 2) (.var 1))) (.add (.mul (.const (1 * mq (0 + 1))) (.mul (.var 1) (.var 2))) (.add (.mul (.const (-1 * mq (0 + 1))) (.mul (.var 1) (.var 2))) (.add (.mul (.const (-1 * mq (0 + 1))) (.mul (.var 0) (.var 3))) (.add (.mul (.const (-1 * mq (0 + 1))) (.mul (.var 1) (.var 2))) (.add (.mul (.const (-1 * mq (0 + 1))) (.mul (.var 0) (.var 3))) (.const 0)))))))))))))
    (e2 := .add (.mul (.const (mq 5)) (.mul (.var 1) (.var 2))) (.neg (.mul (.var 0) (.var 3)))) fun v => by joqr

/-! ## `P_M^{(k)}(0) = P̂_M^{(k)}(0)` -/

theorem jz_hat0 (k M : Nat) : R.Eqv (jdP k M (R.ofQ 0)) (jeQh k (R.ofQ 0) M) := by
  refine R.eqv_trans (jdP_hat k M (R.ofQ 0)) (R.eqv_trans (R.mul_respects (R.eqv_trans (R.exp_respects
    (RE.eqv [] (e1 := .mul (.const (invSucc 3)) (.const 0)) (e2 := .const 0) fun v => by joqr)) R.exp_zero)
    (R.eqv_refl _)) ?_)
  exact RE.eqv [jeQh k (R.ofQ 0) M] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by joqr

/-- **`P_M′(0) ≥ 0`** for every `M` (`Φ̃′(0) = 0`, `Cx.jo_id_c1`, and the sign of the tail). -/
theorem jdP1_zero_nonneg (M : Nat) : R.Le (R.ofQ 0) (jdP 1 M (R.ofQ 0)) :=
  R.le_of_le_of_eqv (jn0_P1_nonneg M) (R.eqv_symm (jz_hat0 1 M))

/-! ## The cubic lower bound -/

/-- The Taylor sum `Σ_{j≤2} g_j t^j/j! − L t³/3!` at `x = 0`, `L = −1/4`. -/
theorem jz_shape (g0 g1 g2 L t i0 i1 i2 i3 : R) (h0 : R.Eqv i0 (R.ofQ 1)) (h1 : R.Eqv i1 (R.ofQ 1))
    (h2 : R.Eqv i2 (R.ofQ (invSucc 1))) (h3 : R.Eqv i3 (R.ofQ (invSucc 5))) (hL : R.Eqv L (R.ofQ (-(invSucc 3)))) :
    R.Eqv (g0 * (R.pw (t + -R.ofQ 0) 0 * i0) + g1 * (R.pw (t + -R.ofQ 0) 1 * i1) + g2 * (R.pw (t + -R.ofQ 0) 2 * i2)
        + -(L * (R.pw (t + -R.ofQ 0) 3 * i3)))
      (g0 + g1 * t + g2 * (t * t * R.ofQ (invSucc 1)) + R.ofQ (invSucc 23) * (t * t * t)) := by
  refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects
    (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) h0))
    (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) h1)))
    (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) h2)))
    (R.neg_respects (R.mul_respects hL (R.mul_respects (R.eqv_refl _) h3)))) ?_
  exact RE.eqv [g0, g1, g2, t]
    (e1 := .add (.add (.add (.mul (.var 0) (.mul (.const 1) (.const 1)))
      (.mul (.var 1) (.mul (.mul (.const 1) (.add (.var 3) (.neg (.const 0)))) (.const 1))))
      (.mul (.var 2) (.mul (.mul (.mul (.const 1) (.add (.var 3) (.neg (.const 0)))) (.add (.var 3) (.neg (.const 0))))
        (.const (invSucc 1)))))
      (.neg (.mul (.const (-(invSucc 3))) (.mul (.mul (.mul (.mul (.const 1) (.add (.var 3) (.neg (.const 0))))
        (.add (.var 3) (.neg (.const 0)))) (.add (.var 3) (.neg (.const 0)))) (.const (invSucc 5))))))
    (e2 := .add (.add (.add (.var 0) (.mul (.var 1) (.var 3))) (.mul (.var 2) (.mul (.mul (.var 3) (.var 3)) (.const (invSucc 1)))))
      (.mul (.const (invSucc 23)) (.mul (.mul (.var 3) (.var 3)) (.var 3)))) fun v => by joqr

theorem jz_nn_add {a b : R} (ha : R.Le (R.ofQ 0) a) (hb : R.Le (R.ofQ 0) b) : R.Le (R.ofQ 0) (a + b) :=
  R.le_of_eqv_of_le jz_zero_add0 (R.add_le_add ha hb)

theorem jz_nn_q {q : Q} (h : Q.Le 0 q) : R.Le (R.ofQ 0) (R.ofQ q) := R.ofQ_le h

/-- **The cubic is nonnegative** (eight nonnegative terms). -/
theorem jz_core (P0 x P2 P3 Z t : R) (hx : R.Le (R.ofQ 0) x)
    (hP0l : R.Le (R.ofQ (invSucc 4)) P0) (hP0u : R.Le P0 (R.ofQ (invSucc 3)))
    (hP2 : R.Le (R.abs P2) (R.ofQ (mq 2))) (hP3 : R.Le (R.abs P3) Z)
    (hxZ : R.Le (R.ofQ (mq 6) * (Z * (Z * Z))) x) (ht0 : R.Le (R.ofQ 0) t) (ht1 : R.Le t (R.ofQ (invSucc 15))) :
    R.Le (R.ofQ 0) (P0 * x + R.ofQ (mq 2) * (x * x) * t + (R.ofQ (mq 5) * (x * P2) + -(P0 * P3)) * (t * t * R.ofQ (invSucc 1))
      + R.ofQ (invSucc 23) * (t * t * t)) := by
  have hZ : R.Le (R.ofQ 0) Z := R.le_trans (R.abs_nonneg _) hP3
  have hP0 : R.Le (R.ofQ 0) P0 := R.le_trans (R.ofQ_le (invSucc_nonneg 4)) hP0l
  have htt := R.mul_self_nonneg t
  have a1 : R.Le (R.ofQ 0) (x * (P0 + -R.ofQ (invSucc 4))) := R.mul_nonneg hx (R.sub_nonneg hP0l)
  have a2 : R.Le (R.ofQ 0) (R.ofQ (mq 2) * (x * x) * t) :=
    R.mul_nonneg (R.mul_nonneg (jz_nn_q (by decide)) (R.mul_nonneg hx hx)) ht0
  have hp2 : R.Le (R.ofQ 0) (P2 + R.ofQ (mq 2)) :=
    R.le_of_le_of_eqv (R.sub_nonneg (R.le_trans (R.le_of_eqv (jo_neg_q _)) (R.neg_le_neg (R.le_trans (R.neg_le_abs P2) hP2))))
      (RE.eqv [P2] (e1 := .add (.neg (.neg (.var 0))) (.neg (.const (-(mq 2))))) (e2 := .add (.var 0) (.const (mq 2))) fun v => by joqr)
  have a3 : R.Le (R.ofQ 0) (R.ofQ (mq 5 * invSucc 1) * (x * (t * t) * (P2 + R.ofQ (mq 2)))) :=
    R.mul_nonneg (jz_nn_q (by decide)) (R.mul_nonneg (R.mul_nonneg hx htt) hp2)
  have a4 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * ((t * t) * P0 * (Z + -P3))) :=
    R.mul_nonneg (jz_nn_q (by decide)) (R.mul_nonneg (R.mul_nonneg htt hP0) (R.sub_nonneg (R.le_trans (R.le_abs_self' P3) hP3)))
  have a5 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * ((t * t) * Z * (R.ofQ (invSucc 3) + -P0))) :=
    R.mul_nonneg (jz_nn_q (by decide)) (R.mul_nonneg (R.mul_nonneg htt hZ) (R.sub_nonneg hP0u))
  have a6 : R.Le (R.ofQ 0) (R.ofQ (mq 5) * (x * ((R.ofQ (invSucc 15) + -t) * (R.ofQ (invSucc 15) + t)))) :=
    R.mul_nonneg (jz_nn_q (by decide)) (R.mul_nonneg hx (R.mul_nonneg (R.sub_nonneg ht1)
      (jz_nn_add (jz_nn_q (invSucc_nonneg 15)) ht0)))
  have a7 : R.Le (R.ofQ 0) (R.ofQ (mq 231 * invSucc 1279) * (x + -(R.ofQ (mq 6) * (Z * (Z * Z))))
      + R.ofQ (mq 1759 * invSucc 1919) * (Z * (Z * Z))) :=
    jz_nn_add (R.mul_nonneg (jz_nn_q (by decide)) (R.sub_nonneg hxZ))
      (R.mul_nonneg (jz_nn_q (by decide)) (R.mul_nonneg hZ (R.mul_nonneg hZ hZ)))
  have a8 : R.Le (R.ofQ 0) (R.ofQ (invSucc 23) * ((t + -(R.ofQ (mq 2) * Z)) * (t + -(R.ofQ (mq 2) * Z)) * (t + Z))) :=
    R.mul_nonneg (jz_nn_q (by decide)) (R.mul_nonneg (R.mul_self_nonneg _) (jz_nn_add ht0 hZ))
  refine R.le_of_le_of_eqv (jz_nn_add (jz_nn_add (jz_nn_add (jz_nn_add (jz_nn_add (jz_nn_add (jz_nn_add a1 a2) a3) a4) a5) a6) a7) a8) ?_
  exact RE.eqv [P0, x, P2, P3, Z, t]
    (e1 := .add (.add (.add (.add (.add (.add (.add
      (.mul (.var 1) (.add (.var 0) (.neg (.const (invSucc 4)))))
      (.mul (.mul (.const (mq 2)) (.mul (.var 1) (.var 1))) (.var 5)))
      (.mul (.const (mq 5 * invSucc 1)) (.mul (.mul (.var 1) (.mul (.var 5) (.var 5))) (.add (.var 2) (.const (mq 2))))))
      (.mul (.const (invSucc 1)) (.mul (.mul (.mul (.var 5) (.var 5)) (.var 0)) (.add (.var 4) (.neg (.var 3))))))
      (.mul (.const (invSucc 1)) (.mul (.mul (.mul (.var 5) (.var 5)) (.var 4)) (.add (.const (invSucc 3)) (.neg (.var 0))))))
      (.mul (.const (mq 5)) (.mul (.var 1) (.mul (.add (.const (invSucc 15)) (.neg (.var 5))) (.add (.const (invSucc 15)) (.var 5))))))
      (.add (.mul (.const (mq 231 * invSucc 1279)) (.add (.var 1) (.neg (.mul (.const (mq 6)) (.mul (.var 4) (.mul (.var 4) (.var 4)))))))
        (.mul (.const (mq 1759 * invSucc 1919)) (.mul (.var 4) (.mul (.var 4) (.var 4))))))
      (.mul (.const (invSucc 23)) (.mul (.mul (.add (.var 5) (.neg (.mul (.const (mq 2)) (.var 4))))
        (.add (.var 5) (.neg (.mul (.const (mq 2)) (.var 4))))) (.add (.var 5) (.var 4)))))
    (e2 := .add (.add (.add (.mul (.var 0) (.var 1)) (.mul (.mul (.const (mq 2)) (.mul (.var 1) (.var 1))) (.var 5)))
      (.mul (.add (.mul (.const (mq 5)) (.mul (.var 1) (.var 2))) (.neg (.mul (.var 0) (.var 3))))
        (.mul (.mul (.var 5) (.var 5)) (.const (invSucc 1)))))
      (.mul (.const (invSucc 23)) (.mul (.mul (.var 5) (.var 5)) (.var 5)))) fun v => by joqrN

theorem jz_IF0 : R.Eqv (R.ofQ (jeIF 0)) (R.ofQ 1) := R.ofQ_eqv (by decide +kernel)
theorem jz_IF1 : R.Eqv (R.ofQ (jeIF 1)) (R.ofQ 1) := R.ofQ_eqv (by decide +kernel)
theorem jz_IF2 : R.Eqv (R.ofQ (jeIF 2)) (R.ofQ (invSucc 1)) := R.ofQ_eqv (by decide +kernel)
theorem jz_IF3 : R.Eqv (R.ofQ (jeIF 3)) (R.ofQ (invSucc 5)) := R.ofQ_eqv (by decide +kernel)

theorem jz_absq (q : Q) {K : Nat} (h : Q.Le (Q.abs q) (mq K)) : R.Le (R.abs (R.ofQ q)) (R.ofQ (mq K)) :=
  R.le_of_eqv_of_le (R.abs_ofQ_eqv q) (R.ofQ_le h)

/-- **`E_M(t) ≥ 0` on `[0, 1/16]`** for `M ≥ 3`, given `P_M(0) ∈ [1/5, 1/4]`, `|P_M″(0)| ≤ 2` and the certificate
  `E_M‴ ≥ 1/4` on `[0, 1/16]`. -/
theorem je_near (M : Nat) (hM : 3 ≤ M)
    (hP0 : R.Le (R.ofQ (invSucc 4)) (jdP 0 M (R.ofQ 0)) ∧ R.Le (jdP 0 M (R.ofQ 0)) (R.ofQ (invSucc 3)))
    (hP2 : R.Le (R.abs (jdP 2 M (R.ofQ 0))) (R.ofQ (mq 2)))
    (hcert : ∀ t, R.Le (R.ofQ 0) t → R.Le t (R.ofQ (invSucc 15)) → R.Le (R.ofQ (invSucc 3)) (jeG M t (jeGDn 3 jeE))) :
    ∀ t, R.Le (R.ofQ 0) t → R.Le t (R.ofQ (invSucc 15)) → R.Le (R.ofQ 0) (jeG M t jeE) := by
  intro t ht0 ht1
  have hL : ∀ s, R.Le (R.ofQ 0) s → R.Le s (R.ofQ (invSucc 15)) →
      R.Le (-R.ofQ (-(invSucc 3))) (jeG M s (jeGDn (2 + 1) jeE)) := fun s hs0 hs1 =>
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.neg_respects (jo_neg_q _))
      (RE.eqv [] (e1 := .neg (.neg (.const (invSucc 3)))) (e2 := .const (invSucc 3)) fun v => by joqr))) (hcert s hs0 hs1)
  have hT : R.Le (jeTay (fun j u => jeG M u (jeGDn j jeE)) (R.ofQ 0) t 2
      + -(R.ofQ (-(invSucc 3)) * (R.pw (t + -R.ofQ 0) (2 + 1) * R.ofQ (jeIF (2 + 1))))) (jeG M t (jeGDn 0 jeE)) :=
    je_taylor (G := fun j u => jeG M u (jeGDn j jeE)) (K := 1) (Nat.le_refl 1)
      (fun j => jeG_der (jeGDn j jeE) M 1) (fun j _ _ e => jeG_resp (jeGDn j jeE) M e) 2
      (x := R.ofQ 0) (y := R.ofQ (invSucc 15)) (L := R.ofQ (-(invSucc 3))) (jz_absq _ (by decide)) (jz_absq _ (by decide))
      (R.ofQ_le (invSucc_nonneg 15)) hL t ht0 ht1
  have hP3 : R.Le (R.abs (jdP 3 M (R.ofQ 0))) (jn0Z M) :=
    R.le_of_eqv_of_le (R.abs_respects (jz_hat0 3 M)) (jn0_P3_abs M hM)
  have hxZ : R.Le (R.ofQ (mq 6) * (jn0Z M * (jn0Z M * jn0Z M))) (jdP 1 M (R.ofQ 0)) :=
    R.le_of_le_of_eqv (jn0_xZ M hM) (R.eqv_symm (jz_hat0 1 M))
  have hc := jz_core _ _ _ _ _ t (jdP1_zero_nonneg M) hP0.1 hP0.2 hP2 hP3 hxZ ht0 ht1
  have g0 : R.Eqv (jeG M (R.ofQ 0) (jeGDn 0 jeE)) (jdP 0 M (R.ofQ 0) * jdP 1 M (R.ofQ 0)) :=
    R.eqv_trans (jz_G0 M jeE) (jz_E0 _)
  have g1 : R.Eqv (jeG M (R.ofQ 0) (jeGDn 1 jeE)) (R.ofQ (mq 2) * (jdP 1 M (R.ofQ 0) * jdP 1 M (R.ofQ 0))) :=
    R.eqv_trans (jz_G0 M _) (jz_E1 _)
  have g2 : R.Eqv (jeG M (R.ofQ 0) (jeGDn 2 jeE))
      (R.ofQ (mq 5) * (jdP 1 M (R.ofQ 0) * jdP 2 M (R.ofQ 0)) + -(jdP 0 M (R.ofQ 0) * jdP 3 M (R.ofQ 0))) :=
    R.eqv_trans (jz_G0 M _) (jz_E2 _)
  have hsh := jz_shape (jeG M (R.ofQ 0) (jeGDn 0 jeE)) (jeG M (R.ofQ 0) (jeGDn 1 jeE)) (jeG M (R.ofQ 0) (jeGDn 2 jeE))
    (R.ofQ (-(invSucc 3))) t _ _ _ _ jz_IF0 jz_IF1 jz_IF2 jz_IF3 (R.eqv_refl _)
  have hsh2 : R.Eqv (jeG M (R.ofQ 0) (jeGDn 0 jeE) + jeG M (R.ofQ 0) (jeGDn 1 jeE) * t
      + jeG M (R.ofQ 0) (jeGDn 2 jeE) * (t * t * R.ofQ (invSucc 1)) + R.ofQ (invSucc 23) * (t * t * t))
      (jdP 0 M (R.ofQ 0) * jdP 1 M (R.ofQ 0) + R.ofQ (mq 2) * (jdP 1 M (R.ofQ 0) * jdP 1 M (R.ofQ 0)) * t
      + (R.ofQ (mq 5) * (jdP 1 M (R.ofQ 0) * jdP 2 M (R.ofQ 0)) + -(jdP 0 M (R.ofQ 0) * jdP 3 M (R.ofQ 0)))
        * (t * t * R.ofQ (invSucc 1)) + R.ofQ (invSucc 23) * (t * t * t)) :=
    R.add_respects (R.add_respects (R.add_respects g0 (R.mul_respects g1 (R.eqv_refl _)))
      (R.mul_respects g2 (R.eqv_refl _))) (R.eqv_refl _)
  exact R.le_trans (R.le_of_le_of_eqv hc (R.eqv_symm (R.eqv_trans hsh hsh2))) hT

end Cx

end TDLean.Constructive
