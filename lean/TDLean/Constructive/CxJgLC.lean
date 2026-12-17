/-
  TDLean.Constructive.CxJgLC -- **W1090: `JgE` implies `JgLC`** (move 15, P4 (D)).

  From the two-point inequality of W1089 (`Cx.jc_two_point`) for `P = P_M` (the truncated CNV kernel, `Cx.jdP 0 M`):

      **`jg_LC_of : JgE M₀ → (∀ M ≥ M₀, P_M′(0) ≥ 0) → JgLC`**   (`Cx.jg_LC_of`)

  * `Cx.jc_W_nonneg` (generic in `P`, `P₁`, `P₂`): if `E ≥ 0` on `[0, ∞)` and `P₁(0) ≥ 0` then
    `W(u,v) = (v² − u²)(vP₁(u)P(v) − uP(u)P₁(v)) ≥ 0` for all real `u, v ≥ 0`. Constructively the cases are decided on
    rational readings of `u`, `v` with a slack `C/(n+1)`: `v` clearly above `u` (two-point inequality, or `u` small:
    `B(u,v) ≥ B(0,v) − O(u) ≥ −O(u)` by `P₁(0) ≥ 0` and a Lipschitz bound `Cx.jc_lip`), `u` clearly above `v`
    (symmetry `W(u,v) = W(v,u)`), or `|u − v|` small (then `|W| = O(|v − u|)`); `R.le_of_le_add_small` removes the slack.
  * `P_M ≥ e^{−4e^K}·(…) > 0` on `[0, K]` (`Cx.jc_P_pos`): every theta term is `≥ 0` (`Cx.jm_V_nonneg`) and the first is
    bounded below.
  * `ω(u) = e^{u/4 − eᵘ} ≥ 0`, so `−ε·ω(u)ω(v) ≤ 0 ≤ W_M(u,v)`.

  The Turán inequalities for the Taylor coefficients of `Ξ` (the target of `JgLC`) are an unconditional family in the
  literature (Csordas–Norfolk–Varga 1986); they do not bear on RH, which is open.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgMono0
import TDLean.Constructive.CxJgEDer
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Small algebra -/

theorem jc_abs3 {x y z : R} {X Y Z : Q} (hX : Q.Le 0 X) (hY : Q.Le 0 Y)
    (hx : R.Le (R.abs x) (R.ofQ X)) (hy : R.Le (R.abs y) (R.ofQ Y)) (hz : R.Le (R.abs z) (R.ofQ Z)) :
    R.Le (R.abs (x * (y * z))) (R.ofQ (X * (Y * Z))) :=
  R.le_trans (R.abs_mul_le_of hX hx) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hX)
    (R.le_trans (R.abs_mul_le_of hY hy) (R.mul_le_mul_left' (R.ofQ_le hY) hz)))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const X) (.mul (.const Y) (.const Z))) (e2 := .const (X * (Y * Z)))
      fun _ => Q.eqv_refl _)))

theorem jc_le_flip {A B C D : R} (h : R.Le A B) (e : R.Eqv (B + -A) (C + -D)) : R.Le D C :=
  R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg h) e)

theorem jc_nonneg_add {X c : R} (hX : R.Le (R.ofQ 0) X) (hc : R.Le (R.ofQ 0) c) : R.Le (R.ofQ 0) (X + c) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by qr2))
    (R.add_le_add hX hc)

theorem jc_ofQ_mul (a b : Q) : R.Eqv (R.ofQ a * R.ofQ b) (R.ofQ (a * b)) :=
  RE.eqv [] (e1 := .mul (.const a) (.const b)) (e2 := .const (a * b)) fun _ => Q.eqv_refl _

theorem jc_abs0 (K : Nat) : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq K)) :=
  R.abs_ofQ_le (Q.le_trans (by decide : Q.Le (Q.abs 0) 0) (ofInt_nonneg _))

/-! ## A Lipschitz bound at `0` -/

/-- **`|P₁(x) − P₁(0)| ≤ B₂·x`** for `0 ≤ x ≤ K`, `|P₁′| ≤ B₂` on `[−K, K]`. -/
theorem jc_lip {P1 P2 : R → R} {K B2 : Nat} (hK : 1 ≤ K) (hd : ∃ ω, R.HasDerivOnR P1 P2 K ω)
    (hr : ∀ {x y : R}, R.Eqv x y → R.Eqv (P1 x) (P1 y))
    (hb : ∀ t, R.Le (R.abs t) (R.ofQ (mq K)) → R.Le (R.abs (P2 t)) (R.ofQ (mq B2)))
    {x : R} (hx0 : R.Le (R.ofQ 0) x) (hxK : R.Le x (R.ofQ (mq K))) :
    R.Le (R.abs (P1 x + -P1 (R.ofQ 0))) (R.ofQ (mq B2) * x) := by
  obtain ⟨ω, d⟩ := hd
  have dl := R.HasDerivOnR.const_mul (R.ofQ (mq B2)) (R.HasDerivOnR.id K ω)
  have dp := R.HasDerivOnR.add d dl
  have dm := R.HasDerivOnR.add dl (R.HasDerivOnR.neg d)
  have hxa : R.Le (R.abs x) (R.ofQ (mq K)) := R.le_of_eqv_of_le (R.abs_of_nonneg hx0) hxK
  have h2 : ∀ t, R.Le (R.abs t) (R.ofQ (mq K)) → R.Le (R.abs (P2 t)) (R.ofQ (mq B2)) := hb
  have mp := jc_mono dp (fun e => R.add_respects (hr e) (R.mul_respects (R.eqv_refl _) e)) hK (jc_abs0 K) hxa hx0
    (fun t ht _ _ => by
      have hn : R.Le (-P2 t) (R.ofQ (mq B2)) :=
        R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (TDLean.Constructive.R.abs_neg_eqv _) (h2 t ht))
      exact R.le_of_le_of_eqv (R.sub_nonneg hn) (RE.eqv [P2 t]
        (e1 := .add (.const (mq B2)) (.neg (.neg (.var 0)))) (e2 := .add (.var 0) (.mul (.const (mq B2)) (.const 1)))
        fun v => by qr2))
  have mm := jc_mono dm (fun e => R.add_respects (R.mul_respects (R.eqv_refl _) e) (R.neg_respects (hr e))) hK
    (jc_abs0 K) hxa hx0
    (fun t ht _ _ => by
      have hn : R.Le (P2 t) (R.ofQ (mq B2)) := R.le_trans (R.le_abs_self' _) (h2 t ht)
      exact R.le_of_le_of_eqv (R.sub_nonneg hn) (RE.eqv [P2 t]
        (e1 := .add (.const (mq B2)) (.neg (.var 0))) (e2 := .add (.mul (.const (mq B2)) (.const 1)) (.neg (.var 0)))
        fun v => by qr2))
  refine R.abs_le_of_both ?_ ?_
  · exact jc_le_flip mm (RE.eqv [P1 x, P1 (R.ofQ 0), x]
      (e1 := .add (.add (.mul (.const (mq B2)) (.var 2)) (.neg (.var 0)))
        (.neg (.add (.mul (.const (mq B2)) (.const 0)) (.neg (.var 1)))))
      (e2 := .add (.mul (.const (mq B2)) (.var 2)) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qr2)
  · exact jc_le_flip mp (RE.eqv [P1 x, P1 (R.ofQ 0), x]
      (e1 := .add (.add (.var 0) (.mul (.const (mq B2)) (.var 2)))
        (.neg (.add (.var 1) (.mul (.const (mq B2)) (.const 0)))))
      (e2 := .add (.mul (.const (mq B2)) (.var 2)) (.neg (.neg (.add (.var 0) (.neg (.var 1)))))) fun v => by qr2)

/-! ## The ordered case -/

theorem jc_sq_alg (x y Z : R) : R.Eqv ((y * y + -(x * x)) * Z) (((y + -x) * (y + x)) * Z) :=
  RE.eqv [x, y, Z] (e1 := .mul (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 0) (.var 0)))) (.var 2))
    (e2 := .mul (.mul (.add (.var 1) (.neg (.var 0))) (.add (.var 1) (.var 0))) (.var 2)) fun v => by qr2

theorem jc_W_alg (x y Bv b Nn : R) :
    R.Eqv ((y * y + -(x * x)) * Bv + Nn * Nn * b)
      (((y + -x) * (y + x)) * (Bv + b) + ((Nn + -y) * (Nn + y) + x * x) * b) :=
  RE.eqv [x, y, Bv, b, Nn]
    (e1 := .add (.mul (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 0) (.var 0)))) (.var 2))
      (.mul (.mul (.var 4) (.var 4)) (.var 3)))
    (e2 := .add (.mul (.mul (.add (.var 1) (.neg (.var 0))) (.add (.var 1) (.var 0))) (.add (.var 2) (.var 3)))
      (.mul (.add (.mul (.add (.var 4) (.neg (.var 1))) (.add (.var 4) (.var 1))) (.mul (.var 0) (.var 0))) (.var 3)))
    fun v => by qr2

theorem jc_B_alg (x y Px Py P1x P1y P10 b1 b2 : R) :
    R.Eqv (y * (P1x * Py) + -(x * (Px * P1y)) + (b1 + b2))
      (y * (P10 * Py) + (y * ((P1x + -P10) * Py) + b1) + (b2 + -(x * (Px * P1y)))) :=
  RE.eqv [x, y, Px, Py, P1x, P1y, P10, b1, b2]
    (e1 := .add (.add (.mul (.var 1) (.mul (.var 4) (.var 3))) (.neg (.mul (.var 0) (.mul (.var 2) (.var 5)))))
      (.add (.var 7) (.var 8)))
    (e2 := .add (.add (.mul (.var 1) (.mul (.var 6) (.var 3)))
        (.add (.mul (.var 1) (.mul (.add (.var 4) (.neg (.var 6))) (.var 3))) (.var 7)))
      (.add (.var 8) (.neg (.mul (.var 0) (.mul (.var 2) (.var 5)))))) fun v => by qr2

theorem jc_plus_abs {T : R} {b : Q} (h : R.Le (R.abs T) (R.ofQ b)) : R.Le (R.ofQ 0) (T + R.ofQ b) :=
  R.le_of_le_of_eqv (R.sub_nonneg (R.le_trans (R.le_abs_self' (-T))
    (R.le_of_eqv_of_le (TDLean.Constructive.R.abs_neg_eqv T) h)))
    (RE.eqv [T] (e1 := .add (.const b) (.neg (.neg (.var 0)))) (e2 := .add (.var 0) (.const b)) fun v => by qr2)

theorem jc_minus_abs {T : R} {b : Q} (h : R.Le (R.abs T) (R.ofQ b)) : R.Le (R.ofQ 0) (R.ofQ b + -T) :=
  R.sub_nonneg (R.le_trans (R.le_abs_self' T) h)

theorem jc_C1_eqv (N B0 B1 B2 n : Nat) :
    Q.Eqv (mq N * mq N * (mq N * ((mq B2 * (invSucc n + invSucc n + invSucc n)) * mq B0) +
        (invSucc n + invSucc n + invSucc n) * (mq B0 * mq B1)))
      (mq (N * N * (3 * (N * (B2 * B0)) + 3 * (B0 * B1))) * invSucc n) := by
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]
  push_cast; iring

theorem jc_x3 {x : R} (n : Nat) (h : Q.Le (x.seq n) (invSucc n + invSucc n)) :
    R.Le x (R.ofQ (invSucc n + invSucc n + invSucc n)) :=
  R.le_trans (R.upper_seq x n) (R.le_trans (R.add_le_add (R.ofQ_le h) (R.le_refl _))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc n + invSucc n)) (.const (invSucc n)))
      (e2 := .const (invSucc n + invSucc n + invSucc n)) fun v => Q.eqv_refl _)))

theorem jc_x1 {x : R} (n : Nat) (h : Q.Le (invSucc n + invSucc n) (x.seq n)) : R.Le (R.ofQ (invSucc n)) x :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc n))
      (e2 := .add (.const (invSucc n + invSucc n)) (.neg (.const (invSucc n)))) fun v => by qring))
    (R.le_trans (R.add_le_add (R.ofQ_le h) (R.le_refl _)) (R.lower_seq x n))

/-- **The ordered case** `0 ≤ x ≤ y ≤ N`, with slack `C₁/(n+1)`. -/
theorem jc_W_ord {P P1 : R → R} {N B0 B1 B2 : Nat} (n : Nat)
    (hP0 : ∀ t, R.Le (R.abs t) (R.ofQ (mq N)) → R.Le (R.abs (P t)) (R.ofQ (mq B0)))
    (hP1 : ∀ t, R.Le (R.abs t) (R.ofQ (mq N)) → R.Le (R.abs (P1 t)) (R.ofQ (mq B1)))
    (hPn : ∀ t, R.Le (R.ofQ 0) t → R.Le t (R.ofQ (mq N)) → R.Le (R.ofQ 0) (P t))
    (h10 : R.Le (R.ofQ 0) (P1 (R.ofQ 0)))
    (hL : ∀ t, R.Le (R.ofQ 0) t → R.Le t (R.ofQ (mq N)) → R.Le (R.abs (P1 t + -P1 (R.ofQ 0))) (R.ofQ (mq B2) * t))
    (htp : ∀ x y : R, R.Le (R.ofQ (invSucc n)) x → R.Le x y → R.Le y (R.ofQ (mq N)) →
      R.Le (R.ofQ 0) (y * (P1 x * P y) + -(x * (P x * P1 y))))
    {x y : R} (hx : R.Le (R.ofQ 0) x) (hxy : R.Le x y) (hy : R.Le y (R.ofQ (mq N))) :
    R.Le (R.ofQ 0) ((y * y + -(x * x)) * (y * (P1 x * P y) + -(x * (P x * P1 y))) +
      R.ofQ (mq (N * N * (3 * (N * (B2 * B0)) + 3 * (B0 * B1))) * invSucc n)) := by
  have hy0 : R.Le (R.ofQ 0) y := R.le_trans hx hxy
  have hxN : R.Le x (R.ofQ (mq N)) := R.le_trans hxy hy
  have hya : R.Le (R.abs y) (R.ofQ (mq N)) := R.le_of_eqv_of_le (R.abs_of_nonneg hy0) hy
  have hxa : R.Le (R.abs x) (R.ofQ (mq N)) := R.le_of_eqv_of_le (R.abs_of_nonneg hx) hxN
  have hYX : R.Le (R.ofQ 0) ((y + -x) * (y + x)) := R.mul_nonneg (R.sub_nonneg hxy) (jc_nonneg_add hy0 hx)
  have hC : Q.Le 0 (mq (N * N * (3 * (N * (B2 * B0)) + 3 * (B0 * B1))) * invSucc n) :=
    Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg n)
  exact if hq : Q.Le (invSucc n + invSucc n) (x.seq n) then
    jc_nonneg_add (R.le_of_le_of_eqv (R.mul_nonneg hYX (htp x y (jc_x1 n hq) hxy hy)) (R.eqv_symm (jc_sq_alg _ _ _)))
      (R.ofQ_le hC)
  else by
    have hx3 := jc_x3 n (Q.le_of_not_le' hq)
    have he3 : Q.Le 0 (invSucc n + invSucc n + invSucc n) :=
      add_nonneg (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)) (invSucc_nonneg n)
    have hx3a : R.Le (R.abs x) (R.ofQ (invSucc n + invSucc n + invSucc n)) :=
      R.le_of_eqv_of_le (R.abs_of_nonneg hx) hx3
    have hB2 : Q.Le 0 (mq B2) := ofInt_nonneg _
    have hD : R.Le (R.abs (P1 x + -P1 (R.ofQ 0))) (R.ofQ (mq B2 * (invSucc n + invSucc n + invSucc n))) :=
      R.le_trans (hL x hx hxN) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hB2) hx3) (R.le_of_eqv (jc_ofQ_mul _ _)))
    have hT1 := jc_abs3 (ofInt_nonneg N) (Q.mul_nonneg hB2 he3) hya hD (hP0 y hya)
    have hT2 := jc_abs3 he3 (ofInt_nonneg B0) hx3a (hP0 x hxa) (hP1 y hya)
    have hT0 : R.Le (R.ofQ 0) (y * (P1 (R.ofQ 0) * P y)) := R.mul_nonneg hy0 (R.mul_nonneg h10 (hPn y hy0 hy))
    have hBb := R.le_of_le_of_eqv (jc_nonneg_add (jc_nonneg_add hT0 (jc_plus_abs hT1)) (jc_minus_abs hT2))
      (R.eqv_symm (jc_B_alg x y (P x) (P y) (P1 x) (P1 y) (P1 (R.ofQ 0)) _ _))
    have hb1 : Q.Le 0 (mq N * ((mq B2 * (invSucc n + invSucc n + invSucc n)) * mq B0)) :=
      Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (Q.mul_nonneg hB2 he3) (ofInt_nonneg _))
    have hb2 : Q.Le 0 ((invSucc n + invSucc n + invSucc n) * (mq B0 * mq B1)) :=
      Q.mul_nonneg he3 (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))
    have main := jc_nonneg_add (R.mul_nonneg hYX hBb) (R.mul_nonneg (jc_nonneg_add (R.mul_nonneg (R.sub_nonneg hy)
      (jc_nonneg_add (R.ofQ_le (ofInt_nonneg N)) hy0)) (R.mul_self_nonneg x)) (jc_nonneg_add (R.ofQ_le hb1) (R.ofQ_le hb2)))
    refine R.le_of_le_of_eqv main (R.eqv_trans (R.eqv_symm (jc_W_alg x y _ _ (R.ofQ (mq N))))
      (R.add_respects (R.eqv_refl _) ?_))
    exact RE.eqv [] (e1 := .mul (.mul (.const (mq N)) (.const (mq N)))
        (.add (.const (mq N * ((mq B2 * (invSucc n + invSucc n + invSucc n)) * mq B0)))
          (.const ((invSucc n + invSucc n + invSucc n) * (mq B0 * mq B1)))))
      (e2 := .const (mq (N * N * (3 * (N * (B2 * B0)) + 3 * (B0 * B1))) * invSucc n))
      fun _ => jc_C1_eqv N B0 B1 B2 n

/-! ## All `u, v ≥ 0` -/

theorem jc_swap_alg (u v Pu Pv P1u P1v : R) :
    R.Eqv ((u * u + -(v * v)) * (u * (P1v * Pu) + -(v * (Pv * P1u))))
      ((v * v + -(u * u)) * (v * (P1u * Pv) + -(u * (Pu * P1v)))) :=
  RE.eqv [u, v, Pu, Pv, P1u, P1v]
    (e1 := .mul (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))
      (.add (.mul (.var 0) (.mul (.var 5) (.var 2))) (.neg (.mul (.var 1) (.mul (.var 3) (.var 4))))))
    (e2 := .mul (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 0) (.var 0))))
      (.add (.mul (.var 1) (.mul (.var 4) (.var 3))) (.neg (.mul (.var 0) (.mul (.var 2) (.var 5)))))) fun v => by qr2

theorem jc_close {u v : R} {a b e d : Q} (hu : R.Le (R.ofQ a + -R.ofQ e) u) (hv : R.Le v (R.ofQ b + R.ofQ e))
    (hab : Q.Le b (a + d)) : R.Le (v + -u) (R.ofQ (d + e + e)) :=
  R.le_trans (R.add_le_add hv (R.neg_le_neg hu)) (R.le_trans (R.add_le_add (R.add_le_add (R.ofQ_le hab)
    (R.le_refl _)) (R.le_refl _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const (a + d)) (.const e))
      (.neg (.add (.const a) (.neg (.const e))))) (e2 := .const (d + e + e)) fun v => by qring)))

theorem jc_lt_of {u v : R} {a b e : Q} (hu : R.Le u (R.ofQ a + R.ofQ e)) (hv : R.Le (R.ofQ b + -R.ofQ e) v)
    (h : Q.Le (a + (e + e + e)) b) (he : Q.Le 0 e) : R.Le u v := by
  have h0 : R.Le (R.ofQ 0) ((R.ofQ b + -R.ofQ (a + (e + e + e))) + R.ofQ e) :=
    jc_nonneg_add (R.sub_nonneg (R.ofQ_le h)) (R.ofQ_le he)
  have h1 : R.Le (R.ofQ a + R.ofQ e) (R.ofQ b + -R.ofQ e) :=
    R.le_of_sub_nonneg (R.le_of_le_of_eqv h0 (RE.eqv []
      (e1 := .add (.add (.const b) (.neg (.const (a + (e + e + e))))) (.const e))
      (e2 := .add (.add (.const b) (.neg (.const e))) (.neg (.add (.const a) (.const e)))) fun v => by qring))
  exact R.le_trans hu (R.le_trans h1 hv)

theorem jc_dW_alg (u v Z : R) : R.Eqv ((v * v + -(u * u)) * Z) ((v + -u) * ((v + u) * Z)) :=
  RE.eqv [u, v, Z] (e1 := .mul (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 0) (.var 0)))) (.var 2))
    (e2 := .mul (.add (.var 1) (.neg (.var 0))) (.mul (.add (.var 1) (.var 0)) (.var 2))) fun v => by qr2

/-- **Near the diagonal** `|v − u| ≤ q`: `|W| ≤ q·2N·B`. -/
theorem jc_W_near {P P1 : R → R} {N B0 B1 : Nat} {u v : R} {q : Q} (hq : Q.Le 0 q)
    (hP0 : ∀ t, R.Le (R.abs t) (R.ofQ (mq N)) → R.Le (R.abs (P t)) (R.ofQ (mq B0)))
    (hP1 : ∀ t, R.Le (R.abs t) (R.ofQ (mq N)) → R.Le (R.abs (P1 t)) (R.ofQ (mq B1)))
    (hua : R.Le (R.abs u) (R.ofQ (mq N))) (hva : R.Le (R.abs v) (R.ofQ (mq N)))
    (hd : R.Le (R.abs (v + -u)) (R.ofQ q)) :
    R.Le (R.ofQ 0) ((v * v + -(u * u)) * (v * (P1 u * P v) + -(u * (P u * P1 v))) +
      R.ofQ (q * mq ((N + N) * (N * (B1 * B0) + N * (B0 * B1))))) := by
  have hB := R.abs_add_mq (R.abs_mul_mq hva (R.abs_mul_mq (hP1 u hua) (hP0 v hva)))
    (jc_abs_negmul (R.abs_mul_mq hua (R.abs_mul_mq (hP0 u hua) (hP1 v hva))))
  have hS := R.abs_mul_mq (R.abs_add_mq hva hua) hB
  refine jc_plus_abs (R.le_of_eqv_of_le (R.abs_respects (jc_dW_alg u v _)) ?_)
  exact R.le_trans (R.abs_mul_le_of hq hd) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hq) hS)
    (R.le_of_eqv (jc_ofQ_mul _ _)))

theorem jc_weak {W : R} {q q' : Q} (h : R.Le (R.ofQ 0) (W + R.ofQ q)) (hq : Q.Le q q') :
    R.Le (R.ofQ 0) (W + R.ofQ q') :=
  R.le_trans h (R.add_le_add (R.le_refl _) (R.ofQ_le hq))

theorem jc_C2_eqv (X n : Nat) :
    Q.Eqv ((invSucc n + invSucc n + invSucc n + invSucc n + invSucc n) * mq X) (mq (5 * X) * invSucc n) := by
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]
  push_cast; iring

theorem jc_Cle {C C' : Nat} (n : Nat) (h : C ≤ C') : Q.Le (mq C * invSucc n) (mq C' * invSucc n) :=
  Q.mul_le_mul (ofInt_nonneg _) (ofInt_le (Int.ofNat_le.2 h)) (invSucc_nonneg n) (Q.le_refl _)

/-- **`W(u,v) ≥ 0` for all real `u, v ≥ 0`** (generic), from `E ≥ 0` on `[0, ∞)` and `P₁(0) ≥ 0`. -/
theorem jc_W_nonneg {P P1 P2 : R → R}
    (hd0 : ∀ K : Nat, ∃ ω, R.HasDerivOnR P P1 K ω) (hd1 : ∀ K : Nat, ∃ ω, R.HasDerivOnR P1 P2 K ω)
    (hr0 : ∀ {x y : R}, R.Eqv x y → R.Eqv (P x) (P y)) (hr1 : ∀ {x y : R}, R.Eqv x y → R.Eqv (P1 x) (P1 y))
    (hb0 : ∀ K : Nat, ∃ B : Nat, ∀ t, R.Le (R.abs t) (R.ofQ (mq K)) → R.Le (R.abs (P t)) (R.ofQ (mq B)))
    (hb1 : ∀ K : Nat, ∃ B : Nat, ∀ t, R.Le (R.abs t) (R.ofQ (mq K)) → R.Le (R.abs (P1 t)) (R.ofQ (mq B)))
    (hb2 : ∀ K : Nat, ∃ B : Nat, ∀ t, R.Le (R.abs t) (R.ofQ (mq K)) → R.Le (R.abs (P2 t)) (R.ofQ (mq B)))
    (hpos : ∀ K : Nat, ∃ c : Nat, ∀ t, R.Le (R.ofQ 0) t → R.Le t (R.ofQ (mq K)) → R.Le (R.ofQ (invSucc c)) (P t))
    (hE : ∀ t, R.Le (R.ofQ 0) t → R.Le (R.ofQ 0) (P t * P1 t + t * (P1 t * P1 t + -(P t * P2 t))))
    (h10 : R.Le (R.ofQ 0) (P1 (R.ofQ 0))) {u v : R} (hu : R.Le (R.ofQ 0) u) (hv : R.Le (R.ofQ 0) v) :
    R.Le (R.ofQ 0) ((v * v + -(u * u)) * (v * (P1 u * P v) + -(u * (P u * P1 v)))) := by
  have hua : R.Le (R.abs u) (R.ofQ (mq (R.bound u + R.bound v))) :=
    R.le_mq_up (R.abs_le_bound u) (Nat.le_add_right _ _)
  have hva : R.Le (R.abs v) (R.ofQ (mq (R.bound u + R.bound v))) :=
    R.le_mq_up (R.abs_le_bound v) (Nat.le_add_left _ _)
  generalize R.bound u + R.bound v = N at hua hva
  have huN : R.Le u (R.ofQ (mq N)) := R.le_trans (R.le_abs_self' u) hua
  have hvN : R.Le v (R.ofQ (mq N)) := R.le_trans (R.le_abs_self' v) hva
  obtain ⟨B0, b0⟩ := hb0 N
  obtain ⟨B1, b1⟩ := hb1 N
  obtain ⟨B2, b2⟩ := hb2 (N + 1)
  obtain ⟨c, hc⟩ := hpos N
  have hPn : ∀ t, R.Le (R.ofQ 0) t → R.Le t (R.ofQ (mq N)) → R.Le (R.ofQ 0) (P t) := fun t h0 h1 =>
    R.le_trans (R.ofQ_le (invSucc_nonneg c)) (hc t h0 h1)
  have hL : ∀ t, R.Le (R.ofQ 0) t → R.Le t (R.ofQ (mq N)) →
      R.Le (R.abs (P1 t + -P1 (R.ofQ 0))) (R.ofQ (mq B2) * t) := fun t h0 h1 =>
    jc_lip (Nat.le_add_left 1 N) (hd1 (N + 1)) hr1 b2 h0 (R.le_mq_up h1 (Nat.le_succ N))
  have htp : ∀ n, ∀ x y : R, R.Le (R.ofQ (invSucc n)) x → R.Le x y → R.Le y (R.ofQ (mq N)) →
      R.Le (R.ofQ 0) (y * (P1 x * P y) + -(x * (P x * P1 y))) := fun n x y hx hxy hy =>
    jc_two_point hd0 hd1 hr0 hr1 hb0 hb1 hb2 hpos hx hxy hy
      (fun t hxt _ => hE t (R.le_trans (R.le_trans (R.ofQ_le (invSucc_nonneg n)) hx) hxt))
  refine R.le_of_le_add_small (c := N * N * (3 * (N * (B2 * B0)) + 3 * (B0 * B1)) +
    5 * ((N + N) * (N * (B1 * B0) + N * (B0 * B1)))) (fun n => ?_)
  have hC1 := jc_Cle n (Nat.le_add_right (N * N * (3 * (N * (B2 * B0)) + 3 * (B0 * B1)))
    (5 * ((N + N) * (N * (B1 * B0) + N * (B0 * B1)))))
  have hC2 := jc_Cle n (Nat.le_add_left (5 * ((N + N) * (N * (B1 * B0) + N * (B0 * B1))))
    (N * N * (3 * (N * (B2 * B0)) + 3 * (B0 * B1))))
  have he : Q.Le 0 (invSucc n) := invSucc_nonneg n
  exact if h1 : Q.Le (u.seq n + (invSucc n + invSucc n + invSucc n)) (v.seq n) then
      jc_weak (jc_W_ord n b0 b1 hPn h10 hL (htp n) hu (jc_lt_of (R.upper_seq u n) (R.lower_seq v n) h1 he) hvN) hC1
    else if h2 : Q.Le (v.seq n + (invSucc n + invSucc n + invSucc n)) (u.seq n) then
      jc_weak (R.le_of_le_of_eqv (jc_W_ord n b0 b1 hPn h10 hL (htp n) hv
        (jc_lt_of (R.upper_seq v n) (R.lower_seq u n) h2 he) huN)
        (R.add_respects (jc_swap_alg _ _ _ _ _ _) (R.eqv_refl _))) hC1
    else by
      have d1 := jc_close (R.lower_seq u n) (R.upper_seq v n) (Q.le_of_not_le' h1)
      have d2 := jc_close (R.lower_seq v n) (R.upper_seq u n) (Q.le_of_not_le' h2)
      have hd : R.Le (R.abs (v + -u)) (R.ofQ (invSucc n + invSucc n + invSucc n + invSucc n + invSucc n)) :=
        R.abs_le_of_both d1 (R.le_of_eqv_of_le (RE.eqv [u, v] (e1 := .neg (.add (.var 1) (.neg (.var 0))))
          (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qr2) d2)
      have hq : Q.Le 0 (invSucc n + invSucc n + invSucc n + invSucc n + invSucc n) :=
        add_nonneg (add_nonneg (add_nonneg (add_nonneg he he) he) he) he
      exact jc_weak (jc_W_near hq b0 b1 hua hva hd)
        (Q.le_trans (Q.le_of_eqv (jc_C2_eqv _ n)) hC2)

/-! ## The kernel: `P_M > 0` on `[0, K]`, `ω ≥ 0` -/

/-- The first theta term is bounded below on `[0, K]`. -/
theorem jc_V0_ge (K : Nat) {t : R} (ht0 : R.Le (R.ofQ 0) t) (htK : R.Le t (R.ofQ (mq K))) :
    R.Le (R.ofQ (invSucc (Cbd (4 * Cbd (K + 2) + 2)))) (jmV (jmA 0) 0 t) := by
  have hA := jmA2 0
  have hA0 : R.Le (R.ofQ 0) (jmA 0) := R.le_trans (R.ofQ_le (by decide)) hA
  have hta : R.Le (R.abs t) (R.ofQ (mq K)) := R.le_of_eqv_of_le (R.abs_of_nonneg ht0) htK
  have he1 : R.Le (R.ofQ 1) (R.exp t) := R.one_le_exp ht0
  have hAa : R.Le (R.abs (jmA 0)) (R.ofQ (mq 4)) :=
    R.le_of_eqv_of_le (R.abs_of_nonneg hA0) (R.le_trans jmA4 (R.ofQ_le (by decide)))
  have hAe := R.abs_mul_mq hAa (R.exp_bounded K t hta)
  have hlo := jc_exp_lo (jc_abs_negmul hAe)
  have hr : R.Le (R.ofQ 0) (jmr1 * t) := R.mul_nonneg (R.le_trans (R.ofQ_le (by decide)) (R.le_of_eqv (RE.eqv []
    (e1 := .const (invSucc 3 + 1)) (e2 := .add (.const (invSucc 3)) (.const 1)) fun v => by qr2))) ht0
  have hx : R.Le (-(jmA 0 * R.exp t)) (jmr1 * t + -(jmA 0 * R.exp t)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [jmA 0 * R.exp t] (e1 := .neg (.var 0)) (e2 := .add (.const 0) (.neg (.var 0)))
      fun v => by qr2)) (R.add_le_add hr (R.le_refl _))
  have hE := R.le_trans hlo (R.exp_mono hx)
  have hAe2 : R.Le (R.ofQ 2) (jmA 0 * R.exp t) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 2)
    (e2 := .mul (.const 2) (.const 1)) fun v => by qr2)) (rmul_le2 hA he1 hA0 (R.ofQ_le (by decide)))
  have hs : R.Le (R.ofQ (invSucc 1)) (jmA 0 * R.exp t + -R.ofQ (1 + invSucc 1)) :=
    R.le_trans (R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 1) (2 + -(1 + invSucc 1)))) (R.le_of_eqv (RE.eqv []
      (e1 := .const (2 + -(1 + invSucc 1))) (e2 := .add (.const 2) (.neg (.const (1 + invSucc 1)))) fun v => by qr2)))
      (R.add_le_add hAe2 (R.le_refl _))
  have hq : R.Le (R.ofQ 1) (jmA 0 * (jmA 0 * R.exp t + -R.ofQ (1 + invSucc 1))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 2) (.const (invSucc 1)))
      fun v => by simp only [RE.ev]; decide)) (rmul_le2 hA hs hA0 (R.ofQ_le (by decide)))
  have hd0 : R.Le (R.ofQ 0) (R.ofQ (invSucc (Cbd (4 * Cbd (K + 2) + 2)))) := R.ofQ_le (invSucc_nonneg _)
  have h01 : R.Le (R.ofQ 0) (R.ofQ 1) := R.ofQ_le (by decide)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (invSucc (Cbd (4 * Cbd (K + 2) + 2)))] (e1 := .var 0)
    (e2 := .mul (.mul (.const 1) (.var 0)) (.const 1)) fun v => by qr2)) ?_
  exact rmul_le2 (rmul_le2 (R.le_refl (R.ofQ 1)) hE h01 hd0) hq (R.mul_nonneg h01 (R.exp_nonneg _)) h01

theorem jc_dsum_ge0 {p : Nat → Cx} {δ : R} (h0 : ∀ n, R.Le (R.ofQ 0) (p n).re) (h : R.Le δ (p 0).re) :
    ∀ N, R.Le δ (dsum p N).re
  | 0 => h
  | N + 1 => by
    show R.Le δ ((dsum p N).re + (p (N + 1)).re)
    exact R.le_trans (R.le_of_eqv (RE.eqv [δ] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2))
      (R.add_le_add (jc_dsum_ge0 h0 h N) (h0 _))

/-- **`P_M ≥ 1/(c+1)` on `[0, K]`** (as `jP0`). -/
theorem jc_P0_pos (M K : Nat) {t : R} (ht0 : R.Le (R.ofQ 0) t) (htK : R.Le t (R.ofQ (mq K))) :
    R.Le (R.ofQ (invSucc (Cbd (4 * Cbd (K + 2) + 2)))) (jP0 M t) :=
  jc_dsum_ge0 (p := fun m => jmH (jmA m) 0 t)
    (fun m => R.le_of_le_of_eqv (jm_V_nonneg (jmA2 m) 0 ht0) (R.eqv_symm (jm_H_re _ 0 t)))
    (R.le_of_le_of_eqv (jc_V0_ge K ht0 htK) (R.eqv_symm (jm_H_re _ 0 t))) M

/-- **`ω(u) = e^{u/4 − eᵘ} ≥ 0`.** -/
theorem jc_omega_nonneg (u : R) : R.Le (R.ofQ 0) (jωt u) :=
  R.le_of_le_of_eqv (R.mul_nonneg (R.ofQ_le (by decide)) (R.exp_nonneg _))
    (R.eqv_symm (jm_real (eqv_refl jq) (R.ofQ 1) 0 u).1)

/-! ## `JgE ⇒ JgLC` -/

/-- **`JgE M₀` and `P_M′(0) ≥ 0` for `M ≥ M₀` give `JgLC`** (indeed `W_M(u,v) ≥ 0` exactly). -/
theorem jg_LC_of {M0 : Nat} (hE : JgE M0) (h1 : ∀ M, M0 ≤ M → R.Le (R.ofQ 0) (jdP 1 M (R.ofQ 0))) : JgLC := by
  intro e
  refine ⟨M0, fun M hM u v hu hv => ?_⟩
  have hW := jc_W_nonneg (P := jdP 0 M) (P1 := jdP 1 M) (P2 := jdP 2 M)
    (fun K => jdP_der 0 M K) (fun K => jdP_der 1 M K) (fun e => jdP_resp 0 M e) (fun e => jdP_resp 1 M e)
    (jdP_bd 0 M) (jdP_bd 1 M) (jdP_bd 2 M)
    (fun K => ⟨_, fun t h0 h1 => R.le_of_le_of_eqv (jc_P0_pos M K h0 h1) (jP0_eqv M t)⟩)
    (fun t ht => R.le_of_le_of_eqv (hE M hM t ht) (jeE_eqv M t)) (h1 M hM) hu hv
  have eW : R.Eqv (jW M u v) ((v * v + -(u * u)) * (v * (jdP 1 M u * jdP 0 M v) + -(u * (jdP 0 M u * jdP 1 M v)))) :=
    R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.eqv_refl v)
      (R.mul_respects (jP1_eqv M u) (jP0_eqv M v))) (R.neg_respects (R.mul_respects (R.eqv_refl u)
        (R.mul_respects (jP0_eqv M u) (jP1_eqv M v)))))
  refine R.le_trans ?_ (R.le_of_le_of_eqv hW (R.eqv_symm eW))
  have hp := R.mul_nonneg (R.ofQ_le (invSucc_nonneg e)) (R.mul_nonneg (jc_omega_nonneg u) (jc_omega_nonneg v))
  exact R.le_of_le_of_eqv (R.neg_le_neg hp) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by qr2)

end Cx

end TDLean.Constructive
