/-
  TDLean.Constructive.CxJgENear0 -- **W1091: the truncated CNV kernel at `t = 0`: sign of `P̂_M′(0)` and the size of `P̂_M‴(0)`** (move 15, P4).

  At `t = 0` the hatted derivatives are the partial sums `P̂_M^{(k)}(0) = Σ_{m≤M} e^{−λ_m} p_k(λ_m)`
  (`Cx.jeQh k 0 M`, `λ_m = π(m+1)²`). The exact theta identities `Cx.jo_id_c1`, `Cx.jo_id_c3` (CxJgOddB) say that the
  full sums for `k = 1, 3` vanish, so each partial sum is minus its tail `m > M`:

  * **`Cx.jn0_P1_nonneg`**: `P̂_M′(0) ≥ 0` for every `M` (each tail term has `−p₁(λ) = λ(λ² − (15/4)λ + 15/8) > 0`);
  * **`Cx.jn0_x_lb`**: `P̂_M′(0) ≥ (1/2)Λ³e^{−Λ}`, `Λ = λ_{M+1}` (the first tail term);
  * **`Cx.jn0_P3_abs`**: `|P̂_M‴(0)| ≤ Z_M := 92160·e^{−Λ/2}` for `M ≥ 3` (`|p₃(λ)| ≤ 2λ⁵` for `λ ≥ 50` and
    `λ⁵e^{−λ/2} ≤ 2⁵·6!/(n+1)²`, `Cx.jo_lpe`);
  * **`Cx.jn0_xZ`**: `6·Z_M³ ≤ P̂_M′(0)` for `M ≥ 3` (`Λ ≥ 25·3.12 = 78`, `e^{−Λ/2} ≤ 2^{−39}`).

  These feed the near-zero Taylor bound for `E_M` (CxJgENear). The Turán inequalities for the Taylor coefficients of
  `Ξ` are an unconditional family in the literature (Csordas–Norfolk–Varga 1986); they do not bear on RH, which is
  open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgEDef

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "joqrN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
    invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; (try iring)))


/-! ## Coefficient lists -/

/-- Entrywise rational equality of two lists of the same length. -/
def jz_leq : List Q → List Q → Bool
  | [], [] => true
  | a :: p, b :: q => decide (Q.Eqv a b) && jz_leq p q
  | _, _ => false

/-- All entries are `≥ 0`. -/
def jz_nn : List Q → Bool
  | [] => true
  | c :: p => decide (Q.Le 0 c) && jz_nn p

theorem jz_Pv_resp : ∀ (p : List Q) {x y : R}, R.Eqv x y → R.Eqv (jePv p x) (jePv p y)
  | [], _, _, _ => R.eqv_refl _
  | _ :: p, _, _, h => R.add_respects (R.eqv_refl _) (R.mul_respects h (jz_Pv_resp p h))

theorem jz_Pv_congr : ∀ (p q : List Q), jz_leq p q = true → ∀ x, R.Eqv (jePv p x) (jePv q x)
  | [], [], _, _ => R.eqv_refl _
  | a :: p, b :: q, h, x => by
    simp only [jz_leq, Bool.and_eq_true, decide_eq_true_eq] at h
    exact R.add_respects (R.ofQ_eqv h.1) (R.mul_respects (R.eqv_refl _) (jz_Pv_congr p q h.2 x))
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h

theorem jz_zero_add0 : R.Eqv (R.ofQ 0) (R.ofQ 0 + R.ofQ 0) :=
  RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => by joqr

theorem jz_Pv_nonneg : ∀ (p : List Q), jz_nn p = true → ∀ {y : R}, R.Le (R.ofQ 0) y → R.Le (R.ofQ 0) (jePv p y)
  | [], _, _, _ => R.le_refl _
  | c :: p, h, y, hy => by
    simp only [jz_nn, Bool.and_eq_true, decide_eq_true_eq] at h
    exact R.le_of_eqv_of_le jz_zero_add0 (R.add_le_add (R.ofQ_le h.1) (R.mul_nonneg hy (jz_Pv_nonneg p h.2 hy)))

/-- `p₁ = [0, −15/8, 15/4, −1]`. -/
def jzq1 : List Q := [0, -(mq 15 * invSucc 7), mq 15 * invSucc 3, -1]

/-- `p₃ = [0, −375/128, 1635/64, −529/16, 45/4, −1]`. -/
def jzq3 : List Q := [0, -(mq 375 * invSucc 127), mq 1635 * invSucc 63, -(mq 529 * invSucc 15), mq 45 * invSucc 3, -1]

theorem jz_pk1 : jz_leq (jePk 1) jzq1 = true := by decide +kernel
theorem jz_pk3 : jz_leq (jePk 3) jzq3 = true := by decide +kernel

theorem jz_Ps1 (x : R) : R.Eqv (jePv jzq1 x) (joPs jcC1 x 5) := by
  refine R.eqv_trans ?_ (R.eqv_symm (jo_Ps_c1 x))
  exact RE.eqv [x] (e1 := .add (.const 0) (.mul (.var 0) (.add (.const (-(mq 15 * invSucc 7))) (.mul (.var 0)
      (.add (.const (mq 15 * invSucc 3)) (.mul (.var 0) (.add (.const (-1)) (.mul (.var 0) (.const 0)))))))))
    (e2 := .add (.add (.neg (.mul (.mul (.var 0) (.var 0)) (.var 0))) (.mul (.const (mq 15 * invSucc 3)) (.mul (.var 0) (.var 0))))
      (.neg (.mul (.const (mq 15 * invSucc 7)) (.var 0)))) fun v => by joqr

theorem jz_Ps3 (x : R) : R.Eqv (jePv jzq3 x) (joPs jcC3 x 5) := by
  show R.Eqv _ (R.ofQ (0) * (R.ofQ 1) + R.ofQ (-(mq 375 * invSucc 127)) * (R.ofQ 1 * x) + R.ofQ (mq 1635 * invSucc 63) * (R.ofQ 1 * x * x) + R.ofQ (-(mq 529 * invSucc 15)) * (R.ofQ 1 * x * x * x) + R.ofQ (mq 45 * invSucc 3) * (R.ofQ 1 * x * x * x * x) + R.ofQ (-1) * (R.ofQ 1 * x * x * x * x * x))
  exact RE.eqv [x] (e1 := .add (.const 0) (.mul (.var 0) (.add (.const (-(mq 375 * invSucc 127))) (.mul (.var 0)
      (.add (.const (mq 1635 * invSucc 63)) (.mul (.var 0) (.add (.const (-(mq 529 * invSucc 15))) (.mul (.var 0)
        (.add (.const (mq 45 * invSucc 3)) (.mul (.var 0) (.add (.const (-1)) (.mul (.var 0) (.const 0)))))))))))))
    (e2 := .add (.add (.add (.add (.add (.mul (.const 0) (.const 1)) (.mul (.const (-(mq 375 * invSucc 127))) (.mul (.const 1) (.var 0))))
      (.mul (.const (mq 1635 * invSucc 63)) (.mul (.mul (.const 1) (.var 0)) (.var 0))))
      (.mul (.const (-(mq 529 * invSucc 15))) (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 0))))
      (.mul (.const (mq 45 * invSucc 3)) (.mul (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 0)) (.var 0))))
      (.mul (.const (-1)) (.mul (.mul (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0)))) fun v => by joqrN

theorem jz_P1 (x : R) : R.Eqv (jePv (jePk 1) x) (joPs jcC1 x 5) := R.eqv_trans (jz_Pv_congr _ _ jz_pk1 x) (jz_Ps1 x)
theorem jz_P3 (x : R) : R.Eqv (jePv (jePk 3) x) (joPs jcC3 x 5) := R.eqv_trans (jz_Pv_congr _ _ jz_pk3 x) (jz_Ps3 x)

/-! ## Polynomial bounds -/

/-- `−p₁(x) ≥ x³/2` for `x ≥ 8`. -/
theorem jz_p1_bd {x : R} (hx : R.Le (R.ofQ (mq 8)) x) :
    R.Le (R.ofQ (invSucc 1) * (x * x * x)) (-(jePv jzq1 x)) := by
  have hy : R.Le (R.ofQ 0) (x + -R.ofQ (mq 8)) := R.sub_nonneg hx
  have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le (by decide)) hx
  have hA : R.Le (R.ofQ 0) ((x + -R.ofQ (mq 8)) * R.ofQ (invSucc 1) + R.ofQ (invSucc 3)) :=
    R.le_of_eqv_of_le jz_zero_add0 (R.add_le_add (R.mul_nonneg hy (R.ofQ_le (by decide))) (R.ofQ_le (by decide)))
  have hB : R.Le (R.ofQ 0) (x * ((x + -R.ofQ (mq 8)) * R.ofQ (invSucc 1) + R.ofQ (invSucc 3)) + R.ofQ (mq 15 * invSucc 7)) :=
    R.le_of_eqv_of_le jz_zero_add0 (R.add_le_add (R.mul_nonneg hx0 hA) (R.ofQ_le (by decide)))
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.mul_nonneg hx0 hB) ?_)
  exact RE.eqv [x] (e1 := .mul (.var 0) (.add (.mul (.var 0) (.add (.mul (.add (.var 0) (.neg (.const (mq 8)))) (.const (invSucc 1)))
      (.const (invSucc 3)))) (.const (mq 15 * invSucc 7))))
    (e2 := .add (.neg (.add (.const 0) (.mul (.var 0) (.add (.const (-(mq 15 * invSucc 7))) (.mul (.var 0)
      (.add (.const (mq 15 * invSucc 3)) (.mul (.var 0) (.add (.const (-1)) (.mul (.var 0) (.const 0))))))))))
      (.neg (.mul (.const (invSucc 1)) (.mul (.mul (.var 0) (.var 0)) (.var 0))))) fun v => by joqr

/-- Shifted coefficients of `2x⁵ − p₃(x)` at `x = 50 + y`. -/
def jzr3a : List Q := [mq 55760421875 * invSucc 63, mq 11311413375 * invSucc 127, mq 229515765 * invSucc 63,
  mq 1164529 * invSucc 15, mq 2955 * invSucc 3, mq 3]
/-- Shifted coefficients of `2x⁵ + p₃(x)` at `x = 50 + y`. -/
def jzr3b : List Q := [mq 24239578125 * invSucc 63, mq 4688586625 * invSucc 127, mq 90484235 * invSucc 63,
  mq 435471 * invSucc 15, mq 1045 * invSucc 3, mq 1]

theorem jz_r3a : jz_nn jzr3a = true := by decide +kernel
theorem jz_r3b : jz_nn jzr3b = true := by decide +kernel

/-- `|p₃(x)| ≤ 2x⁵` for `x ≥ 50`. -/
theorem jz_p3_bd {x : R} (hx : R.Le (R.ofQ (mq 50)) x) :
    R.Le (R.abs (jePv jzq3 x)) (R.ofQ (mq 2) * R.pw x 5) := by
  have hy : R.Le (R.ofQ 0) (x + -R.ofQ (mq 50)) := R.sub_nonneg hx
  refine R.abs_le_of_both (R.le_of_sub_nonneg (R.le_of_le_of_eqv (jz_Pv_nonneg _ jz_r3a hy) ?_))
    (R.le_of_sub_nonneg (R.le_of_le_of_eqv (jz_Pv_nonneg _ jz_r3b hy) ?_))
  · exact RE.eqv [x]
      (e1 := .add (.const (mq 55760421875 * invSucc 63)) (.mul (.add (.var 0) (.neg (.const (mq 50))))
        (.add (.const (mq 11311413375 * invSucc 127)) (.mul (.add (.var 0) (.neg (.const (mq 50))))
        (.add (.const (mq 229515765 * invSucc 63)) (.mul (.add (.var 0) (.neg (.const (mq 50))))
        (.add (.const (mq 1164529 * invSucc 15)) (.mul (.add (.var 0) (.neg (.const (mq 50))))
        (.add (.const (mq 2955 * invSucc 3)) (.mul (.add (.var 0) (.neg (.const (mq 50))))
        (.add (.const (mq 3)) (.mul (.add (.var 0) (.neg (.const (mq 50)))) (.const 0)))))))))))))
      (e2 := .add (.mul (.const (mq 2)) (.mul (.mul (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0)))
        (.neg (.add (.const 0) (.mul (.var 0) (.add (.const (-(mq 375 * invSucc 127))) (.mul (.var 0)
        (.add (.const (mq 1635 * invSucc 63)) (.mul (.var 0) (.add (.const (-(mq 529 * invSucc 15))) (.mul (.var 0)
        (.add (.const (mq 45 * invSucc 3)) (.mul (.var 0) (.add (.const (-1)) (.mul (.var 0) (.const 0)))))))))))))))
      fun v => by joqrN
  · exact RE.eqv [x]
      (e1 := .add (.const (mq 24239578125 * invSucc 63)) (.mul (.add (.var 0) (.neg (.const (mq 50))))
        (.add (.const (mq 4688586625 * invSucc 127)) (.mul (.add (.var 0) (.neg (.const (mq 50))))
        (.add (.const (mq 90484235 * invSucc 63)) (.mul (.add (.var 0) (.neg (.const (mq 50))))
        (.add (.const (mq 435471 * invSucc 15)) (.mul (.add (.var 0) (.neg (.const (mq 50))))
        (.add (.const (mq 1045 * invSucc 3)) (.mul (.add (.var 0) (.neg (.const (mq 50))))
        (.add (.const (mq 1)) (.mul (.add (.var 0) (.neg (.const (mq 50)))) (.const 0)))))))))))))
      (e2 := .add (.mul (.const (mq 2)) (.mul (.mul (.mul (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.var 0)) (.var 0)) (.var 0)))
        (.neg (.neg (.add (.const 0) (.mul (.var 0) (.add (.const (-(mq 375 * invSucc 127))) (.mul (.var 0)
        (.add (.const (mq 1635 * invSucc 63)) (.mul (.var 0) (.add (.const (-(mq 529 * invSucc 15))) (.mul (.var 0)
        (.add (.const (mq 45 * invSucc 3)) (.mul (.var 0) (.add (.const (-1)) (.mul (.var 0) (.const 0))))))))))))))))
      fun v => by joqrN

/-! ## Partial sums at `t = 0` -/

theorem jz_mul_one (a : R) : R.Eqv (a * R.ofQ 1) a := RE.eqv [a] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by joqr
theorem jz_comm (a b : R) : R.Eqv (a * b) (b * a) := RE.eqv [a, b] (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0)) fun v => by joqr
theorem jz_zero_add (a : R) : R.Eqv a (R.ofQ 0 + a) := RE.eqv [a] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by joqr

theorem jz_H0 (k : Nat) (c : Nat → Q) (hc : ∀ x, R.Eqv (jePv (jePk k) x) (joPs c x 5)) (m : Nat) :
    R.Eqv (jeH (jePk k) m (R.ofQ 0)) (jTm c m).re := by
  have hx : R.Eqv (jmA m * R.exp (R.ofQ 0)) (lamN m) := R.eqv_trans (R.mul_respects (R.eqv_refl _) R.exp_zero) (jz_mul_one _)
  exact R.eqv_trans (R.mul_respects (R.exp_respects (R.neg_respects hx)) (R.eqv_trans (jz_Pv_resp _ hx) (hc _))) (jz_comm _ _)

theorem jz_Qh (k : Nat) (c : Nat → Q) (hc : ∀ x, R.Eqv (jePv (jePk k) x) (joPs c x 5)) :
    ∀ M, R.Eqv (jeQh k (R.ofQ 0) M) (esum (jTm c) (M + 1)).re
  | 0 => R.eqv_trans (jz_H0 k c hc 0) (jz_zero_add _)
  | M + 1 => R.add_respects (jz_Qh k c hc M) (jz_H0 k c hc (M + 1))

theorem jz_neg_of (a b s : R) (h : R.Eqv s (a + b)) (h0 : R.Eqv s (R.ofQ 0)) : R.Eqv a (-b) := by
  have e : R.Eqv (a + b) (R.ofQ 0) := R.eqv_trans (R.eqv_symm h) h0
  refine R.eqv_trans (RE.eqv [a, b] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) fun v => by joqr) ?_
  refine R.eqv_trans (R.add_respects e (R.eqv_refl _)) ?_
  exact RE.eqv [b] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0)) fun v => by joqr

/-- A vanishing sum: the partial sum up to `M` is minus the tail. -/
theorem jz_split {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) (h0 : Eqv (dLim f hf) (ofR (R.ofQ 0))) (M : Nat) :
    R.Eqv (esum f (M + 1)).re (-(dLim (fun i => f (M + 1 + i)) (DBound_shift hf (M + 1))).re) :=
  jz_neg_of _ _ _ (dLim_shiftM hf (M + 1)).1 h0.1

theorem jz_Q1 (M : Nat) :
    R.Eqv (jeQh 1 (R.ofQ 0) M) (-(dLim (fun i => jTm jcC1 (M + 1 + i)) (DBound_shift jo_dbT_c1 (M + 1))).re) :=
  R.eqv_trans (jz_Qh 1 jcC1 jz_P1 M) (jz_split jo_dbT_c1 (jo_id_c1 jo_dbT_c1) M)

theorem jz_Q3 (M : Nat) :
    R.Eqv (jeQh 3 (R.ofQ 0) M) (-(dLim (fun i => jTm jcC3 (M + 1 + i)) (DBound_shift jo_dbT_c3 (M + 1))).re) :=
  R.eqv_trans (jz_Qh 3 jcC3 jz_P3 M) (jz_split jo_dbT_c3 (jo_id_c3 jo_dbT_c3) M)

/-! ## The `p₁` tail is positive -/

theorem jz_nat8 {n : Nat} (hn : 1 ≤ n) : 8 ≤ 2 * ((n + 1) * (n + 1)) := by
  have h : 2 * 2 ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem jz_nat50 {n : Nat} (hn : 4 ≤ n) : 50 ≤ 2 * ((n + 1) * (n + 1)) := by
  have h : 5 * 5 ≤ (n + 1) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem jz_lam_ge {n a : Nat} (h : a ≤ 2 * ((n + 1) * (n + 1))) : R.Le (R.ofQ (mq a)) (lamN n) :=
  R.le_trans (R.ofQ_le (mq_le_of h)) (lamN_ge n)

theorem jz_negmul (a e : R) : R.Eqv (-(a * e)) ((-a) * e) :=
  RE.eqv [a, e] (e1 := .neg (.mul (.var 0) (.var 1))) (e2 := .mul (.neg (.var 0)) (.var 1)) fun v => by joqr

/-- **`−p₁(λₙ)e^{−λₙ} ≥ (1/2)λₙ³e^{−λₙ}`** for `n ≥ 1`. -/
theorem jz_c1_term {n : Nat} (hn : 1 ≤ n) :
    R.Le (R.ofQ (invSucc 1) * (lamN n * lamN n * lamN n) * R.exp (-lamN n)) (-(jTm jcC1 n).re) := by
  have h8 := jz_lam_ge (jz_nat8 hn)
  refine R.le_trans (R.mul_le_mul_nonneg (jz_p1_bd h8) (R.exp_nonneg _)) (R.le_of_eqv ?_)
  exact R.eqv_trans (R.eqv_symm (jz_negmul _ _)) (R.neg_respects (R.mul_respects (jz_Ps1 _) (R.eqv_refl _)))

theorem jz_c1_nonneg {n : Nat} (hn : 1 ≤ n) : R.Le (R.ofQ 0) (-(jTm jcC1 n).re) :=
  R.le_trans (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (by decide))
    (R.mul_nonneg (R.mul_self_nonneg _) (lamN_nonneg n))) (R.exp_nonneg _)) (jz_c1_term hn)

theorem jz_re_m1 (z : Cx) : R.Eqv (ofR (R.ofQ (-1)) * z).re (-z.re) :=
  RE.eqv [z.re, z.im] (e1 := .add (.mul (.const (-1)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (e2 := .neg (.var 0))
    fun v => by joqr

theorem jz_dsum_mono {g : Nat → Cx} (h : ∀ n, R.Le (R.ofQ 0) (g n).re) : ∀ N, R.Le (g 0).re (dsum g N).re
  | 0 => R.le_refl _
  | N + 1 => R.le_trans (R.le_of_eqv (RE.eqv [(g 0).re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by joqr))
      (R.add_le_add (jz_dsum_mono h N) (h (N + 1)))

/-- **`P̂_M′(0) ≥ (1/2)Λ³e^{−Λ}`**, `Λ = λ_{M+1}` (the first tail term of `Cx.jo_id_c1`). -/
theorem jn0_x_lb (M : Nat) :
    R.Le (R.ofQ (invSucc 1) * (lamN (M + 1) * lamN (M + 1) * lamN (M + 1)) * R.exp (-lamN (M + 1)))
      (jeQh 1 (R.ofQ 0) M) := by
  have hT := DBound_shift jo_dbT_c1 (M + 1)
  have hg := jo_db_cmul (ofR (R.ofQ (-1))) (Kc := 1) (jo_norm_q _ (by decide)) hT
  have hc := dLim_cmul (ofR (R.ofQ (-1))) hT hg
  have hge := dLim_re_ge hg (c := (ofR (R.ofQ (-1)) * jTm jcC1 (M + 1 + 0)).re) 0 fun N _ =>
    jz_dsum_mono (fun n => R.le_of_le_of_eqv (jz_c1_nonneg (by omega))
      (R.eqv_symm (jz_re_m1 _))) N
  refine R.le_trans (jz_c1_term (n := M + 1) (Nat.le_add_left 1 M)) ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (jz_re_m1 _))) (R.le_trans hge (R.le_of_eqv ?_))
  exact R.eqv_trans hc.1 (R.eqv_trans (jz_re_m1 _) (R.eqv_symm (jz_Q1 M)))

/-- **`P̂_M′(0) ≥ 0`** for every `M`. -/
theorem jn0_P1_nonneg (M : Nat) : R.Le (R.ofQ 0) (jeQh 1 (R.ofQ 0) M) :=
  R.le_trans (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (by decide))
    (R.mul_nonneg (R.mul_self_nonneg _) (lamN_nonneg _))) (R.exp_nonneg _)) (jn0_x_lb M)

/-! ## The `p₃` tail is small -/

/-- `Λ = λ_{M+1} ≤ λₙ` for `n ≥ M + 1`. -/
theorem jz_lam_mono {a n : Nat} (h : a ≤ n) : R.Le (lamN a) (lamN n) := by
  have hq : Q.Le (mq (a + 1)) (mq (n + 1)) := mq_le_of (by omega)
  have h0 : Q.Le 0 (mq (a + 1)) := ofInt_nonneg _
  refine R.le_of_eqv_of_le (R.exp_Lm a) (R.le_of_le_of_eqv ?_ (R.eqv_symm (R.exp_Lm n)))
  exact R.mul_le_mul_left' (R.le_trans (R.ofQ_le (by decide)) R.two_le_pi)
    (rmul_le2 (R.ofQ_le hq) (R.ofQ_le hq) (R.ofQ_le (Q.le_trans h0 hq)) (R.ofQ_le h0))

theorem jz_exp_half (L : R) :
    R.Eqv (R.exp (-L)) (R.exp (-(R.ofQ (invSucc 1) * L)) * R.exp (-(R.ofQ (invSucc 1) * L))) :=
  R.eqv_trans (R.exp_respects (RE.eqv [L] (e1 := .neg (.var 0))
    (e2 := .add (.neg (.mul (.const (invSucc 1)) (.var 0))) (.neg (.mul (.const (invSucc 1)) (.var 0)))) fun v => by joqr))
    (R.exp_add _ _)

theorem jz_abs_mulE {p B E : R} (h : R.Le (R.abs p) B) (hE : R.Le (R.ofQ 0) E) : R.Le (R.abs (p * E)) (B * E) :=
  R.le_of_eqv_of_le (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg hE)))
    (R.mul_le_mul_nonneg h hE)

/-- `e^{−Λ/2}` for `Λ = λ_{M+1}`. -/
abbrev jzE (M : Nat) : R := R.exp (-(R.ofQ (invSucc 1) * lamN (M + 1)))

/-- **`Z_M = 92160·e^{−λ_{M+1}/2}`.** -/
abbrev jn0Z (M : Nat) : R := R.ofQ (mq 92160) * jzE M

theorem jz_c3_alg (P Eh : R) : R.Eqv (R.ofQ (mq 2) * P * (Eh * Eh)) (R.ofQ (mq 2) * (P * Eh) * Eh) :=
  RE.eqv [P, Eh] (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.var 1) (.var 1)))
    (e2 := .mul (.mul (.const (mq 2)) (.mul (.var 0) (.var 1))) (.var 1)) fun v => by joqr

theorem jz_c3_fin (Eh E r : R) (hE0 : R.Le (R.ofQ 0) Eh) (hEE : R.Le Eh E) (hr0 : R.Le (R.ofQ 0) r) :
    R.Le (R.ofQ (mq 2) * (R.ofQ (mq (2 ^ 5 * fact (5 + 1))) * r) * Eh) ((R.ofQ (mq 46080) * E) * r) := by
  have h1 : R.Le (R.ofQ (mq 2) * (R.ofQ (mq (2 ^ 5 * fact (5 + 1))) * r) * Eh)
      (R.ofQ (mq 2) * (R.ofQ (mq (2 ^ 5 * fact (5 + 1))) * r) * E) :=
    R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (by decide)) (R.mul_nonneg (R.ofQ_le (by decide)) hr0)) hEE
  refine R.le_trans h1 (R.le_of_eqv ?_)
  refine R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects
    (R.ofQ_eqv (by decide +kernel : Q.Eqv (mq (2 ^ 5 * fact (5 + 1))) (mq 23040))) (R.eqv_refl _))) (R.eqv_refl _)) ?_
  exact RE.eqv [r, E] (e1 := .mul (.mul (.const (mq 2)) (.mul (.const (mq 23040)) (.var 0))) (.var 1))
    (e2 := .mul (.mul (.const (mq 46080)) (.var 1)) (.var 0)) fun v => by joqrN

/-- **`|p₃(λₙ)|e^{−λₙ} ≤ 46080·e^{−Λ/2}/(i+1)²`**, `n = M + 1 + i`, `M ≥ 3`. -/
theorem jz_c3_term {M : Nat} (hM : 3 ≤ M) (i : Nat) :
    R.Le (norm (jTm jcC3 (M + 1 + i)))
      ((R.ofQ (mq 46080) * jzE M) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) i) := by
  have h50 := jz_lam_ge (n := M + 1 + i) (jz_nat50 (by omega))
  have hEh0 := R.exp_nonneg (-(R.ofQ (invSucc 1) * lamN (M + 1 + i)))
  have hp := jz_abs_mulE (jz_p3_bd h50) (R.mul_nonneg hEh0 hEh0)
  have hEE : R.Le (R.exp (-(R.ofQ (invSucc 1) * lamN (M + 1 + i)))) (jzE M) :=
    R.exp_mono (R.neg_le_neg (R.mul_le_mul_ofQ (invSucc_nonneg 1) (jz_lam_mono (by omega))))
  have hlpe := jo_lpe 5 (M + 1 + i)
  have hr : R.Le (R.ofQ (invSucc (M + 1 + i)) * R.ofQ (invSucc (M + 1 + i))) (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) i) := by
    have hq : Q.Le (invSucc (M + 1 + i)) (invSucc i) := invSucc_anti (by omega)
    refine R.le_of_le_of_eqv (rmul_le2 (R.ofQ_le hq) (R.ofQ_le hq) (R.ofQ_le (invSucc_nonneg _)) (R.ofQ_le (invSucc_nonneg _)))
      (R.eqv_symm (rpow2 i))
  refine R.le_of_eqv_of_le (norm_ofR _) ?_
  refine R.le_of_eqv_of_le (R.abs_respects (R.mul_respects (R.eqv_symm (jz_Ps3 _)) (jz_exp_half _))) ?_
  refine R.le_trans hp (R.le_trans (R.le_of_eqv (jz_c3_alg _ _)) ?_)
  refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_ofQ (by decide) hlpe) hEh0) ?_
  refine R.le_trans (jz_c3_fin _ _ _ hEh0 hEE (R.mul_self_nonneg _)) ?_
  exact R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (by decide)) (R.exp_nonneg _)) hr

/-- **`|P̂_M‴(0)| ≤ Z_M = 92160·e^{−λ_{M+1}/2}`** for `M ≥ 3`. -/
theorem jn0_P3_abs (M : Nat) (hM : 3 ≤ M) : R.Le (R.abs (jeQh 3 (R.ofQ 0) M)) (jn0Z M) := by
  have hb := dLim_norm_real (DBound_shift jo_dbT_c3 (M + 1)) (c := R.ofQ (mq 46080) * jzE M)
    (R.mul_nonneg (R.ofQ_le (by decide)) (R.exp_nonneg _)) (jz_c3_term hM)
  refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (jz_Q3 M)) (R.abs_neg_eqv _)) ?_
  refine R.le_trans (abs_re_le _) (R.le_trans hb (R.le_of_eqv ?_))
  exact RE.eqv [jzE M] (e1 := .mul (.mul (.const (mq 46080)) (.var 0)) (.const (mq (0 + 2))))
    (e2 := .mul (.const (mq 92160)) (.var 0)) fun v => by joqrN

/-! ## `6 Z³ ≤ x` -/

theorem jz_Lam78 {M : Nat} (hM : 3 ≤ M) : R.Le (R.ofQ (mq 78)) (lamN (M + 1)) := by
  have h5 : Q.Le (mq 5) (mq (M + 1 + 1)) := mq_le_of (by omega)
  have h55 := rmul_le2 (R.ofQ_le h5) (R.ofQ_le h5) (R.ofQ_le (Q.le_trans (by decide) h5)) (R.ofQ_le (by decide))
  have hp := rmul_le2 pi_ge_312 h55 (R.le_trans (R.ofQ_le (by decide)) pi_ge_312)
    (R.mul_nonneg (R.ofQ_le (by decide)) (R.ofQ_le (by decide)))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_of_le_of_eqv hp (R.eqv_symm (R.exp_Lm (M + 1))))
  exact RE.eqv [] (e1 := .const (mq 78)) (e2 := .mul (.const ⟨78, 25, by decide⟩) (.mul (.const (mq 5)) (.const (mq 5))))
    fun v => by simp only [RE.ev]; decide

theorem jz_E39 {M : Nat} (hM : 3 ≤ M) : R.Le (jzE M * R.ofQ (mq 549755813888)) (R.ofQ 1) := by
  have hL := jz_Lam78 hM
  have h39 : R.Le (R.ofQ (mq 39)) (R.ofQ (invSucc 1) * lamN (M + 1)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 39)) (e2 := .mul (.const (invSucc 1)) (.const (mq 78)))
      fun v => by simp only [RE.ev]; decide)) (R.mul_le_mul_ofQ (invSucc_nonneg 1) hL)
  have hE : R.Le (jzE M) (R.exp (-(R.ofQ (mq 39)))) := R.exp_mono (R.neg_le_neg h39)
  refine R.le_trans (R.mul_le_mul_nonneg hE (R.ofQ_le (ofInt_nonneg _))) ?_
  exact R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) (R.le_trans (R.ofQ_le (by decide +kernel : Q.Le (mq 549755813888) (mq (2 ^ 39))))
    (exp_ge_two_pow 39))) (R.le_of_eqv (exp_neg_inv _))

/-- The final comparison in variables. -/
theorem jz_fin (L E : R) (hE0 : R.Le (R.ofQ 0) E) (hEB : R.Le (E * R.ofQ (mq 549755813888)) (R.ofQ 1))
    (hL : R.Le (R.ofQ (mq 78)) L) :
    R.Le (R.ofQ (mq 6) * ((R.ofQ (mq 92160) * E) * ((R.ofQ (mq 92160) * E) * (R.ofQ (mq 92160) * E))))
      (R.ofQ (invSucc 1) * (L * L * L) * (E * E)) := by
  have hEE := R.mul_self_nonneg E
  have hL0 : R.Le (R.ofQ 0) (R.ofQ (mq 78)) := R.ofQ_le (by decide)
  have hL2 := rmul_le2 hL hL (R.le_trans hL0 hL) hL0
  have hL3 := rmul_le2 hL2 hL (R.mul_nonneg (R.le_trans hL0 hL) (R.le_trans hL0 hL)) hL0
  have hk : R.Le (R.ofQ (mq 4696546738176000 * invSucc 549755813887)) (R.ofQ (invSucc 1) * (L * L * L)) := by
    refine R.le_trans (R.ofQ_le (by decide +kernel : Q.Le (mq 4696546738176000 * invSucc 549755813887)
      (invSucc 1 * (mq 78 * mq 78 * mq 78)))) (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_ofQ (invSucc_nonneg 1) hL3))
    exact RE.eqv [] (e1 := .const (invSucc 1 * (mq 78 * mq 78 * mq 78)))
      (e2 := .mul (.const (invSucc 1)) (.mul (.mul (.const (mq 78)) (.const (mq 78))) (.const (mq 78)))) fun v => Q.eqv_refl _
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_ofQ (q := mq 4696546738176000 * invSucc 549755813887) (by decide +kernel)
    (R.mul_le_mul_nonneg hEB hEE)) (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_nonneg hk hEE)))
  · exact RE.eqv [E] (e1 := .mul (.const (mq 6)) (.mul (.mul (.const (mq 92160)) (.var 0)) (.mul (.mul (.const (mq 92160)) (.var 0))
        (.mul (.const (mq 92160)) (.var 0)))))
      (e2 := .mul (.const (mq 4696546738176000 * invSucc 549755813887)) (.mul (.mul (.var 0) (.const (mq 549755813888)))
        (.mul (.var 0) (.var 0)))) fun v => by joqrN
  · exact RE.eqv [E] (e1 := .mul (.const (mq 4696546738176000 * invSucc 549755813887)) (.mul (.const 1) (.mul (.var 0) (.var 0))))
      (e2 := .mul (.const (mq 4696546738176000 * invSucc 549755813887)) (.mul (.var 0) (.var 0))) fun v => by joqrN

/-- **`6·Z_M³ ≤ P̂_M′(0)`** for `M ≥ 3` (with `Z_M ≥ |P̂_M‴(0)|`, `Cx.jn0_P3_abs`). -/
theorem jn0_xZ (M : Nat) (hM : 3 ≤ M) :
    R.Le (R.ofQ (mq 6) * (jn0Z M * (jn0Z M * jn0Z M))) (jeQh 1 (R.ofQ 0) M) := by
  refine R.le_trans (jz_fin (lamN (M + 1)) (jzE M) (R.exp_nonneg _) (jz_E39 hM) (jz_Lam78 hM)) ?_
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm (jz_exp_half _)))) (jn0_x_lb M)

end Cx

end TDLean.Constructive
