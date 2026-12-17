/-
  TDLean.Constructive.CxWinConvD -- **W1185: the shifted weight `cos(uz)·ĝ(z)` on a vertical line, and integrals of
  `1/t²`-decaying functions are bounded** (move 18 / Θ link, converse, step 4; RH stays open).

  On the vertical line `Re w = a` of the `w = s/2` plane (`z = wC·w + wD = 2t + i(½ − 2a)`, `t = Im w`):
  * **`Cx.wc_cos_bd`**: `‖cos(uz)‖ ≤ 2e^{Yu}` for `u ≥ 0`, `|Im z| ≤ Y` (`|e^{±iuz}| = e^{∓u Im z}`, the norm being
    the ℓ¹ norm of the tower);
  * **`Cx.wc_adW_dec`**: for any admissible weight `A` and `−1/4 ≤ Re w ≤ 3/4`, `|Im w| ≥ n`:
    `‖adW A (w)‖·(1 + |Im w|) ≤ 4·A.CH/(n+1)²` (the argument of `Cx.gW_rE_bd3` on any vertical line);
  * **`Cx.wc_qadm_line`**: for the weight of `qSh u` (`qAdm u = cos(u·)·ĝ`), `1/4 ≤ Re w ≤ a`:
    `‖adW (qAdm u) (w)‖·(1 + |Im w|) ≤ 2e^{(2a − 1/2)u}·4·CH₀/(n+1)²` with `CH₀ = S0.adm.CH` independent of `u` —
    the exponent `2a − ½ = |Im z|` is the distance of the line from the critical line in the `s`-plane;
  * dyadic pieces with `1/t²` decay (the geometric variant of `Cx.dyad_pos`, W399): `Cx.wc_dyad2_piece`,
    `Cx.wc_dyad2_pos` (`‖∫₁ᵇ h‖ ≤ 4B`), `Cx.wc_dyad2_neg`, and **`Cx.wc_line_int`**: if `‖h(t)‖ ≤ B/(n+1)²` whenever
    `n ≤ |t| ≤ y`, then `‖∫_{−y}^{y} h‖ ≤ 12B` — uniformly in `y`.

  Nothing here concerns the zeros of `ζ`; nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinConvC
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-! ## `cos(uz)` off the real axis -/

theorem wc_exp_part {c z : Cx} {E : R} (h : R.Le (c * z).re E) : R.Le (norm (paE c z)) (R.ofQ (mq 2) * R.exp E) :=
  R.le_of_eqv_of_le (R.eqv_symm (norm_respects (paE_eqv c z))) (R.le_trans (norm_exp_le2 _)
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.exp_mono h)))

/-- **`‖cos(uz)‖ ≤ 2e^{Yu}`** for `u ≥ 0`, `|Im z| ≤ Y`. -/
theorem wc_cos_bd {u : R} (hu : R.Le (R.ofQ 0) u) {z : Cx} {Y : R} (hY : R.Le (R.abs z.im) Y) :
    R.Le (norm (qsCos u z)) (R.ofQ (mq 2) * R.exp (Y * u)) := by
  have hab : R.Le (R.abs (u * z.im)) (Y * u) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg hu) (R.eqv_refl _))))
      (R.le_trans (R.mul_le_mul_left' hu hY) (R.le_of_eqv (RE.eqv [u, Y] (e1 := .mul (.var 0) (.var 1))
        (e2 := .mul (.var 1) (.var 0)) fun v => by qrc)))
  have e1 := wc_exp_part (c := cIm u) (z := z) (E := Y * u)
    (R.le_trans (R.le_of_eqv (qs_re_pos u z)) (R.le_trans (R.neg_le_abs _) hab))
  have e2 := wc_exp_part (c := -cIm u) (z := z) (E := Y * u)
    (R.le_trans (R.le_of_eqv (qs_re_neg u z)) (R.le_trans (R.le_abs_self' _) hab))
  have hE : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.exp (Y * u)) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg _)
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (norm_ofR_inv 1) (R.le_trans (norm_add_le _ _)
    (R.add_le_add e1 e2)) (R.ofQ_le (invSucc_nonneg 1)) (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [R.exp (Y * u)] (e1 := .mul (.const (invSucc 1)) (.add (.mul (.const (mq 2)) (.var 0))
    (.mul (.const (mq 2)) (.var 0)))) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qrc

/-! ## The weight on a vertical line -/

theorem wc_wz (z : Cx) : Eqv (wC * z + wD) ⟨R.ofQ (mq 2) * z.im, R.ofQ (invSucc 1) + -(R.ofQ (mq 2) * z.re)⟩ :=
  ⟨RE.eqv [z.re, z.im] (e1 := .add (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const (-mq 2)) (.var 1)))) (.const 0))
      (e2 := .mul (.const (mq 2)) (.var 1)) fun v => by qrc,
    RE.eqv [z.re, z.im] (e1 := .add (.add (.mul (.const 0) (.var 1)) (.mul (.const (-mq 2)) (.var 0))) (.const (invSucc 1)))
      (e2 := .add (.const (invSucc 1)) (.neg (.mul (.const (mq 2)) (.var 0)))) fun v => by qrc⟩

/-- **`‖adW A (w)‖·(1 + |Im w|) ≤ 4·A.CH/(n+1)²`** for `−1/4 ≤ Re w ≤ 3/4`, `|Im w| ≥ n`. -/
theorem wc_adW_dec (A : AdmW) {z : Cx} (h1 : R.Le (R.ofQ (-invSucc 3)) z.re) (h2 : R.Le z.re (R.ofQ (invSucc 3 + invSucc 1)))
    {n : Nat} (hn : R.Le (R.ofQ (mq n)) (R.abs z.im)) :
    R.Le (norm ((adW A) z) * (R.ofQ 1 + R.abs z.im)) (R.ofQ (mq (4 * A.CH) * (invSucc n * invSucc n))) := by
  have hT : Eqv ((adW A) z) (A.H ⟨R.ofQ (mq 2) * z.im, R.ofQ (invSucc 1) + -(R.ofQ (mq 2) * z.re)⟩) := A.ent.eF (wc_wz z)
  have h1a0 : R.Le (R.ofQ 0) (R.ofQ 1 + R.abs z.im) := R.le_trans (R.ofQ_le (by decide)) (wp_le_add _ (R.abs_nonneg _))
  refine R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (norm_respects hT)) h1a0) ?_
  generalize hu : (⟨R.ofQ (mq 2) * z.im, R.ofQ (invSucc 1) + -(R.ofQ (mq 2) * z.re)⟩ : Cx) = u
  have hure : R.Eqv u.re (R.ofQ (mq 2) * z.im) := by rw [← hu]; exact R.eqv_refl _
  have huim : R.Eqv u.im (R.ofQ (invSucc 1) + -(R.ofQ (mq 2) * z.re)) := by rw [← hu]; exact R.eqv_refl _
  have hm2 : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg 2)
  have a1 : R.Le u.im (R.ofQ (mq 1)) := by
    refine R.le_trans (R.le_of_eqv huim) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg
      (R.mul_le_mul_left' hm2 h1))) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.const (invSucc 1)) (.neg (.mul (.const (mq 2)) (.const (-invSucc 3)))))
      (e2 := .const (mq 1)) fun v => by simp only [RE.ev]; decide
  have a2 : R.Le (-u.im) (R.ofQ (mq 1)) := by
    refine R.le_trans (R.le_of_eqv (R.neg_respects huim)) (R.le_trans (R.le_of_eqv (RE.eqv [z.re]
      (e1 := .neg (.add (.const (invSucc 1)) (.neg (.mul (.const (mq 2)) (.var 0)))))
      (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.neg (.const (invSucc 1)))) fun v => by qrc))
      (R.le_trans (R.add_le_add (R.mul_le_mul_left' hm2 h2) (R.le_refl _)) (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.mul (.const (mq 2)) (.const (invSucc 3 + invSucc 1))) (.neg (.const (invSucc 1))))
      (e2 := .const (mq 1)) fun v => by simp only [RE.ev]; decide
  have hd := A.dec u (R.abs_le_of_both a1 a2)
  have eY : R.Eqv (R.ofQ 1 + u.re * u.re) (R.ofQ 1 + R.ofQ (mq 4) * (R.abs z.im * R.abs z.im)) := by
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects hure hure)) ?_
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (abs_sq_eqv _))))
    exact RE.eqv [z.im] (e1 := .add (.const 1) (.mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 0))))
      (e2 := .add (.const 1) (.mul (.const (mq 4)) (.mul (.var 0) (.var 0)))) fun v => by qrc
  generalize R.abs z.im = a at hn eY h1a0 ⊢
  generalize R.ofQ 1 + u.re * u.re = Y at hd eY
  have ha0 : R.Le (R.ofQ 0) a := R.le_trans (R.ofQ_le (ofInt_nonneg n)) hn
  have h1a : R.Le (R.ofQ 0) (R.ofQ 1 + a) := h1a0
  have s1 := R.le_trans (sq1_le a) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm eY)))
  have s2 := R.le_trans (lin1_le a) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm eY)))
  have h2Y : R.Le (R.ofQ 0) (R.ofQ (mq 2) * Y) := R.le_trans h1a s2
  have s3 := rmul_le2 s1 s2 h2Y h1a
  have s4 : R.Le (R.ofQ (mq (n + 1))) (R.ofQ 1 + a) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (n + 1))) (e2 := .add (.const 1) (.const (mq n))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring))
      (R.add_le_add (R.le_refl _) hn)
  have hq0 : R.Le (R.ofQ 0) (R.ofQ (mq (n + 1))) := R.ofQ_le (ofInt_nonneg _)
  have s5 : R.Le ((R.ofQ 1 + a) * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1))))
      ((R.ofQ 1 + a) * ((R.ofQ 1 + a) * (R.ofQ 1 + a))) :=
    R.mul_le_mul_left' h1a (rmul_le2 s4 s4 h1a hq0)
  have hN := norm_nonneg (A.H u)
  have s6 : R.Le (norm (A.H u) * ((R.ofQ 1 + a) * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1)))))
      (R.ofQ (mq (4 * A.CH))) := by
    have e3 : R.Eqv ((R.ofQ 1 + a) * ((R.ofQ 1 + a) * (R.ofQ 1 + a))) ((R.ofQ 1 + a) * (R.ofQ 1 + a) * (R.ofQ 1 + a)) :=
      RE.eqv [R.ofQ 1 + a] (e1 := .mul (.var 0) (.mul (.var 0) (.var 0))) (e2 := .mul (.mul (.var 0) (.var 0)) (.var 0))
        fun v => by qrc
    refine R.le_trans (R.mul_le_mul_left' hN (R.le_trans s5 (R.le_of_eqv e3))) ?_
    refine R.le_trans (R.mul_le_mul_left' hN s3) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm (A.H u), Y] (e1 := .mul (.var 0) (.mul (.mul (.const (mq 2)) (.var 1))
      (.mul (.const (mq 2)) (.var 1)))) (e2 := .mul (.const (mq 4)) (.mul (.var 0) (.mul (.var 1) (.var 1)))) fun v => by qrc))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) hd) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (mq 4)) (.const (mq A.CH))) (e2 := .const (mq (4 * A.CH))) fun v => by
      simp only [RE.ev]; generalize A.CH = c; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  generalize norm (A.H u) = X at s6 hN ⊢
  have e : R.Eqv (X * (R.ofQ 1 + a))
      (X * ((R.ofQ 1 + a) * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1)))) * R.ofQ (invSucc n * invSucc n)) :=
    RE.eqv [X, a] (e1 := .mul (.var 0) (.add (.const 1) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.mul (.add (.const 1) (.var 1)) (.mul (.const (mq (n + 1))) (.const (mq (n + 1))))))
      (.const (invSucc n * invSucc n))) fun v => by qrc
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.mul_le_mul_nonneg s6 (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _)
    (invSucc_nonneg _)))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq (4 * A.CH))) (.const (invSucc n * invSucc n)))
    (e2 := .const (mq (4 * A.CH) * (invSucc n * invSucc n))) fun v => by qrc

/-- **The weight of `qSh u` on `1/4 ≤ Re w ≤ a`**: `‖adW (qAdm u) w‖·(1 + |Im w|) ≤ 2e^{(2a−1/2)u}·4CH₀/(n+1)²`. -/
theorem wc_qadm_line {u : R} (hu : R.Le (R.ofQ 0) u) {a : Q} (ha2 : Q.Le a (invSucc 3 + invSucc 1)) {z : Cx}
    (h1 : R.Le (R.ofQ (invSucc 3)) z.re) (h2 : R.Le z.re (R.ofQ a)) {n : Nat} (hn : R.Le (R.ofQ (mq n)) (R.abs z.im)) :
    R.Le (norm ((adW (qAdm u)) z) * (R.ofQ 1 + R.abs z.im))
      ((R.ofQ (mq 2) * R.exp (R.ofQ (a + a + -invSucc 1) * u)) * R.ofQ (mq (4 * S0.adm.CH) * (invSucc n * invSucc n))) := by
  have h1' : R.Le (R.ofQ (-invSucc 3)) z.re := R.le_trans (R.ofQ_le (by decide)) h1
  have h2' : R.Le z.re (R.ofQ (invSucc 3 + invSucc 1)) := R.le_trans h2 (R.ofQ_le ha2)
  have hD := wc_adW_dec S0.adm h1' h2' hn
  -- `|Im z'| ≤ 2a − 1/2` for `z' = wC·z + wD`
  have him : R.Eqv (wC * z + wD).im (R.ofQ (invSucc 1) + -(R.ofQ (mq 2) * z.re)) := (wc_wz z).2
  have hY : R.Le (R.abs (wC * z + wD).im) (R.ofQ (a + a + -invSucc 1)) := by
    refine R.le_of_eqv_of_le (R.abs_respects him) (R.abs_le_of_both ?_ ?_)
    · refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) h1)))
        (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 1)) (.neg (.mul (.const (mq 2)) (.const (invSucc 3)))))
          (e2 := .add (.add (.mul (.const (mq 2)) (.const (invSucc 3))) (.neg (.const (invSucc 1)))) (.const 0))
          fun v => by simp only [RE.ev]; decide)) ?_)
      refine R.le_trans (R.add_le_add (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.le_trans h1 h2))
        (R.le_refl _)) (R.le_refl _)) (R.le_of_eqv ?_)
      exact RE.eqv [] (e1 := .add (.add (.mul (.const (mq 2)) (.const a)) (.neg (.const (invSucc 1)))) (.const 0))
        (e2 := .const (a + a + -invSucc 1)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring
    · refine R.le_trans (R.le_of_eqv (RE.eqv [z.re] (e1 := .neg (.add (.const (invSucc 1)) (.neg (.mul (.const (mq 2)) (.var 0)))))
        (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.neg (.const (invSucc 1)))) fun v => by qrc)) ?_
      refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) h2) (R.le_refl _)) (R.le_of_eqv ?_)
      exact RE.eqv [] (e1 := .add (.mul (.const (mq 2)) (.const a)) (.neg (.const (invSucc 1))))
        (e2 := .const (a + a + -invSucc 1)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]
          push_cast; iring
  have hC := wc_cos_bd hu hY
  have hE : R.Le (R.ofQ 0) (R.ofQ (mq 2) * R.exp (R.ofQ (a + a + -invSucc 1) * u)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg _)
  have h1a0 : R.Le (R.ofQ 0) (R.ofQ 1 + R.abs z.im) := R.le_trans (R.ofQ_le (by decide)) (wp_le_add _ (R.abs_nonneg _))
  show R.Le (norm (qsCos u (wC * z + wD) * S0.adm.H (wC * z + wD)) * (R.ofQ 1 + R.abs z.im)) _
  refine R.le_trans (R.mul_le_mul_nonneg (norm_mul_le _ _) h1a0) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm (qsCos u (wC * z + wD)), norm (S0.adm.H (wC * z + wD)), R.ofQ 1 + R.abs z.im]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qrc)) ?_
  exact rmul_le2 hC hD hE (R.mul_nonneg (norm_nonneg _) h1a0)

/-! ## Dyadic pieces with `1/t²` decay -/

theorem wc_dy_q (K : Nat) :
    Q.Eqv ((mq 4 + -(mq 4 * invSucc (2 ^ (K + 1) - 1))) + mq 2 * invSucc (2 ^ (K + 1) - 1))
      (mq 4 + -(mq 4 * invSucc (2 ^ (K + 1 + 1) - 1))) := by
  have h2 : 2 ^ (K + 1 + 1) = 2 * 2 ^ (K + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hp := Nat.one_le_two_pow (n := K + 1)
  rw [h2]
  generalize 2 ^ (K + 1) = p at hp ⊢
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [show q + 1 - 1 = q by omega, show 2 * (q + 1) - 1 = 2 * q + 1 by omega]
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring

theorem wc_dy_mono (K : Nat) :
    Q.Le (mq 4 + -(mq 4 * invSucc (2 ^ (K + 1) - 1))) (mq 4 + -(mq 4 * invSucc (2 ^ (K + 1 + 1) - 1))) := by
  have h2 : 2 ^ (K + 1 + 1) = 2 * 2 ^ (K + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  refine Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (Q.mul_le_mul_left' (ofInt_nonneg _) (invSucc_anti ?_)))
  rw [h2]; omega

theorem wc_dy_le4 (K : Nat) : Q.Le (mq 4 + -(mq 4 * invSucc (2 ^ (K + 1) - 1))) (mq 4) := by
  have h : Q.Le 0 (mq 4 * invSucc (2 ^ (K + 1) - 1)) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  refine Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' h)) (Q.le_of_eqv ?_)
  unfold Q.Eqv mq ofInt; decide

section
variable {h : R → Cx} {M : Nat} {ω : Nat → Nat} (hh : UCI h M ω) (hhe : ∀ x y, R.Eqv x y → Eqv (h x) (h y))
  {B : R} (hB0 : R.Le (R.ofQ 0) B) {U : Q}
  (hdec : ∀ (k : Nat) (t : R), R.Le (R.ofQ (mq (2 ^ k))) t → R.Le t (R.ofQ U) →
    R.Le (norm (h t)) (B * R.ofQ (invSucc (2 ^ k - 1) * invSucc (2 ^ k - 1))))
  (h1 : Q.Le (Q.abs 1) (mq M))

include hh hhe hB0 hdec in
/-- One dyadic piece `[a, b] ⊆ [2^k, 2^{k+1}]` contributes at most `2B/2^k`. -/
theorem wc_dyad2_piece (k : Nat) {a b : Q} (ha2 : Q.Le (mq (2 ^ k)) a) (hab : Q.Le a b) (hb2 : Q.Le b (mq (2 ^ (k + 1))))
    (hbU : Q.Le b U) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) :
    R.Le (norm (intI h hh ha hb)) (B * R.ofQ (mq 2 * invSucc (2 ^ k - 1))) := by
  have hC := R.mul_nonneg hB0 (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg (2 ^ k - 1)) (invSucc_nonneg (2 ^ k - 1))))
  have p := intI_piece hh hhe hab ha hb hC fun t ht ht' => hdec k t (R.le_trans (R.ofQ_le ha2) ht)
    (R.le_trans ht' (R.ofQ_le hbU))
  have hq : Q.Le (invSucc (2 ^ k - 1) * Q.abs (b - a)) 1 := by
    have e := p2_pred k
    refine q_piece (2 ^ k - 1) (by rw [e]; exact ha2) hab ?_
    rw [e, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ, Nat.mul_comm]]; exact hb2
  refine R.le_trans p (R.le_trans (R.le_of_eqv (RE.eqv [B] (e1 := .add
      (.mul (.mul (.var 0) (.const (invSucc (2 ^ k - 1) * invSucc (2 ^ k - 1)))) (.const (Q.abs (b - a))))
      (.mul (.mul (.var 0) (.const (invSucc (2 ^ k - 1) * invSucc (2 ^ k - 1)))) (.const (Q.abs (b - a)))))
    (e2 := .mul (.var 0) (.const (invSucc (2 ^ k - 1) * (invSucc (2 ^ k - 1) * Q.abs (b - a) +
      invSucc (2 ^ k - 1) * Q.abs (b - a)))))
    fun v => by qrp)) (R.mul_le_mul_left' hB0 (R.ofQ_le ?_)))
  refine Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg _) (Q.add_le_add hq hq)) (Q.le_of_eqv ?_)
  generalize invSucc (2 ^ k - 1) = i
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

include hh hhe hB0 hdec in
/-- **`‖∫₁ᵇ h‖ ≤ B(4 − 4/2^{K+1})`** for `1 ≤ b ≤ 2^{K+1}`. -/
theorem wc_dyad2_pos (K : Nat) : ∀ {b : Q} (hb1 : Q.Le 1 b) (hbK : Q.Le b (mq (2 ^ (K + 1)))) (hbU : Q.Le b U)
    (hb : Q.Le (Q.abs b) (mq M)),
    R.Le (norm (intI h hh h1 hb)) (B * R.ofQ (mq 4 + -(mq 4 * invSucc (2 ^ (K + 1) - 1)))) := by
  induction K with
  | zero =>
    intro b hb1 hbK hbU hb
    have p := wc_dyad2_piece hh hhe hB0 hdec 0 (by unfold Q.Le mq ofInt; decide) hb1 hbK hbU h1 hb
    exact R.le_trans p (R.mul_le_mul_left' hB0 (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide)))
  | succ K ih =>
    intro b hb1 hbK hbU hb
    rcases q_lt_or_le (mq (2 ^ (K + 1))) b with hlt | hle
    · have hc0 : Q.Le 0 (mq (2 ^ (K + 1))) := ofInt_nonneg _
      have hcM := q_abs_mid hc0 (Q.le_of_lt hlt) hb
      have e := intI_split hh hhe h1 hcM hb (q_p2_lt (K + 1) (by omega)) hlt
      have i1 := ih (q_one_le_p2 _) (Q.le_refl _) (Q.le_trans (Q.le_of_lt hlt) hbU) hcM
      have i2 := wc_dyad2_piece hh hhe hB0 hdec (K + 1) (Q.le_refl _) (Q.le_of_lt hlt) hbK hbU hcM hb
      refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add i1 i2) ?_))
      refine R.le_trans (R.le_of_eqv (RE.eqv [B] (e1 := .add (.mul (.var 0) (.const (mq 4 + -(mq 4 * invSucc (2 ^ (K + 1) - 1)))))
        (.mul (.var 0) (.const (mq 2 * invSucc (2 ^ (K + 1) - 1)))))
        (e2 := .mul (.var 0) (.const ((mq 4 + -(mq 4 * invSucc (2 ^ (K + 1) - 1))) + mq 2 * invSucc (2 ^ (K + 1) - 1))))
        fun v => by qrc)) (R.mul_le_mul_left' hB0 (R.ofQ_le (Q.le_of_eqv (wc_dy_q K))))
    · exact R.le_trans (ih hb1 hle hbU hb) (R.mul_le_mul_left' hB0 (R.ofQ_le (wc_dy_mono K)))

end

/-- **The mirror image**: `‖∫_{−b}^{−1} h‖ ≤ B(4 − 4/2^{K+1})`. -/
theorem wc_dyad2_neg {h : R → Cx} {M : Nat} {ω : Nat → Nat} (hh : UCI h M ω) (hhe : ∀ x y, R.Eqv x y → Eqv (h x) (h y))
    {B : R} (hB0 : R.Le (R.ofQ 0) B)
    {U : Q} (hdec : ∀ (k : Nat) (t : R), R.Le t (-R.ofQ (mq (2 ^ k))) → R.Le (-R.ofQ U) t →
      R.Le (norm (h t)) (B * R.ofQ (invSucc (2 ^ k - 1) * invSucc (2 ^ k - 1))))
    (h1 : Q.Le (Q.abs 1) (mq M)) (K : Nat) {b : Q} (hb1 : Q.Le 1 b) (hbK : Q.Le b (mq (2 ^ (K + 1)))) (hbU : Q.Le b U)
    (hb : Q.Le (Q.abs b) (mq M)) (hnb : Q.Le (Q.abs (-b)) (mq M)) (hn1 : Q.Le (Q.abs (-1)) (mq M)) :
    R.Le (norm (intI h hh hnb hn1)) (B * R.ofQ (mq 4 + -(mq 4 * invSucc (2 ^ (K + 1) - 1)))) := by
  have eneg : ∀ x : R, R.Eqv (R.abs (R.ofQ 0 + -x)) (R.abs x) := fun x =>
    R.eqv_trans (R.abs_respects (RE.eqv [x] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0))
      fun v => by qr2)) (R.abs_neg_eqv x)
  have hh' : UCI (fun x => h (R.ofQ 0 + -x)) M ω := fun k x y hx hy hxy =>
    hh k _ _ (R.le_of_eqv_of_le (eneg x) hx) (R.le_of_eqv_of_le (eneg y) hy)
      (R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [x, y]
        (e1 := .add (.add (.const 0) (.neg (.var 0))) (.neg (.add (.const 0) (.neg (.var 1)))))
        (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qr2)) (R.abs_neg_eqv _)) hxy)
  have hhe' : ∀ x y, R.Eqv x y → Eqv (h (R.ofQ 0 + -x)) (h (R.ofQ 0 + -y)) := fun x y e =>
    hhe _ _ (R.add_respects (R.eqv_refl _) (R.neg_respects e))
  have hdec' : ∀ (k : Nat) (t : R), R.Le (R.ofQ (mq (2 ^ k))) t → R.Le t (R.ofQ U) →
      R.Le (norm (h (R.ofQ 0 + -t))) (B * R.ofQ (invSucc (2 ^ k - 1) * invSucc (2 ^ k - 1))) := fun k t ht htU =>
    hdec k _ (R.le_trans (R.le_of_eqv (RE.eqv [t] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0))
      fun v => by qr2)) (R.neg_le_neg ht)) (R.le_trans (R.neg_le_neg htU) (R.le_of_eqv (RE.eqv [t]
        (e1 := .neg (.var 0)) (e2 := .add (.const 0) (.neg (.var 0))) fun v => by qr2)))
  have d := wc_dyad2_pos hh' hhe' hB0 hdec' h1 K hb1 hbK hbU hb
  have ha' : Q.Le (Q.abs (0 - b)) (mq M) := Q.le_of_eqv_of_le (Q.abs_respects (by
    unfold Q.Eqv; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; iring_nf)) hnb
  have hb' : Q.Le (Q.abs (0 - 1)) (mq M) := Q.le_trans (by unfold Q.Le Q.abs; decide) hn1
  have r := intI_refl 0 hh hh' hhe hb1 h1 hb ha' hb'
  have en := intI_endpoints hh hh hhe (a := 0 - b) (b := 0 - 1) (a' := -b) (b' := -1) (by
    unfold Q.Eqv; simp only [Q.sub_def, add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; iring_nf) (by unfold Q.Eqv; decide) ha' hb' hnb hn1
  exact R.le_of_eqv_of_le (norm_respects (eqv_symm (eqv_trans r en))) d

theorem wc_inv_p2 (k : Nat) : Q.Le (invSucc (2 ^ k) * invSucc (2 ^ k)) (invSucc (2 ^ k - 1) * invSucc (2 ^ k - 1)) :=
  Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg _) (invSucc_anti (Nat.sub_le _ _)))
    (Q.le_trans (Q.le_of_eqv (Q.mul_comm _ _)) (Q.mul_le_mul_left' (invSucc_nonneg _) (invSucc_anti (Nat.sub_le _ _))))

/-- **`‖∫_{−y}^{y} h‖ ≤ 12B`** if `‖h(t)‖ ≤ B/(n+1)²` whenever `n ≤ |t| ≤ y` (`y > 1`), uniformly in `y`. -/
theorem wc_line_int {h : R → Cx} {M : Nat} {ω : Nat → Nat} (hh : UCI h M ω) (hhe : ∀ x y, R.Eqv x y → Eqv (h x) (h y))
    {B : R} (hB0 : R.Le (R.ofQ 0) B) {y : Q} (hy1 : Q.Lt 1 y) (hyM : Q.Le (Q.abs y) (mq M))
    (hnyM : Q.Le (Q.abs (-y)) (mq M))
    (hdec : ∀ (n : Nat) (t : R), R.Le (R.ofQ (mq n)) (R.abs t) → R.Le (R.abs t) (R.ofQ y) →
      R.Le (norm (h t)) (B * R.ofQ (invSucc n * invSucc n))) :
    R.Le (norm (intI h hh hnyM hyM)) (B * R.ofQ (mq 12)) := by
  have hy0 : Q.Le 0 y := Q.le_trans (by decide) (Q.le_of_lt hy1)
  have h1 : Q.Le (Q.abs 1) (mq M) := Q.le_trans (Q.le_trans (by decide) (Q.le_of_lt hy1)) (Q.le_trans (Q.le_abs_self y) hyM)
  have hn1 : Q.Le (Q.abs (-1)) (mq M) := Q.le_trans (by decide) h1
  have hyK : Q.Le y (mq (2 ^ (M + 1))) := by
    have hM : M < 2 ^ M := Nat.lt_two_pow_self
    have h2 : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [Nat.pow_succ, Nat.mul_comm]
    exact Q.le_trans (Q.le_abs_self y) (Q.le_trans hyM (mq_le_of (by omega)))
  have hdP : ∀ (k : Nat) (t : R), R.Le (R.ofQ (mq (2 ^ k))) t → R.Le t (R.ofQ y) →
      R.Le (norm (h t)) (B * R.ofQ (invSucc (2 ^ k - 1) * invSucc (2 ^ k - 1))) := fun k t ht hty => by
    have t0 : R.Le (R.ofQ 0) t := R.le_trans (R.ofQ_le (ofInt_nonneg _)) ht
    have ea := R.abs_of_nonneg t0
    exact R.le_trans (hdec (2 ^ k) t (R.le_trans ht (R.le_of_eqv (R.eqv_symm ea))) (R.le_of_eqv_of_le ea hty))
      (R.mul_le_mul_left' hB0 (R.ofQ_le (wc_inv_p2 k)))
  have hdN : ∀ (k : Nat) (t : R), R.Le t (-R.ofQ (mq (2 ^ k))) → R.Le (-R.ofQ y) t →
      R.Le (norm (h t)) (B * R.ofQ (invSucc (2 ^ k - 1) * invSucc (2 ^ k - 1))) := fun k t ht hty => by
    have nt : R.Le (R.ofQ (mq (2 ^ k))) (-t) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (2 ^ k)))
      (e2 := .neg (.neg (.const (mq (2 ^ k))))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring))
      (R.neg_le_neg ht)
    have t0 : R.Le (R.ofQ 0) (-t) := R.le_trans (R.ofQ_le (ofInt_nonneg _)) nt
    have ea : R.Eqv (R.abs t) (-t) := R.eqv_trans (R.eqv_symm (R.abs_neg_eqv t)) (R.abs_of_nonneg t0)
    have hty' : R.Le (-t) (R.ofQ y) := R.le_trans (R.neg_le_neg hty) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.neg (.const y)))
      (e2 := .const y) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring))
    exact R.le_trans (hdec (2 ^ k) t (R.le_trans nt (R.le_of_eqv (R.eqv_symm ea))) (R.le_of_eqv_of_le ea hty'))
      (R.mul_le_mul_left' hB0 (R.ofQ_le (wc_inv_p2 k)))
  have dP := wc_dyad2_pos hh hhe hB0 hdP h1 M (Q.le_of_lt hy1) hyK (Q.le_refl y) hyM
  have dN := wc_dyad2_neg hh hhe hB0 hdN h1 M (Q.le_of_lt hy1) hyK (Q.le_refl y) hyM hnyM hn1
  -- the middle piece `[−1, 1]`
  have hm1 : Q.Le (-1 : Q) 1 := by decide
  have mid := intI_piece hh hhe hm1 hn1 h1 (C := B) hB0 fun t ht1 ht2 => by
    have hb := hdec 0 t (R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) (R.abs_nonneg t))
      (R.le_trans (R.abs_le_of_both ht2 (R.le_trans (R.neg_le_neg ht1) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-1)))
        (e2 := .const 1) fun v => by simp only [RE.ev]; decide)))) (R.ofQ_le (Q.le_of_lt hy1)))
    exact R.le_trans hb (R.le_of_eqv (RE.eqv [B] (e1 := .mul (.var 0) (.const (invSucc 0 * invSucc 0))) (e2 := .var 0)
      fun v => by qrc))
  have mid' : R.Le (norm (intI h hh hn1 h1)) (B * R.ofQ (mq 4)) := by
    have hc : R.Eqv (R.ofQ (Q.abs (1 - -1))) (R.ofQ (mq 2)) := R.ofQ_eqv (by decide)
    refine R.le_trans mid (R.le_of_eqv (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) hc)
      (R.mul_respects (R.eqv_refl _) hc)) ?_))
    exact RE.eqv [B] (e1 := .add (.mul (.var 0) (.const (mq 2))) (.mul (.var 0) (.const (mq 2))))
      (e2 := .mul (.var 0) (.const (mq 4))) fun v => by qrc
  -- splitting `[−y, y] = [−y, −1] ∪ [−1, 1] ∪ [1, y]`
  have l1 : Q.Lt (-y) (-1) := by
    unfold Q.Lt at hy1 ⊢; simp only [neg_num, neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl] at hy1 ⊢
    omega
  have l2 : Q.Lt (-1 : Q) 1 := by decide
  have s1 := intI_split hh hhe hnyM h1 hyM (Q.lt_trans l1 l2) hy1
  have s2 := intI_split hh hhe hnyM hn1 h1 l1 l2
  have e := eqv_trans s1 (add_respects s2 (eqv_refl _))
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans dN (R.mul_le_mul_left' hB0 (R.ofQ_le (wc_dy_le4 M)))) mid'))
    (R.le_trans dP (R.mul_le_mul_left' hB0 (R.ofQ_le (wc_dy_le4 M))))) (R.le_of_eqv ?_)))
  exact RE.eqv [B] (e1 := .add (.add (.mul (.var 0) (.const (mq 4))) (.mul (.var 0) (.const (mq 4))))
    (.mul (.var 0) (.const (mq 4)))) (e2 := .mul (.var 0) (.const (mq 12))) fun v => by qrc

end Cx

end TDLean.Constructive
