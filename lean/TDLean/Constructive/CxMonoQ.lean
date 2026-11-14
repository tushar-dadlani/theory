/-
  TDLean.Constructive.CxMonoQ -- **the monotonicity form at rational points, and as a Π⁰₁ sentence**
  (reformulations; RH stays open).

  * **`Cx.XiMonoQ`**: the monotonicity form `Cx.XiMono` restricted to rational points `w = a + bi`: for rational
    `γ > 0` and rational `a ≥ 1/4 + γ/2`, `|ξ(a − γ + bi)|² ≤ |ξ(a + bi)|²`.
  * **`Cx.mono_of_monoQ`**: the rational points suffice. A point `w` with `Re w ≥ 1/4 + γ/2` is approximated by the
    rational points `(x_K + 1/(K+1)) + (y_K + 1/(K+1))i`, where `x_K`, `y_K` are the Cauchy approximants of `Re w` and
    `Im w`; their real part stays above `1/4 + γ/2`, so no comparison of reals is decided. `|ξ|²` is uniformly continuous
    on balls (`Cx.nsq_uc`, from `Cx.Xi_ucs` and `Cx.normSq_lip`), and an inequality that holds up to every `1/(i+1)`
    holds (`Cx.le_of_le_add_allR`).
  * **`Cx.monoTest`**: one Boolean test per `(γ, a, b, n)`: it passes when the hypotheses `γ > 0`, `a ≥ 1/4 + γ/2` fail,
    and otherwise compares the `n`-th rational approximants of `|ξ(a − γ + bi)|²` and `|ξ(a + bi)|²` with the slack
    `2/(n+1)` of `R.Le`.
  * **`Cx.rh_iff_monoQ`**: `RH ↔ XiMonoQ`; **`Cx.rh_iff_monoTest`**: `RH ↔ ∀ γ a b n, monoTest γ a b n = true`. This is
    a Π⁰₁ form of RH over the countable set of tuples `(γ, a, b, n)` with no level function (the form of `CxRHMono` uses
    the level `kbY`). Like every equivalent form it is exactly as hard as RH. The test is defined by kernel-reducible
    terms, but no instance is evaluated here, and there is no reason to expect that evaluating one is feasible.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMonoRH
import TDLean.Constructive.CxXiData
import TDLean.Constructive.CxSideLog
import TDLean.Constructive.CxHurBox
import TDLean.Constructive.CxZetaRight
import TDLean.Constructive.CxXiBox
import TDLean.Constructive.CxRouchePoly
import TDLean.Constructive.CxZFHRate

namespace TDLean.Constructive

open Q

namespace Cx

/-- The rational point `a + bi`. -/
abbrev qpt (a b : Q) : Cx := ⟨R.ofQ a, R.ofQ b⟩

/-- **The monotonicity form at rational points**: for rational `γ > 0` and rational `a ≥ 1/4 + γ/2`, and every
  rational `b`, `|ξ(a − γ + bi)|² ≤ |ξ(a + bi)|²`. -/
def XiMonoQ : Prop :=
  ∀ γ : Q, Q.Lt 0 γ → ∀ a b : Q, Q.Le (invSucc 3 + γ * invSucc 1) a →
    R.Le (normSq (Xi (qpt a b + -ofR (R.ofQ γ)))) (normSq (Xi (qpt a b)))

theorem monoQ_of_mono (h : XiMono) : XiMonoQ := fun γ hγ a b ha => h γ hγ (qpt a b) (R.ofQ_le ha)

/-! ## `|ξ|²` is uniformly continuous on balls -/

/-- `2B/(2B(k+1)+1) ≤ 1/(k+1)`. -/
theorem mqn_inv_le (B k : Nat) : Q.Le (mq (2 * B) * invSucc (2 * B * (k + 1))) (invSucc k) := by
  unfold Q.Le mq ofInt invSucc
  simp only [mul_num, mul_den]
  push_cast
  simp only [Int.mul_one, Int.one_mul]
  exact Int.le_add_of_nonneg_right (by decide)

/-- The modulus of uniform continuity of `|ξ|²` on `‖w‖ ≤ S`. -/
abbrev ωN (S k : Nat) : Nat := (Xi_hasDeriv S).1 0 + (XB' S + 1) * (2 * XB S * (k + 1) + 1)

/-- **`|ξ|²` is uniformly continuous on `‖w‖ ≤ S`**, with the modulus `ωN S`. -/
theorem nsq_uc {S k : Nat} {z w : Cx} (hz : Ball S z) (hw : Ball S w)
    (h : R.Le (norm (z + -w)) (R.ofQ (invSucc (ωN S k)))) :
    R.Le (R.abs (normSq (Xi z) + -normSq (Xi w))) (R.ofQ (invSucc k)) :=
  R.le_trans (normSq_lip (Xi_bd hz) (Xi_bd hw))
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (Xi_ucs S (2 * XB S * (k + 1)) z w hz hw h))
      (R.le_trans (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const (mq (2 * XB S))) (.const (invSucc (2 * XB S * (k + 1)))))
          (e2 := .const (mq (2 * XB S) * invSucc (2 * XB S * (k + 1)))) fun v => by simp only [RE.ev]; exact Q.eqv_refl _))
        (R.ofQ_le (mqn_inv_le (XB S) k))))

/-! ## Rational points close to a point -/

/-- The approximant from above: `|x − (x_K + 1/(K+1))| ≤ 2/(K+1)`. -/
theorem up_close (x : R) (K : Nat) :
    R.Le (R.abs (x + -R.ofQ (x.seq K + invSucc K))) (R.ofQ (invSucc K + invSucc K)) :=
  abs_sub_le_of_R (R.le_of_eqv_of_le (R.ofQ_eqv (by qeq)) (seq_lo' x K))
    (R.le_trans (seq_hi' x K) (R.ofQ_le (Q.le_add_of_le (Q.le_refl _)
      (Q.le_add_of_le (invSucc_nonneg K) (invSucc_nonneg K)))))

/-- The approximant from above lies above every rational lower bound of `x`. -/
theorem up_ge {x : R} {c : Q} (h : R.Le (R.ofQ c) x) (K : Nat) : Q.Le c (x.seq K + invSucc K) :=
  R.ofQ_le_reflect (R.le_trans h (seq_hi' x K))

/-- The index used for the rational point at precision `1/(j+1)`. -/
abbrev mqK (j : Nat) : Nat := 2 * (2 * j + 1) + 1

/-- The rational point at precision `1/(j+1)` next to `w`. -/
abbrev mqw (w : Cx) (j : Nat) : Cx := qpt (w.re.seq (mqK j) + invSucc (mqK j)) (w.im.seq (mqK j) + invSucc (mqK j))

theorem mqw_close (w : Cx) (j : Nat) : R.Le (norm (w + -mqw w j)) (R.ofQ (invSucc j)) :=
  R.le_trans (R.add_le_add (up_close w.re (mqK j)) (up_close w.im (mqK j)))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by qeq))))

theorem mqw_re_ge {w : Cx} {c : Q} (h : R.Le (R.ofQ c) w.re) (j : Nat) :
    Q.Le c (w.re.seq (mqK j) + invSucc (mqK j)) := up_ge h (mqK j)

/-! ## Balls -/

theorem mball_add {S T : Nat} {x y : Cx} (hx : Ball S x) (hy : Ball T y) : Ball (S + T) (x + y) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hx hy) (R.le_of_eqv (R.eqv_trans R.ofQ_add
    (R.ofQ_eqv (by qeq)))))

theorem mball_neg {S : Nat} {x : Cx} (h : Ball S x) : Ball S (-x) := R.le_of_eqv_of_le (norm_neg x) h

theorem mball_mono {S T : Nat} (h : S ≤ T) {x : Cx} (hx : Ball S x) : Ball T x := R.le_trans hx (mq_mono h)

theorem mball_self (x : Cx) : Ball (R.bound (norm x)) x := le_bound_mq _

/-- `x = w + -(w + -x)`. -/
theorem eqv_back (w x : Cx) : Eqv (w + -(w + -x)) x :=
  ⟨RE.eqv [w.re, x.re] (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) (e2 := .var 1)
      fun v => by simp only [RE.ev]; qeq,
    RE.eqv [w.im, x.im] (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) (e2 := .var 1)
      fun v => by simp only [RE.ev]; qeq⟩

/-- A common shift does not change a difference. -/
theorem eqv_shift (w z c : Cx) : Eqv ((w + -c) + -(z + -c)) (w + -z) :=
  ⟨RE.eqv [w.re, z.re, c.re] (e1 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2)))))
      (e2 := .add (.var 0) (.neg (.var 1))) fun v => by simp only [RE.ev]; qeq,
    RE.eqv [w.im, z.im, c.im] (e1 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2)))))
      (e2 := .add (.var 0) (.neg (.var 1))) fun v => by simp only [RE.ev]; qeq⟩

/-- A point within `1/(j+1)` of a point of `‖w‖ ≤ S` lies in `‖w‖ ≤ S + 1`. -/
theorem mball_near {S j : Nat} {w x : Cx} (hw : Ball S w) (h : R.Le (norm (w + -x)) (R.ofQ (invSucc j))) :
    Ball (S + 1) x :=
  Ball_respects (S + 1) (eqv_back w x) (mball_add hw (mball_neg (R.le_trans h (R.ofQ_le (Q.le_of_le_of_eqv
    (invSucc_le_one j) (by unfold Q.Eqv; decide))))))

/-! ## Two inequalities from a bound on a difference -/

theorem le_of_abs_l {x y : R} {e : Q} (h : R.Le (R.abs (x + -y)) (R.ofQ e)) : R.Le x (y + R.ofQ e) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x, y] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
    fun v => by simp only [RE.ev]; qeq)) (R.add_le_add (R.le_refl y) (R.le_trans (R.le_abs_self' _) h))

theorem le_of_abs_r {x y : R} {e : Q} (h : R.Le (R.abs (x + -y)) (R.ofQ e)) : R.Le y (x + R.ofQ e) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x, y] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
    fun v => by simp only [RE.ev]; qeq)) (R.add_le_add (R.le_refl x)
      (R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) h)))

/-! ## The rational points suffice -/

/-- **The monotonicity form at rational points gives the monotonicity form** (`XiMono`). -/
theorem mono_of_monoQ (h : XiMonoQ) : XiMono := by
  intro γ hγ w hw
  refine le_of_le_add_allR fun i => ?_
  have hW : Ball (R.bound (norm w)) w := mball_self w
  have hC : Ball (R.bound (norm (ofR (R.ofQ γ)))) (ofR (R.ofQ γ)) := mball_self _
  -- the radius and the precision
  have hzw := mqw_close w (ωN (R.bound (norm w) + 1 + R.bound (norm (ofR (R.ofQ γ)))) (2 * i + 1))
  have hZ := mball_near hW hzw
  have hS1 : Ball (R.bound (norm w) + 1 + R.bound (norm (ofR (R.ofQ γ)))) w :=
    mball_mono (Nat.le_add_right _ _) (mball_mono (Nat.le_add_right _ _) hW)
  have hS2 : Ball (R.bound (norm w) + 1 + R.bound (norm (ofR (R.ofQ γ)))) _ := mball_mono (Nat.le_add_right _ _) hZ
  have hS3 : Ball (R.bound (norm w) + 1 + R.bound (norm (ofR (R.ofQ γ)))) (w + -ofR (R.ofQ γ)) :=
    mball_mono (Nat.add_le_add_right (Nat.le_add_right _ _) _) (mball_add hW (mball_neg hC))
  have hS4 := mball_add hZ (mball_neg hC)
  -- the two comparisons
  have h1 := nsq_uc hS3 hS4 (R.le_of_eqv_of_le (norm_respects (eqv_shift _ _ _)) hzw)
  have h2 := nsq_uc hS1 hS2 hzw
  have hm := h γ hγ _ (w.im.seq (mqK (ωN (R.bound (norm w) + 1 + R.bound (norm (ofR (R.ofQ γ)))) (2 * i + 1))) +
    invSucc (mqK (ωN (R.bound (norm w) + 1 + R.bound (norm (ofR (R.ofQ γ)))) (2 * i + 1))))
    (mqw_re_ge hw (ωN (R.bound (norm w) + 1 + R.bound (norm (ofR (R.ofQ γ)))) (2 * i + 1)))
  refine R.le_trans (le_of_abs_l h1) (R.le_trans (R.add_le_add hm (R.le_refl _))
    (R.le_trans (R.add_le_add (le_of_abs_r h2) (R.le_refl _)) (R.le_of_eqv ?_)))
  exact RE.eqv [normSq (Xi w)] (e1 := .add (.add (.var 0) (.const (invSucc (2 * i + 1)))) (.const (invSucc (2 * i + 1))))
    (e2 := .add (.var 0) (.const (invSucc i))) fun v => by simp only [RE.ev]; qeq

/-- **RH ⇔ the monotonicity form at rational points.** A reformulation; RH stays open. -/
theorem rh_iff_monoQ : RiemannHypothesis ↔ XiMonoQ :=
  ⟨fun h => monoQ_of_mono (rh_iff_mono.1 h), fun h => rh_iff_mono.2 (mono_of_monoQ h)⟩

/-! ## The Boolean test -/

/-- **One test of the Π⁰₁ form**: it passes if `γ > 0` or `a ≥ 1/4 + γ/2` fails, and otherwise if the `n`-th
  approximants satisfy the inequality of `R.Le` at index `n`. -/
def monoTest (γ a b : Q) (n : Nat) : Bool :=
  !(decide (Q.Lt 0 γ) && decide (Q.Le (invSucc 3 + γ * invSucc 1) a)) ||
    decide (Q.Le ((normSq (Xi (qpt a b + -ofR (R.ofQ γ)))).seq n) ((normSq (Xi (qpt a b))).seq n + (invSucc n + invSucc n)))

theorem monoTest_of {γ a b : Q} (hγ : Q.Lt 0 γ) (ha : Q.Le (invSucc 3 + γ * invSucc 1) a) {n : Nat}
    (h : monoTest γ a b n = true) :
    Q.Le ((normSq (Xi (qpt a b + -ofR (R.ofQ γ)))).seq n) ((normSq (Xi (qpt a b))).seq n + (invSucc n + invSucc n)) := by
  unfold monoTest at h
  rw [decide_eq_true hγ, decide_eq_true ha] at h
  exact of_decide_eq_true h

theorem monoTest_true {γ a b : Q} {n : Nat}
    (h : Q.Lt 0 γ → Q.Le (invSucc 3 + γ * invSucc 1) a →
      Q.Le ((normSq (Xi (qpt a b + -ofR (R.ofQ γ)))).seq n) ((normSq (Xi (qpt a b))).seq n + (invSucc n + invSucc n))) :
    monoTest γ a b n = true := by
  unfold monoTest
  cases h1 : decide (Q.Lt 0 γ) with
  | false => rfl
  | true =>
    cases h2 : decide (Q.Le (invSucc 3 + γ * invSucc 1) a) with
    | false => rfl
    | true => rw [decide_eq_true (h (of_decide_eq_true h1) (of_decide_eq_true h2))]; rfl

/-- **RH as a Π⁰₁ sentence over rational tuples**: `RH ↔ ∀ γ a b n, monoTest γ a b n = true`. A reformulation; RH
  stays open, and no instance is evaluated. -/
theorem rh_iff_monoTest : RiemannHypothesis ↔ ∀ γ a b : Q, ∀ n : Nat, monoTest γ a b n = true := by
  refine ⟨fun hRH γ a b n => monoTest_true fun hγ ha => rh_iff_monoQ.1 hRH γ hγ a b ha n, fun h => ?_⟩
  exact rh_iff_monoQ.2 fun γ hγ a b ha n => monoTest_of hγ ha (h γ a b n)

end Cx

end TDLean.Constructive
