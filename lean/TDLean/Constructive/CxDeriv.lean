/-
  TDLean.Constructive.CxDeriv -- complex derivatives.

  The norm is `‖z‖ = |re z| + |im z|` (no square root): `‖z + w‖ ≤ ‖z‖ + ‖w‖`,
  `‖z w‖ ≤ ‖z‖ ‖w‖`. **`Cx.HasDerivOn F G M ω`** is Bishop's derivative with the modulus as data:
  for `‖z‖, ‖h‖ ≤ M` with `‖h‖ ≤ 1/(ω k + 1)`, `‖F(z + h) − F z − G z · h‖ ≤ ‖h‖/(k+1)`.

  * the rules for constants, the identity, sums and constant multiples;
  * **Cauchy–Riemann**: along the real axis `Re F` and `Im F` have derivatives `Re G`, `Im G`;
    along the imaginary axis they have derivatives `−Im G` and `Re G`;
  * **`exp' = exp`** on `ℂ`, from `exp (z + h) = exp z · exp h` and
    `‖exp h − 1 − h‖ ≤ K ‖h‖²` (the quadratic remainders of `eᵃ`, `cos b`, `sin b`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.ExpInj
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- **`‖z‖ = |re z| + |im z|`.** -/
def norm (z : Cx) : R := R.abs z.re + R.abs z.im

theorem norm_respects {z w : Cx} (h : Eqv z w) : R.Eqv (norm z) (norm w) :=
  R.add_respects (R.abs_respects h.1) (R.abs_respects h.2)

theorem norm_nonneg (z : Cx) : R.Le (R.ofQ 0) (norm z) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; decide) (R.add_le_add (R.abs_nonneg _) (R.abs_nonneg _))

theorem norm_add_le (z w : Cx) : R.Le (norm (z + w)) (norm z + norm w) :=
  R.le_trans (R.add_le_add (R.abs_add_le _ _) (R.abs_add_le _ _)) (R.le_of_eqv (RE.eqv
    [R.abs z.re, R.abs w.re, R.abs z.im, R.abs w.im]
    (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
    (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) fun v => by qring))

theorem norm_neg (z : Cx) : R.Eqv (norm (-z)) (norm z) :=
  R.add_respects (R.abs_neg_eqv _) (R.abs_neg_eqv _)

theorem Q.abs_mul_sum (a b c d : Q) :
    Q.Le (Q.abs (a * c + -(b * d)) + Q.abs (a * d + b * c))
      ((Q.abs a + Q.abs b) * (Q.abs c + Q.abs d)) := by
  have h1 : Q.Le (Q.abs (a * c + -(b * d))) (Q.abs a * Q.abs c + Q.abs b * Q.abs d) :=
    Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_of_eqv (abs_mul _ _))
      (Q.le_of_eqv (Q.eqv_trans (abs_neg _) (abs_mul _ _))))
  have h2 : Q.Le (Q.abs (a * d + b * c)) (Q.abs a * Q.abs d + Q.abs b * Q.abs c) :=
    Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_of_eqv (abs_mul _ _))
      (Q.le_of_eqv (abs_mul _ _)))
  refine Q.le_trans (Q.add_le_add h1 h2) (Q.le_of_eqv ?_)
  generalize Q.abs a = A; generalize Q.abs b = B; generalize Q.abs c = C; generalize Q.abs d = D
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring

/-- **`‖z w‖ ≤ ‖z‖ ‖w‖`.** -/
theorem norm_mul_le (z w : Cx) : R.Le (norm (z * w)) (norm z * norm w) :=
  RE.le [z.re, z.im, w.re, w.im]
    (e1 := .add (.abs (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))
      (.abs (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))
    (e2 := .mul (.add (.abs (.var 0)) (.abs (.var 1))) (.add (.abs (.var 2)) (.abs (.var 3))))
    fun v => by simp only [RE.ev]; exact Q.abs_mul_sum _ _ _ _

theorem abs_re_le (z : Cx) : R.Le (R.abs z.re) (norm z) :=
  R.le_of_eqv_of_le (RE.eqv [R.abs z.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
    (R.add_le_add (R.le_refl _) (R.abs_nonneg _))

theorem abs_im_le (z : Cx) : R.Le (R.abs z.im) (norm z) :=
  R.le_of_eqv_of_le (RE.eqv [R.abs z.im] (e1 := .var 0) (e2 := .add (.const 0) (.var 0))
    fun v => by simp only [RE.ev]; exact Q.eqv_symm (Q.zero_add_eqv _))
    (R.add_le_add (R.abs_nonneg _) (R.le_refl _))

theorem norm_zero_eqv {E : Cx} (h : Eqv E (ofR (R.ofQ 0))) : R.Eqv (norm E) (R.ofQ 0) :=
  R.eqv_trans (norm_respects h) (R.eqv_trans (R.add_respects R.abs_zero_eqv R.abs_zero_eqv)
    (RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide))

/-! ## The derivative -/

/-- **Bishop's complex derivative, with the modulus as data.** -/
def HasDerivOn (F G : Cx → Cx) (M : Nat) (ω : Nat → Nat) : Prop :=
  ∀ (k : Nat) (z h : Cx), R.Le (norm z) (R.ofQ (mq M)) → R.Le (norm h) (R.ofQ (mq M)) →
    R.Le (norm h) (R.ofQ (invSucc (ω k))) →
    R.Le (norm (F (z + h) + -F z + -(G z * h))) (R.ofQ (invSucc k) * norm h)

theorem rem_zero_le {E h : Cx} (hE : Eqv E (ofR (R.ofQ 0))) (k : Nat) :
    R.Le (norm E) (R.ofQ (invSucc k) * norm h) :=
  R.le_of_eqv_of_le (norm_zero_eqv hE) (R.ofQ_mul_nonneg (invSucc_nonneg k) (norm_nonneg h))

theorem HasDerivOn.congr {F G G' : Cx → Cx} {M : Nat} {ω : Nat → Nat} (hD : HasDerivOn F G M ω)
    (hG : ∀ z, Eqv (G z) (G' z)) : HasDerivOn F G' M ω := fun k z h hz hh hs =>
  R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _)
    (neg_respects (mul_respects (eqv_symm (hG z)) (eqv_refl _))))) (hD k z h hz hh hs)

/-- **A constant has derivative `0`.** -/
theorem HasDerivOn.const (c : Cx) (M : Nat) (ω : Nat → Nat) :
    HasDerivOn (fun _ => c) (fun _ => ofR (R.ofQ 0)) M ω := by
  intro k _ h _ _ _
  refine rem_zero_le ⟨?_, ?_⟩ k
  · change R.Eqv (c.re + -c.re + -(R.ofQ 0 * h.re + -(R.ofQ 0 * h.im))) (R.ofQ 0)
    generalize c.re = a; generalize h.re = x; generalize h.im = y
    exact RE.eqv [a, x, y] (e1 := .add (.add (.var 0) (.neg (.var 0)))
      (.neg (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))))
      (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring
  · change R.Eqv (c.im + -c.im + -(R.ofQ 0 * h.im + R.ofQ 0 * h.re)) (R.ofQ 0)
    generalize c.im = a; generalize h.re = x; generalize h.im = y
    exact RE.eqv [a, x, y] (e1 := .add (.add (.var 0) (.neg (.var 0)))
      (.neg (.add (.mul (.const 0) (.var 2)) (.mul (.const 0) (.var 1)))))
      (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring

/-- **The identity has derivative `1`.** -/
theorem HasDerivOn.id (M : Nat) (ω : Nat → Nat) :
    HasDerivOn (fun z => z) (fun _ => ofR (R.ofQ 1)) M ω := by
  intro k z h _ _ _
  refine rem_zero_le ⟨?_, ?_⟩ k
  · change R.Eqv (z.re + h.re + -z.re + -(R.ofQ 1 * h.re + -(R.ofQ 0 * h.im))) (R.ofQ 0)
    generalize z.re = a; generalize h.re = x; generalize h.im = y
    exact RE.eqv [a, x, y] (e1 := .add (.add (.add (.var 0) (.var 1))
      (.neg (.var 0))) (.neg (.add (.mul (.const 1) (.var 1)) (.neg (.mul (.const 0) (.var 2))))))
      (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; iring
  · change R.Eqv (z.im + h.im + -z.im + -(R.ofQ 1 * h.im + R.ofQ 0 * h.re)) (R.ofQ 0)
    generalize z.im = a; generalize h.re = x; generalize h.im = y
    exact RE.eqv [a, x, y] (e1 := .add (.add (.add (.var 0) (.var 2)) (.neg (.var 0)))
      (.neg (.add (.mul (.const 1) (.var 2)) (.mul (.const 0) (.var 1)))))
      (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; iring

theorem norm_small_mono {h : Cx} {w w' : Nat} (hs : R.Le (norm h) (R.ofQ (invSucc w)))
    (hw : w' ≤ w) : R.Le (norm h) (R.ofQ (invSucc w')) :=
  R.le_trans hs (R.ofQ_le (invSucc_anti hw))

/-- The remainder of a sum is the sum of the remainders. -/
theorem rem_add (a b c d g1 g2 h : Cx) :
    Eqv (a + b + -(c + d) + -((g1 + g2) * h)) ((a + -c + -(g1 * h)) + (b + -d + -(g2 * h))) :=
  ⟨RE.eqv [a.re, b.re, c.re, d.re, g1.re, g1.im, g2.re, g2.im, h.re, h.im]
      (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
        (.neg (.add (.mul (.add (.var 4) (.var 6)) (.var 8))
          (.neg (.mul (.add (.var 5) (.var 7)) (.var 9))))))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 4) (.var 8))
          (.neg (.mul (.var 5) (.var 9))))))
        (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 6) (.var 8))
          (.neg (.mul (.var 7) (.var 9))))))) fun v => by qring,
    RE.eqv [a.im, b.im, c.im, d.im, g1.re, g1.im, g2.re, g2.im, h.re, h.im]
      (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
        (.neg (.add (.mul (.add (.var 4) (.var 6)) (.var 9))
          (.mul (.add (.var 5) (.var 7)) (.var 8)))))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 4) (.var 9))
          (.mul (.var 5) (.var 8)))))
        (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 6) (.var 9))
          (.mul (.var 7) (.var 8)))))) fun v => by qring⟩

/-- **The sum rule.** -/
theorem HasDerivOn.add {F1 G1 F2 G2 : Cx → Cx} {M : Nat} {ω1 ω2 : Nat → Nat}
    (h1 : HasDerivOn F1 G1 M ω1) (h2 : HasDerivOn F2 G2 M ω2) :
    HasDerivOn (fun z => F1 z + F2 z) (fun z => G1 z + G2 z) M
      (fun k => ω1 (2 * k + 1) + ω2 (2 * k + 1)) := by
  intro k z h hz hh hs
  have D1 := h1 (2 * k + 1) z h hz hh (norm_small_mono hs (Nat.le_add_right _ _))
  have D2 := h2 (2 * k + 1) z h hz hh (norm_small_mono hs (Nat.le_add_left _ _))
  refine R.le_of_eqv_of_le (norm_respects (rem_add _ _ _ _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add D1 D2) (R.le_of_eqv ?_)))
  exact RE.eqv [norm h] (e1 := .add (.mul (.const (invSucc (2 * k + 1))) (.var 0))
    (.mul (.const (invSucc (2 * k + 1))) (.var 0))) (e2 := .mul (.const (invSucc k)) (.var 0))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring)

/-- The remainder of `c F` is `c` times the remainder of `F`. -/
theorem rem_const_mul (c a b g h : Cx) :
    Eqv (c * a + -(c * b) + -((c * g) * h)) (c * (a + -b + -(g * h))) :=
  ⟨RE.eqv [c.re, c.im, a.re, a.im, b.re, b.im, g.re, g.im, h.re, h.im]
      (e1 := .add (.add (reE (.var 0, .var 1) (.var 2, .var 3))
        (.neg (reE (.var 0, .var 1) (.var 4, .var 5))))
        (.neg (reE (reE (.var 0, .var 1) (.var 6, .var 7), imE (.var 0, .var 1) (.var 6, .var 7))
          (.var 8, .var 9))))
      (e2 := reE (.var 0, .var 1) (.add (.add (.var 2) (.neg (.var 4)))
          (.neg (reE (.var 6, .var 7) (.var 8, .var 9))),
        .add (.add (.var 3) (.neg (.var 5))) (.neg (imE (.var 6, .var 7) (.var 8, .var 9)))))
      fun v => by simp only [reE, imE]; qring,
    RE.eqv [c.re, c.im, a.re, a.im, b.re, b.im, g.re, g.im, h.re, h.im]
      (e1 := .add (.add (imE (.var 0, .var 1) (.var 2, .var 3))
        (.neg (imE (.var 0, .var 1) (.var 4, .var 5))))
        (.neg (imE (reE (.var 0, .var 1) (.var 6, .var 7), imE (.var 0, .var 1) (.var 6, .var 7))
          (.var 8, .var 9))))
      (e2 := imE (.var 0, .var 1) (.add (.add (.var 2) (.neg (.var 4)))
          (.neg (reE (.var 6, .var 7) (.var 8, .var 9))),
        .add (.add (.var 3) (.neg (.var 5))) (.neg (imE (.var 6, .var 7) (.var 8, .var 9)))))
      fun v => by simp only [reE, imE]; qring⟩

/-- **A constant multiple**: `(c F)' = c G`, for `‖c‖ ≤ B`, with the modulus `ω (B (k+1))`. -/
theorem HasDerivOn.const_mul {F G : Cx → Cx} {M B : Nat} {ω : Nat → Nat} (c : Cx)
    (hc : R.Le (norm c) (R.ofQ (mq B))) (hD : HasDerivOn F G M ω) :
    HasDerivOn (fun z => c * F z) (fun z => c * G z) M (fun k => ω (B * (k + 1))) := by
  intro k z h hz hh hs
  have D := hD (B * (k + 1)) z h hz hh hs
  refine R.le_of_eqv_of_le (norm_respects (rem_const_mul _ _ _ _ _)) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (R.mul_le_mul_nonneg hc (norm_nonneg _)) ?_))
  refine R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_trans (R.mul_le_mul_nonneg D
    (R.ofQ_le (ofInt_nonneg _))) ?_)
  have hn := norm_nonneg h
  generalize norm h = n at hn ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [n]
    (e1 := .mul (.mul (.const (invSucc (B * (k + 1)))) (.var 0)) (.const (mq B)))
    (e2 := .mul (.const (ofInt (B : Int) * invSucc (B * (k + 1)))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring)))
    (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))) hn)

/-! ## Cauchy–Riemann -/

/-- The imaginary axis: `t ↦ i t`. -/
def iR (t : R) : Cx := ⟨R.ofQ 0, t⟩

theorem zero_add_zero : R.Eqv (R.ofQ 0) (R.ofQ 0 + R.ofQ 0) :=
  RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; decide

theorem ofR_add (x h : R) : Eqv (ofR (x + h)) (ofR x + ofR h) := ⟨R.eqv_refl _, zero_add_zero⟩
theorem iR_add (x h : R) : Eqv (iR (x + h)) (iR x + iR h) := ⟨zero_add_zero, R.eqv_refl _⟩

theorem norm_ofR (x : R) : R.Eqv (norm (ofR x)) (R.abs x) :=
  R.eqv_trans (R.add_respects (R.eqv_refl _) R.abs_zero_eqv) (RE.eqv [R.abs x]
    (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)

theorem norm_iR (x : R) : R.Eqv (norm (iR x)) (R.abs x) :=
  R.eqv_trans (R.add_respects R.abs_zero_eqv (R.eqv_refl _)) (RE.eqv [R.abs x]
    (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
      simp only [RE.ev]; exact Q.zero_add_eqv _)

/-- **The derivative along a line** `L` (`L (x + h) = L x + L h`, `‖L h‖ = |h|`). -/
theorem HasDerivOn.line {F G : Cx → Cx} {M : Nat} {ω : Nat → Nat} (hD : HasDerivOn F G M ω)
    (hF : ∀ {z w : Cx}, Eqv z w → Eqv (F z) (F w)) {L : R → Cx}
    (hL : ∀ x h, Eqv (L (x + h)) (L x + L h)) (hn : ∀ x, R.Eqv (norm (L x)) (R.abs x))
    (k : Nat) (x h : R) (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hh : R.Le (R.abs h) (R.ofQ (mq M)))
    (hs : R.Le (R.abs h) (R.ofQ (invSucc (ω k)))) :
    R.Le (norm (F (L (x + h)) + -F (L x) + -(G (L x) * L h))) (R.ofQ (invSucc k) * R.abs h) :=
  R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (hF (hL x h)) (eqv_refl _))
    (eqv_refl _))) (R.le_of_le_of_eqv (hD k (L x) (L h) (R.le_of_eqv_of_le (hn x) hx)
      (R.le_of_eqv_of_le (hn h) hh) (R.le_of_eqv_of_le (hn h) hs))
      (R.mul_respects (R.eqv_refl _) (hn h)))

/-- **Cauchy–Riemann, real direction, real part**: `(Re F)' = Re G` on the real axis. -/
theorem HasDerivOn.re_real {F G : Cx → Cx} {M : Nat} {ω : Nat → Nat} (hD : HasDerivOn F G M ω)
    (hF : ∀ {z w : Cx}, Eqv z w → Eqv (F z) (F w)) :
    R.HasDerivOnR (fun t => (F (ofR t)).re) (fun t => (G (ofR t)).re) M ω := by
  intro k x h hx hh hs
  have D := hD.line hF ofR_add norm_ofR k x h hx hh hs
  refine R.le_of_eqv_of_le (R.abs_respects ?_) (R.le_trans (abs_re_le _) D)
  change R.Eqv _ ((F (ofR (x + h))).re + -(F (ofR x)).re +
    -((G (ofR x)).re * h + -((G (ofR x)).im * R.ofQ 0)))
  refine R.add_respects (R.eqv_refl _) (R.neg_respects ?_)
  dsimp only
  generalize (G (ofR x)).re = a; generalize (G (ofR x)).im = b
  exact RE.eqv [a, b, h] (e1 := .mul (.var 0) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring

/-- **Cauchy–Riemann, real direction, imaginary part**: `(Im F)' = Im G` on the real axis. -/
theorem HasDerivOn.im_real {F G : Cx → Cx} {M : Nat} {ω : Nat → Nat} (hD : HasDerivOn F G M ω)
    (hF : ∀ {z w : Cx}, Eqv z w → Eqv (F z) (F w)) :
    R.HasDerivOnR (fun t => (F (ofR t)).im) (fun t => (G (ofR t)).im) M ω := by
  intro k x h hx hh hs
  have D := hD.line hF ofR_add norm_ofR k x h hx hh hs
  refine R.le_of_eqv_of_le (R.abs_respects ?_) (R.le_trans (abs_im_le _) D)
  change R.Eqv _ ((F (ofR (x + h))).im + -(F (ofR x)).im +
    -((G (ofR x)).re * R.ofQ 0 + (G (ofR x)).im * h))
  refine R.add_respects (R.eqv_refl _) (R.neg_respects ?_)
  dsimp only
  generalize (G (ofR x)).re = a; generalize (G (ofR x)).im = b
  exact RE.eqv [a, b, h] (e1 := .mul (.var 1) (.var 2))
    (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring

/-- **Cauchy–Riemann, imaginary direction, real part**: `(Re F (i t))' = −Im G (i t)`. -/
theorem HasDerivOn.re_imag {F G : Cx → Cx} {M : Nat} {ω : Nat → Nat} (hD : HasDerivOn F G M ω)
    (hF : ∀ {z w : Cx}, Eqv z w → Eqv (F z) (F w)) :
    R.HasDerivOnR (fun t => (F (iR t)).re) (fun t => -(G (iR t)).im) M ω := by
  intro k x h hx hh hs
  have D := hD.line hF iR_add norm_iR k x h hx hh hs
  refine R.le_of_eqv_of_le (R.abs_respects ?_) (R.le_trans (abs_re_le _) D)
  change R.Eqv _ ((F (iR (x + h))).re + -(F (iR x)).re +
    -((G (iR x)).re * R.ofQ 0 + -((G (iR x)).im * h)))
  refine R.add_respects (R.eqv_refl _) (R.neg_respects ?_)
  dsimp only
  generalize (G (iR x)).re = a; generalize (G (iR x)).im = b
  exact RE.eqv [a, b, h] (e1 := .mul (.neg (.var 1)) (.var 2))
    (e2 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.var 2)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring

/-- **Cauchy–Riemann, imaginary direction, imaginary part**: `(Im F (i t))' = Re G (i t)`. -/
theorem HasDerivOn.im_imag {F G : Cx → Cx} {M : Nat} {ω : Nat → Nat} (hD : HasDerivOn F G M ω)
    (hF : ∀ {z w : Cx}, Eqv z w → Eqv (F z) (F w)) :
    R.HasDerivOnR (fun t => (F (iR t)).im) (fun t => (G (iR t)).re) M ω := by
  intro k x h hx hh hs
  have D := hD.line hF iR_add norm_iR k x h hx hh hs
  refine R.le_of_eqv_of_le (R.abs_respects ?_) (R.le_trans (abs_im_le _) D)
  change R.Eqv _ ((F (iR (x + h))).im + -(F (iR x)).im +
    -((G (iR x)).re * h + (G (iR x)).im * R.ofQ 0))
  refine R.add_respects (R.eqv_refl _) (R.neg_respects ?_)
  dsimp only
  generalize (G (iR x)).re = a; generalize (G (iR x)).im = b
  exact RE.eqv [a, b, h] (e1 := .mul (.var 0) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.const 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring

end Cx

/-! ## `exp' = exp` -/

/-- The quadratic remainder of a series, needing the rational bound only for `K ≥ 2`. -/
theorem R.ofSeries_quad2 {S : Series} {α β : Q} {M : Nat} (hα : Q.Le (Q.abs α) 1)
    (hq : ∀ {q : Q} (K : Nat), 2 ≤ K → Q.Le (Q.abs q) (mq (M + 2)) →
      Q.Le (Q.abs (S.P q K - (α * q + β))) (Q.abs q * Q.abs q * ofInt (Cbd (M + 2) : Int)))
    {h : R} (hh : R.Le (R.abs h) (R.ofQ (mq M))) :
    R.Le (R.abs (R.ofSeries S h + -(R.ofQ α * h + R.ofQ β)))
      (R.ofQ (ofInt (Cbd (M + 2) : Int)) * R.abs (h * h)) :=
  R.le_of_eventually _ _ (fun j => ((qE1 α β).err (RE.envB [R.ofSeries S h, h]) +
    (qE2 (ofInt (Cbd (M + 2) : Int))).err (RE.envB [R.ofSeries S h, h]) +
      4 * Cbd (M + 2) * (M + 2) + 2) * (j + 1)) fun j m hm => by
    dsimp only at hm
    have a1 := RE.approx (RE.env_bound [R.ofSeries S h, h]) (qE1 α β) m
    have a2 := RE.approx (RE.env_bound [R.ofSeries S h, h]) (qE2 (ofInt (Cbd (M + 2) : Int))) m
    change Q.Le (Q.abs ((R.abs (R.ofSeries S h + -(R.ofQ α * h + R.ofQ β))).seq m -
      Q.abs (S.P (h.seq (expIdx (R.bound h) m)) (deg (R.bound h) m) + -(α * h.seq m + β))))
      (ofInt (((qE1 α β).err (RE.envB [R.ofSeries S h, h]) : Nat) : Int) * invSucc m) at a1
    change Q.Le (Q.abs ((R.ofQ (ofInt (Cbd (M + 2) : Int)) * R.abs (h * h)).seq m -
      ofInt (Cbd (M + 2) : Int) * Q.abs (h.seq m * h.seq m)))
      (ofInt (((qE2 (ofInt (Cbd (M + 2) : Int))).err (RE.envB [R.ofSeries S h, h]) : Nat) :
        Int) * invSucc m) at a2
    have hu := read_le hh (expIdx (R.bound h) m)
    have hw := read_le hh m
    have ht := Q.le_trans (h.reg (expIdx (R.bound h) m) m)
      (Q.add_le_add (invSucc_anti (le_expIdx _ m)) (Q.le_refl _))
    have core := quad_shift (hq (deg (R.bound h) m) (show 2 ≤ deg (R.bound h) m by
      unfold deg; have : 2 ≤ R.bound h := Nat.le_add_left 2 _; omega) hu) (ofInt_nonneg _) hα
      hu hw ht
    generalize (R.abs (R.ofSeries S h + -(R.ofQ α * h + R.ofQ β))).seq m = X at a1 ⊢
    generalize (R.ofQ (ofInt (Cbd (M + 2) : Int)) * R.abs (h * h)).seq m = Y at a2 ⊢
    generalize (qE1 α β).err (RE.envB [R.ofSeries S h, h]) = E1 at a1 hm
    generalize (qE2 (ofInt (Cbd (M + 2) : Int))).err (RE.envB [R.ofSeries S h, h]) = E2 at a2 hm
    have s1 := Q.le_add_of_abs_sub_le a1
    have s3 := Q.le_add_of_abs_sub_le (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) a2)
    have tot := Q.le_trans s1 (Q.add_le_add (Q.le_trans core (Q.add_le_add s3 (Q.le_refl _)))
      (Q.le_refl _))
    refine Q.le_trans (Q.le_of_le_of_eqv tot (rearr_le3 _ _ _ _)) (Q.add_le_add (Q.le_refl _) ?_)
    exact Q.le_trans (Q.le_of_eqv (qerr_eqv E1 E2 (Cbd (M + 2)) (M + 2) m))
      (ofInt_mul_invSucc_le (by omega))


/-- **`|eᵃ − (1 + a)| ≤ C a²`** on `|a| ≤ M`. -/
theorem R.exp_rem {M : Nat} {a : R} (ha : R.Le (R.abs a) (R.ofQ (mq M))) :
    R.Le (R.abs (R.exp a + -(R.ofQ 1 * a + R.ofQ 1)))
      (R.ofQ (ofInt (Cbd (M + 2) : Int)) * R.abs (a * a)) :=
  R.ofSeries_quad2 (S := expSeries) (by unfold Q.Le; decide) (fun K hK hq => by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 2 := ⟨K - 2, by omega⟩
    refine Q.le_of_eqv_of_le (Q.abs_respects (Q.add_respects (Q.eqv_refl _) (Q.neg_respects
      (show Q.Eqv (1 + _) (1 * _ + 1) by
        unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring))))
      (Q.le_trans (tay_quad hq K') (Q.mul_le_mul (Q.mul_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _))
        (Q.le_refl _) (tay_nonneg _ _) (tay_le_Cbd _ _)))) ha

theorem R.abs_mul_le_sq {x y n : R} (hx : R.Le (R.abs x) n) (hy : R.Le (R.abs y) n) :
    R.Le (R.abs (x * y)) (n * n) :=
  R.le_of_eqv_of_le (R.abs_mul_eqv x y) (R.le_trans (R.mul_le_mul_nonneg hx (R.abs_nonneg y))
    (R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.mul_le_mul_nonneg hy
      (R.le_trans (R.abs_nonneg x) hx)) (R.eqv_refl _))))

/-- The constant of `‖exp h − 1 − h‖ ≤ K ‖h‖²`. -/
def cxK (M : Nat) : Nat := 2 * Cbd (M + 2) * Cbd (M + 2) + 2 * (1 + M) * Cbd (M + 2) + 1

/-- A bounded factor times a quadratic remainder: `|u X| ≤ A (C n²)`. -/
theorem R.term_le {u X n : R} {A C : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq A)))
    (hX : R.Le (R.abs X) (R.ofQ (mq C) * (n * n))) :
    R.Le (R.abs (u * X)) (R.ofQ (mq A) * (R.ofQ (mq C) * (n * n))) :=
  R.le_trans (R.abs_mul_le_of (ofInt_nonneg _) hu) (R.mul_le_mul_ofQ (ofInt_nonneg _) hX)

/-- **`‖exp h − 1 − h‖ ≤ K ‖h‖²`** for `‖h‖ ≤ M`. -/
theorem Cx.exp_rem {M : Nat} {h : Cx} (hh : R.Le (Cx.norm h) (R.ofQ (mq M))) :
    R.Le (Cx.norm (Cx.exp h + -Cx.ofR (R.ofQ 1) + -h)) (R.ofQ (mq (cxK M)) *
      (Cx.norm h * Cx.norm h)) := by
  have ha := Cx.abs_re_le h
  have hb := Cx.abs_im_le h
  have haM := R.le_trans ha hh
  have hbM := R.le_trans hb hh
  have hX := R.le_trans (R.exp_rem haM) (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.abs_mul_le_sq ha ha))
  have hC := R.le_trans (R.cos_rem hbM) (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.abs_mul_le_sq hb hb))
  have hS := R.le_trans (R.sin_rem hbM) (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.abs_mul_le_sq hb hb))
  have cb := R.abs_cos_le hbM
  have sb := R.abs_sin_le hbM
  have p1 := R.abs_add_mq (R.abs_ofQ_le (show Q.Le (Q.abs 1) (mq 1) by unfold Q.Le; decide)) haM
  have ab := R.abs_mul_le_sq ha hb
  change R.Le (R.abs (R.exp h.re * R.cos h.im + -R.ofQ 1 + -h.re) +
    R.abs (R.exp h.re * R.sin h.im + -R.ofQ 0 + -h.im)) _
  generalize Cx.norm h = n at ha hb hX hC hS ab ⊢
  generalize R.exp h.re = e at hX ⊢
  generalize R.cos h.im = c at hC cb ⊢
  generalize R.sin h.im = sn at hS sb ⊢
  generalize h.re = a at hX p1 ab ⊢
  generalize h.im = b at hC hS ab ⊢
  have re : R.Le (R.abs (e * c + -R.ofQ 1 + -a)) (R.ofQ (mq (Cbd (M + 2))) *
      (R.ofQ (mq (Cbd (M + 2))) * (n * n)) + R.ofQ (mq (1 + M)) *
      (R.ofQ (mq (Cbd (M + 2))) * (n * n))) :=
    R.le_of_eqv_of_le (R.abs_respects (RE.eqv [e, c, a, b]
      (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.const 1))) (.neg (.var 2)))
      (e2 := .add (.mul (.var 1) (.add (.var 0) (.neg (.add (.mul (.const 1) (.var 2))
          (.const 1)))))
        (.mul (.add (.const 1) (.var 2)) (.add (.var 1) (.neg (.add (.mul (.const 0) (.var 3))
          (.const 1)))))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring))
      (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.term_le cb hX) (R.term_le p1 hC)))
  have im : R.Le (R.abs (e * sn + -R.ofQ 0 + -b)) ((R.ofQ (mq (Cbd (M + 2))) *
      (R.ofQ (mq (Cbd (M + 2))) * (n * n)) + R.ofQ (mq (1 + M)) *
      (R.ofQ (mq (Cbd (M + 2))) * (n * n))) + n * n) :=
    R.le_of_eqv_of_le (R.abs_respects (RE.eqv [e, sn, a, b]
      (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.const 0))) (.neg (.var 3)))
      (e2 := .add (.add (.mul (.var 1) (.add (.var 0) (.neg (.add (.mul (.const 1) (.var 2))
          (.const 1)))))
        (.mul (.add (.const 1) (.var 2)) (.add (.var 1) (.neg (.add (.mul (.const 1) (.var 3))
          (.const 0)))))) (.mul (.var 2) (.var 3))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring))
      (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_trans (R.abs_add_le _ _)
        (R.add_le_add (R.term_le sb hX) (R.term_le p1 hS))) ab))
  refine R.le_trans (R.add_le_add re im) (R.le_of_eqv ?_)
  exact RE.eqv [n * n] (e1 := .add (.add (.mul (.const (mq (Cbd (M + 2))))
      (.mul (.const (mq (Cbd (M + 2)))) (.var 0))) (.mul (.const (mq (1 + M)))
      (.mul (.const (mq (Cbd (M + 2)))) (.var 0))))
      (.add (.add (.mul (.const (mq (Cbd (M + 2)))) (.mul (.const (mq (Cbd (M + 2)))) (.var 0)))
        (.mul (.const (mq (1 + M))) (.mul (.const (mq (Cbd (M + 2)))) (.var 0)))) (.var 0)))
    (e2 := .mul (.const (mq (cxK M))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv cxK; simp only [add_num, add_den, mul_num, mul_den, mq,
        ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- The bound `‖exp z‖ ≤ 2C²` on `‖z‖ ≤ M`. -/
def cxB (M : Nat) : Nat := Cbd (M + 2) * Cbd (M + 2) + Cbd (M + 2) * Cbd (M + 2)

theorem R.abs_exp_le {M : Nat} {a : R} (ha : R.Le (R.abs a) (R.ofQ (mq M))) :
    R.Le (R.abs (R.exp a)) (R.ofQ (mq (Cbd (M + 2)))) := fun n =>
  Q.le_trans (abs_tay_le_Cbd (read_le ha (expIdx (R.bound a) n)) (deg (R.bound a) n))
    (Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

theorem Cx.norm_exp_le {M : Nat} {z : Cx} (hz : R.Le (Cx.norm z) (R.ofQ (mq M))) :
    R.Le (Cx.norm (Cx.exp z)) (R.ofQ (mq (cxB M))) := by
  have he := R.abs_exp_le (R.le_trans (Cx.abs_re_le z) hz)
  have hb := R.le_trans (Cx.abs_im_le z) hz
  change R.Le (R.abs (R.exp z.re * R.cos z.im) + R.abs (R.exp z.re * R.sin z.im))
    (R.ofQ (mq (Cbd (M + 2) * Cbd (M + 2) + Cbd (M + 2) * Cbd (M + 2))))
  generalize R.exp z.re = E at he ⊢
  refine R.le_trans (R.add_le_add (R.abs_mul_mq he (R.abs_cos_le hb))
    (R.abs_mul_mq he (R.abs_sin_le hb))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.const (mq (Cbd (M + 2) * Cbd (M + 2))))
    (.const (mq (Cbd (M + 2) * Cbd (M + 2)))))
    (e2 := .const (mq (Cbd (M + 2) * Cbd (M + 2) + Cbd (M + 2) * Cbd (M + 2)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt, Int.natCast_mul]
      first | iring | (push_cast; iring)

/-- The remainder of `exp` at `z` is `exp z · (exp h − 1 − h)`. -/
theorem Cx.exp_rem_eqv (P W h : Cx) :
    Cx.Eqv (P * W + -P + -(P * h)) (P * (W + -Cx.ofR (R.ofQ 1) + -h)) :=
  ⟨RE.eqv [P.re, P.im, W.re, W.im, h.re, h.im]
      (e1 := .add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
        (.neg (.var 0))) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
      (e2 := .add (.mul (.var 0) (.add (.add (.var 2) (.neg (.const 1))) (.neg (.var 4))))
        (.neg (.mul (.var 1) (.add (.add (.var 3) (.neg (.const 0))) (.neg (.var 5))))))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring,
    RE.eqv [P.re, P.im, W.re, W.im, h.re, h.im]
      (e1 := .add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
        (.neg (.var 1))) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
      (e2 := .add (.mul (.var 0) (.add (.add (.var 3) (.neg (.const 0))) (.neg (.var 5))))
        (.mul (.var 1) (.add (.add (.var 2) (.neg (.const 1))) (.neg (.var 4)))))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring⟩

/-- **`exp' = exp` on `ℂ`**, on `‖z‖ ≤ M`, with the modulus `ω k = B K (k+1)`. -/
theorem Cx.exp_hasDeriv (M : Nat) :
    Cx.HasDerivOn Cx.exp Cx.exp M (fun k => cxB M * cxK M * (k + 1)) := by
  intro k z h hz hh hs
  have e := Cx.eqv_trans (Cx.add_respects (Cx.add_respects (Cx.exp_add z h) (Cx.eqv_refl _))
    (Cx.eqv_refl _)) (Cx.exp_rem_eqv (Cx.exp z) (Cx.exp h) h)
  have hE := Cx.exp_rem hh
  have hP := Cx.norm_exp_le hz
  have hn := Cx.norm_nonneg h
  have hsq : R.Le (Cx.norm h * Cx.norm h)
      (R.ofQ (invSucc (cxB M * cxK M * (k + 1))) * Cx.norm h) := R.mul_le_mul_nonneg hs hn
  refine R.le_of_eqv_of_le (Cx.norm_respects e) (R.le_trans (Cx.norm_mul_le _ _)
    (R.le_trans (R.mul_le_mul_nonneg hP (Cx.norm_nonneg _)) ?_))
  refine R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_trans (R.mul_le_mul_nonneg (R.le_trans hE
    (R.mul_le_mul_ofQ (ofInt_nonneg _) hsq)) (R.ofQ_le (ofInt_nonneg _))) ?_)
  generalize Cx.norm h = n at hn ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [n]
    (e1 := .mul (.mul (.const (mq (cxK M))) (.mul (.const (invSucc (cxB M * cxK M * (k + 1))))
      (.var 0))) (.const (mq (cxB M))))
    (e2 := .mul (.const (ofInt ((cxB M * cxK M : Nat) : Int) *
      invSucc (cxB M * cxK M * (k + 1)))) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring)))
    (R.mul_le_mul_nonneg (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))) hn)

end TDLean.Constructive
