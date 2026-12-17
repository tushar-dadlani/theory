/-
  TDLean.Constructive.CxPerronC -- **W298c: the Perron kernel lemma for `1/(s(s+1))`**.

  For `y = e^ℓ`, `1 < c ≤ 2` and the vertical integral
  `V = ∫_{−(T+2)}^{T+2} y^{c+it} / ((c+it)(c+it+1)) · i dt` (`Cx.pI`):
  * **`y ≥ 1`** (`Cx.perron_pos`): `‖V − 2πi (1 − 1/y)‖ ≤ 128 y^c/(T+2)`;
  * **`y ≤ 1`** (`Cx.perron_neg`): `‖V‖ ≤ 128 y^c/(T+2)`.
  The first by the Cauchy integral formula at `0` and `−1` on `[−(T+3), c] × [−(T+2), T+2]` with
  `1/(s(s+1)) = 1/s − 1/(s+1)` on its boundary; the second by Cauchy's theorem on `[c, T+3] × [−(T+2), T+2]`;
  the other three sides are bounded with `‖1/(s(s+1))‖ ≤ 4/(T+2)²` there.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPerronB
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- Ring normalisation with `invSucc`. -/
macro "qrp" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
    show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; try (push_cast; iring)))

/-! ### Partial fractions on the boundary -/

theorem pf_key (k0 k1 d0 d1 : Cx) : Eqv (k0 * (d1 * k1) + -((d0 * k0) * k1)) ((k0 * k1) * (d1 + -d0)) :=
  ⟨RE.eqv [k0.re, k0.im, k1.re, k1.im, d0.re, d0.im, d1.re, d1.im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.mul (.var 6) (.var 2)) (.neg (.mul (.var 7) (.var
        3))))) (.neg (.mul (.var 1) (.add (.mul (.var 6) (.var 3)) (.mul (.var 7) (.var 2))))))
        (.neg (.add (.mul (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))) (.var
        2)) (.neg (.mul (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))) (.var 3)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add
        (.var 6) (.neg (.var 4)))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var
        2))) (.add (.var 7) (.neg (.var 5)))))))
      fun v => by qr2,
    RE.eqv [k0.re, k0.im, k1.re, k1.im, d0.re, d0.im, d1.re, d1.im]
      (e1 := (.add (.add (.mul (.var 0) (.add (.mul (.var 6) (.var 3)) (.mul (.var 7) (.var 2))))
        (.mul (.var 1) (.add (.mul (.var 6) (.var 2)) (.neg (.mul (.var 7) (.var 3)))))) (.neg
        (.add (.mul (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1)))) (.var 3))
        (.mul (.add (.mul (.var 4) (.var 1)) (.mul (.var 5) (.var 0))) (.var 2))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add
        (.var 7) (.neg (.var 5)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
        (.add (.var 6) (.neg (.var 4))))))
      fun v => by qr2⟩

theorem cmul1 (a : Cx) : Eqv (a * ofR (R.ofQ 1)) a :=
  ⟨RE.eqv [a.re, a.im] (e1 := (.add (.mul (.var 0) (.const 1)) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := (.var 0)) fun v => by qr2,
    RE.eqv [a.re, a.im] (e1 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))))
      (e2 := (.var 1)) fun v => by qr2⟩

theorem c1mul (a : Cx) : Eqv (ofR (R.ofQ 1) * a) a :=
  ⟨RE.eqv [a.re, a.im] (e1 := (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
      (e2 := (.var 0)) fun v => by qr2,
    RE.eqv [a.re, a.im] (e1 := (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))))
      (e2 := (.var 1)) fun v => by qr2⟩

/-- **Partial fractions**: `d₀k₀ = 1`, `d₁k₁ = 1`, `d₁ − d₀ = 1` give `k₀k₁ = k₀ − k₁`. -/
theorem pfrac {k0 k1 d0 d1 : Cx} (h0 : Eqv (d0 * k0) (ofR (R.ofQ 1))) (h1 : Eqv (d1 * k1) (ofR (R.ofQ 1)))
    (hd : Eqv (d1 + -d0) (ofR (R.ofQ 1))) : Eqv (k0 * k1) (k0 + -k1) :=
  eqv_trans (eqv_symm (cmul1 _)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm hd))
    (eqv_trans (eqv_symm (pf_key k0 k1 d0 d1)) (eqv_trans (add_respects (mul_respects (eqv_refl _) h1)
      (neg_respects (mul_respects h0 (eqv_refl _)))) (add_respects (cmul1 _) (neg_respects (c1mul _))))))

theorem d10_alg (z : Cx) : Eqv ((z + -ctr (-1) 0) + -(z + -ctr 0 0)) (ofR (R.ofQ 1)) := by
  constructor
  · change R.Eqv ((z.re + -R.ofQ (-1)) + -(z.re + -R.ofQ 0)) (R.ofQ 1)
    exact RE.eqv [z.re] (e1 := .add (.add (.var 0) (.neg (.const (-1)))) (.neg (.add (.var 0) (.neg (.const 0)))))
      (e2 := .const 1) fun v => by qr2
  · change R.Eqv ((z.im + -R.ofQ 0) + -(z.im + -R.ofQ 0)) (R.ofQ 0)
    exact RE.eqv [z.im] (e1 := .add (.add (.var 0) (.neg (.const 0))) (.neg (.add (.var 0) (.neg (.const 0)))))
      (e2 := .const 0) fun v => by qr2

theorem pdist_alg (a b c : Cx) : Eqv (a * (b + -c)) (a * b + -(a * c)) :=
  ⟨RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im]
      (e1 := .add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5))))))
      (e2 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
        (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))) fun v => by qr2,
   RE.eqv [a.re, a.im, b.re, b.im, c.re, c.im]
      (e1 := .add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4)))))
      (e2 := .add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
        (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))) fun v => by qr2⟩

/-- On points far from `0` and `−1`: `y^z/(z(z+1)) = y^z/z − y^z/(z+1)`. -/
theorem pk_split (ℓ : R) {z : Cx} (h0 : Far 0 0 0 z) (h1 : Far (-1) 0 0 z) :
    Eqv (ePow ℓ z * pk z) (ePow ℓ z * kern 0 0 (0 + 1) z + -(ePow ℓ z * kern (-1) 0 (0 + 1) z)) := by
  have a0 : Eqv ((z + -ctr 0 0) * kern 0 0 (0 + 1) z) (ofR (R.ofQ 1)) := kern_mul (far_dsq (Nat.le_refl 0) h0)
  have a1 : Eqv ((z + -ctr (-1) 0) * kern (-1) 0 (0 + 1) z) (ofR (R.ofQ 1)) := kern_mul (far_dsq (Nat.le_refl 0) h1)
  have p := pfrac a0 a1 (d10_alg z)
  exact eqv_trans (mul_respects (eqv_refl (ePow ℓ z)) p) (pdist_alg _ _ _)

/-! ### Distances on the sides -/

theorem farHi {x : R} {q a ρ : Q} (h : Q.Le a (q + -ρ)) (hx : R.Le x (R.ofQ a)) :
    R.Le (R.ofQ ρ) (R.abs (x + -R.ofQ q)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ρ) (e2 := .add (.const q) (.neg (.const (q + -ρ))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring))
    (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_trans hx (R.ofQ_le h))))
      (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .add (.const q) (.neg (.var 0)))
        (e2 := .neg (.add (.var 0) (.neg (.const q)))) fun v => by qr2))
        (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _)))))

theorem qle_of (a b : Int) (h : a ≤ b) : Q.Le ⟨a, 1, Nat.one_pos⟩ ⟨b, 1, Nat.one_pos⟩ := by
  unfold Q.Le; simp only; push_cast; omega

/-! ### The vertical integrand -/

/-- `y^{c+it}/((c+it)(c+it+1)) · i`. -/
def pI (ℓ : R) (c : Q) (T : Nat) (t : R) : Cx :=
  ePow ℓ (vp c (-mq (T + 2)) (mq (T + 2)) t) * pk (vp c (-mq (T + 2)) (mq (T + 2)) t) * cI

theorem pI_ha (T : Nat) : Q.Le (Q.abs (-mq (T + 2))) (mq (pM T T)) := absnegmq _ _ (by unfold pM; omega)
theorem pI_hb (T : Nat) : Q.Le (Q.abs (mq (T + 2))) (mq (pM T T)) := absmq _ _ (by unfold pM; omega)

/-! ### UCS on the rectangles -/

section
variable (ℓ : R) {c : Q} (hc : Q.Lt 1 c) (hc2 : Q.Le c 2) (T : Nat)

theorem kb2 (B : Nat) {px : Q} (hpx : Q.Le (Q.abs px) (mq 1)) {r : Rct} (hM : r.Bd B) :
    ∀ z, r.In z → R.Le (norm (kern px 0 (0 + 1) z)) (R.ofQ (mq (2 * (B + 1) * ((0 + 1) * (0 + 1))))) :=
  fun _ hz => kern_bd_box (in_pboxP hM hz hpx q_abs0)

theorem kucs (B : Nat) {px : Q} (hpx : Q.Le (Q.abs px) (mq 1)) {r : Rct} (hM : r.Bd B) :
    UCS r.In (kern px 0 (0 + 1)) (fun k => kL (0 + 1) (B + 1) * (k + 1)) :=
  (kern_ucs px 0 (0 + 1) (B + 1)).mono fun z hz => in_pboxP hM hz hpx q_abs0

end

/-- The value `2πi (1 − 1/y)`. -/
abbrev prVal (ℓ : R) : Cx := c2pi * (ofR (R.ofQ 1) + -exp (ofR (-ℓ)))

/-! ### Pointwise bound on the far sides -/

/-- The side bound `e = 2e^{cℓ} (2/(T+2))²`. -/
abbrev prE (ℓ : R) (c : Q) (T : Nat) : R :=
  R.ofQ (mq 2) * R.exp (R.ofQ c * ℓ) * (R.ofQ (mq 2 * invSucc (T + 1)) * R.ofQ (mq 2 * invSucc (T + 1)))

theorem prE_nonneg (ℓ : R) (c : Q) (T : Nat) : R.Le (R.ofQ 0) (prE ℓ c T) :=
  R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg _))
    (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 2) (invSucc_nonneg _)))
      (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 2) (invSucc_nonneg _))))

theorem kfar (T : Nat) {px : Q} {z : Cx}
    (h : R.Le (R.ofQ (mq (T + 2))) (R.abs (z.re + -R.ofQ px)) ∨ R.Le (R.ofQ (mq (T + 2))) (R.abs (z.im + -R.ofQ 0))) :
    R.Le (norm (kern px 0 (0 + 1) z)) (R.ofQ (mq 2 * invSucc (T + 1))) :=
  kern_bd_far (by omega) h

theorem pt_bd (ℓ : R) {c : Q} (T : Nat) {z : Cx} (hre : R.Le (z.re * ℓ) (R.ofQ c * ℓ))
    (b0 : R.Le (norm (kern 0 0 (0 + 1) z)) (R.ofQ (mq 2 * invSucc (T + 1))))
    (b1 : R.Le (norm (kern (-1) 0 (0 + 1) z)) (R.ofQ (mq 2 * invSucc (T + 1)))) :
    R.Le (norm (ePow ℓ z * pk z)) (prE ℓ c T) :=
  R.le_trans (norm_mul_le _ _) (rmul_le2 (ePow_bd hre)
    (R.le_trans (norm_mul_le _ _) (rmul_le2 b0 b1 (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 2) (invSucc_nonneg _)))
      (norm_nonneg _)))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg _)) (norm_nonneg _))

/-! ### The final arithmetic -/

theorem pfin_q (T : Nat) :
    Q.Le (mq 2 * (mq 2 * invSucc (T + 1) * (mq 2 * invSucc (T + 1))) * (mq (T + 5) * 4 + mq (2 * T + 4) * 2))
      (mq 128 * invSucc (T + 1)) := by
  unfold Q.Le; simp only [mul_num, mul_den, add_num, add_den, mq, ofInt, invSucc,
    show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
    show (2 : Q).den = 1 from rfl]
  push_cast
  have hT : (0 : Int) ≤ T := Int.natCast_nonneg T
  generalize (T : Int) = t at *
  have h2 : 0 ≤ t * t := Int.mul_nonneg hT hT
  iring_nf; iring_nf at h2; omega

theorem pfin_R (E : R) (hE : R.Le (R.ofQ 0) E) (T : Nat) :
    R.Le ((R.ofQ (mq 2) * E * (R.ofQ (mq 2 * invSucc (T + 1)) * R.ofQ (mq 2 * invSucc (T + 1))) * R.ofQ (mq (T + 5)) +
        R.ofQ (mq 2) * E * (R.ofQ (mq 2 * invSucc (T + 1)) * R.ofQ (mq 2 * invSucc (T + 1))) * R.ofQ (mq (T + 5))) +
      (R.ofQ (mq 2) * E * (R.ofQ (mq 2 * invSucc (T + 1)) * R.ofQ (mq 2 * invSucc (T + 1))) * R.ofQ (mq (T + 5)) +
        R.ofQ (mq 2) * E * (R.ofQ (mq 2 * invSucc (T + 1)) * R.ofQ (mq 2 * invSucc (T + 1))) * R.ofQ (mq (T + 5))) +
      (R.ofQ (mq 2) * E * (R.ofQ (mq 2 * invSucc (T + 1)) * R.ofQ (mq 2 * invSucc (T + 1))) * R.ofQ (mq (2 * T + 4)) +
        R.ofQ (mq 2) * E * (R.ofQ (mq 2 * invSucc (T + 1)) * R.ofQ (mq 2 * invSucc (T + 1))) * R.ofQ (mq (2 * T + 4))))
      (R.ofQ (mq 128 * invSucc (T + 1)) * E) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [E]
    (e1 := .add (.add (.add (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2 * invSucc (T + 1)))
        (.const (mq 2 * invSucc (T + 1))))) (.const (mq (T + 5))))
      (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2 * invSucc (T + 1)))
        (.const (mq 2 * invSucc (T + 1))))) (.const (mq (T + 5)))))
      (.add (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2 * invSucc (T + 1)))
        (.const (mq 2 * invSucc (T + 1))))) (.const (mq (T + 5))))
      (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2 * invSucc (T + 1)))
        (.const (mq 2 * invSucc (T + 1))))) (.const (mq (T + 5))))))
      (.add (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2 * invSucc (T + 1)))
        (.const (mq 2 * invSucc (T + 1))))) (.const (mq (2 * T + 4))))
      (.mul (.mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2 * invSucc (T + 1)))
        (.const (mq 2 * invSucc (T + 1))))) (.const (mq (2 * T + 4))))))
    (e2 := .mul (.const (mq 2 * (mq 2 * invSucc (T + 1) * (mq 2 * invSucc (T + 1))) *
      (mq (T + 5) * 4 + mq (2 * T + 4) * 2))) (.var 0)) fun v => by qrp)) ?_
  exact R.mul_le_mul_nonneg (R.ofQ_le (pfin_q T)) hE

end Cx

end TDLean.Constructive
