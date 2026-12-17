/-
  TDLean.Constructive.CxWinding -- **the winding number of a square** and a total kernel for
  `1/(z − p)`.

  * `Cx.kern p m z = conj(z − p) · m²/max(1, m²|z − p|²)` is total, and equals `1/(z − p)`
    wherever `|z − p| ≥ 1/m` (`Cx.kern_eq_inv`).
  * On the square of half-width `ε = 1/m` around `p`, bottom − top and right − left combine to
    `∫ 2i m/(1 + m²u²) du`, a difference of `arctan`s (`Cx.side_h`, `Cx.side_v`, `Cx.arc_int`);
    with `2 arctan 1 = π/2`, **`∮ dz/(z − p) = 2πi`** (`Cx.winding_square`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRectCauchy
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

theorem R.invC0_respects {x y : R} (h : R.Eqv x y) : R.Eqv (R.invC 0 x) (R.invC 0 y) :=
  R.eqv_of_abs_sub_le_zero (R.le_trans (R.invC_lip 0 _ _) (R.le_of_eqv (R.eqv_trans
    (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.abs_respects (R.eqv_trans
      (R.add_respects h (R.eqv_refl _)) (R.sub_self_eqv y))) (RE.eqv [] (e1 := .abs (.const 0))
        (e2 := .const 0) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)))
    (RE.eqv [] (e1 := .mul (.const (mq ((0 + 1) * (0 + 1)))) (.const 0)) (e2 := .const 0)
      fun v => by simp only [RE.ev]; unfold Q.Eqv; decide))))

theorem R.mul_invC0 {x : R} (h : R.Le (R.ofQ (invSucc 0)) x) :
    R.Eqv (x * R.invC 0 x) (R.ofQ 1) :=
  R.eqv_trans (R.mul_respects (R.eqv_symm (R.clamp_eqv h)) (R.eqv_refl _)) (R.mul_inv _ _)

namespace Cx

/-- `|z − p|²`. -/
abbrev dsq (px py : Q) (z : Cx) : R :=
  (z.re + -R.ofQ px) * (z.re + -R.ofQ px) + (z.im + -R.ofQ py) * (z.im + -R.ofQ py)

/-- `m²/max(1, m²|z − p|²)`. -/
abbrev wK (px py : Q) (m : Nat) (z : Cx) : R :=
  R.ofQ (mq (m * m)) * R.invC 0 (R.ofQ (mq (m * m)) * dsq px py z)

/-- **The kernel** `conj(z − p) · m²/max(1, m²|z − p|²)`: `1/(z − p)` where `|z − p| ≥ 1/m`. -/
def kern (px py : Q) (m : Nat) (z : Cx) : Cx :=
  ⟨(z.re + -R.ofQ px) * wK px py m z, -((z.im + -R.ofQ py) * wK px py m z)⟩

theorem kern_mul {px py : Q} {m : Nat} {z : Cx}
    (h : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (m * m)) * dsq px py z)) :
    Eqv ((z + -ctr px py) * kern px py m z) (ofR (R.ofQ 1)) :=
  ⟨R.eqv_trans (RE.eqv [z.re + -R.ofQ px, z.im + -R.ofQ py,
      R.invC 0 (R.ofQ (mq (m * m)) * dsq px py z)]
    (e1 := .add (.mul (.var 0) (.mul (.var 0) (.mul (.const (mq (m * m))) (.var 2))))
      (.neg (.mul (.var 1) (.neg (.mul (.var 1) (.mul (.const (mq (m * m))) (.var 2)))))))
    (e2 := .mul (.mul (.const (mq (m * m))) (.add (.mul (.var 0) (.var 0))
      (.mul (.var 1) (.var 1)))) (.var 2)) fun v => by qring) (R.mul_invC0 h),
   RE.eqv [z.re + -R.ofQ px, z.im + -R.ofQ py, R.invC 0 (R.ofQ (mq (m * m)) * dsq px py z)]
    (e1 := .add (.mul (.var 0) (.neg (.mul (.var 1) (.mul (.const (mq (m * m))) (.var 2)))))
      (.mul (.var 1) (.mul (.var 0) (.mul (.const (mq (m * m))) (.var 2)))))
    (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

/-- **`kern = 1/(z − p)`** where `m²|z − p|² ≥ 1`. -/
theorem kern_eq_inv {px py : Q} {m : Nat} {z : Cx}
    (h : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (m * m)) * dsq px py z))
    (a : Apart0 (z + -ctr px py)) : Eqv (kern px py m z) (inv (z + -ctr px py) a) :=
  inv_unique (kern_mul h) (mul_inv _ a)

/-! ## The sides of the square -/

theorem me_one (E : Nat) : Q.Eqv (mq (E + 1) * invSucc E) 1 := by
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- `m²(u² + ε²) = 1 + (mu)²` for `ε m = 1`. -/
theorem dsq_h (E : Nat) (c y : Q) (hy : Q.Eqv (y + -c) (invSucc E) ∨ Q.Eqv (y + -c) (-invSucc E))
    (u : R) : R.Eqv (R.ofQ (mq ((E + 1) * (E + 1))) * (u * u + (R.ofQ y + -R.ofQ c) *
      (R.ofQ y + -R.ofQ c))) (R.ofQ 1 + R.ofQ (mq (E + 1)) * u * (R.ofQ (mq (E + 1)) * u)) := by
  have e : R.Eqv (R.ofQ y + -R.ofQ c) (R.ofQ (y + -c)) :=
    RE.eqv [] (e1 := .add (.const y) (.neg (.const c))) (e2 := .const (y + -c))
      fun _ => Q.eqv_refl _
  rcases hy with hy | hy
  · refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
      (R.mul_respects (R.eqv_trans e (R.ofQ_eqv hy)) (R.eqv_trans e (R.ofQ_eqv hy))))) ?_
    exact RE.eqv [u] (e1 := .mul (.const (mq ((E + 1) * (E + 1)))) (.add (.mul (.var 0) (.var 0))
      (.mul (.const (invSucc E)) (.const (invSucc E)))))
      (e2 := .add (.const 1) (.mul (.mul (.const (mq (E + 1))) (.var 0))
        (.mul (.const (mq (E + 1))) (.var 0)))) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [add_num, add_den, mul_num,
          mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  · refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
      (R.mul_respects (R.eqv_trans e (R.ofQ_eqv hy)) (R.eqv_trans e (R.ofQ_eqv hy))))) ?_
    exact RE.eqv [u] (e1 := .mul (.const (mq ((E + 1) * (E + 1)))) (.add (.mul (.var 0) (.var 0))
      (.mul (.const (-invSucc E)) (.const (-invSucc E)))))
      (e2 := .add (.const 1) (.mul (.mul (.const (mq (E + 1))) (.var 0))
        (.mul (.const (mq (E + 1))) (.var 0)))) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [add_num, add_den, mul_num,
          mul_den, neg_num, neg_den, mq, ofInt, invSucc, Int.natCast_mul,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

theorem lo_eq (c : Q) (E : Nat) : Q.Eqv ((c + -invSucc E) + -c) (-invSucc E) := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, invSucc, Int.natCast_mul]
  first | iring | (push_cast; iring)

theorem hi_eq (c : Q) (E : Nat) : Q.Eqv ((c + invSucc E) + -c) (invSucc E) := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, invSucc, Int.natCast_mul]
  first | iring | (push_cast; iring)

/-- `wK` on the horizontal sides is `m² · atanF(m(t − p_x))`. -/
theorem wK_h (px py : Q) (E : Nat) (t : R) {y : Q}
    (hy : Q.Eqv (y + -py) (invSucc E) ∨ Q.Eqv (y + -py) (-invSucc E)) :
    R.Eqv (wK px py (E + 1) ⟨t, R.ofQ y⟩)
      (R.ofQ (mq ((E + 1) * (E + 1))) * R.atanF (R.ofQ (mq (E + 1)) * (t + -R.ofQ px))) :=
  R.mul_respects (R.eqv_refl _) (R.invC0_respects (dsq_h E py y hy _))

/-- `wK` on the vertical sides is `m² · atanF(m(t − p_y))`. -/
theorem wK_v (px py : Q) (E : Nat) (t : R) {x : Q}
    (hx : Q.Eqv (x + -px) (invSucc E) ∨ Q.Eqv (x + -px) (-invSucc E)) :
    R.Eqv (wK px py (E + 1) ⟨R.ofQ x, t⟩)
      (R.ofQ (mq ((E + 1) * (E + 1))) * R.atanF (R.ofQ (mq (E + 1)) * (t + -R.ofQ py))) :=
  R.mul_respects (R.eqv_refl _) (R.invC0_respects (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (RE.eqv [R.ofQ x + -R.ofQ px, t + -R.ofQ py]
      (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (e2 := .add (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0))) fun v => by qring))
    (dsq_h E px x hx _)))

/-- **Bottom − top**: `kern(t − iε) − kern(t + iε) = 2i m · atanF(m(t − p_x))`. -/
theorem side_h (px py : Q) (E : Nat) (t : R) :
    Eqv (kern px py (E + 1) ⟨t, R.ofQ (py + -invSucc E)⟩ +
        -kern px py (E + 1) ⟨t, R.ofQ (py + invSucc E)⟩)
      ⟨R.ofQ 0, R.ofQ (mq (2 * (E + 1))) * R.atanF (R.ofQ (mq (E + 1)) * (t + -R.ofQ px))⟩ := by
  have h1 := wK_h px py E t (y := py + -invSucc E) (Or.inr (lo_eq py E))
  have h2 := wK_h px py E t (y := py + invSucc E) (Or.inl (hi_eq py E))
  have e1 : R.Eqv (R.ofQ (py + -invSucc E) + -R.ofQ py) (R.ofQ (-invSucc E)) :=
    R.eqv_trans (RE.eqv [] (e1 := .add (.const (py + -invSucc E)) (.neg (.const py)))
      (e2 := .const ((py + -invSucc E) + -py)) fun _ => Q.eqv_refl _) (R.ofQ_eqv (lo_eq py E))
  have e2 : R.Eqv (R.ofQ (py + invSucc E) + -R.ofQ py) (R.ofQ (invSucc E)) :=
    R.eqv_trans (RE.eqv [] (e1 := .add (.const (py + invSucc E)) (.neg (.const py)))
      (e2 := .const ((py + invSucc E) + -py)) fun _ => Q.eqv_refl _) (R.ofQ_eqv (hi_eq py E))
  generalize R.atanF (R.ofQ (mq (E + 1)) * (t + -R.ofQ px)) = A at h1 h2
  constructor
  · change R.Eqv ((t + -R.ofQ px) * wK px py (E + 1) ⟨t, R.ofQ (py + -invSucc E)⟩ +
      -((t + -R.ofQ px) * wK px py (E + 1) ⟨t, R.ofQ (py + invSucc E)⟩)) (R.ofQ 0)
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) h1)
      (R.neg_respects (R.mul_respects (R.eqv_refl _) h2))) ?_
    exact RE.eqv [t + -R.ofQ px, A]
      (e1 := .add (.mul (.var 0) (.mul (.const (mq ((E + 1) * (E + 1)))) (.var 1)))
        (.neg (.mul (.var 0) (.mul (.const (mq ((E + 1) * (E + 1)))) (.var 1)))))
      (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring
  · change R.Eqv (-((R.ofQ (py + -invSucc E) + -R.ofQ py) *
      wK px py (E + 1) ⟨t, R.ofQ (py + -invSucc E)⟩) +
      - -((R.ofQ (py + invSucc E) + -R.ofQ py) * wK px py (E + 1) ⟨t, R.ofQ (py + invSucc E)⟩)) _
    refine R.eqv_trans (R.add_respects (R.neg_respects (R.mul_respects e1 h1))
      (R.neg_respects (R.neg_respects (R.mul_respects e2 h2)))) ?_
    exact RE.eqv [A]
      (e1 := .add (.neg (.mul (.const (-invSucc E)) (.mul (.const (mq ((E + 1) * (E + 1))))
        (.var 0)))) (.neg (.neg (.mul (.const (invSucc E)) (.mul (.const (mq ((E + 1) * (E + 1))))
        (.var 0))))))
      (e2 := .mul (.const (mq (2 * (E + 1)))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [add_num, add_den, neg_num,
          neg_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **Right − left**: `kern(ε + it)·i − kern(−ε + it)·i = 2i m · atanF(m(t − p_y))`. -/
theorem side_v (px py : Q) (E : Nat) (t : R) :
    Eqv (kern px py (E + 1) ⟨R.ofQ (px + invSucc E), t⟩ * cI +
        -(kern px py (E + 1) ⟨R.ofQ (px + -invSucc E), t⟩ * cI))
      ⟨R.ofQ 0, R.ofQ (mq (2 * (E + 1))) * R.atanF (R.ofQ (mq (E + 1)) * (t + -R.ofQ py))⟩ := by
  have h1 := wK_v px py E t (x := px + invSucc E) (Or.inl (hi_eq px E))
  have h2 := wK_v px py E t (x := px + -invSucc E) (Or.inr (lo_eq px E))
  have e1 : R.Eqv (R.ofQ (px + invSucc E) + -R.ofQ px) (R.ofQ (invSucc E)) :=
    R.eqv_trans (RE.eqv [] (e1 := .add (.const (px + invSucc E)) (.neg (.const px)))
      (e2 := .const ((px + invSucc E) + -px)) fun _ => Q.eqv_refl _) (R.ofQ_eqv (hi_eq px E))
  have e2 : R.Eqv (R.ofQ (px + -invSucc E) + -R.ofQ px) (R.ofQ (-invSucc E)) :=
    R.eqv_trans (RE.eqv [] (e1 := .add (.const (px + -invSucc E)) (.neg (.const px)))
      (e2 := .const ((px + -invSucc E) + -px)) fun _ => Q.eqv_refl _) (R.ofQ_eqv (lo_eq px E))
  generalize R.atanF (R.ofQ (mq (E + 1)) * (t + -R.ofQ py)) = A at h1 h2
  constructor
  · change R.Eqv (((R.ofQ (px + invSucc E) + -R.ofQ px) * wK px py (E + 1) ⟨R.ofQ (px + invSucc
    E), t⟩) *
      R.ofQ 0 + -(-((t + -R.ofQ py) * wK px py (E + 1) ⟨R.ofQ (px + invSucc E), t⟩) * R.ofQ 1) +
      -(((R.ofQ (px + -invSucc E) + -R.ofQ px) * wK px py (E + 1) ⟨R.ofQ (px + -invSucc E), t⟩) *
      R.ofQ 0 + -(-((t + -R.ofQ py) * wK px py (E + 1) ⟨R.ofQ (px + -invSucc E), t⟩) * R.ofQ 1)))
      (R.ofQ 0)
    refine R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects (R.mul_respects e1 h1)
      (R.eqv_refl _)) (R.neg_respects (R.mul_respects (R.neg_respects (R.mul_respects
        (R.eqv_refl _) h1)) (R.eqv_refl _)))) (R.neg_respects (R.add_respects (R.mul_respects
          (R.mul_respects e2 h2) (R.eqv_refl _)) (R.neg_respects (R.mul_respects (R.neg_respects
            (R.mul_respects (R.eqv_refl _) h2)) (R.eqv_refl _)))))) ?_
    exact RE.eqv [t + -R.ofQ py, A]
      (e1 := .add (.add (.mul (.mul (.const (invSucc E)) (.mul (.const (mq ((E + 1) * (E + 1))))
        (.var 1))) (.const 0)) (.neg (.mul (.neg (.mul (.var 0) (.mul (.const (mq ((E + 1) *
        (E + 1)))) (.var 1)))) (.const 1)))) (.neg (.add (.mul (.mul (.const (-invSucc E))
        (.mul (.const (mq ((E + 1) * (E + 1)))) (.var 1))) (.const 0)) (.neg (.mul (.neg (.mul
        (.var 0) (.mul (.const (mq ((E + 1) * (E + 1)))) (.var 1)))) (.const 1))))))
      (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring
  · change R.Eqv (((R.ofQ (px + invSucc E) + -R.ofQ px) * wK px py (E + 1) ⟨R.ofQ (px + invSucc
    E), t⟩) *
      R.ofQ 1 + -((t + -R.ofQ py) * wK px py (E + 1) ⟨R.ofQ (px + invSucc E), t⟩) * R.ofQ 0 +
      -(((R.ofQ (px + -invSucc E) + -R.ofQ px) * wK px py (E + 1) ⟨R.ofQ (px + -invSucc E), t⟩) *
      R.ofQ 1 + -((t + -R.ofQ py) * wK px py (E + 1) ⟨R.ofQ (px + -invSucc E), t⟩) * R.ofQ 0)) _
    refine R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects (R.mul_respects e1 h1)
      (R.eqv_refl _)) (R.mul_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) h1))
        (R.eqv_refl _))) (R.neg_respects (R.add_respects (R.mul_respects (R.mul_respects e2 h2)
          (R.eqv_refl _)) (R.mul_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) h2))
            (R.eqv_refl _))))) ?_
    exact RE.eqv [t + -R.ofQ py, A]
      (e1 := .add (.add (.mul (.mul (.const (invSucc E)) (.mul (.const (mq ((E + 1) * (E + 1))))
        (.var 1))) (.const 1)) (.mul (.neg (.mul (.var 0) (.mul (.const (mq ((E + 1) * (E + 1))))
        (.var 1)))) (.const 0))) (.neg (.add (.mul (.mul (.const (-invSucc E)) (.mul
        (.const (mq ((E + 1) * (E + 1)))) (.var 1))) (.const 1)) (.mul (.neg (.mul (.var 0)
        (.mul (.const (mq ((E + 1) * (E + 1)))) (.var 1)))) (.const 0)))))
      (e2 := .mul (.const (mq (2 * (E + 1)))) (.var 1)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-! ## The `arctan` integral -/

/-- An imaginary-valued function with a real derivative. -/
theorem hasDerivRM_im {f f' : R → R} {M : Nat} {ω : Nat → Nat} (h : R.HasDerivOnR f f' M ω) :
    HasDerivRM (fun t => (⟨R.ofQ 0, f t⟩ : Cx)) (fun t => ⟨R.ofQ 0, f' t⟩) M ω := by
  intro k x hx' hx hh hs
  refine R.le_trans (R.le_of_eqv ?_) (h k x hx' hx hh hs)
  change R.Eqv (R.abs (R.ofQ 0 + -R.ofQ 0 + -(R.ofQ 0 * hx' + -(f' x * R.ofQ 0))) +
    R.abs (f (x + hx') + -f x + -(R.ofQ 0 * R.ofQ 0 + f' x * hx'))) _
  refine R.eqv_trans (R.add_respects (R.eqv_trans (R.abs_respects (RE.eqv [hx', f' x]
    (e1 := .add (.add (.const 0) (.neg (.const 0))) (.neg (.add (.mul (.const 0) (.var 0))
      (.neg (.mul (.var 1) (.const 0)))))) (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring))
    (R.abs_of_nonneg (R.le_refl _))) (R.abs_respects (RE.eqv [f (x + hx'), f x, f' x, hx']
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.mul (.const 0) (.const 0))
        (.mul (.var 2) (.var 3)))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring))) ?_
  exact RE.eqv [R.abs (f (x + hx') + -f x + -(f' x * hx'))] (e1 := .add (.const 0) (.var 0))
    (e2 := .var 0) fun v => by qr2

theorem abs_ofQ_mq (m : Nat) : R.Le (R.abs (R.ofQ (mq m))) (R.ofQ (mq m)) :=
  R.le_of_eqv (R.ofQ_eqv (Q.abs_of_nonneg (ofInt_nonneg m)))

/-- `|m(x − c)| ≤ m(M + C)` on `[−M, M]`. -/
theorem lin_bound {m M C : Nat} {c : Q} (hc : Q.Le (Q.abs c) (mq C)) {x : R}
    (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (R.abs (R.ofQ (mq m) * (x + -R.ofQ c))) (R.ofQ (mq (m * (M + C)))) :=
  R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_nonneg (abs_ofQ_mq m)
    (R.abs_nonneg _)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg m) (R.le_trans
      (R.abs_add_le _ _) (R.add_le_add hx (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _))
        (R.ofQ_le hc))))) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const (mq m)) (.add (.const (mq M)) (.const (mq C))))
          (e2 := .const (mq (m * (M + C)))) fun v => by qr2))))

/-- `|x² − y²| ≤ 2B |x − y|` for `|x|, |y| ≤ B`. -/
theorem sq_sub_le {x y : R} {B : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq B)))
    (hy : R.Le (R.abs y) (R.ofQ (mq B))) :
    R.Le (R.abs (x * x + -(y * y))) (R.ofQ (mq (2 * B)) * R.abs (x + -y)) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [x, y]
    (e1 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))
    (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.var 1))) fun v => by qring))
    (R.abs_mul_eqv _ _))) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) (R.le_trans
      (R.abs_add_le _ _) (R.add_le_add hx hy))) (R.le_of_eqv (RE.eqv [R.abs (x + -y)]
        (e1 := .mul (.var 0) (.add (.const (mq B)) (.const (mq B))))
        (e2 := .mul (.const (mq (2 * B))) (.var 0)) fun v => by qr2)))

theorem lip_uci' {g : R → Cx} {B M : Nat}
    (hg : ∀ t t', R.Le (R.abs t) (R.ofQ (mq M)) → R.Le (R.abs t') (R.ofQ (mq M)) →
      R.Le (norm (g t + -g t')) (R.ofQ (mq B) * R.abs (t + -t'))) :
    UCI g M (fun k => B * (k + 1)) :=
  fun k t t' ht ht' h => R.le_trans (hg t t' ht ht') (R.le_trans (R.mul_le_mul_ofQ
    (ofInt_nonneg _) h) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq B)) (.const (invSucc (B * (k + 1)))))
      (e2 := .const (ofInt ((B : Nat) : Int) * invSucc (B * (k + 1)))) fun _ => Q.eqv_refl _))
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))

/-- The integrand `2i m · atanF(m(t − c))` (as `2 (atanF(m(t − c)) · m)`). -/
abbrev arcF (m : Nat) (c : Q) (t : R) : Cx :=
  ⟨R.ofQ 0, R.ofQ (mq 2) * (R.atanF (R.ofQ (mq m) * (t + -R.ofQ c)) * R.ofQ (mq m))⟩

theorem arcF_uci (m : Nat) {c : Q} {C : Nat} (hc : Q.Le (Q.abs c) (mq C)) (M : Nat) :
    UCI (arcF m c) M (fun k => (2 * m * (2 * (m * (M + C))) * m) * (k + 1)) := by
  refine lip_uci' fun t t' ht ht' => ?_
  have h1 := lin_bound (m := m) hc ht
  have h2 := lin_bound (m := m) hc ht'
  change R.Le (R.abs (R.ofQ 0 + -R.ofQ 0) + R.abs (R.ofQ (mq 2) * (R.atanF (R.ofQ (mq m) *
    (t + -R.ofQ c)) * R.ofQ (mq m)) + -(R.ofQ (mq 2) * (R.atanF (R.ofQ (mq m) *
      (t' + -R.ofQ c)) * R.ofQ (mq m))))) _
  have hA := R.le_trans (R.atanF_lip _ _) (R.mul_le_mul_ofQ (ofInt_nonneg 1) (sq_sub_le h1 h2))
  generalize R.atanF (R.ofQ (mq m) * (t + -R.ofQ c)) = A at hA ⊢
  generalize R.atanF (R.ofQ (mq m) * (t' + -R.ofQ c)) = A' at hA ⊢
  have hd : R.Eqv (R.ofQ (mq m) * (t + -R.ofQ c) + -(R.ofQ (mq m) * (t' + -R.ofQ c)))
      (R.ofQ (mq m) * (t + -t')) :=
    RE.eqv [t, t'] (e1 := .add (.mul (.const (mq m)) (.add (.var 0) (.neg (.const c))))
      (.neg (.mul (.const (mq m)) (.add (.var 1) (.neg (.const c))))))
      (e2 := .mul (.const (mq m)) (.add (.var 0) (.neg (.var 1)))) fun v => by qring
  have hd2 := R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects hd) (R.abs_mul_eqv _ _)))
    (R.mul_le_mul_nonneg (abs_ofQ_mq m) (R.abs_nonneg (t + -t')))
  refine R.le_trans (R.add_le_add (R.le_of_eqv (abs_self_sub 0)) (R.le_trans (R.le_of_eqv
    (R.eqv_trans (R.abs_respects (RE.eqv [A, A'] (e1 := .add (.mul (.const (mq 2)) (.mul (.var 0)
      (.const (mq m)))) (.neg (.mul (.const (mq 2)) (.mul (.var 1) (.const (mq m))))))
      (e2 := .mul (.const (mq (2 * m))) (.add (.var 0) (.neg (.var 1)))) fun v => by qr2))
      (R.abs_mul_eqv _ _))) (R.mul_le_mul_nonneg (abs_ofQ_mq _) (R.abs_nonneg _)))) ?_
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_trans hA (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 1)) (R.mul_le_mul_left'
      (R.ofQ_le (ofInt_nonneg _)) hd2))))) ?_
  generalize R.abs (t + -t') = d
  exact R.le_of_eqv (RE.eqv [d] (e1 := .add (.const 0) (.mul (.const (mq (2 * m)))
    (.mul (.const (mq 1)) (.mul (.const (mq (2 * (m * (M + C))))) (.mul (.const (mq m))
      (.var 0))))))
    (e2 := .mul (.const (mq (2 * m * (2 * (m * (M + C))) * m))) (.var 0)) fun v => by qr2)

/-- **The `arctan` integral**: `∫_{c−ε}^{c+ε} 2 atanF(m(t − c)) m dt = 2(arctan 1 − arctan(−1))`,
  `m = 1/ε`, as an imaginary number. -/
theorem arc_int (E : Nat) {c : Q} {C M : Nat} (hc : Q.Le (Q.abs c) (mq C)) (hM : 1 ≤ M)
    (ha : Q.Le (Q.abs (c + -invSucc E)) (mq M)) (hb : Q.Le (Q.abs (c + invSucc E)) (mq M)) :
    Eqv (intI (arcF (E + 1) c) (arcF_uci (E + 1) hc M) ha hb)
      ⟨R.ofQ 0, R.ofQ (mq 4) * R.arctan (R.ofQ 1)⟩ := by
  have hMF : 1 ≤ (E + 1) * (M + C) := Nat.mul_pos (Nat.succ_pos _) (by omega)
  obtain ⟨ωa, hA⟩ := R.arctan_hasDeriv hMF
  have hK0 := R.HasDerivOnR.add (R.HasDerivOnR.id M (fun k => k))
    (R.HasDerivOnR.const (-R.ofQ c) M (fun k => k))
  have hK1 := R.HasDerivOnR.const_mul (R.ofQ (mq (E + 1))) hK0
  have hK := R.HasDerivOnR.congr hK1 (G' := fun _ => R.ofQ (mq (E + 1))) fun t =>
    RE.eqv [] (e1 := .mul (.const (mq (E + 1))) (.add (.const 1) (.const 0)))
      (e2 := .const (mq (E + 1))) fun v => by qr2
  have hC := R.HasDerivOnR.comp hA hK (fun a b h => R.arctan_respects h)
    (fun x hx => lin_bound hc hx)
    (fun y _ => R.le_trans (R.atanF_bound y) (R.ofQ_le (ofInt_le (Int.ofNat_le.2
      (Nat.succ_le_succ (Nat.zero_le E))))))
    (fun _ _ => abs_ofQ_mq (E + 1)) hMF
  have hD := hasDerivRM_im (R.HasDerivOnR.const_mul (R.ofQ (mq 2)) hC)
  have f := intI_ftc (arcF_uci (E + 1) hc M) hD (fun x y h => ⟨R.eqv_refl _, R.mul_respects
    (R.eqv_refl _) (R.arctan_respects (R.mul_respects (R.eqv_refl _)
      (R.add_respects h (R.eqv_refl _))))⟩) hM ha hb
  refine eqv_trans f ⟨?_, ?_⟩
  · exact RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring
  · have e1 : R.Eqv (R.arctan (R.ofQ (mq (E + 1)) * (R.ofQ (c + invSucc E) + -R.ofQ c)))
        (R.arctan (R.ofQ 1)) := R.arctan_respects (RE.eqv []
          (e1 := .mul (.const (mq (E + 1))) (.add (.const (c + invSucc E)) (.neg (.const c))))
          (e2 := .const 1) fun v => by
            simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
              mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul,
              show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))
    have e2 : R.Eqv (R.arctan (R.ofQ (mq (E + 1)) * (R.ofQ (c + -invSucc E) + -R.ofQ c)))
        (-R.arctan (R.ofQ 1)) := R.eqv_trans (R.arctan_respects (RE.eqv []
          (e1 := .mul (.const (mq (E + 1))) (.add (.const (c + -invSucc E)) (.neg (.const c))))
          (e2 := .neg (.const 1)) fun v => by
            simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
              mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul,
              show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))
          (R.arctan_neg (Nat.le_refl 1) (R.le_of_eqv (RE.eqv [] (e1 := .abs (.const 1))
            (e2 := .const (mq 1)) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)))
    change R.Eqv (R.ofQ (mq 2) * R.arctan (R.ofQ (mq (E + 1)) * (R.ofQ (c + invSucc E) +
      -R.ofQ c)) + -(R.ofQ (mq 2) * R.arctan (R.ofQ (mq (E + 1)) * (R.ofQ (c + -invSucc E) +
        -R.ofQ c)))) _
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) e1)
      (R.neg_respects (R.mul_respects (R.eqv_refl _) e2))) ?_
    exact RE.eqv [R.arctan (R.ofQ 1)] (e1 := .add (.mul (.const (mq 2)) (.var 0))
      (.neg (.mul (.const (mq 2)) (.neg (.var 0))))) (e2 := .mul (.const (mq 4)) (.var 0))
      fun v => by qr2

/-! ## `kern` is Lipschitz on boxes -/

theorem prod_lip {a a' s s' : R} {B S : Nat} (ha' : R.Le (R.abs a') (R.ofQ (mq B)))
    (hs : R.Le (R.abs s) (R.ofQ (mq S))) :
    R.Le (R.abs (a * s + -(a' * s')))
      (R.ofQ (mq S) * R.abs (a + -a') + R.ofQ (mq B) * R.abs (s + -s')) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [a, a', s, s']
    (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
    (e2 := .add (.mul (.add (.var 0) (.neg (.var 1))) (.var 2))
      (.mul (.var 1) (.add (.var 2) (.neg (.var 3))))) fun v => by qring)))
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add
      (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_of_eqv_of_le (R.mul_comm _ _)
        (R.mul_le_mul_nonneg hs (R.abs_nonneg _))))
      (R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.mul_le_mul_nonneg ha' (R.abs_nonneg _)))))

/-- The box `|Re z − p_x| ≤ B`, `|Im z − p_y| ≤ B`. -/
abbrev PBox (px py : Q) (B : Nat) (z : Cx) : Prop :=
  R.Le (R.abs (z.re + -R.ofQ px)) (R.ofQ (mq B)) ∧ R.Le (R.abs (z.im + -R.ofQ py)) (R.ofQ (mq B))

theorem wK_bd (px py : Q) (m : Nat) (z : Cx) :
    R.Le (R.abs (wK px py m z)) (R.ofQ (mq (m * m))) :=
  R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_nonneg (abs_ofQ_mq _)
    (R.abs_nonneg _)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.invC_bound 0 _))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (m * m))) (.const (mq (0 + 1))))
        (e2 := .const (mq (m * m))) fun v => by qr2))))

theorem wK_lip (px py : Q) (m : Nat) {B : Nat} {z w : Cx} (hz : PBox px py B z)
    (hw : PBox px py B w) :
    R.Le (R.abs (wK px py m z + -wK px py m w))
      (R.ofQ (mq (m * m * (m * m) * (2 * B))) * norm (z + -w)) := by
  have hN : R.Le (R.abs (dsq px py z + -dsq px py w)) (R.ofQ (mq (2 * B)) * norm (z + -w)) := by
    refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [z.re + -R.ofQ px, w.re + -R.ofQ px,
      z.im + -R.ofQ py, w.im + -R.ofQ py]
      (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 2) (.var 2))) (.neg (.add
        (.mul (.var 1) (.var 1)) (.mul (.var 3) (.var 3)))))
      (e2 := .add (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))
        (.add (.mul (.var 2) (.var 2)) (.neg (.mul (.var 3) (.var 3))))) fun v => by qring)))
      (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (sq_sub_le hz.1 hw.1)
        (sq_sub_le hz.2 hw.2)) ?_))
    have e1 : R.Eqv (z.re + -R.ofQ px + -(w.re + -R.ofQ px)) (z + -w).re :=
      RE.eqv [z.re, w.re] (e1 := .add (.add (.var 0) (.neg (.const px)))
        (.neg (.add (.var 1) (.neg (.const px))))) (e2 := .add (.var 0) (.neg (.var 1)))
        fun v => by qring
    have e2 : R.Eqv (z.im + -R.ofQ py + -(w.im + -R.ofQ py)) (z + -w).im :=
      RE.eqv [z.im, w.im] (e1 := .add (.add (.var 0) (.neg (.const py)))
        (.neg (.add (.var 1) (.neg (.const py))))) (e2 := .add (.var 0) (.neg (.var 1)))
        fun v => by qring
    refine R.le_of_eqv (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _)
      (R.abs_respects e1)) (R.mul_respects (R.eqv_refl _) (R.abs_respects e2))) ?_)
    exact RE.eqv [R.abs (z + -w).re, R.abs (z + -w).im]
      (e1 := .add (.mul (.const (mq (2 * B))) (.var 0)) (.mul (.const (mq (2 * B))) (.var 1)))
      (e2 := .mul (.const (mq (2 * B))) (.add (.var 0) (.var 1))) fun v => by qring
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv
    [R.invC 0 (R.ofQ (mq (m * m)) * dsq px py z), R.invC 0 (R.ofQ (mq (m * m)) * dsq px py w)]
    (e1 := .add (.mul (.const (mq (m * m))) (.var 0)) (.neg (.mul (.const (mq (m * m))) (.var 1))))
    (e2 := .mul (.const (mq (m * m))) (.add (.var 0) (.neg (.var 1)))) fun v => by qring))
    (R.abs_mul_eqv _ _))) (R.le_trans (R.mul_le_mul_nonneg (abs_ofQ_mq _) (R.abs_nonneg _))
      (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.invC_lip 0 _ _)) ?_))
  refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [dsq px py z, dsq px py w]
      (e1 := .add (.mul (.const (mq (m * m))) (.var 0)) (.neg (.mul (.const (mq (m * m)))
        (.var 1)))) (e2 := .mul (.const (mq (m * m))) (.add (.var 0) (.neg (.var 1))))
        fun v => by qring)) (R.abs_mul_eqv _ _))) (R.mul_le_mul_nonneg (abs_ofQ_mq _)
          (R.abs_nonneg _))))) ?_
  refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (R.mul_le_mul_ofQ (ofInt_nonneg _) hN))) ?_
  exact R.le_of_eqv (RE.eqv [norm (z + -w)]
    (e1 := .mul (.const (mq (m * m))) (.mul (.const (mq ((0 + 1) * (0 + 1)))) (.mul
      (.const (mq (m * m))) (.mul (.const (mq (2 * B))) (.var 0)))))
    (e2 := .mul (.const (mq (m * m * (m * m) * (2 * B)))) (.var 0)) fun v => by qr2)

/-- The Lipschitz constant of `kern` on the box of half-width `B`. -/
abbrev kL (m B : Nat) : Nat := 2 * (m * m + B * (m * m * (m * m) * (2 * B)))

theorem kern_lip (px py : Q) (m : Nat) {B : Nat} {z w : Cx} (hz : PBox px py B z)
    (hw : PBox px py B w) :
    R.Le (norm (kern px py m z + -kern px py m w)) (R.ofQ (mq (kL m B)) * norm (z + -w)) := by
  have hl := wK_lip px py m hz hw
  have hre : R.Le (R.abs (z.re + -R.ofQ px + -(w.re + -R.ofQ px))) (norm (z + -w)) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [z.re, w.re]
      (e1 := .add (.add (.var 0) (.neg (.const px))) (.neg (.add (.var 1) (.neg (.const px)))))
      (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qring))) (abs_re_le _)
  have him : R.Le (R.abs (z.im + -R.ofQ py + -(w.im + -R.ofQ py))) (norm (z + -w)) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [z.im, w.im]
      (e1 := .add (.add (.var 0) (.neg (.const py))) (.neg (.add (.var 1) (.neg (.const py)))))
      (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qring))) (abs_im_le _)
  have p1 := R.le_trans (prod_lip (s' := wK px py m w) hw.1 (wK_bd px py m z))
    (R.add_le_add (R.mul_le_mul_ofQ (ofInt_nonneg _) hre) (R.mul_le_mul_ofQ (ofInt_nonneg _) hl))
  have p2 := R.le_trans (prod_lip (s' := wK px py m w) hw.2 (wK_bd px py m z))
    (R.add_le_add (R.mul_le_mul_ofQ (ofInt_nonneg _) him) (R.mul_le_mul_ofQ (ofInt_nonneg _) hl))
  change R.Le (R.abs ((z.re + -R.ofQ px) * wK px py m z + -((w.re + -R.ofQ px) * wK px py m w)) +
    R.abs (-((z.im + -R.ofQ py) * wK px py m z) + - -((w.im + -R.ofQ py) * wK px py m w))) _
  refine R.le_trans (R.add_le_add p1 (R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects
    (RE.eqv [(z.im + -R.ofQ py) * wK px py m z, (w.im + -R.ofQ py) * wK px py m w]
      (e1 := .add (.neg (.var 0)) (.neg (.neg (.var 1))))
      (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qring)) (R.abs_neg_eqv _)) p2)) ?_
  exact R.le_of_eqv (RE.eqv [norm (z + -w)]
    (e1 := .add (.add (.mul (.const (mq (m * m))) (.var 0)) (.mul (.const (mq B))
      (.mul (.const (mq (m * m * (m * m) * (2 * B)))) (.var 0)))) (.add (.mul (.const
      (mq (m * m))) (.var 0)) (.mul (.const (mq B)) (.mul (.const (mq (m * m * (m * m) *
      (2 * B)))) (.var 0)))))
    (e2 := .mul (.const (mq (kL m B))) (.var 0)) fun v => by qr2)

theorem kern_ucs (px py : Q) (m B : Nat) :
    UCS (PBox px py B) (kern px py m) (fun k => kL m B * (k + 1)) :=
  fun k _ _ hz hw h => R.le_trans (kern_lip px py m hz hw) (R.le_trans (R.mul_le_mul_ofQ
    (ofInt_nonneg _) h) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (kL m B))) (.const (invSucc (kL m B * (k + 1)))))
      (e2 := .const (ofInt ((kL m B : Nat) : Int) * invSucc (kL m B * (k + 1))))
      fun _ => Q.eqv_refl _)) (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))

theorem kern_respects (px py : Q) (m : Nat) {a b : Cx} (h : Eqv a b) :
    Eqv (kern px py m a) (kern px py m b) := by
  have hw : R.Eqv (wK px py m a) (wK px py m b) := R.mul_respects (R.eqv_refl _)
    (R.invC0_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects
      (R.add_respects h.1 (R.eqv_refl _)) (R.add_respects h.1 (R.eqv_refl _))) (R.mul_respects
        (R.add_respects h.2 (R.eqv_refl _)) (R.add_respects h.2 (R.eqv_refl _))))))
  exact ⟨R.mul_respects (R.add_respects h.1 (R.eqv_refl _)) hw,
    R.neg_respects (R.mul_respects (R.add_respects h.2 (R.eqv_refl _)) hw)⟩

/-! ## The winding number of a square -/

theorem Q.sq_lt (c : Q) (E : Nat) : Q.Lt (c + -invSucc E) (c + invSucc E) := by
  have h : c.num * ((E : Int) + 1) + -(c.den : Int) < c.num * ((E : Int) + 1) + c.den := by
    have := den_pos_int c; omega
  have hd : (0 : Int) < (c.den : Int) * ((E : Int) + 1) :=
    Int.mul_pos (den_pos_int c) (by omega)
  have h2 := Int.mul_lt_mul_of_pos_right h hd
  unfold Q.Lt; simp only [add_num, add_den, neg_num, neg_den, invSucc, Int.natCast_mul]
  push_cast
  iring_nf at h2 ⊢
  exact h2

/-- **The square** of half-width `1/(E+1)` around `p`. -/
def sqR (px py : Q) (E : Nat) : Rct :=
  ⟨px + -invSucc E, px + invSucc E, py + -invSucc E, py + invSucc E, Q.sq_lt px E, Q.sq_lt py E⟩

theorem abs_le_half_width {x : R} {c e : Q} (h1 : R.Le (R.ofQ (c + -e)) x)
    (h2 : R.Le x (R.ofQ (c + e))) : R.Le (R.abs (x + -R.ofQ c)) (R.ofQ e) :=
  R.abs_le_of_both (R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (c + e)) (.neg (.const c))) (e2 := .const e) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul]; iring)))
    (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.add (.var 0) (.neg (.const c))))
      (e2 := .add (.const c) (.neg (.var 0))) fun v => by qring)) (R.le_trans (R.add_le_add
        (R.le_refl _) (R.neg_le_neg h1)) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const c) (.neg (.const (c + -e)))) (e2 := .const e) fun v => by
            simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
              Int.natCast_mul]; iring))))

theorem sq_box (px py : Q) (E : Nat) {z : Cx} (hz : (sqR px py E).In z) : PBox px py 1 z :=
  ⟨R.le_trans (abs_le_half_width hz.1.1 hz.1.2) (R.ofQ_le (Q.le_trans (invSucc_le_one _)
    (by unfold Q.Le mq ofInt; decide))), R.le_trans (abs_le_half_width hz.2.1 hz.2.2)
      (R.ofQ_le (Q.le_trans (invSucc_le_one _) (by unfold Q.Le mq ofInt; decide)))⟩

theorem regroup_alg (B V T L : Cx) : Eqv (B + V + -T + -L) ((B + -T) + (V + -L)) :=
  ⟨RE.eqv [B.re, V.re, T.re, L.re]
    (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3)))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) fun v => by qring,
   RE.eqv [B.im, V.im, T.im, L.im]
    (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3)))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) fun v => by qring⟩

def R.onePB : R.PosBound (R.ofQ 1) :=
  ⟨0, 0, fun _ _ => (by unfold Q.Le invSucc; decide : Q.Le (invSucc 0) 1)⟩

theorem R.two_arctan_one : R.Eqv (R.arctan (R.ofQ 1) + R.arctan (R.ofQ 1)) R.piHalf := by
  have e : R.Eqv (R.ofQ 1 * R.inv (R.ofQ 1) R.onePB) (R.ofQ 1) := R.mul_inv _ _
  exact R.eqv_trans (R.add_respects (R.arctan_respects (R.eqv_symm e))
    (R.arctan_respects (R.eqv_symm e))) (R.arctan_add_inv R.onePB R.onePB)

theorem arcF_side (m : Nat) (c : Q) (t : R) :
    Eqv (⟨R.ofQ 0, R.ofQ (mq (2 * m)) * R.atanF (R.ofQ (mq m) * (t + -R.ofQ c))⟩ : Cx)
      (arcF m c t) :=
  ⟨R.eqv_refl _, RE.eqv [R.atanF (R.ofQ (mq m) * (t + -R.ofQ c))]
    (e1 := .mul (.const (mq (2 * m))) (.var 0))
    (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.const (mq m)))) fun v => by qr2⟩

theorem pt_BT (px py : Q) (E : Nat) {q : Q} (hq1 : Q.Le (px + -invSucc E) q)
    (hq2 : Q.Le q (px + invSucc E)) :
    Eqv (kern px py (E + 1) (hp (py + -invSucc E) (px + -invSucc E) (px + invSucc E) (R.ofQ q)) +
        -kern px py (E + 1) (hp (py + invSucc E) (px + -invSucc E) (px + invSucc E) (R.ofQ q)))
      (arcF (E + 1) px (R.ofQ q)) :=
  eqv_trans (add_respects (kern_respects px py (E + 1)
    (b := ⟨R.ofQ q, R.ofQ (py + -invSucc E)⟩) ⟨R.clampQ_eqv (R.ofQ_le hq1) (R.ofQ_le hq2),
      R.eqv_refl _⟩) (neg_respects (kern_respects px py (E + 1)
        (b := ⟨R.ofQ q, R.ofQ (py + invSucc E)⟩) ⟨R.clampQ_eqv (R.ofQ_le hq1) (R.ofQ_le hq2),
          R.eqv_refl _⟩)))
    (eqv_trans (side_h px py E (R.ofQ q)) (arcF_side (E + 1) px (R.ofQ q)))

theorem pt_VL (px py : Q) (E : Nat) {q : Q} (hq1 : Q.Le (py + -invSucc E) q)
    (hq2 : Q.Le q (py + invSucc E)) :
    Eqv (kern px py (E + 1) (vp (px + invSucc E) (py + -invSucc E) (py + invSucc E) (R.ofQ q)) *
          cI +
        -(kern px py (E + 1) (vp (px + -invSucc E) (py + -invSucc E) (py + invSucc E) (R.ofQ q)) *
          cI))
      (arcF (E + 1) py (R.ofQ q)) :=
  eqv_trans (add_respects (mul_respects (kern_respects px py (E + 1)
    (b := ⟨R.ofQ (px + invSucc E), R.ofQ q⟩) ⟨R.eqv_refl _,
      R.clampQ_eqv (R.ofQ_le hq1) (R.ofQ_le hq2)⟩) (eqv_refl _))
    (neg_respects (mul_respects (kern_respects px py (E + 1)
      (b := ⟨R.ofQ (px + -invSucc E), R.ofQ q⟩) ⟨R.eqv_refl _,
        R.clampQ_eqv (R.ofQ_le hq1) (R.ofQ_le hq2)⟩) (eqv_refl _))))
    (eqv_trans (side_v px py E (R.ofQ q)) (arcF_side (E + 1) py (R.ofQ q)))

/-- **The winding number of a square**: `∮_{∂S} dz/(z − p) = 2πi`. -/
theorem winding_square (px py : Q) (E : Nat) {C M : Nat} (hpx : Q.Le (Q.abs px) (mq C))
    (hpy : Q.Le (Q.abs py) (mq C)) (hM : (sqR px py E).Bd M) (hM1 : 1 ≤ M) :
    Eqv (rint (kern px py (E + 1)) (sqR px py E)
      ((kern_ucs px py (E + 1) 1).mono fun _ hz => sq_box px py E hz) hM) c2pi := by
  have hK : UCS (sqR px py E).In (kern px py (E + 1)) _ :=
    (kern_ucs px py (E + 1) 1).mono fun _ hz => sq_box px py E hz
  have hx := Q.le_of_lt (sqR px py E).hx
  have hy := Q.le_of_lt (sqR px py E).hy
  have uB := hp_uci hK (Q.le_refl _) hy M
  have uT := hp_uci hK hy (Q.le_refl _) M
  have uV := vp_uci hK hx (Q.le_refl _) M
  have uL := vp_uci hK (Q.le_refl _) hx M
  have eBT := eqv_trans (add_respects (eqv_refl _) (eqv_symm (intI_neg uT (uci_neg uT) hM.x1
    hM.x2)))
    (eqv_symm (intI_add uB (uci_neg uT) (uci_add uB (uci_neg uT)) hM.x1 hM.x2))
  have cBT := intI_congr_on (uci_add uB (uci_neg uT)) (arcF_uci (E + 1) hpx M) hM.x1 hM.x2
    hM.x1 hM.x2 hx fun q hq1 hq2 => pt_BT px py E hq1 hq2
  have aBT := arc_int E hpx hM1 hM.x1 hM.x2
  have eVL := eqv_trans (add_respects (eqv_refl _) (eqv_symm (intI_neg uL (uci_neg uL) hM.y1
    hM.y2)))
    (eqv_symm (intI_add uV (uci_neg uL) (uci_add uV (uci_neg uL)) hM.y1 hM.y2))
  have cVL := intI_congr_on (uci_add uV (uci_neg uL)) (arcF_uci (E + 1) hpy M) hM.y1 hM.y2
    hM.y1 hM.y2 hy fun q hq1 hq2 => pt_VL px py E hq1 hq2
  have aVL := arc_int E hpy hM1 hM.y1 hM.y2
  refine eqv_trans (regroup_alg _ _ _ _) (eqv_trans (add_respects (eqv_trans eBT
    (eqv_trans cBT aBT)) (eqv_trans eVL (eqv_trans cVL aVL))) ⟨?_, ?_⟩)
  · exact RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide
  · change R.Eqv (R.ofQ (mq 4) * R.arctan (R.ofQ 1) + R.ofQ (mq 4) * R.arctan (R.ofQ 1))
      (R.ofQ 2 * (R.piHalf + R.piHalf))
    refine R.eqv_trans (RE.eqv [R.arctan (R.ofQ 1)]
      (e1 := .add (.mul (.const (mq 4)) (.var 0)) (.mul (.const (mq 4)) (.var 0)))
      (e2 := .mul (.const (mq 4)) (.add (.var 0) (.var 0))) fun v => by qr2)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) R.two_arctan_one) ?_)
    exact RE.eqv [R.piHalf] (e1 := .mul (.const (mq 4)) (.var 0))
      (e2 := .mul (.const 2) (.add (.var 0) (.var 0))) fun v => by qr2

end Cx

end TDLean.Constructive
