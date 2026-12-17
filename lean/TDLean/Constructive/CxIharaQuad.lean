/-
  TDLean.Constructive.CxIharaQuad -- **one factor of the Ihara zeta: RH ⇔ Ramanujan** (Move 9, stage 3; W840).

  For a `(q+1)`-regular graph (`q = Q + 1 ≥ 1`) and a real eigenvalue `λ` of the adjacency matrix, the Ihara–Bass
  factor is `f(u) = 1 − λu + q u²` (`Cx.ihF`). Its zeros are the poles of the Ihara zeta coming from `λ`.

  * **`Cx.ih_rh_of_ram`**: if `λ² ≤ 4q` (Ramanujan for `λ`), every zero of `f` has `|u|² = 1/q`. Proof by algebra, with no
    case split: for `u = x + iy`, `E = 2qx − λ`, `D = 4q − λ²`, the identities
    `E⁴ + DE² = 4q²(Im f)² + 4q (Re f) E²` and `q|u|² − 1 = xE − Re f` give `E = 0` and then `q|u|² = 1`.
  * **`Cx.ih_ram_of_rh`**: conversely, if every zero of `f` lies on `|u|² = 1/q`, then `λ² ≤ 4q`: otherwise
    `x₀ = (λ − √(λ² − 4q))/(2q)` is a real zero with `x₀² − 1/q = d(d − λ)/(2q²) ≠ 0`.
  * **`Cx.ih_rh_iff_ram`**: the equivalence.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxResid4
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The Ihara–Bass factor** `1 − λu + q u²`, `q = g + 1`. -/
abbrev ihF (g : Nat) (lam : R) (u : Cx) : Cx :=
  ofR (R.ofQ 1) + -(ofR lam * u) + ofR (R.ofQ (mq (g + 1))) * (u * u)

/-- **RH for the factor**: every zero lies on `|u|² = 1/q`. -/
def ihRH (g : Nat) (lam : R) : Prop :=
  ∀ u : Cx, Eqv (ihF g lam u) (ofR (R.ofQ 0)) → R.Eqv (normSq u) (R.ofQ (invSucc g))

/-- **Ramanujan for the eigenvalue**: `λ² ≤ 4q`. -/
def ihRam (g : Nat) (lam : R) : Prop := R.Le (lam * lam) (R.ofQ (mq (4 * (g + 1))))

/-- `Re f` and `Im f` written out. -/
abbrev ihRe (g : Nat) (lam x y : R) : R :=
  R.ofQ 1 + -(lam * x + -(R.ofQ 0 * y)) + (R.ofQ (mq (g + 1)) * (x * x + -(y * y)) + -(R.ofQ 0 * (x * y + y * x)))

abbrev ihIm (g : Nat) (lam x y : R) : R :=
  R.ofQ 0 + -(lam * y + R.ofQ 0 * x) + (R.ofQ (mq (g + 1)) * (x * y + y * x) + R.ofQ 0 * (x * x + -(y * y)))

theorem ihF_re (g : Nat) (lam : R) (u : Cx) : (ihF g lam u).re = ihRe g lam u.re u.im := rfl
theorem ihF_im (g : Nat) (lam : R) (u : Cx) : (ihF g lam u).im = ihIm g lam u.re u.im := rfl

/-- `E⁴ + DE² = 4q²(Im f)² + 4q (Re f) E²`. -/
theorem ih_key4 (g : Nat) (lam x y : R) :
    R.Eqv ((R.ofQ (mq (2 * (g + 1))) * x + -lam) * (R.ofQ (mq (2 * (g + 1))) * x + -lam) *
        ((R.ofQ (mq (2 * (g + 1))) * x + -lam) * (R.ofQ (mq (2 * (g + 1))) * x + -lam)) +
        (R.ofQ (mq (4 * (g + 1))) + -(lam * lam)) *
          ((R.ofQ (mq (2 * (g + 1))) * x + -lam) * (R.ofQ (mq (2 * (g + 1))) * x + -lam)))
      (R.ofQ (mq (4 * (g + 1) * (g + 1))) * (ihIm g lam x y * ihIm g lam x y) +
        R.ofQ (mq (4 * (g + 1))) * (ihRe g lam x y *
          ((R.ofQ (mq (2 * (g + 1))) * x + -lam) * (R.ofQ (mq (2 * (g + 1))) * x + -lam)))) := by
  generalize hE : (R.ofQ (mq (2 * (g + 1))) * x + -lam) = E
  subst hE
  exact RE.eqv [lam, x, y]
    (e1 := .add (.mul (.mul (.add (.mul (.const (mq (2 * (g + 1)))) (.var 1)) (.neg (.var 0)))
        (.add (.mul (.const (mq (2 * (g + 1)))) (.var 1)) (.neg (.var 0))))
        (.mul (.add (.mul (.const (mq (2 * (g + 1)))) (.var 1)) (.neg (.var 0)))
          (.add (.mul (.const (mq (2 * (g + 1)))) (.var 1)) (.neg (.var 0)))))
      (.mul (.add (.const (mq (4 * (g + 1)))) (.neg (.mul (.var 0) (.var 0))))
        (.mul (.add (.mul (.const (mq (2 * (g + 1)))) (.var 1)) (.neg (.var 0)))
          (.add (.mul (.const (mq (2 * (g + 1)))) (.var 1)) (.neg (.var 0))))))
    (e2 := .add (.mul (.const (mq (4 * (g + 1) * (g + 1))))
        (.mul (.add (.add (.const 0) (.neg (.add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1)))))
            (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 1) (.var 2)) (.mul (.var 2) (.var 1))))
              (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.var 2)))))))
          (.add (.add (.const 0) (.neg (.add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1)))))
            (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 1) (.var 2)) (.mul (.var 2) (.var 1))))
              (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.var 2)))))))))
      (.mul (.const (mq (4 * (g + 1))))
        (.mul (.add (.add (.const 1) (.neg (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))))
            (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.var 2)))))
              (.neg (.mul (.const 0) (.add (.mul (.var 1) (.var 2)) (.mul (.var 2) (.var 1)))))))
          (.mul (.add (.mul (.const (mq (2 * (g + 1)))) (.var 1)) (.neg (.var 0)))
            (.add (.mul (.const (mq (2 * (g + 1)))) (.var 1)) (.neg (.var 0)))))))
    fun v => by qrc

/-- `q|u|² − 1 = xE − Re f`. -/
theorem ih_key1 (g : Nat) (lam x y : R) :
    R.Eqv (R.ofQ (mq (g + 1)) * (x * x + y * y) + -R.ofQ 1)
      (x * (R.ofQ (mq (2 * (g + 1))) * x + -lam) + -ihRe g lam x y) :=
  RE.eqv [lam, x, y]
    (e1 := .add (.mul (.const (mq (g + 1))) (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2)))) (.neg (.const 1)))
    (e2 := .add (.mul (.var 1) (.add (.mul (.const (mq (2 * (g + 1)))) (.var 1)) (.neg (.var 0))))
      (.neg (.add (.add (.const 1) (.neg (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))))
        (.add (.mul (.const (mq (g + 1))) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.var 2)))))
          (.neg (.mul (.const 0) (.add (.mul (.var 1) (.var 2)) (.mul (.var 2) (.var 1)))))))))
    fun v => by qrc

theorem ih_sqnn (s : R) : R.Le (R.ofQ 0) (s * s) := R.mul_self_nonneg s

/-- **Ramanujan ⇒ RH for the factor.** -/
theorem ih_rh_of_ram {g : Nat} {lam : R} (h : ihRam g lam) : ihRH g lam := by
  intro u h0
  have hB : R.Eqv (ihRe g lam u.re u.im) (R.ofQ 0) := h0.1
  have hA : R.Eqv (ihIm g lam u.re u.im) (R.ofQ 0) := h0.2
  have k4 := ih_key4 g lam u.re u.im
  have k1 := ih_key1 g lam u.re u.im
  generalize ihRe g lam u.re u.im = B at hB k4 k1
  generalize ihIm g lam u.re u.im = A at hA k4
  generalize R.ofQ (mq (2 * (g + 1))) * u.re + -lam = E at k4 k1
  have hD : R.Le (R.ofQ 0) (R.ofQ (mq (4 * (g + 1))) + -(lam * lam)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [lam * lam] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by qrc))
      (R.add_le_add h (R.le_refl _))
  -- `E⁴ + DE² = 0`
  have z4 : R.Eqv (E * E * (E * E) + (R.ofQ (mq (4 * (g + 1))) + -(lam * lam)) * (E * E)) (R.ofQ 0) := by
    refine R.eqv_trans k4 (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects hA hA))
      (R.mul_respects (R.eqv_refl _) (R.mul_respects hB (R.eqv_refl _)))) ?_)
    exact RE.eqv [E * E] (e1 := .add (.mul (.const (mq (4 * (g + 1) * (g + 1)))) (.mul (.const 0) (.const 0)))
      (.mul (.const (mq (4 * (g + 1)))) (.mul (.const 0) (.var 0)))) (e2 := .const 0) fun v => by qrc
  have hE4 : R.Le (E * E * (E * E)) (R.ofQ 0) :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [E * E * (E * E)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun v => by qrc)) (R.add_le_add (R.le_refl _) (R.mul_nonneg hD (ih_sqnn E)))) (R.le_of_eqv z4)
  have hE2 := R.eqv_zero_of_sq hE4
  have hE := R.eqv_zero_of_sq (R.le_of_eqv hE2)
  -- `q|u|² = 1`
  have hq : R.Eqv (R.ofQ (mq (g + 1)) * (u.re * u.re + u.im * u.im) + -R.ofQ 1) (R.ofQ 0) := by
    refine R.eqv_trans k1 (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) hE) (R.neg_respects hB)) ?_)
    exact RE.eqv [u.re] (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.const 0))) (e2 := .const 0) fun v => by qrc
  show R.Eqv (u.re * u.re + u.im * u.im) _
  generalize u.re * u.re + u.im * u.im = ρ at hq ⊢
  refine R.eqv_trans (RE.eqv [ρ] (e1 := .var 0) (e2 := .add (.mul (.const (invSucc g))
    (.add (.mul (.const (mq (g + 1))) (.var 0)) (.neg (.const 1)))) (.const (invSucc g))) fun v => by qrc) ?_
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) hq) (R.eqv_refl _)) ?_
  exact RE.eqv [] (e1 := .add (.mul (.const (invSucc g)) (.const 0)) (.const (invSucc g))) (e2 := .const (invSucc g))
    fun v => by qrc

/-- A strict lower bound with a rational gap. -/
theorem ih_lt_gap {a : Q} {y : R} (h : R.Lt (R.ofQ a) y) : R.Le (R.ofQ (a + invSucc h.n)) y := by
  refine R.le_trans (R.ofQ_le ?_) (seq_lo' y h.n)
  have w := Q.le_of_lt h.witness
  change Q.Le (a + (invSucc h.n + invSucc h.n)) (y.seq h.n) at w
  generalize y.seq h.n = s at w ⊢
  generalize invSucc h.n = i at w ⊢
  refine Q.le_trans (Q.le_of_eqv (show Q.Eqv (a + i) ((a + (i + i)) + -i) by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring)) (Q.add_le_add w (Q.le_refl _))

/-- The real zero `x₀ = (λ − d)/(2q)` when `d² = λ² − 4q`. -/
theorem ih_root (g : Nat) (lam d : R) (hd : R.Eqv (d * d) (lam * lam + -R.ofQ (mq (4 * (g + 1))))) :
    Eqv (ihF g lam (ofR ((lam + -d) * R.ofQ (invSucc (2 * g + 1))))) (ofR (R.ofQ 0)) := by
  constructor
  · show R.Eqv (ihRe g lam ((lam + -d) * R.ofQ (invSucc (2 * g + 1))) (R.ofQ 0)) _
    refine R.eqv_trans (RE.eqv [lam, d] (e1 := .add (.add (.const 1) (.neg (.add (.mul (.var 0) (.mul (.add (.var 0)
      (.neg (.var 1))) (.const (invSucc (2 * g + 1))))) (.neg (.mul (.const 0) (.const 0))))))
      (.add (.mul (.const (mq (g + 1))) (.add (.mul (.mul (.add (.var 0) (.neg (.var 1))) (.const (invSucc (2 * g + 1))))
        (.mul (.add (.var 0) (.neg (.var 1))) (.const (invSucc (2 * g + 1))))) (.neg (.mul (.const 0) (.const 0)))))
        (.neg (.mul (.const 0) (.add (.mul (.mul (.add (.var 0) (.neg (.var 1))) (.const (invSucc (2 * g + 1))))
          (.const 0)) (.mul (.const 0) (.mul (.add (.var 0) (.neg (.var 1))) (.const (invSucc (2 * g + 1))))))))))
      (e2 := .mul (.const (invSucc (4 * g + 3))) (.add (.mul (.var 1) (.var 1))
        (.neg (.add (.mul (.var 0) (.var 0)) (.neg (.const (mq (4 * (g + 1))))))))) fun v => by qrc) ?_
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects hd (R.eqv_refl _))) ?_
    exact RE.eqv [lam * lam + -R.ofQ (mq (4 * (g + 1)))] (e1 := .mul (.const (invSucc (4 * g + 3))) (.add (.var 0)
      (.neg (.var 0)))) (e2 := .const 0) fun v => by qrc
  · show R.Eqv (ihIm g lam ((lam + -d) * R.ofQ (invSucc (2 * g + 1))) (R.ofQ 0)) _
    exact RE.eqv [lam, d] (e1 := .add (.add (.const 0) (.neg (.add (.mul (.var 0) (.const 0)) (.mul (.const 0)
        (.mul (.add (.var 0) (.neg (.var 1))) (.const (invSucc (2 * g + 1))))))))
      (.add (.mul (.const (mq (g + 1))) (.add (.mul (.mul (.add (.var 0) (.neg (.var 1))) (.const (invSucc (2 * g + 1))))
        (.const 0)) (.mul (.const 0) (.mul (.add (.var 0) (.neg (.var 1))) (.const (invSucc (2 * g + 1)))))))
        (.mul (.const 0) (.add (.mul (.mul (.add (.var 0) (.neg (.var 1))) (.const (invSucc (2 * g + 1))))
          (.mul (.add (.var 0) (.neg (.var 1))) (.const (invSucc (2 * g + 1))))) (.neg (.mul (.const 0) (.const 0)))))))
      (e2 := .const 0) fun v => by qrc

/-- `x₀² − 1/q = d(d − λ)/(2q²) + (λ² − 4q − d²)/(4q²)`. -/
theorem ih_e1 (g : Nat) (lam d : R) : R.Eqv ((lam + -d) * R.ofQ (invSucc (2 * g + 1)) * ((lam + -d) * R.ofQ (invSucc (2 * g + 1))) +
    R.ofQ 0 * R.ofQ 0 + -R.ofQ (invSucc g))
    (R.ofQ (invSucc (2 * g + 1) * invSucc g) * (d * (d + -lam)) +
      R.ofQ (invSucc (4 * g + 3) * invSucc g) * (lam * lam + -R.ofQ (mq (4 * (g + 1))) + -(d * d))) :=
  RE.eqv [lam, d] (e1 := .add (.add (.mul (.mul (.add (.var 0) (.neg (.var 1))) (.const (invSucc (2 * g + 1))))
      (.mul (.add (.var 0) (.neg (.var 1))) (.const (invSucc (2 * g + 1))))) (.mul (.const 0) (.const 0)))
      (.neg (.const (invSucc g))))
    (e2 := .add (.mul (.const (invSucc (2 * g + 1) * invSucc g)) (.mul (.var 1) (.add (.var 1) (.neg (.var 0)))))
      (.mul (.const (invSucc (4 * g + 3) * invSucc g)) (.add (.add (.mul (.var 0) (.var 0))
        (.neg (.const (mq (4 * (g + 1)))))) (.neg (.mul (.var 1) (.var 1)))))) fun v => by qrc

/-- `p·x = 0` with `|p| ≥ 1/(m+1)` gives `x = 0` (copy of `ih_zero_of_mul_apart`, CxSpeiserLine). -/
theorem ih_zero_of_mul_apart {p x : R} {m : Nat} (hp : R.Le (R.ofQ (invSucc m)) (R.abs p))
    (h : R.Eqv (p * x) (R.ofQ 0)) : R.Eqv x (R.ofQ 0) := by
  have h1 : R.Le (R.abs x * R.ofQ (invSucc m)) (R.ofQ 0) :=
    R.le_trans (R.mul_le_mul_left' (R.abs_nonneg x) hp)
      (R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) (R.eqv_trans (R.eqv_symm (R.abs_mul_eqv p x))
        (R.eqv_trans (R.abs_respects h) (R.abs_of_nonneg (R.le_refl _))))))
  refine R.eqv_zero_of_abs_le ?_
  generalize R.abs x = Z at h1 ⊢
  exact R.le_of_eqv_of_le (RE.eqv [Z] (e1 := .var 0)
    (e2 := .mul (.const (mq (m + 1))) (.mul (.var 0) (.const (invSucc m)))) fun v => by
      simp only [RE.ev]; generalize v 0 = y; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; push_cast; iring)
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) h1) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (m + 1))) (.const 0)) (e2 := .const 0) fun v => by qringc)))

/-- The contradiction: a real zero off the circle. -/
theorem ih_core {g m : Nat} {lam d : R} (h : ihRH g lam) (hd : R.Eqv (d * d) (lam * lam + -R.ofQ (mq (4 * (g + 1)))))
    (hdl : R.Le (R.ofQ (invSucc m)) d) : False := by
  have hn := h _ (ih_root g lam d hd)
  change R.Eqv ((lam + -d) * R.ofQ (invSucc (2 * g + 1)) * ((lam + -d) * R.ofQ (invSucc (2 * g + 1))) +
    R.ofQ 0 * R.ofQ 0) (R.ofQ (invSucc g)) at hn
  have e1 := ih_e1 g lam d
  have h0 : R.Eqv (R.ofQ (invSucc (2 * g + 1) * invSucc g) * (d * (d + -lam))) (R.ofQ 0) := by
    have hz : R.Eqv ((lam + -d) * R.ofQ (invSucc (2 * g + 1)) * ((lam + -d) * R.ofQ (invSucc (2 * g + 1))) +
        R.ofQ 0 * R.ofQ 0 + -R.ofQ (invSucc g)) (R.ofQ 0) :=
      R.eqv_trans (R.add_respects hn (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const (invSucc g)) (.neg (.const (invSucc g))))
        (e2 := .const 0) fun v => by qrc)
    have hr : R.Eqv (lam * lam + -R.ofQ (mq (4 * (g + 1))) + -(d * d)) (R.ofQ 0) :=
      R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects hd))
        (RE.eqv [lam * lam + -R.ofQ (mq (4 * (g + 1)))] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qrc)
    have := R.eqv_trans (R.eqv_symm e1) hz
    refine R.eqv_trans (RE.eqv [R.ofQ (invSucc (2 * g + 1) * invSucc g) * (d * (d + -lam)),
      R.ofQ (invSucc (4 * g + 3) * invSucc g) * (lam * lam + -R.ofQ (mq (4 * (g + 1))) + -(d * d))]
      (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) fun v => by qrc) ?_
    refine R.eqv_trans (R.add_respects this (R.neg_respects (R.eqv_trans (R.mul_respects (R.eqv_refl _) hr)
      (RE.eqv [] (e1 := .mul (.const (invSucc (4 * g + 3) * invSucc g)) (.const 0)) (e2 := .const 0) fun v => by qrc)))) ?_
    exact RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide
  -- `d − λ = 0`
  have hc : R.Le (R.ofQ (invSucc ((2 * g + 1) * g + 2 * g + 1 + g))) (R.abs (R.ofQ (invSucc (2 * g + 1) * invSucc g))) :=
    R.le_trans (R.ofQ_le (Q.le_of_eqv (by unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring)))
      (R.le_abs_self' _)
  have h1 := ih_zero_of_mul_apart hc h0
  have h2 := ih_zero_of_mul_apart (R.le_trans hdl (R.le_abs_self' d)) h1
  -- then `4q = 0`
  have h4 : R.Eqv (R.ofQ (mq (4 * (g + 1)))) (R.ofQ 0) := by
    refine R.eqv_trans (RE.eqv [lam, d, lam * lam + -R.ofQ (mq (4 * (g + 1)))] (e1 := .const (mq (4 * (g + 1))))
      (e2 := .add (.neg (.mul (.add (.var 1) (.neg (.var 0))) (.add (.var 1) (.var 0))))
        (.add (.mul (.var 1) (.var 1)) (.neg (.add (.mul (.var 0) (.var 0)) (.neg (.const (mq (4 * (g + 1)))))))))
      fun v => by qrc) ?_
    refine R.eqv_trans (R.add_respects (R.neg_respects (R.mul_respects h2 (R.eqv_refl _)))
      (R.add_respects hd (R.eqv_refl _))) ?_
    exact RE.eqv [lam, d] (e1 := .add (.neg (.mul (.const 0) (.add (.var 1) (.var 0))))
      (.add (.add (.mul (.var 0) (.var 0)) (.neg (.const (mq (4 * (g + 1))))))
        (.neg (.add (.mul (.var 0) (.var 0)) (.neg (.const (mq (4 * (g + 1))))))))) (e2 := .const 0) fun v => by qrc
  have h5 : R.Eqv (R.ofQ 1) (R.ofQ 0) := by
    refine R.eqv_trans (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const (invSucc (4 * g + 3))) (.const (mq (4 * (g + 1)))))
      fun v => by qrc) ?_
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) h4) ?_
    exact RE.eqv [] (e1 := .mul (.const (invSucc (4 * g + 3))) (.const 0)) (e2 := .const 0) fun v => by qrc
  have := R.ofQ_le_reflect (R.le_of_eqv h5)
  unfold Q.Le at this
  exact absurd this (by decide)

/-- The gap above a strict lower bound. -/
theorem ih_pos_gap {c : Q} {y : R} (h : R.Lt (R.ofQ c) y) : R.Le (R.ofQ (invSucc h.n)) (y + -R.ofQ c) := by
  have hg := ih_lt_gap h
  generalize invSucc h.n = i at hg ⊢
  refine R.le_trans ?_ (R.add_le_add hg (R.le_refl (-R.ofQ c)))
  exact R.le_of_eqv (RE.eqv [] (e1 := .const i) (e2 := .add (.const (c + i)) (.neg (.const c))) fun v => by qrc)

/-- **RH for the factor ⇒ Ramanujan.** -/
theorem ih_ram_of_rh {g : Nat} {lam : R} (h : ihRH g lam) : ihRam g lam := by
  refine R.le_of_not_lt fun hlt => ?_
  have hPg := ih_pos_gap hlt
  generalize hlt.n = n at hPg
  have hPB : R.PosBound (lam * lam + -R.ofQ (mq (4 * (g + 1)))) := R.posBound_of_ge _ hPg
  exact ih_core h (R.sqrtP_sq _ hPB) (R.lower_of_pos (R.PosBound.toPos (R.sqrtP_pos _ hPB)))

/-- **RH for the factor ⇔ Ramanujan for the eigenvalue.** -/
theorem ih_rh_iff_ram (g : Nat) (lam : R) : ihRH g lam ↔ ihRam g lam := ⟨ih_ram_of_rh, ih_rh_of_ram⟩

end Cx

end TDLean.Constructive
