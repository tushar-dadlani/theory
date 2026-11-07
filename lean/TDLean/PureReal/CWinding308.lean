/-
  TDLean.PureReal.CWinding308 -- **H149: the winding number of a square, `∮ dz/(z − p) = 2πi`, with no axioms at all**
  (the rest of `TDLean.Constructive.CxWinding` the height-308 chain uses).

  * On the horizontal and vertical sides of the square of half-width `ε = 1/m` around `p`, the truncated kernel
    `C.kern` (H148) is `1/(z − p)`, and bottom − top and right − left are both `2i m · atanF(m(t − c))`
    (`C.side_h`, `C.side_v`).
  * `C.arcF` is uniformly continuous with the modulus as data (`C.arcF_uci`), and by the fundamental theorem of
    calculus its integral over `[c − ε, c + ε]` is `4i · arctan 1` (`C.arc_int`).
  * **`2 arctan 1 = π/2`** (`R.two_arctan_one`): with `a = arctan 1 ≥ 0` (comparison mean value inequality),
    `sin a = cos a` and `2 cos² a = 1` give `sin 2a = 1`, so `cos (2a − π/2) = 1` and `|2a − π/2| ≤ π + 1/4` force
    `2a = π/2` (`R.cos_one_zero`); the constructive proof through `arctan x + arctan (1/x)` is not needed.
  * **`∮_{∂S} kern = 2πi`** for the square `S = C.sqR p E` (`C.winding_square`).
  * `R.HasDerivOnR.qmul`: a derivative times a natural constant `q`, with the modulus `ω (q (k + 1))` (no `R.bound`).

  Guards: `TDLean/Audit/PureRealWave189.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CWindKern
import TDLean.PureReal.CArctanInv
import TDLean.PureReal.CLog1p2
import TDLean.PureReal.CDirichlet
import TDLean.PureReal.CCircle

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

theorem qm_alg (q k : Nat) (a : Q) :
    Q.Eqv (qn q * (invSucc (q * (k + 1)) * a)) ((qn q * invSucc (q * (k + 1))) * a) := by pring

/-- **A derivative times a natural constant**, the modulus `ω (q (k + 1))`. -/
theorem R.HasDerivOnR.qmul (q : Nat) {f f' : R → R} {M : Nat} {ω : Nat → Nat}
    (hD : R.HasDerivOnR f f' M ω) :
    R.HasDerivOnR (fun t => R.ofQ (qn q) * f t) (fun t => R.ofQ (qn q) * f' t) M (fun k => ω (q * (k + 1))) := by
  intro k x h hx hh hsm
  have D := hD (q * (k + 1)) x h hx hh hsm
  have e : R.Eqv (R.ofQ (qn q) * f (x + h) + -(R.ofQ (qn q) * f x) + -(R.ofQ (qn q) * f' x * h))
      (R.ofQ (qn q) * (f (x + h) + -f x + -(f' x * h))) :=
    RE.eqvQ [R.ofQ (qn q), f (x + h), f x, f' x, h]
      (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
        (.neg (.mul (.mul (.var 0) (.var 3)) (.var 4))))
      (e2 := .mul (.var 0) (.add (.add (.var 1) (.neg (.var 2))) (.neg (.mul (.var 3) (.var 4)))))
      (by decide +kernel)
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_mul_le_of (Q.ofNat_nonneg _) (C.abs_ofQ_mq q))
    (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) D) ?_))
  refine R.le_of_eqv_of_le (RE.eqv [R.abs h]
    (e1 := .mul (.const (qn q)) (.mul (.const (invSucc (q * (k + 1)))) (.var 0)))
    (e2 := .mul (.const (qn q * invSucc (q * (k + 1)))) (.var 0)) fun v => qm_alg q k (v 0))
    (R.const_abs_le h (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))

/-! ### `2 arctan 1 = π/2` -/

theorem R.arctan_one_nonneg : R.Le (R.ofQ 0) (R.arctan (R.ofQ 1)) := by
  obtain ⟨ω, hA⟩ := R.arctan_hasDeriv (M := 1) (Nat.le_refl 1)
  have h0 := R.HasDerivOnR.const (R.ofQ 0) 1 (fun k => k)
  have m := R.mean_value_cmp h0 hA (fun _ => R.eqv_refl _) (fun h => R.arctan_respects h) (x := R.ofQ 0)
    (y := R.ofQ 1) (fun t _ _ => R.le_of_eqv_of_le (R.abs_of_nonneg' (R.le_refl _)) (R.atanF_nonneg t))
    (Nat.le_refl 1) (R.abs_ofQ_le (by decide)) (R.abs_ofQ_le (by decide)) (R.ofQ_le (by decide))
  refine R.le_trans (R.abs_nonneg _) (R.le_trans m (R.le_of_eqv ?_))
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects R.arctan_zero)) ?_
  exact RE.eqvQ [R.arctan (R.ofQ 1)] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (by decide +kernel)

theorem R.sin_two_arctan_one : R.Eqv (R.sin (R.arctan (R.ofQ 1) + R.arctan (R.ofQ 1))) (R.ofQ 1) := by
  have hs := R.sin_arctan (R.ofQ 1)
  have hc := R.cos_arctan_sq (R.ofQ 1)
  refine R.eqv_trans (R.sin_add _ _) ?_
  generalize R.sin (R.arctan (R.ofQ 1)) = s at hs ⊢
  generalize R.cos (R.arctan (R.ofQ 1)) = c at hs hc ⊢
  refine R.eqv_trans (R.add_respects (R.mul_respects hs (R.eqv_refl _)) (R.mul_respects (R.eqv_refl _) hs)) ?_
  refine R.eqv_trans (RE.eqvQ [c]
    (e1 := .add (.mul (.mul (.const 1) (.var 0)) (.var 0)) (.mul (.var 0) (.mul (.const 1) (.var 0))))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.add (.const 1) (.mul (.const 1) (.const 1)))) (by decide +kernel)) hc

theorem R.abs_two_atan_sub_le :
    R.Le (R.abs (R.arctan (R.ofQ 1) + R.arctan (R.ofQ 1) + -R.piHalf)) (R.pi + R.ofQ (invSucc 3)) := by
  have h0 := R.arctan_one_nonneg
  have h1 := R.arctan_one_le
  have p1 := R.one_le_piHalf
  have p2 := R.piHalf_le_85
  have hpi := R.two_le_piM
  generalize R.arctan (R.ofQ 1) = a at h0 h1
  generalize R.piHalf = p at p1 p2
  have lo : R.Le (R.ofQ (-q85)) (a + a + -p) :=
    R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const (-q85))
      (e2 := .add (.add (.const 0) (.const 0)) (.neg (.const q85))) (by decide +kernel)))
      (R.add_le_add (R.add_le_add h0 h0) (R.neg_le_neg p2))
  have hi : R.Le (a + a + -p) (R.ofQ q85) :=
    R.le_trans (R.add_le_add (R.add_le_add h1 h1) (R.neg_le_neg p1)) (R.le_trans (R.le_of_eqv (RE.eqvQ []
      (e1 := .add (.add (.const 1) (.const 1)) (.neg (.const 1))) (e2 := .const 1) (by decide +kernel)))
      (R.ofQ_le (by decide)))
  refine R.le_trans (R.abs_le_of_two lo hi) (R.le_trans (R.ofQ_le (show Q.Le q85 (2 + invSucc 3) by decide))
    (R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const (2 + invSucc 3)) (e2 := .add (.const 2) (.const (invSucc 3)))
      (by decide +kernel))) (R.add_le_add hpi (R.le_refl _))))

/-- **`2 arctan 1 = π/2`.** -/
theorem R.two_arctan_one : R.Eqv (R.arctan (R.ofQ 1) + R.arctan (R.ofQ 1)) R.piHalf := by
  have hs := R.sin_two_arctan_one
  have hb := R.abs_two_atan_sub_le
  have hc : R.Eqv (R.cos (R.arctan (R.ofQ 1) + R.arctan (R.ofQ 1) + -R.piHalf)) (R.ofQ 1) := by
    refine R.eqv_trans (R.cos_add _ _) ?_
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.cos_neg _))
      (R.neg_respects (R.mul_respects hs (R.sin_neg _)))) ?_
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) R.cos_piHalf)
      (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.neg_respects R.sin_piHalf)))) ?_
    exact RE.eqvQ [R.cos (R.arctan (R.ofQ 1) + R.arctan (R.ofQ 1))]
      (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.const 1) (.neg (.const 1))))) (e2 := .const 1)
      (by decide +kernel)
  have z := C.R.cos_one_zero hc hb
  generalize R.arctan (R.ofQ 1) + R.arctan (R.ofQ 1) = b at z
  refine R.eqv_trans (RE.eqvQ [b, R.piHalf] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (by decide +kernel)) ?_
  refine R.eqv_trans (R.add_respects z (R.eqv_refl _)) ?_
  exact RE.eqvQ [R.piHalf] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) (by decide +kernel)

namespace C

/-! ### The kernel on the sides of the square -/

theorem dsq_alg (E : Nat) (x : Q) :
    Q.Eqv (qn ((E + 1) * (E + 1)) * (x * x + invSucc E * invSucc E)) (1 + qn (E + 1) * x * (qn (E + 1) * x)) := by
  pring

theorem dsq_alg' (E : Nat) (x : Q) :
    Q.Eqv (qn ((E + 1) * (E + 1)) * (x * x + -invSucc E * -invSucc E)) (1 + qn (E + 1) * x * (qn (E + 1) * x)) := by
  pring

/-- `m²(u² + ε²) = 1 + (mu)²` for `ε m = 1`. -/
theorem dsq_h (E : Nat) (c y : Q) (hy : Q.Eqv (y + -c) (invSucc E) ∨ Q.Eqv (y + -c) (-invSucc E))
    (u : R) : R.Eqv (R.ofQ (qn ((E + 1) * (E + 1))) * (u * u + (R.ofQ y + -R.ofQ c) *
      (R.ofQ y + -R.ofQ c))) (R.ofQ 1 + R.ofQ (qn (E + 1)) * u * (R.ofQ (qn (E + 1)) * u)) := by
  have e : R.Eqv (R.ofQ y + -R.ofQ c) (R.ofQ (y + -c)) :=
    RE.eqv [] (e1 := .add (.const y) (.neg (.const c))) (e2 := .const (y + -c)) fun _ => Q.eqv_refl' _
  rcases hy with hy | hy
  · refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
      (R.mul_respects (R.eqv_trans e (R.ofQ_eqv hy)) (R.eqv_trans e (R.ofQ_eqv hy))))) ?_
    exact RE.eqv [u] (e1 := .mul (.const (qn ((E + 1) * (E + 1)))) (.add (.mul (.var 0) (.var 0))
      (.mul (.const (invSucc E)) (.const (invSucc E)))))
      (e2 := .add (.const 1) (.mul (.mul (.const (qn (E + 1))) (.var 0))
        (.mul (.const (qn (E + 1))) (.var 0)))) fun v => dsq_alg E (v 0)
  · refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
      (R.mul_respects (R.eqv_trans e (R.ofQ_eqv hy)) (R.eqv_trans e (R.ofQ_eqv hy))))) ?_
    exact RE.eqv [u] (e1 := .mul (.const (qn ((E + 1) * (E + 1)))) (.add (.mul (.var 0) (.var 0))
      (.mul (.const (-invSucc E)) (.const (-invSucc E)))))
      (e2 := .add (.const 1) (.mul (.mul (.const (qn (E + 1))) (.var 0))
        (.mul (.const (qn (E + 1))) (.var 0)))) fun v => dsq_alg' E (v 0)

theorem lo_eq (c : Q) (E : Nat) : Q.Eqv ((c + -invSucc E) + -c) (-invSucc E) := by pring

theorem hi_eq (c : Q) (E : Nat) : Q.Eqv ((c + invSucc E) + -c) (invSucc E) := by pring

/-- `wK` on the horizontal sides is `m² · atanF(m(t − p_x))`. -/
theorem wK_h (px py : Q) (E : Nat) (t : R) {y : Q}
    (hy : Q.Eqv (y + -py) (invSucc E) ∨ Q.Eqv (y + -py) (-invSucc E)) :
    R.Eqv (wK px py (E + 1) ⟨t, R.ofQ y⟩)
      (R.ofQ (qn ((E + 1) * (E + 1))) * R.atanF (R.ofQ (qn (E + 1)) * (t + -R.ofQ px))) :=
  R.mul_respects (R.eqv_refl _) (R.invC0_respects (dsq_h E py y hy _))

/-- `wK` on the vertical sides is `m² · atanF(m(t − p_y))`. -/
theorem wK_v (px py : Q) (E : Nat) (t : R) {x : Q}
    (hx : Q.Eqv (x + -px) (invSucc E) ∨ Q.Eqv (x + -px) (-invSucc E)) :
    R.Eqv (wK px py (E + 1) ⟨R.ofQ x, t⟩)
      (R.ofQ (qn ((E + 1) * (E + 1))) * R.atanF (R.ofQ (qn (E + 1)) * (t + -R.ofQ py))) :=
  R.mul_respects (R.eqv_refl _) (R.invC0_respects (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (RE.eqvQ [R.ofQ x + -R.ofQ px, t + -R.ofQ py]
      (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (e2 := .add (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0))) (by decide +kernel)))
    (dsq_h E px x hx _)))

theorem sh1_alg (k a b : Q) : Q.Eqv (a * (k * b) + -(a * (k * b))) 0 := by pring

theorem sh2_alg (E : Nat) (a : Q) :
    Q.Eqv (-(-invSucc E * (qn ((E + 1) * (E + 1)) * a)) + - -(invSucc E * (qn ((E + 1) * (E + 1)) * a)))
      (qn (2 * (E + 1)) * a) := by pring

theorem lo_eqR (c : Q) (E : Nat) : R.Eqv (R.ofQ (c + -invSucc E) + -R.ofQ c) (R.ofQ (-invSucc E)) :=
  R.eqv_trans (RE.eqv [] (e1 := .add (.const (c + -invSucc E)) (.neg (.const c)))
    (e2 := .const ((c + -invSucc E) + -c)) fun _ => Q.eqv_refl' _) (R.ofQ_eqv (lo_eq c E))

theorem hi_eqR (c : Q) (E : Nat) : R.Eqv (R.ofQ (c + invSucc E) + -R.ofQ c) (R.ofQ (invSucc E)) :=
  R.eqv_trans (RE.eqv [] (e1 := .add (.const (c + invSucc E)) (.neg (.const c)))
    (e2 := .const ((c + invSucc E) + -c)) fun _ => Q.eqv_refl' _) (R.ofQ_eqv (hi_eq c E))

/-- **Bottom − top**: `kern(t − iε) − kern(t + iε) = 2i m · atanF(m(t − p_x))`. -/
theorem side_h (px py : Q) (E : Nat) (t : R) :
    Eqv (kern px py (E + 1) ⟨t, R.ofQ (py + -invSucc E)⟩ +
        -kern px py (E + 1) ⟨t, R.ofQ (py + invSucc E)⟩)
      ⟨R.ofQ 0, R.ofQ (qn (2 * (E + 1))) * R.atanF (R.ofQ (qn (E + 1)) * (t + -R.ofQ px))⟩ := by
  have h1 := wK_h px py E t (y := py + -invSucc E) (Or.inr (lo_eq py E))
  have h2 := wK_h px py E t (y := py + invSucc E) (Or.inl (hi_eq py E))
  have e1 := lo_eqR py E
  have e2 := hi_eqR py E
  generalize R.atanF (R.ofQ (qn (E + 1)) * (t + -R.ofQ px)) = A at h1 h2
  constructor
  · change R.Eqv ((t + -R.ofQ px) * wK px py (E + 1) ⟨t, R.ofQ (py + -invSucc E)⟩ +
      -((t + -R.ofQ px) * wK px py (E + 1) ⟨t, R.ofQ (py + invSucc E)⟩)) (R.ofQ 0)
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) h1)
      (R.neg_respects (R.mul_respects (R.eqv_refl _) h2))) ?_
    exact RE.eqv [t + -R.ofQ px, A]
      (e1 := .add (.mul (.var 0) (.mul (.const (qn ((E + 1) * (E + 1)))) (.var 1)))
        (.neg (.mul (.var 0) (.mul (.const (qn ((E + 1) * (E + 1)))) (.var 1)))))
      (e2 := .const 0) fun v => sh1_alg _ (v 0) (v 1)
  · change R.Eqv (-((R.ofQ (py + -invSucc E) + -R.ofQ py) *
      wK px py (E + 1) ⟨t, R.ofQ (py + -invSucc E)⟩) +
      - -((R.ofQ (py + invSucc E) + -R.ofQ py) * wK px py (E + 1) ⟨t, R.ofQ (py + invSucc E)⟩)) _
    refine R.eqv_trans (R.add_respects (R.neg_respects (R.mul_respects e1 h1))
      (R.neg_respects (R.neg_respects (R.mul_respects e2 h2)))) ?_
    exact RE.eqv [A]
      (e1 := .add (.neg (.mul (.const (-invSucc E)) (.mul (.const (qn ((E + 1) * (E + 1))))
        (.var 0)))) (.neg (.neg (.mul (.const (invSucc E)) (.mul (.const (qn ((E + 1) * (E + 1))))
        (.var 0))))))
      (e2 := .mul (.const (qn (2 * (E + 1)))) (.var 0)) fun v => sh2_alg E (v 0)

theorem sv1_alg (e f k a b : Q) :
    Q.Eqv (e * (k * b) * 0 + -(-(a * (k * b)) * 1) + -(f * (k * b) * 0 + -(-(a * (k * b)) * 1))) 0 := by pring

theorem sv2_alg (E : Nat) (a b : Q) :
    Q.Eqv (invSucc E * (qn ((E + 1) * (E + 1)) * b) * 1 + -(a * (qn ((E + 1) * (E + 1)) * b)) * 0 +
      -(-invSucc E * (qn ((E + 1) * (E + 1)) * b) * 1 + -(a * (qn ((E + 1) * (E + 1)) * b)) * 0))
      (qn (2 * (E + 1)) * b) := by pring

/-- **Right − left**: `kern(ε + it)·i − kern(−ε + it)·i = 2i m · atanF(m(t − p_y))`. -/
theorem side_v (px py : Q) (E : Nat) (t : R) :
    Eqv (kern px py (E + 1) ⟨R.ofQ (px + invSucc E), t⟩ * I +
        -(kern px py (E + 1) ⟨R.ofQ (px + -invSucc E), t⟩ * I))
      ⟨R.ofQ 0, R.ofQ (qn (2 * (E + 1))) * R.atanF (R.ofQ (qn (E + 1)) * (t + -R.ofQ py))⟩ := by
  have h1 := wK_v px py E t (x := px + invSucc E) (Or.inl (hi_eq px E))
  have h2 := wK_v px py E t (x := px + -invSucc E) (Or.inr (lo_eq px E))
  have e1 := hi_eqR px E
  have e2 := lo_eqR px E
  generalize R.atanF (R.ofQ (qn (E + 1)) * (t + -R.ofQ py)) = A at h1 h2
  constructor
  · change R.Eqv (((R.ofQ (px + invSucc E) + -R.ofQ px) * wK px py (E + 1) ⟨R.ofQ (px + invSucc E), t⟩) *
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
      (e1 := .add (.add (.mul (.mul (.const (invSucc E)) (.mul (.const (qn ((E + 1) * (E + 1))))
        (.var 1))) (.const 0)) (.neg (.mul (.neg (.mul (.var 0) (.mul (.const (qn ((E + 1) *
        (E + 1)))) (.var 1)))) (.const 1)))) (.neg (.add (.mul (.mul (.const (-invSucc E))
        (.mul (.const (qn ((E + 1) * (E + 1)))) (.var 1))) (.const 0)) (.neg (.mul (.neg (.mul
        (.var 0) (.mul (.const (qn ((E + 1) * (E + 1)))) (.var 1)))) (.const 1))))))
      (e2 := .const 0) fun v => sv1_alg _ _ _ (v 0) (v 1)
  · change R.Eqv (((R.ofQ (px + invSucc E) + -R.ofQ px) * wK px py (E + 1) ⟨R.ofQ (px + invSucc E), t⟩) *
      R.ofQ 1 + -((t + -R.ofQ py) * wK px py (E + 1) ⟨R.ofQ (px + invSucc E), t⟩) * R.ofQ 0 +
      -(((R.ofQ (px + -invSucc E) + -R.ofQ px) * wK px py (E + 1) ⟨R.ofQ (px + -invSucc E), t⟩) *
      R.ofQ 1 + -((t + -R.ofQ py) * wK px py (E + 1) ⟨R.ofQ (px + -invSucc E), t⟩) * R.ofQ 0)) _
    refine R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects (R.mul_respects e1 h1)
      (R.eqv_refl _)) (R.mul_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) h1))
        (R.eqv_refl _))) (R.neg_respects (R.add_respects (R.mul_respects (R.mul_respects e2 h2)
          (R.eqv_refl _)) (R.mul_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) h2))
            (R.eqv_refl _))))) ?_
    exact RE.eqv [t + -R.ofQ py, A]
      (e1 := .add (.add (.mul (.mul (.const (invSucc E)) (.mul (.const (qn ((E + 1) * (E + 1))))
        (.var 1))) (.const 1)) (.mul (.neg (.mul (.var 0) (.mul (.const (qn ((E + 1) * (E + 1))))
        (.var 1)))) (.const 0))) (.neg (.add (.mul (.mul (.const (-invSucc E)) (.mul
        (.const (qn ((E + 1) * (E + 1)))) (.var 1))) (.const 1)) (.mul (.neg (.mul (.var 0)
        (.mul (.const (qn ((E + 1) * (E + 1)))) (.var 1)))) (.const 0)))))
      (e2 := .mul (.const (qn (2 * (E + 1)))) (.var 1)) fun v => sv2_alg E (v 0) (v 1)

/-! ### The `arctan` integral -/

/-- An imaginary-valued function with a real derivative. -/
theorem hasDerivRM_im {f f' : R → R} {M : Nat} {ω : Nat → Nat} (h : R.HasDerivOnR f f' M ω) :
    HasDerivRM (fun t => (⟨R.ofQ 0, f t⟩ : C)) (fun t => ⟨R.ofQ 0, f' t⟩) M ω := by
  intro k x hx' hx hh hs
  refine R.le_trans (R.le_of_eqv ?_) (h k x hx' hx hh hs)
  change R.Eqv (R.abs (R.ofQ 0 + -R.ofQ 0 + -(R.ofQ 0 * hx' + -(f' x * R.ofQ 0))) +
    R.abs (f (x + hx') + -f x + -(R.ofQ 0 * R.ofQ 0 + f' x * hx'))) _
  have e1 : R.Eqv (R.ofQ 0 + -R.ofQ 0 + -(R.ofQ 0 * hx' + -(f' x * R.ofQ 0))) (R.ofQ 0) :=
    RE.eqvQ [hx', f' x] (e1 := .add (.add (.const 0) (.neg (.const 0))) (.neg (.add (.mul (.const 0) (.var 0))
      (.neg (.mul (.var 1) (.const 0)))))) (e2 := .const 0) (by decide +kernel)
  have e2 : R.Eqv (f (x + hx') + -f x + -(R.ofQ 0 * R.ofQ 0 + f' x * hx')) (f (x + hx') + -f x + -(f' x * hx')) :=
    RE.eqvQ [f (x + hx'), f x, f' x, hx']
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.var 2) (.var 3)))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3)))) (by decide +kernel)
  have e0 : R.Eqv (R.abs (R.ofQ 0)) (R.ofQ 0) :=
    RE.eqv [] (e1 := .abs (.const 0)) (e2 := .const 0) fun _ => (show Q.Eqv (Q.abs 0) 0 by decide)
  refine R.eqv_trans (R.add_respects (R.eqv_trans (R.abs_respects e1) e0) (R.abs_respects e2)) ?_
  exact RE.eqvQ [R.abs (f (x + hx') + -f x + -(f' x * hx'))] (e1 := .add (.const 0) (.var 0))
    (e2 := .var 0) (by decide +kernel)

theorem lb_alg (m M C : Nat) : Q.Eqv (qn m * (qn M + qn C)) (qn (m * (M + C))) := by pring

/-- `|m(x − c)| ≤ m(M + C)` on `[−M, M]`. -/
theorem lin_bound {m M C : Nat} {c : Q} (hc : Q.Le (Q.abs c) (qn C)) {x : R}
    (hx : R.Le (R.abs x) (R.ofQ (qn M))) :
    R.Le (R.abs (R.ofQ (qn m) * (x + -R.ofQ c))) (R.ofQ (qn (m * (M + C)))) :=
  R.le_trans (R.abs_mul_le_of (Q.ofNat_nonneg m) (abs_ofQ_mq m)) (R.le_trans (R.mul_le_mul_ofQ
    (Q.ofNat_nonneg m) (R.le_trans (R.abs_add_le _ _) (R.add_le_add hx (R.le_trans (R.le_of_eqv
      (R.abs_neg_eqv _)) (R.abs_ofQ_le hc))))) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (qn m)) (.add (.const (qn M)) (.const (qn C))))
        (e2 := .const (qn (m * (M + C)))) fun _ => lb_alg m M C)))

theorem lip_uci' {g : R → C} {B M : Nat}
    (hg : ∀ t t', R.Le (R.abs t) (R.ofQ (qn M)) → R.Le (R.abs t') (R.ofQ (qn M)) →
      R.Le (n1 (g t + -g t')) (R.ofQ (qn B) * R.abs (t + -t'))) :
    UCI g M (fun k => B * (k + 1)) :=
  fun k t t' ht ht' h => R.le_trans (hg t t' ht ht') (R.le_trans (R.mul_le_mul_ofQ
    (Q.ofNat_nonneg _) h) (R.le_of_eqv_of_le (R.ofQ_mulE _ _)
      (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))))

/-- The integrand `2i m · atanF(m(t − c))` (as `2 (atanF(m(t − c)) · m)`). -/
abbrev arcF (m : Nat) (c : Q) (t : R) : C :=
  ⟨R.ofQ 0, R.ofQ (qn 2) * (R.atanF (R.ofQ (qn m) * (t + -R.ofQ c)) * R.ofQ (qn m))⟩

theorem au_alg1 (k c a b : Q) : Q.Eqv (k * (a + -c) + -(k * (b + -c))) (k * (a + -b)) := by pring

theorem au_alg2 (m : Nat) (a b : Q) :
    Q.Eqv (qn 2 * (a * qn m) + -(qn 2 * (b * qn m))) (qn (2 * m) * (a + -b)) := by pring

theorem au_alg3 (m M C : Nat) (d : Q) :
    Q.Eqv (0 + qn (2 * m) * (qn 1 * (qn (2 * (m * (M + C))) * (qn m * d))))
      (qn (2 * m * (2 * (m * (M + C))) * m) * d) := by pring

theorem arcF_uci (m : Nat) {c : Q} {C : Nat} (hc : Q.Le (Q.abs c) (qn C)) (M : Nat) :
    UCI (arcF m c) M (fun k => (2 * m * (2 * (m * (M + C))) * m) * (k + 1)) := by
  refine lip_uci' fun t t' ht ht' => ?_
  have h1 := lin_bound (m := m) hc ht
  have h2 := lin_bound (m := m) hc ht'
  change R.Le (R.abs (R.ofQ 0 + -R.ofQ 0) + R.abs (R.ofQ (qn 2) * (R.atanF (R.ofQ (qn m) *
    (t + -R.ofQ c)) * R.ofQ (qn m)) + -(R.ofQ (qn 2) * (R.atanF (R.ofQ (qn m) *
      (t' + -R.ofQ c)) * R.ofQ (qn m))))) _
  have hA := R.le_trans (R.atanF_lip _ _) (R.mul_le_mul_ofQ (Q.ofNat_nonneg 1) (sq_sub_le h1 h2))
  have hd : R.Eqv (R.ofQ (qn m) * (t + -R.ofQ c) + -(R.ofQ (qn m) * (t' + -R.ofQ c)))
      (R.ofQ (qn m) * (t + -t')) :=
    RE.eqv [t, t'] (e1 := .add (.mul (.const (qn m)) (.add (.var 0) (.neg (.const c))))
      (.neg (.mul (.const (qn m)) (.add (.var 1) (.neg (.const c))))))
      (e2 := .mul (.const (qn m)) (.add (.var 0) (.neg (.var 1)))) fun v => au_alg1 _ _ (v 0) (v 1)
  have hd2 := R.le_trans (R.le_of_eqv (R.abs_respects hd)) (R.abs_mul_le_of (Q.ofNat_nonneg m) (abs_ofQ_mq m))
  generalize R.atanF (R.ofQ (qn m) * (t + -R.ofQ c)) = A at hA ⊢
  generalize R.atanF (R.ofQ (qn m) * (t' + -R.ofQ c)) = A' at hA ⊢
  refine R.le_trans (R.add_le_add (R.le_of_eqv (abs_self_sub 0)) (R.le_trans (R.le_of_eqv
    (R.abs_respects (RE.eqv [A, A'] (e1 := .add (.mul (.const (qn 2)) (.mul (.var 0)
      (.const (qn m)))) (.neg (.mul (.const (qn 2)) (.mul (.var 1) (.const (qn m))))))
      (e2 := .mul (.const (qn (2 * m))) (.add (.var 0) (.neg (.var 1)))) fun v => au_alg2 m (v 0) (v 1))))
      (R.abs_mul_le_of (Q.ofNat_nonneg _) (abs_ofQ_mq _)))) ?_
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_ofQ (Q.ofNat_nonneg _)
    (R.le_trans hA (R.mul_le_mul_ofQ (Q.ofNat_nonneg 1) (R.mul_le_mul_ofQ
      (Q.ofNat_nonneg _) hd2))))) ?_
  generalize R.abs (t + -t') = d
  exact R.le_of_eqv (RE.eqv [d] (e1 := .add (.const 0) (.mul (.const (qn (2 * m)))
    (.mul (.const (qn 1)) (.mul (.const (qn (2 * (m * (M + C))))) (.mul (.const (qn m))
      (.var 0))))))
    (e2 := .mul (.const (qn (2 * m * (2 * (m * (M + C))) * m))) (.var 0)) fun v => au_alg3 m M C (v 0))

theorem ai_alg1 (E : Nat) (c : Q) : Q.Eqv (qn (E + 1) * ((c + invSucc E) + -c)) 1 := by pring

theorem ai_alg2 (E : Nat) (c : Q) : Q.Eqv (qn (E + 1) * ((c + -invSucc E) + -c)) (-1) := by pring

theorem ai_alg3 (E : Nat) : Q.Eqv (qn (E + 1) * (1 + 0)) (qn (E + 1)) := by pring

theorem one_le_qn_succ (E : Nat) : Q.Le (qn 1) (qn (E + 1)) := Q.ofZ_le (Z.ofNat_le (Nat.succ_le_succ (Nat.zero_le E)))

/-- **The `arctan` integral**: `∫_{c−ε}^{c+ε} 2 atanF(m(t − c)) m dt = 4 arctan 1`, `m = 1/ε`, as an imaginary
number. -/
theorem arc_int (E : Nat) {c : Q} {C M : Nat} (hc : Q.Le (Q.abs c) (qn C)) (hM : 1 ≤ M)
    (ha : Q.Le (Q.abs (c + -invSucc E)) (qn M)) (hb : Q.Le (Q.abs (c + invSucc E)) (qn M)) :
    Eqv (intI (arcF (E + 1) c) (arcF_uci (E + 1) hc M) ha hb)
      ⟨R.ofQ 0, R.ofQ (qn 4) * R.arctan (R.ofQ 1)⟩ := by
  have hMF : 1 ≤ (E + 1) * (M + C) := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le E)) (Nat.le_trans hM (Nat.le_add_right M C))
  obtain ⟨ωa, hA⟩ := R.arctan_hasDeriv hMF
  have hK0 := R.HasDerivOnR.add (R.HasDerivOnR.id M (fun k => k))
    (R.HasDerivOnR.const (-R.ofQ c) M (fun k => k))
  have hK1 := R.HasDerivOnR.qmul (E + 1) hK0
  have hK := R.HasDerivOnR.congr hK1 (G' := fun _ => R.ofQ (qn (E + 1))) fun t =>
    RE.eqv [] (e1 := .mul (.const (qn (E + 1))) (.add (.const 1) (.const 0)))
      (e2 := .const (qn (E + 1))) fun _ => ai_alg3 E
  have hC := R.HasDerivOnR.comp hA hK (fun h => R.arctan_respects h)
    (fun x hx => lin_bound hc hx)
    (fun y _ => R.le_trans (R.atanF_bound y) (R.ofQ_le (one_le_qn_succ E)))
    (fun _ _ => abs_ofQ_mq (E + 1)) hMF
  have hD := hasDerivRM_im (R.HasDerivOnR.qmul 2 hC)
  have f := intI_ftc (arcF_uci (E + 1) hc M) hD (fun h => ⟨R.eqv_refl _, R.mul_respects
    (R.eqv_refl _) (R.arctan_respects (R.mul_respects (R.eqv_refl _)
      (R.add_respects h (R.eqv_refl _))))⟩) hM ha hb
  refine eqv_trans f ⟨?_, ?_⟩
  · exact RE.eqvQ [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) (by decide +kernel)
  · have e1 : R.Eqv (R.arctan (R.ofQ (qn (E + 1)) * (R.ofQ (c + invSucc E) + -R.ofQ c)))
        (R.arctan (R.ofQ 1)) := R.arctan_respects (RE.eqv []
          (e1 := .mul (.const (qn (E + 1))) (.add (.const (c + invSucc E)) (.neg (.const c))))
          (e2 := .const 1) fun _ => ai_alg1 E c)
    have e2 : R.Eqv (R.arctan (R.ofQ (qn (E + 1)) * (R.ofQ (c + -invSucc E) + -R.ofQ c)))
        (-R.arctan (R.ofQ 1)) := R.eqv_trans (R.arctan_respects (RE.eqv []
          (e1 := .mul (.const (qn (E + 1))) (.add (.const (c + -invSucc E)) (.neg (.const c))))
          (e2 := .neg (.const 1)) fun _ => ai_alg2 E c))
          (R.arctan_neg (Nat.le_refl 1) R.abs_one_qn)
    change R.Eqv (R.ofQ (qn 2) * R.arctan (R.ofQ (qn (E + 1)) * (R.ofQ (c + invSucc E) +
      -R.ofQ c)) + -(R.ofQ (qn 2) * R.arctan (R.ofQ (qn (E + 1)) * (R.ofQ (c + -invSucc E) +
        -R.ofQ c)))) _
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) e1)
      (R.neg_respects (R.mul_respects (R.eqv_refl _) e2))) ?_
    exact RE.eqvQ [R.arctan (R.ofQ 1)] (e1 := .add (.mul (.const (qn 2)) (.var 0))
      (.neg (.mul (.const (qn 2)) (.neg (.var 0))))) (e2 := .mul (.const (qn 4)) (.var 0))
      (by decide +kernel)

/-! ### The winding number of a square -/

theorem sq_lt_alg1 (c e : Q) : Q.Eqv (c + -e) (0 + (c + -e)) := by pring
theorem sq_lt_alg2 (c e : Q) : Q.Eqv ((e + e) + (c + -e)) (c + e) := by pring

theorem Q.sq_lt (c : Q) (E : Nat) : Q.Lt (c + -invSucc E) (c + invSucc E) := by
  have h0 : Q.Lt 0 (invSucc E + invSucc E) :=
    Q.lt_of_le_of_lt (Q.le_of_lt (Q.invSucc_pos E)) (Q.invSucc_lt_double E)
  have h := Q.add_lt_add_of_lt_of_le h0 (Q.le_refl (c + -invSucc E))
  exact Q.lt_of_le_of_lt (Q.le_of_eqv (sq_lt_alg1 c _)) (Q.lt_of_lt_of_le h (Q.le_of_eqv (sq_lt_alg2 c _)))

/-- **The square** of half-width `1/(E+1)` around `p`. -/
def sqR (px py : Q) (E : Nat) : Rct :=
  ⟨px + -invSucc E, px + invSucc E, py + -invSucc E, py + invSucc E, Q.sq_lt px E, Q.sq_lt py E⟩

theorem hw_alg1 (c e : Q) : Q.Eqv ((c + e) + -c) e := by pring
theorem hw_alg2 (c e : Q) : Q.Eqv (-e) ((c + -e) + -c) := by pring

theorem abs_le_half_width {x : R} {c e : Q} (h1 : R.Le (R.ofQ (c + -e)) x)
    (h2 : R.Le x (R.ofQ (c + e))) : R.Le (R.abs (x + -R.ofQ c)) (R.ofQ e) :=
  R.abs_le_of_two (R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (hw_alg2 c e))
    (RE.eqv [] (e1 := .const ((c + -e) + -c)) (e2 := .add (.const (c + -e)) (.neg (.const c)))
      fun _ => Q.eqv_refl' _))) (R.add_le_add h1 (R.le_refl _)))
    (R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (R.eqv_trans
      (RE.eqv [] (e1 := .add (.const (c + e)) (.neg (.const c))) (e2 := .const ((c + e) + -c))
        fun _ => Q.eqv_refl' _) (R.ofQ_eqv (hw_alg1 c e)))))

theorem invSucc_le_qn1 (E : Nat) : Q.Le (invSucc E) (qn 1) := Q.le_trans (Q.invSucc_le_one _) (by decide)

theorem sq_box (px py : Q) (E : Nat) {z : C} (hz : (sqR px py E).In z) : PBox px py 1 z :=
  ⟨R.le_trans (abs_le_half_width hz.1.1 hz.1.2) (R.ofQ_le (invSucc_le_qn1 E)),
   R.le_trans (abs_le_half_width hz.2.1 hz.2.2) (R.ofQ_le (invSucc_le_qn1 E))⟩

theorem regroup_alg (B V T L : C) : Eqv (B + V + -T + -L) ((B + -T) + (V + -L)) :=
  ⟨RE.eqvQ [B.re, V.re, T.re, L.re]
    (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3)))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) (by decide +kernel),
   RE.eqvQ [B.im, V.im, T.im, L.im]
    (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.var 2))) (.neg (.var 3)))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))) (by decide +kernel)⟩

theorem as_alg (m : Nat) (a : Q) : Q.Eqv (qn (2 * m) * a) (qn 2 * (a * qn m)) := by pring

theorem arcF_side (m : Nat) (c : Q) (t : R) :
    Eqv (⟨R.ofQ 0, R.ofQ (qn (2 * m)) * R.atanF (R.ofQ (qn m) * (t + -R.ofQ c))⟩ : C)
      (arcF m c t) :=
  ⟨R.eqv_refl _, RE.eqv [R.atanF (R.ofQ (qn m) * (t + -R.ofQ c))]
    (e1 := .mul (.const (qn (2 * m))) (.var 0))
    (e2 := .mul (.const (qn 2)) (.mul (.var 0) (.const (qn m)))) fun v => as_alg m (v 0)⟩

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
    Eqv (kern px py (E + 1) (vp (px + invSucc E) (py + -invSucc E) (py + invSucc E) (R.ofQ q)) * I +
        -(kern px py (E + 1) (vp (px + -invSucc E) (py + -invSucc E) (py + invSucc E) (R.ofQ q)) * I))
      (arcF (E + 1) py (R.ofQ q)) :=
  eqv_trans (add_respects (mul_respects (kern_respects px py (E + 1)
    (b := ⟨R.ofQ (px + invSucc E), R.ofQ q⟩) ⟨R.eqv_refl _,
      R.clampQ_eqv (R.ofQ_le hq1) (R.ofQ_le hq2)⟩) (eqv_refl _))
    (neg_respects (mul_respects (kern_respects px py (E + 1)
      (b := ⟨R.ofQ (px + -invSucc E), R.ofQ q⟩) ⟨R.eqv_refl _,
        R.clampQ_eqv (R.ofQ_le hq1) (R.ofQ_le hq2)⟩) (eqv_refl _))))
    (eqv_trans (side_v px py E (R.ofQ q)) (arcF_side (E + 1) py (R.ofQ q)))

/-- **The winding number of a square**: `∮_{∂S} dz/(z − p) = 2πi`. -/
theorem winding_square (px py : Q) (E : Nat) {C M : Nat} (hpx : Q.Le (Q.abs px) (qn C))
    (hpy : Q.Le (Q.abs py) (qn C)) (hM : (sqR px py E).Bd M) (hM1 : 1 ≤ M) :
    Eqv (rint (kern px py (E + 1)) (sqR px py E)
      ((kern_ucs px py (E + 1) 1).mono fun _ hz => sq_box px py E hz) hM) c2pi := by
  have hK : UCS (sqR px py E).In (kern px py (E + 1)) _ :=
    (kern_ucs px py (E + 1) 1).mono fun _ hz => sq_box px py E hz
  have hx := Q.le_of_lt' (sqR px py E).hx
  have hy := Q.le_of_lt' (sqR px py E).hy
  have uB := hp_uci hK (Q.le_refl _) hy M
  have uT := hp_uci hK hy (Q.le_refl _) M
  have uV := vp_uci hK hx (Q.le_refl _) M
  have uL := vp_uci hK (Q.le_refl _) hx M
  have eBT := eqv_trans (add_respects (eqv_refl _) (eqv_symm (intI_neg uT (uci_neg uT) hM.x1 hM.x2)))
    (eqv_symm (intI_add uB (uci_neg uT) (uci_add uB (uci_neg uT)) hM.x1 hM.x2))
  have cBT := intI_congr_on (uci_add uB (uci_neg uT)) (arcF_uci (E + 1) hpx M) hM.x1 hM.x2
    hM.x1 hM.x2 hx fun q hq1 hq2 => pt_BT px py E hq1 hq2
  have aBT := arc_int E hpx hM1 hM.x1 hM.x2
  have eVL := eqv_trans (add_respects (eqv_refl _) (eqv_symm (intI_neg uL (uci_neg uL) hM.y1 hM.y2)))
    (eqv_symm (intI_add uV (uci_neg uL) (uci_add uV (uci_neg uL)) hM.y1 hM.y2))
  have cVL := intI_congr_on (uci_add uV (uci_neg uL)) (arcF_uci (E + 1) hpy M) hM.y1 hM.y2
    hM.y1 hM.y2 hy fun q hq1 hq2 => pt_VL px py E hq1 hq2
  have aVL := arc_int E hpy hM1 hM.y1 hM.y2
  refine eqv_trans (regroup_alg _ _ _ _) (eqv_trans (add_respects (eqv_trans eBT
    (eqv_trans cBT aBT)) (eqv_trans eVL (eqv_trans cVL aVL))) ⟨?_, ?_⟩)
  · exact RE.eqvQ [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) (by decide +kernel)
  · change R.Eqv (R.ofQ (qn 4) * R.arctan (R.ofQ 1) + R.ofQ (qn 4) * R.arctan (R.ofQ 1))
      ((R.piHalf + R.piHalf) + (R.piHalf + R.piHalf))
    refine R.eqv_trans (RE.eqvQ [R.arctan (R.ofQ 1)]
      (e1 := .add (.mul (.const (qn 4)) (.var 0)) (.mul (.const (qn 4)) (.var 0)))
      (e2 := .add (.add (.add (.var 0) (.var 0)) (.add (.var 0) (.var 0)))
        (.add (.add (.var 0) (.var 0)) (.add (.var 0) (.var 0)))) (by decide +kernel)) ?_
    have t := R.two_arctan_one
    exact R.add_respects (R.add_respects t t) (R.add_respects t t)

end C

end TDLean.PureReal
