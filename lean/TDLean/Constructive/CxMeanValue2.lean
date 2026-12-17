/-
  TDLean.Constructive.CxMeanValue2 -- **the two-sided mean value comparison, monotone-derivative inequalities and the chord**
  (W599, Turing's bound TB3b).

  `R.mean_value_cmp` (Taylor.lean) assumes `|F′| ≤ G′` on the whole ray `[x, ∞)`, although its stepping proof only uses the
  bound at the points `mvPt x y N i ∈ [x, y]`. Here the same proof is replayed with the bound required on `[x, y]` only
  (`R.mvPt_le`, `R.cmp_steps2`, **`R.mean_value_cmp2`**). Consequences: `F′ ≤ 0` on `[x, y]` gives `F y ≤ F x`
  (`R.anti_of_deriv_nonpos2`), and **a function whose derivative is nondecreasing on `[a, b]` lies below its chord**:
  `F t · (b − a) ≤ F a · (b − t) + F b · (t − a)` for `t ∈ [a, b]` (`R.chord_of_deriv_mono`) -- apply the previous lemma to
  `F − F′(t)·x` on `[a, t]` and to `F′(t)·x − F` on `[t, b]`, then multiply the two inequalities by `b − t` and `t − a`.
  For Turing's method: `θ′` is nondecreasing, so on a Gram interval `θ(t) − jπ ≤ π (t − g_j)/Δ` and `∫ (θ − jπ) ≤ πΔ/2`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.Taylor
import TDLean.Constructive.PiFacts
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- A ring identity on rational readings, with the numerals `0`, `1` and `mq` unfolded. -/
macro "qrng" : tactic =>
  `(tactic| first
    | (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))
    | (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]))

namespace Cx

/-- The points lie to the left of `y` when `x ≤ y` and `i ≤ N + 1`. -/
theorem R.mvPt_le {x y : R} (hxy : R.Le x y) (N i : Nat) (hi : i ≤ N + 1) : R.Le (R.mvPt x y N i) y := by
  have hq : Q.Le (ofInt (i : Int) * invSucc N) 1 := by
    unfold Q.Le; simp only [mul_num, mul_den, ofInt, invSucc, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; omega
  have h1 : R.Le (R.ofQ (ofInt (i : Int) * invSucc N) * (y + -x)) (R.ofQ 1 * (y + -x)) :=
    R.mul_le_mul_nonneg (R.ofQ_le hq) (R.sub_nonneg hxy)
  exact R.le_of_le_of_eqv (R.add_le_add (R.le_refl x) h1)
    (RE.eqv [x, y] (e1 := .add (.var 0) (.mul (.const 1) (.add (.var 1) (.neg (.var 0))))) (e2 := .var 1) fun v => by qrng)

/-- The telescoped comparison with the derivative bound required on `[x, y]` only. -/
theorem R.cmp_steps2 {F F' G G' : R → R} {M : Nat} {ωF ωG : Nat → Nat}
    (hF : R.HasDerivOnR F F' M ωF) (hG : R.HasDerivOnR G G' M ωG)
    (hGr : ∀ {u v : R}, R.Eqv u v → R.Eqv (G u) (G v))
    (hFr : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v)) {x y : R}
    (hFG : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le x t → R.Le t y → R.Le (R.abs (F' t)) (G' t))
    (hM : 1 ≤ M) (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hy : R.Le (R.abs y) (R.ofQ (mq M)))
    (hxy : R.Le x y) (k : Nat) : ∀ i, i ≤ mvN M (fun j => ωF j + ωG j) k + 1 →
    R.Le (R.abs (F (R.mvPt x y (mvN M (fun j => ωF j + ωG j) k) i) + -F x))
      ((G (R.mvPt x y (mvN M (fun j => ωF j + ωG j) k) i) + -G x) +
        R.ofQ (ofInt (i : Int)) * (R.ofQ (invSucc k + invSucc k) *
          R.abs (R.mvStep x y (mvN M (fun j => ωF j + ωG j) k))))
  | 0, _ => by
    refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (R.add_respects
      (hFr (R.mvPt_zero x y _)) (R.eqv_refl _))) (R.abs_zero_of_self _))
      (R.le_of_le_of_eqv (R.le_refl _) (R.eqv_symm (R.eqv_trans (R.add_respects (R.add_respects
        (hGr (R.mvPt_zero x y _)) (R.eqv_refl _)) (R.eqv_refl _)) ?_)))
    exact RE.eqv [G x, R.abs (R.mvStep x y (mvN M (fun j => ωF j + ωG j) k))]
      (e1 := .add (.add (.var 0) (.neg (.var 0))) (.mul (.const (ofInt ((0 : Nat) : Int)))
        (.mul (.const (invSucc k + invSucc k)) (.var 1)))) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, ofInt, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  | i + 1, hi => by
    have hp := R.mvPt_bound hx hy (N := mvN M (fun j => ωF j + ωG j) k) (i := i) (by omega)
    have hpx := R.mvPt_ge hxy (mvN M (fun j => ωF j + ωG j) k) i
    have hpy := R.mvPt_le hxy (mvN M (fun j => ωF j + ωG j) k) i (by omega)
    have hs := R.mvStep_small hx hy (fun j => ωF j + ωG j) k
    have hsM := R.mvStep_le hM hx hy (fun j => ωF j + ωG j) k
    have hh0 := R.mvStep_nonneg hxy (mvN M (fun j => ωF j + ωG j) k)
    have DF := hF k _ _ hp hsM (R.small_mono hs (Nat.le_add_right _ _))
    have DG := hG k _ _ hp hsM (R.small_mono hs (Nat.le_add_left _ _))
    have hb := R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_of_le_of_eqv
      (R.mul_le_mul_nonneg (hFG _ hp hpx hpy) (R.abs_nonneg (R.mvStep x y _)))
      (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg hh0)))
    have hg := R.ge_of_abs_add' DG
    have P := R.cmp_steps2 hF hG hGr hFr hFG hM hx hy hxy k i (by omega)
    have e := R.mvPt_succ x y (mvN M (fun j => ωF j + ωG j) k) i
    generalize R.mvPt x y (mvN M (fun j => ωF j + ωG j) k) i = p at hp hpx hpy DF DG hb hg P e
    generalize R.mvPt x y (mvN M (fun j => ωF j + ωG j) k) (i + 1) = p' at e ⊢
    generalize R.mvStep x y (mvN M (fun j => ωF j + ωG j) k) = h at e DF DG hb hg P ⊢
    have eF : R.Eqv (F p' + -F x) ((F (p + h) + -F p + -(F' p * h)) +
        (F' p * h + (F p + -F x))) :=
      R.eqv_trans (R.add_respects (hFr e) (R.eqv_refl _))
        (RE.eqv [F (p + h), F p, F' p * h, F x] (e1 := .add (.var 0) (.neg (.var 3)))
          (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2)))
            (.add (.var 2) (.add (.var 1) (.neg (.var 3))))) fun v => by qring)
    have col : R.Eqv (R.ofQ (invSucc k) * R.abs h +
        (((G (p + h) + -G p) + R.ofQ (invSucc k) * R.abs h) +
          ((G p + -G x) + R.ofQ (ofInt (i : Int)) * (R.ofQ (invSucc k + invSucc k) * R.abs h))))
        ((G p' + -G x) + R.ofQ (ofInt ((i + 1 : Nat) : Int)) *
          (R.ofQ (invSucc k + invSucc k) * R.abs h)) := by
      refine R.eqv_trans ?_ (R.add_respects (R.add_respects (hGr (R.eqv_symm e)) (R.eqv_refl _))
        (R.eqv_refl _))
      exact RE.eqv [G (p + h), G p, G x, R.abs h]
        (e1 := .add (.mul (.const (invSucc k)) (.var 3))
          (.add (.add (.add (.var 0) (.neg (.var 1))) (.mul (.const (invSucc k)) (.var 3)))
            (.add (.add (.var 1) (.neg (.var 2))) (.mul (.const (ofInt ((i : Nat) : Int)))
              (.mul (.const (invSucc k + invSucc k)) (.var 3))))))
        (e2 := .add (.add (.var 0) (.neg (.var 2))) (.mul (.const (ofInt ((i + 1 : Nat) : Int)))
          (.mul (.const (invSucc k + invSucc k)) (.var 3)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)
    exact R.le_of_eqv_of_le (R.abs_respects eF) (R.le_trans (R.abs_add_le _ _)
      (R.le_trans (R.add_le_add DF (R.le_trans (R.abs_add_le _ _) (R.add_le_add hb P)))
        (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.add_le_add hg (R.le_refl _))) col)))

/-- **The two-sided comparison mean value inequality**: `|F′| ≤ G′` on `[x, y]` gives `|F y − F x| ≤ G y − G x`. -/
theorem R.mean_value_cmp2 {F F' G G' : R → R} {M : Nat} {ωF ωG : Nat → Nat}
    (hF : R.HasDerivOnR F F' M ωF) (hG : R.HasDerivOnR G G' M ωG)
    (hFr : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v))
    (hGr : ∀ {u v : R}, R.Eqv u v → R.Eqv (G u) (G v)) {x y : R}
    (hFG : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le x t → R.Le t y → R.Le (R.abs (F' t)) (G' t))
    (hM : 1 ≤ M) (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hy : R.Le (R.abs y) (R.ofQ (mq M)))
    (hxy : R.Le x y) : R.Le (R.abs (F y + -F x)) (G y + -G x) :=
  R.le_of_le_add_small (c := 4 * M) fun k => by
    have S := R.cmp_steps2 hF hG hGr hFr hFG hM hx hy hxy k _ (Nat.le_refl _)
    have eF := R.abs_respects (R.add_respects (hFr (R.mvPt_last x y
      (mvN M (fun j => ωF j + ωG j) k))) (R.eqv_refl (-F x)))
    have eG : R.Eqv ((G (R.mvPt x y (mvN M (fun j => ωF j + ωG j) k)
          (mvN M (fun j => ωF j + ωG j) k + 1)) + -G x) +
        R.ofQ (ofInt ((mvN M (fun j => ωF j + ωG j) k + 1 : Nat) : Int)) *
          (R.ofQ (invSucc k + invSucc k) * R.abs (R.mvStep x y (mvN M (fun j => ωF j + ωG j) k))))
        ((G y + -G x) + R.ofQ (invSucc k + invSucc k) * R.abs (y + -x)) := by
      refine R.add_respects (R.add_respects (hGr (R.mvPt_last x y _)) (R.eqv_refl _)) ?_
      exact RE.eqv [x, y]
        (e1 := .mul (.const (ofInt ((mvN M (fun j => ωF j + ωG j) k + 1 : Nat) : Int)))
          (.mul (.const (invSucc k + invSucc k)) (.abs (.mul
            (.const (invSucc (mvN M (fun j => ωF j + ωG j) k))) (.add (.var 1) (.neg (.var 0)))))))
        (e2 := .mul (.const (invSucc k + invSucc k)) (.abs (.add (.var 1) (.neg (.var 0)))))
        fun v => by
        simp only [RE.ev]
        refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (Q.mul_respects (Q.eqv_refl _)
          (Q.eqv_trans (abs_mul _ _) (Q.mul_respects (Q.abs_of_nonneg (invSucc_nonneg _))
            (Q.eqv_refl _))))) ?_
        generalize Q.abs (v 1 + -v 0) = A
        unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc,
          Int.natCast_mul]; first | iring | (push_cast; iring)
    have e3 : R.Le (R.ofQ (invSucc k + invSucc k) * R.abs (y + -x))
        (R.ofQ (ofInt ((4 * M : Nat) : Int) * invSucc k)) :=
      R.le_trans (R.mul_le_mul_ofQ (add_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
        (R.abs_sub_le_two hx hy)) (R.le_of_eqv (RE.eqv []
          (e1 := .mul (.const (invSucc k + invSucc k)) (.const (mq (2 * M))))
          (e2 := .const (ofInt ((4 * M : Nat) : Int) * invSucc k)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq,
            ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)))
    exact R.le_of_eqv_of_le (R.eqv_symm eF) (R.le_trans S (R.le_of_eqv_of_le eG
      (R.add_le_add (R.le_refl _) e3)))

/-! ## Monotone-derivative inequalities -/

/-- **`F′ ≤ 0` on `[x, y]` ⇒ `F y ≤ F x`.** -/
theorem R.anti_of_deriv_nonpos2 {F F' : R → R} {M : Nat} {ω : Nat → Nat} (hF : R.HasDerivOnR F F' M ω)
    (hFr : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v)) (hM : 1 ≤ M) {x y : R}
    (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hy : R.Le (R.abs y) (R.ofQ (mq M))) (hxy : R.Le x y)
    (hneg : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le x t → R.Le t y → R.Le (F' t) (R.ofQ 0)) : R.Le (F y) (F x) := by
  have hG := R.HasDerivOnR.neg hF
  have hFG : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le x t → R.Le t y → R.Le (R.abs (F' t)) (-F' t) := fun t ht hxt hty => by
    have h0 : R.Le (R.ofQ 0) (-F' t) :=
      R.le_of_le_of_eqv (R.sub_nonneg (hneg t ht hxt hty))
        (RE.eqv [F' t] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0)) fun v => by qrng)
    exact R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_neg_eqv _)) (R.abs_of_nonneg h0))
  have mv := R.mean_value_cmp2 hF hG hFr (fun e => R.neg_respects (hFr e)) hFG hM hx hy hxy
  have h := R.le_trans (R.abs_nonneg _) mv
  refine R.le_trans (R.le_of_eqv (RE.eqv [F y] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrng))
    (R.le_trans (R.add_le_add (R.le_refl _) h) (R.le_of_eqv ?_))
  exact RE.eqv [F y, F x] (e1 := .add (.var 0) (.add (.neg (.var 0)) (.neg (.neg (.var 1))))) (e2 := .var 1) fun v => by qrng

/-- `|t| ≤ M` for `a ≤ t ≤ b` with `|a|, |b| ≤ M`. -/
theorem R.abs_le_of_between {a b t : R} {M : Nat} (ha : R.Le (R.abs a) (R.ofQ (mq M))) (hb : R.Le (R.abs b) (R.ofQ (mq M)))
    (hat : R.Le a t) (htb : R.Le t b) : R.Le (R.abs t) (R.ofQ (mq M)) :=
  R.abs_le_of_both (R.le_trans htb (R.le_trans (R.le_abs_self' b) hb))
    (R.le_trans (R.neg_le_neg hat) (R.le_trans (R.le_abs_self' (-a)) (R.le_of_eqv_of_le (R.abs_neg_eqv a) ha)))

/-- **Below the chord**: a nondecreasing derivative on `[a, b]` gives `F t · (b − a) ≤ F a · (b − t) + F b · (t − a)`. -/
theorem R.chord_of_deriv_mono {F F' : R → R} {M : Nat} {ω : Nat → Nat} (hF : R.HasDerivOnR F F' M ω)
    (hFr : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v)) (hM : 1 ≤ M) {a b t : R}
    (ha : R.Le (R.abs a) (R.ofQ (mq M))) (hb : R.Le (R.abs b) (R.ofQ (mq M))) (hat : R.Le a t) (htb : R.Le t b)
    (hmono : ∀ u v, R.Le (R.abs u) (R.ofQ (mq M)) → R.Le (R.abs v) (R.ofQ (mq M)) → R.Le a u → R.Le u v → R.Le v b →
      R.Le (F' u) (F' v)) :
    R.Le (F t * (b + -a)) (F a * (b + -t) + F b * (t + -a)) := by
  have ht : R.Le (R.abs t) (R.ofQ (mq M)) := R.abs_le_of_between ha hb hat htb
  -- `K₁ = F − F′(t)·x` is nonincreasing on `[a, t]`
  have dK1 := R.HasDerivOnR.add hF (R.HasDerivOnR.neg (R.HasDerivOnR.const_mul (F' t) (R.HasDerivOnR.id M fun k => k)))
  have hK1 := R.anti_of_deriv_nonpos2 dK1 (fun e => R.add_respects (hFr e) (R.neg_respects (R.mul_respects (R.eqv_refl _) e)))
    hM ha ht hat fun u hu hau hut => by
    have hm := hmono u t hu ht hau hut htb
    exact R.le_of_le_of_eqv (R.add_le_add hm (R.le_refl _))
      (RE.eqv [F' t] (e1 := .add (.var 0) (.neg (.mul (.var 0) (.const 1)))) (e2 := .const 0) fun v => by qrng)
  -- `K₂ = F′(t)·x − F` is nonincreasing on `[t, b]`
  have dK2 := R.HasDerivOnR.add (R.HasDerivOnR.const_mul (F' t) (R.HasDerivOnR.id M fun k => k)) (R.HasDerivOnR.neg hF)
  have hK2 := R.anti_of_deriv_nonpos2 dK2 (fun e => R.add_respects (R.mul_respects (R.eqv_refl _) e) (R.neg_respects (hFr e)))
    hM ht hb htb fun u hu htu hub => by
    have hm := hmono t u ht hu hat htu hub
    exact R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.neg_le_neg hm))
      (RE.eqv [F' t] (e1 := .add (.mul (.var 0) (.const 1)) (.neg (.var 0))) (e2 := .const 0) fun v => by qrng)
  -- `A : F t − F a ≤ F′(t)(t − a)`, `B : F′(t)(b − t) ≤ F b − F t`
  have A : R.Le (F t + -F a) (F' t * (t + -a)) :=
    R.le_of_eqv_of_le (RE.eqv [F t, F a, F' t, t, a] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.add (.var 0) (.neg (.mul (.var 2) (.var 3)))) (.add (.neg (.add (.var 1) (.neg (.mul (.var 2) (.var 4)))))
        (.mul (.var 2) (.add (.var 3) (.neg (.var 4)))))) fun v => by qrng)
      (R.le_of_le_of_eqv (R.add_le_add hK1 (R.le_refl _)) (RE.eqv [F a, F' t, a, t]
        (e1 := .add (.add (.var 0) (.neg (.mul (.var 1) (.var 2)))) (.add (.neg (.add (.var 0) (.neg (.mul (.var 1) (.var 2)))))
          (.mul (.var 1) (.add (.var 3) (.neg (.var 2)))))) (e2 := .mul (.var 1) (.add (.var 3) (.neg (.var 2)))) fun v => by qrng))
  have B : R.Le (F' t * (b + -t)) (F b + -F t) :=
    R.le_of_eqv_of_le (RE.eqv [F' t, b, t, F b, F t] (e1 := .mul (.var 0) (.add (.var 1) (.neg (.var 2))))
      (e2 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.var 3))) (.add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.var 4))))
        (.add (.var 3) (.neg (.var 4))))) fun v => by qrng)
      (R.le_of_le_of_eqv (R.add_le_add hK2 (R.le_refl _)) (RE.eqv [F' t, t, F t, F b]
        (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.var 2))) (.add (.neg (.add (.mul (.var 0) (.var 1)) (.neg (.var 2))))
          (.add (.var 3) (.neg (.var 2))))) (e2 := .add (.var 3) (.neg (.var 2))) fun v => by qrng))
  have hbt : R.Le (R.ofQ 0) (b + -t) := R.sub_nonneg htb
  have hta : R.Le (R.ofQ 0) (t + -a) := R.sub_nonneg hat
  have A' := R.mul_le_mul_nonneg A hbt
  have B' := R.mul_le_mul_nonneg B hta
  have main : R.Le ((F t + -F a) * (b + -t)) ((F b + -F t) * (t + -a)) :=
    R.le_trans A' (R.le_trans (R.le_of_eqv (RE.eqv [F' t, t, a, b] (e1 := .mul (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (.add (.var 3) (.neg (.var 1))))
      (e2 := .mul (.mul (.var 0) (.add (.var 3) (.neg (.var 1)))) (.add (.var 1) (.neg (.var 2)))) fun v => by qrng)) B')
  refine R.le_of_eqv_of_le (RE.eqv [F t, F a, F b, a, b, t] (e1 := .mul (.var 0) (.add (.var 4) (.neg (.var 3))))
    (e2 := .add (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 4) (.neg (.var 5))))
      (.add (.mul (.var 1) (.add (.var 4) (.neg (.var 5)))) (.mul (.var 0) (.add (.var 5) (.neg (.var 3)))))) fun v => by qrng) ?_
  refine R.le_of_le_of_eqv (R.add_le_add main (R.le_refl _)) ?_
  exact RE.eqv [F t, F a, F b, a, b, t] (e1 := .add (.mul (.add (.var 2) (.neg (.var 0))) (.add (.var 5) (.neg (.var 3))))
      (.add (.mul (.var 1) (.add (.var 4) (.neg (.var 5)))) (.mul (.var 0) (.add (.var 5) (.neg (.var 3))))))
    (e2 := .add (.mul (.var 1) (.add (.var 4) (.neg (.var 5)))) (.mul (.var 2) (.add (.var 5) (.neg (.var 3))))) fun v => by qrng

end Cx

end TDLean.Constructive
