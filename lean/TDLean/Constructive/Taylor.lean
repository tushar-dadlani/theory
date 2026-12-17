/-
  TDLean.Constructive.Taylor -- Taylor's theorem with remainder.

  For a family of derivatives `D 0 = F, D 1 = F', …` on `[−M, M]` (each `HasDerivOnR` with its
  modulus as data, each respecting equality) with `|D (n+1)| ≤ B` there, and `x ≤ y` in `[−M, M]`:

      |F y − Σ_{k ≤ n} D k x · (y − x)ᵏ/k!| ≤ B (y − x)ⁿ⁺¹/(n+1)!.

  The proof is the comparison form of the mean value inequality — `|F'| ≤ G'` on `[x, y]` gives
  `|F y − F x| ≤ G y − G x`, by the telescoping of `MVI` — applied to the remainder, whose
  derivative is the remainder of the shifted family, against `G = B (t − x)ⁿ⁺¹/(n+1)!`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.Complex
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## Order tools -/

theorem R.abs_nonneg (u : R) : R.Le (R.ofQ 0) (R.abs u) := fun n =>
  Q.le_trans (Q.abs_nonneg _) (Q.le_add_of_nonneg_right
    (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

theorem R.sub_nonneg {a b : R} (h : R.Le a b) : R.Le (R.ofQ 0) (b + -a) :=
  R.le_of_eqv_of_le (RE.eqv [a] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
    (R.add_le_add h (R.le_refl _))

/-- **Multiplying by a nonnegative real preserves `≤`.** -/
theorem R.mul_le_mul_nonneg {a b c : R} (hab : R.Le a b) (hc : R.Le (R.ofQ 0) c) :
    R.Le (a * c) (b * c) := by
  have p := R.mul_nonneg (R.sub_nonneg hab) hc
  refine R.le_of_eqv_of_le (RE.eqv [a, c] (e1 := .mul (.var 0) (.var 1))
    (e2 := .add (.mul (.var 0) (.var 1)) (.const 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
    (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) p) ?_)
  exact RE.eqv [a, b, c] (e1 := .add (.mul (.var 0) (.var 2))
      (.mul (.add (.var 1) (.neg (.var 0))) (.var 2)))
    (e2 := .mul (.var 1) (.var 2)) fun v => by qring

theorem Q.abs_sub_self_abs {a e : Q} (h : Q.Le 0 (a + e)) (he : Q.Le 0 e) :
    Q.Le (Q.abs (Q.abs a - a)) ((e + e) + (e + e)) := by
  have h1 : Q.Le (Q.abs a) (a + ((e + e) + (e + e))) := by
    have k := abs_sub_le_of (a := a) (b := 0) (c := a + (e + e))
      (Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right (add_nonneg he he)) (Q.eqv_symm
        (Q.zero_add_eqv _)))
      (Q.le_of_le_of_eqv (add_nonneg h h) (by
        unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring))
    refine Q.le_trans (Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv (a - 0) a by
      unfold Q.Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)) k)
      (Q.add_le_add (Q.le_refl a) (Q.le_add_of_nonneg_right (add_nonneg he he)))
  exact abs_sub_le_of (Q.le_trans h1 (Q.le_refl _))
    (Q.le_trans (le_abs_self a) (Q.le_add_of_nonneg_right
      (add_nonneg (add_nonneg he he) (add_nonneg he he))))

/-- **`|d| = d` for `d ≥ 0`.** -/
theorem R.abs_of_nonneg {d : R} (hd : R.Le (R.ofQ 0) d) : R.Eqv (R.abs d) d :=
  R.eqv_of_eventually _ _ (fun j => 8 * (j + 1)) fun j m hm => by
    dsimp only at hm
    change Q.Le (Q.abs (Q.abs (d.seq m) - d.seq m)) (invSucc j)
    have h : Q.Le 0 (d.seq m + (invSucc m + invSucc m)) :=
      Q.le_of_eqv_of_le (Q.zero_add_eqv _) (hd m)
    refine Q.le_trans (Q.abs_sub_self_abs h (add_nonneg (invSucc_nonneg m) (invSucc_nonneg m)))
      (Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le (S := 8) (p := m) (m := j) ?_))
    · unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring)
    · omega

theorem R.abs_mul_eqv (a b : R) : R.Eqv (R.abs (a * b)) (R.abs a * R.abs b) :=
  RE.eqv [a, b] (e1 := .abs (.mul (.var 0) (.var 1)))
    (e2 := .mul (.abs (.var 0)) (.abs (.var 1))) fun v => by simp only [RE.ev]; exact abs_mul _ _

/-- `|X − Y| ≤ E` gives `Y ≤ X + E`. -/
theorem R.ge_of_abs_add' {X Y E : R} (h : R.Le (R.abs (X + -Y)) E) : R.Le Y (X + E) :=
  R.le_of_eqv_of_le (RE.eqv [X, Y] (e1 := .var 1) (e2 := .add (.neg (.add (.var 0)
    (.neg (.var 1)))) (.var 0)) fun v => by qring)
    (R.le_trans (R.add_le_add (R.le_trans (R.le_abs_self' _)
        (R.le_of_eqv_of_le (R.abs_neg_eqv _) h)) (R.le_refl X))
      (R.le_of_eqv (RE.eqv [X, E] (e1 := .add (.var 1) (.var 0)) (e2 := .add (.var 0) (.var 1))
        fun v => by qring)))

/-! ## The comparison mean value inequality -/

theorem R.ofQ_mul_nonneg {c : Q} (hc : Q.Le 0 c) {d : R} (hd : R.Le (R.ofQ 0) d) :
    R.Le (R.ofQ 0) (R.ofQ c * d) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0) (e2 := .mul (.const c) (.const 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, Int.mul_zero, Int.zero_mul])
    (R.mul_le_mul_ofQ hc hd)

/-- The points lie to the right of `x` when `x ≤ y`. -/
theorem R.mvPt_ge {x y : R} (hxy : R.Le x y) (N i : Nat) : R.Le x (R.mvPt x y N i) :=
  R.le_of_eqv_of_le (RE.eqv [x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
    (R.add_le_add (R.le_refl x) (R.ofQ_mul_nonneg (ofInt_mul_invSucc_nonneg _ _)
      (R.sub_nonneg hxy)))

theorem R.mvStep_nonneg {x y : R} (hxy : R.Le x y) (N : Nat) :
    R.Le (R.ofQ 0) (R.mvStep x y N) :=
  R.ofQ_mul_nonneg (invSucc_nonneg _) (R.sub_nonneg hxy)

theorem R.abs_zero_of_self (a : R) : R.Eqv (R.abs (a + -a)) (R.ofQ 0) :=
  RE.eqv [a] (e1 := .abs (.add (.var 0) (.neg (.var 0)))) (e2 := .const 0) fun v => by
    simp only [RE.ev]
    exact Q.eqv_trans (Q.abs_respects (show Q.Eqv (v 0 + -v 0) 0 by
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring))
      (by unfold Q.Eqv; decide)

/-- **The telescoped comparison**: `|F(pᵢ) − F x| ≤ (G(pᵢ) − G x) + i · 2/(k+1) · |h|`. -/
theorem R.cmp_steps {F F' G G' : R → R} {M : Nat} {ωF ωG : Nat → Nat}
    (hF : R.HasDerivOnR F F' M ωF) (hG : R.HasDerivOnR G G' M ωG)
    (hGr : ∀ {u v : R}, R.Eqv u v → R.Eqv (G u) (G v))
    (hFr : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v)) {x y : R}
    (hFG : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le x t → R.Le (R.abs (F' t)) (G' t))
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
    have hs := R.mvStep_small hx hy (fun j => ωF j + ωG j) k
    have hsM := R.mvStep_le hM hx hy (fun j => ωF j + ωG j) k
    have hh0 := R.mvStep_nonneg hxy (mvN M (fun j => ωF j + ωG j) k)
    have DF := hF k _ _ hp hsM (R.small_mono hs (Nat.le_add_right _ _))
    have DG := hG k _ _ hp hsM (R.small_mono hs (Nat.le_add_left _ _))
    have hb := R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (R.le_of_le_of_eqv
      (R.mul_le_mul_nonneg (hFG _ hp hpx) (R.abs_nonneg (R.mvStep x y _)))
      (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg hh0)))
    have hg := R.ge_of_abs_add' DG
    have P := R.cmp_steps hF hG hGr hFr hFG hM hx hy hxy k i (by omega)
    have e := R.mvPt_succ x y (mvN M (fun j => ωF j + ωG j) k) i
    generalize R.mvPt x y (mvN M (fun j => ωF j + ωG j) k) i = p at hp hpx DF DG hb hg P e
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

/-- **The comparison mean value inequality**: if `F' , G'` are derivatives on `[−M, M]`
  (`1 ≤ M`) and `|F' t| ≤ G' t` for `t ≥ x`, then `|F y − F x| ≤ G y − G x` for `x ≤ y`. -/
theorem R.mean_value_cmp {F F' G G' : R → R} {M : Nat} {ωF ωG : Nat → Nat}
    (hF : R.HasDerivOnR F F' M ωF) (hG : R.HasDerivOnR G G' M ωG)
    (hFr : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v))
    (hGr : ∀ {u v : R}, R.Eqv u v → R.Eqv (G u) (G v)) {x y : R}
    (hFG : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le x t → R.Le (R.abs (F' t)) (G' t))
    (hM : 1 ≤ M) (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hy : R.Le (R.abs y) (R.ofQ (mq M)))
    (hxy : R.Le x y) : R.Le (R.abs (F y + -F x)) (G y + -G x) :=
  R.le_of_le_add_small (c := 4 * M) fun k => by
    have S := R.cmp_steps hF hG hGr hFr hFG hM hx hy hxy k _ (Nat.le_refl _)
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

/-! ## Derivative rules for constants -/

/-- A remainder equal to `0` is within any `|h|/(k+1)`. -/
theorem R.rem_zero_le {E h : R} (hE : R.Eqv E (R.ofQ 0)) (k : Nat) :
    R.Le (R.abs E) (R.ofQ (invSucc k) * R.abs h) :=
  R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects hE) (RE.eqv [] (e1 := .abs (.const 0))
    (e2 := .const 0) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide))
    (R.ofQ_mul_nonneg (invSucc_nonneg k) (R.abs_nonneg h))

/-- **Changing the derivative within equality.** -/
theorem R.HasDerivOnR.congr {F G G' : R → R} {M : Nat} {ω : Nat → Nat}
    (hD : R.HasDerivOnR F G M ω) (hG : ∀ t, R.Eqv (G t) (G' t)) : R.HasDerivOnR F G' M ω :=
  fun k x h hx hh hsm => R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _)
    (R.neg_respects (R.mul_respects (R.eqv_symm (hG x)) (R.eqv_refl _))))) (hD k x h hx hh hsm)

/-- **A constant has derivative `0`.** -/
theorem R.HasDerivOnR.const (c : R) (M : Nat) (ω : Nat → Nat) :
    R.HasDerivOnR (fun _ => c) (fun _ => R.ofQ 0) M ω := fun k _ h _ _ _ =>
  R.rem_zero_le (RE.eqv [c, h] (e1 := .add (.add (.var 0) (.neg (.var 0)))
    (.neg (.mul (.const 0) (.var 1)))) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring) k

theorem R.abs_le_bound (c : R) : R.Le (R.abs c) (R.ofQ (mq (R.bound c))) := fun n =>
  Q.le_trans (R.bound_spec c n) (Q.le_add_of_nonneg_right
    (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

/-- **A constant multiple**: `(c f)' = c f'`, with the modulus `ω (B (k+1))`, `B = bound c`. -/
theorem R.HasDerivOnR.const_mul (c : R) {f f' : R → R} {M : Nat} {ω : Nat → Nat}
    (hD : R.HasDerivOnR f f' M ω) :
    R.HasDerivOnR (fun t => c * f t) (fun t => c * f' t) M
      (fun k => ω (R.bound c * (k + 1))) := by
  intro k x h hx hh hsm
  have D := hD (R.bound c * (k + 1)) x h hx hh hsm
  have e : R.Eqv (c * f (x + h) + -(c * f x) + -(c * f' x * h))
      (c * (f (x + h) + -f x + -(f' x * h))) :=
    RE.eqv [c, f (x + h), f x, f' x, h]
      (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
        (.neg (.mul (.mul (.var 0) (.var 3)) (.var 4))))
      (e2 := .mul (.var 0) (.add (.add (.var 1) (.neg (.var 2)))
        (.neg (.mul (.var 3) (.var 4))))) fun v => by qring
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_mul_le_of (ofInt_nonneg _)
    (R.abs_le_bound c)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) D) ?_))
  refine R.le_of_eqv_of_le (RE.eqv [h]
    (e1 := .mul (.const (mq (R.bound c))) (.mul (.const (invSucc (R.bound c * (k + 1))))
      (.abs (.var 0))))
    (e2 := .mul (.const (mq (R.bound c) * invSucc (R.bound c * (k + 1)))) (.abs (.var 0)))
    fun v => by qring) (R.const_abs_le h (ofInt_mul_invSucc_le (Nat.le_succ _)))

/-- **Negation**: `(−f)' = −f'`. -/
theorem R.HasDerivOnR.neg {f f' : R → R} {M : Nat} {ω : Nat → Nat}
    (hD : R.HasDerivOnR f f' M ω) : R.HasDerivOnR (fun t => -f t) (fun t => -f' t) M ω :=
  fun k x h hx hh hsm => R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv
    [f (x + h), f x, f' x, h]
    (e1 := .add (.add (.neg (.var 0)) (.neg (.neg (.var 1))))
      (.neg (.mul (.neg (.var 2)) (.var 3))))
    (e2 := .neg (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3)))))
    fun v => by qring)) (R.abs_neg_eqv _)) (hD k x h hx hh hsm)

/-! ## The polynomials `(t − x)ᵏ/k!` -/

/-- `uᵏ/k!`, built as `u^{k+1}/(k+1)! = (uᵏ/k!) · (u/(k+1))`. -/
def R.tq : Nat → R → R
  | 0, _ => R.ofQ 1
  | k + 1, u => R.tq k u * (u * R.ofQ (invSucc k))

/-- `(t − x)ᵏ/k!`. -/
def R.tp (x : R) (k : Nat) (t : R) : R := R.tq k (t + -x)

theorem R.tq_respects : ∀ (k : Nat) {u v : R}, R.Eqv u v → R.Eqv (R.tq k u) (R.tq k v)
  | 0, _, _, _ => R.eqv_refl _
  | k + 1, _, _, h => R.mul_respects (R.tq_respects k h) (R.mul_respects h (R.eqv_refl _))

theorem R.tp_respects (x : R) (k : Nat) {u v : R} (h : R.Eqv u v) :
    R.Eqv (R.tp x k u) (R.tp x k v) :=
  R.tq_respects k (R.add_respects h (R.eqv_refl _))

theorem R.sub_self_eqv (x : R) : R.Eqv (x + -x) (R.ofQ 0) :=
  RE.eqv [x] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
      Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring

/-- `(x − x)^{k+1}/(k+1)! = 0`. -/
theorem R.tp_self (x : R) (k : Nat) : R.Eqv (R.tp x (k + 1) x) (R.ofQ 0) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.sub_self_eqv x) (R.eqv_refl _)))
    (RE.eqv [R.tq k (x + -x)] (e1 := .mul (.var 0) (.mul (.const 0) (.const (invSucc k))))
      (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.mul_zero,
        Int.zero_mul])

theorem R.le_mq_up {z : R} {a b : Nat} (h : R.Le z (R.ofQ (mq a))) (hab : a ≤ b) :
    R.Le z (R.ofQ (mq b)) :=
  R.le_trans h (R.ofQ_le (ofInt_le (Int.ofNat_le.2 hab)))

theorem R.abs_mul_inv_le {u : R} {A : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq A))) (k : Nat) :
    R.Le (R.abs (u * R.ofQ (invSucc k))) (R.ofQ (mq A)) :=
  R.le_of_eqv_of_le (R.abs_respects (R.mul_comm _ _)) (R.le_trans
    (R.abs_ofQ_mul_le (invSucc_nonneg k) hu) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (invSucc k)) (.const (mq A)))
      (e2 := .const (invSucc k * mq A)) fun _ => Q.eqv_refl _))
      (R.ofQ_le (Q.le_of_le_of_eqv (Q.mul_le_mul (invSucc_nonneg k) (invSucc_le_one k)
        (ofInt_nonneg _) (Q.le_refl _)) (one_mul' _)))))

/-- **`|uᵏ/k!| ≤ Aᵏ`** for `|u| ≤ A`. -/
theorem R.tq_bound {u : R} {A : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq A))) :
    ∀ k, R.Le (R.abs (R.tq k u)) (R.ofQ (mq (A ^ k)))
  | 0 => R.abs_ofQ_le (by rw [Nat.pow_zero]; unfold Q.Le; decide)
  | k + 1 => by
    refine R.le_trans (R.abs_mul_le_of (ofInt_nonneg _) (R.tq_bound hu k))
      (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.abs_mul_inv_le hu k)) (R.le_of_eqv
        (RE.eqv [] (e1 := .mul (.const (mq (A ^ k))) (.const (mq A)))
          (e2 := .const (mq (A ^ (k + 1)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Nat.pow_succ,
            Int.natCast_mul]; iring)))

theorem R.abs_add_mq {a b : R} {A B : Nat} (ha : R.Le (R.abs a) (R.ofQ (mq A)))
    (hb : R.Le (R.abs b) (R.ofQ (mq B))) : R.Le (R.abs (a + b)) (R.ofQ (mq (A + B))) :=
  R.le_trans (R.abs_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add ha hb) (RE.eqv []
    (e1 := .add (.const (mq A)) (.const (mq B))) (e2 := .const (mq (A + B))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt, Int.natCast_mul]
      first | iring | (push_cast; iring)))

theorem R.abs_neg_mq {a : R} {A : Nat} (ha : R.Le (R.abs a) (R.ofQ (mq A))) :
    R.Le (R.abs (-a)) (R.ofQ (mq A)) := R.le_of_eqv_of_le (R.abs_neg_eqv a) ha

/-- **`((t − x)^{k+1}/(k+1)!)' = (t − x)ᵏ/k!`** on `[−M, M]`, for `|x| ≤ M`. -/
theorem R.tp_hasDeriv {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    ∀ k, ∃ ω, R.HasDerivOnR (fun t => R.tp x (k + 1) t) (fun t => R.tp x k t) M ω
  | 0 => ⟨fun _ => 0, fun k t h _ _ _ => R.rem_zero_le (RE.eqv [t, h, x]
      (e1 := .add (.add (.mul (.const 1) (.mul (.add (.add (.var 0) (.var 1)) (.neg (.var 2)))
          (.const (invSucc 0))))
        (.neg (.mul (.const 1) (.mul (.add (.var 0) (.neg (.var 2))) (.const (invSucc 0))))))
        (.neg (.mul (.const 1) (.var 1))))
      (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, invSucc, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring) k⟩
  | k + 1 => by
    obtain ⟨ω, hD⟩ := R.tp_hasDeriv hx k
    -- `L t = (t − x)/(k+2)` has derivative `1/(k+2)`
    have hL : R.HasDerivOnR (fun t => (t + -x) * R.ofQ (invSucc (k + 1)))
        (fun _ => R.ofQ (invSucc (k + 1))) M (fun _ => 0) := fun j t h _ _ _ =>
      R.rem_zero_le (RE.eqv [t, h, x]
        (e1 := .add (.add (.mul (.add (.add (.var 0) (.var 1)) (.neg (.var 2)))
            (.const (invSucc (k + 1))))
          (.neg (.mul (.add (.var 0) (.neg (.var 2))) (.const (invSucc (k + 1))))))
          (.neg (.mul (.const (invSucc (k + 1))) (.var 1))))
        (e2 := .const 0) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
            mul_num, mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
            show (0 : Q).den = 1 from rfl]; iring) j
    -- bounds, all by `B = (3M + 1)^(k+3)`
    have hA : ∀ t, R.Le (R.abs t) (R.ofQ (mq (2 * M))) →
        R.Le (R.abs (t + -x)) (R.ofQ (mq (3 * M + 1))) := fun t ht =>
      R.le_mq_up (R.abs_add_mq ht (R.abs_neg_mq hx)) (by omega)
    have hpow : ∀ j, j ≤ k + 3 → (3 * M + 1) ^ j ≤ (3 * M + 1) ^ (k + 3) := fun j hj =>
      Nat.pow_le_pow_right (by omega) hj
    have h2M : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le (R.abs t) (R.ofQ (mq (2 * M))) :=
      fun t ht => R.le_mq_up ht (by omega)
    have hB1 : ∀ t h, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le (R.abs h) (R.ofQ (mq M)) →
        R.Le (R.abs (R.tp x (k + 1) (t + h))) (R.ofQ (mq ((3 * M + 1) ^ (k + 3)))) :=
      fun t h ht hh => R.le_mq_up (R.tq_bound (hA _ (R.le_mq_up (R.abs_add_mq ht hh) (by omega)))
        (k + 1)) (hpow _ (by omega))
    have hB2 : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) →
        R.Le (R.abs ((t + -x) * R.ofQ (invSucc (k + 1))))
          (R.ofQ (mq ((3 * M + 1) ^ (k + 3)))) := fun t ht =>
      R.le_mq_up (R.abs_mul_inv_le (hA t (h2M t ht)) (k + 1))
        (Nat.le_trans (Nat.le_of_eq (Nat.pow_one _).symm) (hpow 1 (by omega)))
    have hB3 : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) →
        R.Le (R.abs (R.tp x k t)) (R.ofQ (mq ((3 * M + 1) ^ (k + 3)))) := fun t ht =>
      R.le_mq_up (R.tq_bound (hA t (h2M t ht)) k) (hpow _ (by omega))
    have hB4 : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) →
        R.Le (R.abs ((fun _ => R.ofQ (invSucc (k + 1))) t))
          (R.ofQ (mq ((3 * M + 1) ^ (k + 3)))) := fun _ _ =>
      R.abs_ofQ_le (Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg (invSucc_nonneg _)))
        (Q.le_trans (invSucc_le_one _) (ofInt_le (Int.ofNat_le.2 (Nat.one_le_pow _ _
          (by omega))))))
    have P := R.HasDerivOnR.mul (B := (3 * M + 1) ^ (k + 3)) hD hL hB1 hB2 hB3 hB4
    refine ⟨_, R.HasDerivOnR.congr P fun t => ?_⟩
    exact RE.eqv [R.tq k (t + -x), t + -x]
      (e1 := .add (.mul (.var 0) (.mul (.var 1) (.const (invSucc (k + 1)))))
        (.mul (.mul (.var 0) (.mul (.var 1) (.const (invSucc k)))) (.const (invSucc (k + 1)))))
      (e2 := .mul (.var 0) (.mul (.var 1) (.const (invSucc k)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, invSucc,
        Int.natCast_mul]; first | iring | (push_cast; iring)

/-! ## The Taylor sum and its remainder -/

/-- `Σ_{k ≤ n} D k x · (t − x)ᵏ/k!`. -/
def R.tsum (D : Nat → R → R) (x : R) : Nat → R → R
  | 0, t => D 0 x * R.tp x 0 t
  | n + 1, t => R.tsum D x n t + D (n + 1) x * R.tp x (n + 1) t

/-- The remainder `F t − Σ_{k ≤ n} D k x · (t − x)ᵏ/k!`. -/
def R.trem (D : Nat → R → R) (x : R) (n : Nat) (t : R) : R := D 0 t + -R.tsum D x n t

theorem R.tsum_respects (D : Nat → R → R) (x : R) :
    ∀ n {u v : R}, R.Eqv u v → R.Eqv (R.tsum D x n u) (R.tsum D x n v)
  | 0, _, _, h => R.mul_respects (R.eqv_refl _) (R.tp_respects x 0 h)
  | n + 1, _, _, h => R.add_respects (R.tsum_respects D x n h)
      (R.mul_respects (R.eqv_refl _) (R.tp_respects x (n + 1) h))

theorem R.trem_respects {D : Nat → R → R} (hDr : ∀ k {u v : R}, R.Eqv u v → R.Eqv (D k u) (D k v))
    (x : R) (n : Nat) {u v : R} (h : R.Eqv u v) : R.Eqv (R.trem D x n u) (R.trem D x n v) :=
  R.add_respects (hDr 0 h) (R.neg_respects (R.tsum_respects D x n h))

/-- The remainder vanishes at `x`. -/
theorem R.trem_self (D : Nat → R → R) (x : R) : ∀ n, R.Eqv (R.trem D x n x) (R.ofQ 0)
  | 0 => RE.eqv [D 0 x] (e1 := .add (.var 0) (.neg (.mul (.var 0) (.const 1))))
      (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring
  | n + 1 => by
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.add_respects
      (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.tp_self x n))))) ?_
    refine R.eqv_trans ?_ (R.trem_self D x n)
    exact RE.eqv [D 0 x, R.tsum D x n x, D (n + 1) x]
      (e1 := .add (.var 0) (.neg (.add (.var 1) (.mul (.var 2) (.const 0)))))
      (e2 := .add (.var 0) (.neg (.var 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring

/-- **The Taylor sum's derivative** is the Taylor sum of the shifted family. -/
theorem R.tsum_hasDeriv {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    ∀ (n : Nat) (D : Nat → R → R), ∃ ω, R.HasDerivOnR (fun t => R.tsum D x (n + 1) t)
      (fun t => R.tsum (fun k => D (k + 1)) x n t) M ω
  | 0, D => by
    obtain ⟨ω, hP⟩ := R.tp_hasDeriv hx 0
    refine ⟨_, R.HasDerivOnR.congr (R.HasDerivOnR.add
      (R.HasDerivOnR.const (D 0 x * R.ofQ 1) M (fun _ => 0))
      (R.HasDerivOnR.const_mul (D 1 x) hP)) fun t => ?_⟩
    exact RE.eqv [D 1 x * R.tp x 0 t] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0)
      fun v => by simp only [RE.ev]; exact Q.zero_add_eqv _
  | n + 1, D => by
    obtain ⟨ω, hS⟩ := R.tsum_hasDeriv hx n D
    obtain ⟨ω', hP⟩ := R.tp_hasDeriv hx (n + 1)
    exact ⟨_, R.HasDerivOnR.add hS (R.HasDerivOnR.const_mul (D (n + 2) x) hP)⟩

/-- **The remainder's derivative** is the remainder of the shifted family. -/
theorem R.trem_hasDeriv {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    {D : Nat → R → R} {ω0 : Nat → Nat} (hD0 : R.HasDerivOnR (D 0) (D 1) M ω0) (n : Nat) :
    ∃ ω, R.HasDerivOnR (fun t => R.trem D x (n + 1) t)
      (fun t => R.trem (fun k => D (k + 1)) x n t) M ω := by
  obtain ⟨ω, hS⟩ := R.tsum_hasDeriv hx n D
  exact ⟨_, R.HasDerivOnR.add hD0 (R.HasDerivOnR.neg hS)⟩

theorem R.trem0_hasDeriv {M : Nat} {x : R} {D : Nat → R → R} {ω0 : Nat → Nat}
    (hD0 : R.HasDerivOnR (D 0) (D 1) M ω0) :
    ∃ ω, R.HasDerivOnR (fun t => R.trem D x 0 t) (fun t => D 1 t) M ω :=
  ⟨_, R.HasDerivOnR.congr (R.HasDerivOnR.add hD0 (R.HasDerivOnR.neg
    (R.HasDerivOnR.const (D 0 x * R.ofQ 1) M (fun _ => 0)))) fun t =>
    RE.eqv [D 1 t] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring⟩

/-! ## Taylor's theorem -/

/-- `|F y − F x| ≤ G y − G x` with `F x = 0 = G x` gives `|F y| ≤ G y`. -/
theorem R.abs_le_of_cmp {F G : R → R} {x y : R} (h : R.Le (R.abs (F y + -F x)) (G y + -G x))
    (hF : R.Eqv (F x) (R.ofQ 0)) (hG : R.Eqv (G x) (R.ofQ 0)) : R.Le (R.abs (F y)) (G y) := by
  have z : ∀ {a b : R}, R.Eqv b (R.ofQ 0) → R.Eqv (a + -b) a := fun hb =>
    R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects hb)) (RE.eqv [_]
      (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
  exact R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (z hF))) (R.le_of_le_of_eqv h (z hG))

theorem R.G_self (B : Q) (x : R) (n : Nat) : R.Eqv (R.ofQ B * R.tp x (n + 1) x) (R.ofQ 0) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.tp_self x n)) (RE.eqv []
    (e1 := .mul (.const B) (.const 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, Int.mul_zero, Int.zero_mul])

/-- **Taylor's theorem with remainder.** For a family of derivatives `D 0, D 1, …` on `[−M, M]`
  (`1 ≤ M`), respecting equality, with `|D (n+1) t| ≤ B` for `t ≥ x`, and `x ≤ y` in `[−M, M]`:
  `|D 0 y − Σ_{k ≤ n} D k x · (y − x)ᵏ/k!| ≤ B (y − x)ⁿ⁺¹/(n+1)!`. -/
theorem R.taylor {M : Nat} (hM : 1 ≤ M) {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    ∀ (n : Nat) (D : Nat → R → R) (ωD : Nat → Nat → Nat) {B : Q}, Q.Le 0 B →
      (∀ k, R.HasDerivOnR (D k) (D (k + 1)) M (ωD k)) →
      (∀ k {u v : R}, R.Eqv u v → R.Eqv (D k u) (D k v)) →
      (∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le x t → R.Le (R.abs (D (n + 1) t)) (R.ofQ B)) →
      ∀ y, R.Le (R.abs y) (R.ofQ (mq M)) → R.Le x y →
        R.Le (R.abs (R.trem D x n y)) (R.ofQ B * R.tp x (n + 1) y)
  | 0, D, ωD, B, hB, hD, hDr, hb, y, hy, hxy => by
    obtain ⟨ω, hF⟩ := R.trem0_hasDeriv (x := x) (hD 0)
    obtain ⟨ω', hP⟩ := R.tp_hasDeriv hx 0
    have hG := R.HasDerivOnR.const_mul (R.ofQ B) hP
    have c := R.mean_value_cmp (F := fun t => R.trem D x 0 t) (F' := fun t => D 1 t)
      (G := fun t => R.ofQ B * R.tp x 1 t) (G' := fun t => R.ofQ B * R.tp x 0 t)
      hF hG (fun h => R.trem_respects hDr x 0 h)
      (fun h => R.mul_respects (R.eqv_refl _) (R.tp_respects x 1 h))
      (fun t ht hxt => R.le_of_le_of_eqv (hb t ht hxt) (RE.eqv [] (e1 := .const B)
        (e2 := .mul (.const B) (.const 1)) fun v => by
          simp only [RE.ev]; exact Q.eqv_symm (Q.eqv_trans (Q.mul_comm _ _) (one_mul' _))))
      hM hx hy hxy
    exact R.abs_le_of_cmp (F := fun t => R.trem D x 0 t) (G := fun t => R.ofQ B * R.tp x 1 t)
      c (R.trem_self D x 0) (R.G_self B x 0)
  | n + 1, D, ωD, B, hB, hD, hDr, hb, y, hy, hxy => by
    obtain ⟨ω, hF⟩ := R.trem_hasDeriv hx (hD 0) n
    obtain ⟨ω', hP⟩ := R.tp_hasDeriv hx (n + 1)
    have hG := R.HasDerivOnR.const_mul (R.ofQ B) hP
    have c := R.mean_value_cmp (F := fun t => R.trem D x (n + 1) t)
      (F' := fun t => R.trem (fun k => D (k + 1)) x n t)
      (G := fun t => R.ofQ B * R.tp x (n + 2) t) (G' := fun t => R.ofQ B * R.tp x (n + 1) t)
      hF hG (fun h => R.trem_respects hDr x (n + 1) h)
      (fun h => R.mul_respects (R.eqv_refl _) (R.tp_respects x (n + 2) h))
      (fun t ht hxt => R.taylor hM hx n (fun k => D (k + 1)) (fun k => ωD (k + 1)) hB
        (fun k => hD (k + 1)) (fun k _ _ h => hDr (k + 1) h) hb t ht hxt) hM hx hy hxy
    exact R.abs_le_of_cmp (F := fun t => R.trem D x (n + 1) t)
      (G := fun t => R.ofQ B * R.tp x (n + 2) t) c (R.trem_self D x (n + 1)) (R.G_self B x (n + 1))

/-! ## Examples: `exp` and `sin` -/

/-- **Taylor for `exp`**: `|eʸ − Σ_{k ≤ n} eˣ (y − x)ᵏ/k!| ≤ C (y − x)ⁿ⁺¹/(n+1)!`. -/
theorem R.exp_taylor {M : Nat} (hM : 1 ≤ M) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    (hy : R.Le (R.abs y) (R.ofQ (mq M))) (hxy : R.Le x y) (n : Nat) :
    R.Le (R.abs (R.trem (fun _ => R.exp) x n y))
      (R.ofQ (ofInt (Cbd (M + 2) : Int)) * R.tp x (n + 1) y) :=
  R.taylor hM hx n (fun _ => R.exp) (fun _ k => dC M * dC M * (k + 1)) (ofInt_nonneg _)
    (fun _ => R.exp_hasDerivR M) (fun _ _ _ h => R.exp_respects h)
    (fun _ ht _ => R.ofSeries_abs_le (S := expSeries) (fun hq K => abs_tay_le_Cbd hq K) ht)
    y hy hxy

/-- The derivatives of `sin`: `sin, cos, −sin, −cos, …`. -/
def R.sinD : Nat → R → R
  | 0 => R.sin
  | 1 => R.cos
  | 2 => fun t => -R.sin t
  | 3 => fun t => -R.cos t
  | k + 4 => R.sinD k

theorem R.sinD_hasDeriv (M : Nat) : ∀ k, R.HasDerivOnR (R.sinD k) (R.sinD (k + 1)) M (trigω M)
  | 0 => R.sin_hasDerivR M
  | 1 => R.cos_hasDerivR M
  | 2 => R.HasDerivOnR.neg (R.sin_hasDerivR M)
  | 3 => R.HasDerivOnR.congr (R.HasDerivOnR.neg (R.cos_hasDerivR M)) fun _ => R.neg_neg_eqv _
  | k + 4 => R.sinD_hasDeriv M k

theorem R.sinD_respects : ∀ k {u v : R}, R.Eqv u v → R.Eqv (R.sinD k u) (R.sinD k v)
  | 0, _, _, h => R.sin_respects h
  | 1, _, _, h => R.cos_respects h
  | 2, _, _, h => R.neg_respects (R.sin_respects h)
  | 3, _, _, h => R.neg_respects (R.cos_respects h)
  | k + 4, _, _, h => R.sinD_respects k h

theorem R.sinD_bound {M : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq M))) :
    ∀ k, R.Le (R.abs (R.sinD k t)) (R.ofQ (ofInt (Cbd (M + 2) : Int)))
  | 0 => R.ofSeries_abs_le bdd_sin ht
  | 1 => R.ofSeries_abs_le bdd_cos ht
  | 2 => R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.ofSeries_abs_le bdd_sin ht)
  | 3 => R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.ofSeries_abs_le bdd_cos ht)
  | k + 4 => R.sinD_bound ht k

/-- **Taylor for `sin`** about any `x`. -/
theorem R.sin_taylor {M : Nat} (hM : 1 ≤ M) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    (hy : R.Le (R.abs y) (R.ofQ (mq M))) (hxy : R.Le x y) (n : Nat) :
    R.Le (R.abs (R.trem R.sinD x n y)) (R.ofQ (ofInt (Cbd (M + 2) : Int)) * R.tp x (n + 1) y) :=
  R.taylor hM hx n R.sinD (fun _ => trigω M) (ofInt_nonneg _) (R.sinD_hasDeriv M)
    (fun k _ _ h => R.sinD_respects k h) (fun _ ht _ => R.sinD_bound ht (n + 1)) y hy hxy

end TDLean.Constructive
