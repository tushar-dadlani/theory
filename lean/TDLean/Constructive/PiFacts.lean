/-
  TDLean.Constructive.PiFacts -- `sin (π/2) = 1`, and `π/2` is the only zero of `cos` in `[1, 2]`.

  The rational bounds of `Pi` move to real points: a real `t ∈ [1, 2]` is within `3/(n+1)` of
  its reading clamped into `[1, 2]`, so `sin t ≥ 1/3` there (by `R.sin_lip`). Then:

  * **`sin (π/2) = 1`**: `sin² (π/2) = 1` (`sin² + cos² = 1`), and `sin (π/2) ≥ 1/3` rules out `−1`;
  * **the slope at real points**: `cos x − cos y ≥ (y − x)/3` for `1 ≤ x ≤ y ≤ 2`, by the
    comparison mean value inequality applied to `cos t + c t` against `g t`, where
    `c = (S + 1/3)/2`, `g = (S − 1/3)/2` and `1/3 ≤ sin ≤ S`;
  * **uniqueness**: `cos u = cos v` on `[1, 2]` gives `u = v`. Each reading comparison is
    decidable, and a gap would force `cos u < cos v`, so no case split on the reals is needed.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.Taylor
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## Rational tools -/

/-- `R.ofQ a ≤ R.ofQ b` gives `a ≤ b`. -/
theorem R.ofQ_le_reflect {a b : Q} (h : R.Le (R.ofQ a) (R.ofQ b)) : Q.Le a b :=
  le_of_forall_le_add_frac fun j => Q.le_trans (h j) (Q.add_le_add (Q.le_refl b)
    (Q.le_trans (Q.le_add_of_nonneg_right (invSucc_nonneg j)) (three_le_six j)))

theorem Q.abs_le_of_two {a c : Q} (h1 : Q.Le a c) (h2 : Q.Le 0 (a + c)) : Q.Le (Q.abs a) c :=
  Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv (a - 0) a by
      unfold Q.Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring))
    (abs_sub_le_of (Q.le_of_le_of_eqv h1 (Q.eqv_symm (Q.zero_add_eqv _))) h2)

theorem Q.nonneg_add_of_neg_le {a c : Q} (h : Q.Le (-a) c) : Q.Le 0 (a + c) := by
  unfold Q.Le at *; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.zero_mul,
    Int.neg_mul] at *; omega

/-- A reading clamped into `[1, 2]`. -/
def Q.clamp12 (c : Q) : Q := Q.min (Q.max c 1) 2

theorem Q.clamp12_ge (c : Q) : Q.Le 1 (Q.clamp12 c) := by
  unfold Q.clamp12 Q.min Q.max
  by_cases h1 : Q.Le c 1
  · rw [if_pos h1]; by_cases h2 : Q.Le 1 2
    · rw [if_pos h2]; exact Q.le_refl _
    · rw [if_neg h2]; unfold Q.Le; decide
  · rw [if_neg h1]; by_cases h2 : Q.Le c 2
    · rw [if_pos h2]; exact Q.le_of_not_le' h1
    · rw [if_neg h2]; unfold Q.Le; decide

theorem Q.clamp12_le (c : Q) : Q.Le (Q.clamp12 c) 2 := by
  unfold Q.clamp12 Q.min Q.max
  by_cases h1 : Q.Le c 1
  · rw [if_pos h1]; by_cases h2 : Q.Le 1 2
    · rw [if_pos h2]; unfold Q.Le; decide
    · rw [if_neg h2]; exact Q.le_refl _
  · rw [if_neg h1]; by_cases h2 : Q.Le c 2
    · rw [if_pos h2]; exact h2
    · rw [if_neg h2]; exact Q.le_refl _

theorem Q.clamp12_close {c e : Q} (he : Q.Le 0 e) (h1 : Q.Le 1 (c + e)) (h2 : Q.Le c (2 + e)) :
    Q.Le (Q.abs (Q.clamp12 c - c)) e := by
  unfold Q.clamp12 Q.min Q.max
  by_cases ha : Q.Le c 1
  · rw [if_pos ha]; by_cases hb : Q.Le 1 2
    · rw [if_pos hb]; exact abs_sub_le_of h1 (Q.le_trans ha (Q.le_add_of_nonneg_right he))
    · exact absurd (by unfold Q.Le; decide) hb
  · rw [if_neg ha]; by_cases hb : Q.Le c 2
    · rw [if_pos hb]; exact abs_sub_self_le he
    · rw [if_neg hb]
      exact abs_sub_le_of (Q.le_trans (Q.le_of_not_le' hb) (Q.le_add_of_nonneg_right he)) h2

/-! ## Real points of `[1, 2]` -/

theorem R.reading_bounds {t : R} (h1 : R.Le (R.ofQ 1) t) (h2 : R.Le t (R.ofQ 2)) (n : Nat) :
    Q.Le 1 (t.seq n + (invSucc n + invSucc n)) ∧ Q.Le (t.seq n) (2 + (invSucc n + invSucc n)) :=
  ⟨h1 n, h2 n⟩

theorem R.abs_le_two_of {t : R} (h1 : R.Le (R.ofQ 1) t) (h2 : R.Le t (R.ofQ 2)) :
    R.Le (R.abs t) (R.ofQ (mq 2)) := fun n => by
  obtain ⟨a, b⟩ := R.reading_bounds h1 h2 n
  change Q.Le (Q.abs (t.seq n)) ((2 : Q) + (invSucc n + invSucc n))
  refine Q.abs_le_of_two b (Q.le_trans (show Q.Le 0 (1 + 2) by unfold Q.Le; decide)
    (Q.le_trans (Q.add_le_add a (Q.le_refl 2)) (Q.le_of_eqv ?_)))
  unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

/-- A real point of `[1, 2]` is within `3/(n+1)` of a rational point of `[1, 2]`. -/
theorem R.near12 {t : R} (h1 : R.Le (R.ofQ 1) t) (h2 : R.Le t (R.ofQ 2)) (n : Nat) :
    R.Le (R.abs (t + -R.ofQ (Q.clamp12 (t.seq n))))
      (R.ofQ (invSucc n + (invSucc n + invSucc n))) := by
  obtain ⟨a, b⟩ := R.reading_bounds h1 h2 n
  have c := Q.clamp12_close (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)) a b
  refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [t]
    (e1 := .add (.var 0) (.neg (.const (Q.clamp12 (t.seq n)))))
    (e2 := .add (.add (.var 0) (.neg (.const (t.seq n))))
      (.const (t.seq n + -Q.clamp12 (t.seq n)))) fun v => by qring)) ?_
  refine R.le_trans (R.abs_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add (R.abs_sub_reading t n)
    (R.abs_ofQ_le (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) c))) ?_)
  exact RE.eqv [] (e1 := .add (.const _) (.const _)) (e2 := .const _) fun v => Q.eqv_refl _

/-- **`sin t ≥ 1/3` at real points of `[1, 2]`.** -/
theorem R.sin_ge_third_real {t : R} (h1 : R.Le (R.ofQ 1) t) (h2 : R.Le t (R.ofQ 2)) :
    R.Le (R.ofQ qthird) (R.sin t) :=
  R.le_of_le_add_small (c := 3 * Cbd (2 + 2)) fun n => by
    have hp1 := Q.clamp12_ge (t.seq n)
    have hp2 := Q.clamp12_le (t.seq n)
    have L := R.sin_lip (M := 2) (by decide) (x := R.ofQ (Q.clamp12 (t.seq n)))
      (R.abs_ofQ_le (abs_le_two (Q.le_trans (by unfold Q.Le; decide) hp1) hp2))
      (R.abs_le_two_of h1 h2)
    refine R.le_trans (R.sin_ge_third hp1 hp2) (R.le_trans (R.ge_of_abs_add' L)
      (R.add_le_add (R.le_refl _) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
        (R.near12 h1 h2 n)) (R.le_of_eqv ?_))))
    exact RE.eqv [] (e1 := .mul (.const (ofInt (Cbd (2 + 2) : Int)))
        (.const (invSucc n + (invSucc n + invSucc n))))
      (e2 := .const (ofInt ((3 * Cbd (2 + 2) : Nat) : Int) * invSucc n)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

/-! ## `sin (π/2) = 1` -/

/-- `s² = 1` and `s ≥ 1/3` give `s = 1`: `(4/3)|s − 1| ≤ |s + 1||s − 1| = |s² − 1| = 0`. -/
theorem R.eqv_one_of_sq {s : R} (h : R.Eqv (s * s) (R.ofQ 1)) (hs : R.Le (R.ofQ qthird) s) :
    R.Eqv s (R.ofQ 1) := by
  have h43 : R.Le (R.ofQ ⟨4, 3, by decide⟩) (R.abs (s + R.ofQ 1)) :=
    R.le_trans (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const ⟨4, 3, by decide⟩)
      (e2 := .add (.const qthird) (.const 1)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv qthird; decide)
      (R.add_le_add hs (R.le_refl _))) (R.le_abs_self' _)
  have p := R.mul_le_mul_nonneg h43 (R.abs_nonneg (s + -R.ofQ 1))
  have z : R.Eqv (R.abs (s + R.ofQ 1) * R.abs (s + -R.ofQ 1)) (R.ofQ 0) :=
    R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.eqv_trans (R.abs_respects
      (R.eqv_trans (RE.eqv [s] (e1 := .mul (.add (.var 0) (.const 1))
        (.add (.var 0) (.neg (.const 1))))
        (e2 := .add (.mul (.var 0) (.var 0)) (.neg (.const 1))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
            mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; iring)
        (R.eqv_trans (R.add_respects h (R.eqv_refl _)) (R.sub_self_eqv _))))
      (RE.eqv [] (e1 := .abs (.const 0)) (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide))
  have q := R.mul_le_mul_ofQ (q := ⟨3, 4, by decide⟩) (by unfold Q.Le; decide)
    (R.le_of_le_of_eqv p z)
  have a0 : R.Le (R.abs (s + -R.ofQ 1)) (R.ofQ 0) :=
    R.le_of_eqv_of_le (RE.eqv [s + -R.ofQ 1] (e1 := .abs (.var 0))
      (e2 := .mul (.const ⟨3, 4, by decide⟩) (.mul (.const ⟨4, 3, by decide⟩) (.abs (.var 0))))
      fun v => by qring) (R.le_of_le_of_eqv q (RE.eqv []
        (e1 := .mul (.const ⟨3, 4, by decide⟩) (.const 0)) (e2 := .const 0) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; decide))
  exact R.eqv_trans (RE.eqv [s] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.const 1)))
    (.const 1)) fun v => by qring) (R.eqv_trans (R.add_respects (R.eqv_zero_of_abs_le a0)
      (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const 0) (.const 1)) (e2 := .const 1) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide))

/-- **`sin (π/2) = 1`.** -/
theorem R.sin_piHalf : R.Eqv (R.sin R.piHalf) (R.ofQ 1) := by
  have cc : R.Eqv (R.cos R.piHalf * R.cos R.piHalf) (R.ofQ 0) :=
    R.eqv_trans (R.mul_respects R.cos_piHalf R.cos_piHalf) (RE.eqv []
      (e1 := .mul (.const 0) (.const 0)) (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide)
  refine R.eqv_one_of_sq ?_ (R.sin_ge_third_real R.one_le_piHalf R.piHalf_le_two)
  refine R.eqv_trans (RE.eqv [R.sin R.piHalf * R.sin R.piHalf] (e1 := .var 0)
    (e2 := .add (.var 0) (.const 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring) ?_
  exact R.eqv_trans (R.add_respects (R.eqv_refl _) (R.eqv_symm cc)) (R.pyth _)

/-! ## The slope of `cos` at real points -/

/-- **The identity has derivative `1`.** -/
theorem R.HasDerivOnR.id (M : Nat) (ω : Nat → Nat) :
    R.HasDerivOnR (fun t => t) (fun _ => R.ofQ 1) M ω := fun k t h _ _ _ =>
  R.rem_zero_le (RE.eqv [t, h] (e1 := .add (.add (.add (.var 0) (.var 1)) (.neg (.var 0)))
    (.neg (.mul (.const 1) (.var 1)))) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring) k

theorem R.neg_le_neg {a b : R} (h : R.Le a b) : R.Le (-b) (-a) :=
  R.le_of_eqv_of_le (RE.eqv [a, b] (e1 := .neg (.var 1))
    (e2 := .add (.add (.neg (.var 0)) (.neg (.var 1))) (.var 0)) fun v => by qring)
    (R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) h) (RE.eqv [a, b]
      (e1 := .add (.add (.neg (.var 0)) (.neg (.var 1))) (.var 1)) (e2 := .neg (.var 0))
      fun v => by qring))

/-- `|u| ≤ B` from `u ≤ B` and `−u ≤ B`. -/
theorem R.abs_le_of_both {u B : R} (h1 : R.Le u B) (h2 : R.Le (-u) B) : R.Le (R.abs u) B :=
  fun n => Q.abs_le_of_two (h1 n) (Q.nonneg_add_of_neg_le (h2 n))

/-- The bound `S` on `sin`, and the constants `c = (S + 1/3)/2`, `g = (S − 1/3)/2`. -/
def slS : Q := ofInt (Cbd (2 + 2) : Int)
def slC : Q := (slS + qthird) * qhalf
def slG : Q := (slS + -qthird) * qhalf

/-- **The slope at real points**: `cos y + (y − x)/3 ≤ cos x` for `1 ≤ x ≤ y ≤ 2`. -/
theorem R.cos_slope_real {x y : R} (hx1 : R.Le (R.ofQ 1) x) (hxy : R.Le x y)
    (hy2 : R.Le y (R.ofQ 2)) :
    R.Le (R.cos y + R.ofQ qthird * (y + -x)) (R.cos x) := by
  have hx2 : R.Le x (R.ofQ 2) := R.le_trans hxy hy2
  have hy1 : R.Le (R.ofQ 1) y := R.le_trans hx1 hxy
  have hF := R.HasDerivOnR.add (R.cos_hasDerivR 2)
    (R.HasDerivOnR.const_mul (R.ofQ slC) (R.HasDerivOnR.id 2 (fun _ => 0)))
  have hG := R.HasDerivOnR.const_mul (R.ofQ slG) (R.HasDerivOnR.id 2 (fun _ => 0))
  have hFG : ∀ t, R.Le (R.abs t) (R.ofQ (mq 2)) → R.Le x t →
      R.Le (R.abs ((fun t => -R.sin t + R.ofQ slC * R.ofQ 1) t)) (R.ofQ slG * R.ofQ 1) := by
    intro t ht hxt
    have t1 := R.le_trans hx1 hxt
    have t2 : R.Le t (R.ofQ 2) := R.le_trans (R.le_abs_self' t) ht
    have lo := R.sin_ge_third_real t1 t2
    have hi : R.Le (R.sin t) (R.ofQ slS) :=
      R.le_trans (R.le_abs_self' _) (R.ofSeries_abs_le bdd_sin ht)
    refine R.abs_le_of_both (R.le_trans (R.add_le_add (R.neg_le_neg lo) (R.le_refl _))
      (R.le_of_eqv ?_)) (R.le_trans (R.le_of_eqv (RE.eqv [R.sin t]
        (e1 := .neg (.add (.neg (.var 0)) (.mul (.const slC) (.const 1))))
        (e2 := .add (.var 0) (.neg (.mul (.const slC) (.const 1)))) fun v => by qring))
        (R.le_trans (R.add_le_add hi (R.le_refl _)) (R.le_of_eqv ?_)))
    · exact RE.eqv [] (e1 := .add (.neg (.const qthird)) (.mul (.const slC) (.const 1)))
        (e2 := .mul (.const slG) (.const 1)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv slC slG qthird qhalf; simp only [add_num, add_den,
          neg_num, neg_den, mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; iring
    · exact RE.eqv [] (e1 := .add (.const slS) (.neg (.mul (.const slC) (.const 1))))
        (e2 := .mul (.const slG) (.const 1)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv slC slG qthird qhalf; simp only [add_num, add_den,
          neg_num, neg_den, mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; iring
  have c := R.mean_value_cmp (F := fun t => R.cos t + R.ofQ slC * t)
    (F' := fun t => -R.sin t + R.ofQ slC * R.ofQ 1) (G := fun t => R.ofQ slG * t)
    (G' := fun _ => R.ofQ slG * R.ofQ 1) hF hG
    (fun h => R.add_respects (R.cos_respects h) (R.mul_respects (R.eqv_refl _) h))
    (fun h => R.mul_respects (R.eqv_refl _) h) hFG (by decide)
    (R.abs_le_two_of hx1 hx2) (R.abs_le_two_of hy1 hy2) hxy
  refine R.le_of_eqv_of_le ?_ (R.le_trans (R.add_le_add (R.le_trans (R.le_abs_self' _) c)
    (R.le_refl (R.cos x + -(R.ofQ slG * y + -(R.ofQ slG * x))))) (R.le_of_eqv ?_))
  · exact RE.eqv [R.cos y, R.cos x, y, x]
      (e1 := .add (.var 0) (.mul (.const qthird) (.add (.var 2) (.neg (.var 3)))))
      (e2 := .add (.add (.add (.var 0) (.mul (.const slC) (.var 2)))
          (.neg (.add (.var 1) (.mul (.const slC) (.var 3)))))
        (.add (.var 1) (.neg (.add (.mul (.const slG) (.var 2))
          (.neg (.mul (.const slG) (.var 3))))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv slC slG qthird qhalf; simp only [add_num, add_den,
        neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; iring
  · exact RE.eqv [R.cos x, R.ofQ slG * y, R.ofQ slG * x]
      (e1 := .add (.add (.var 1) (.neg (.var 2))) (.add (.var 0) (.neg (.add (.var 1)
        (.neg (.var 2)))))) (e2 := .var 0) fun v => by qring

/-! ## Uniqueness -/

/-- **`cos u = cos v` on `[1, 2]` gives `u ≤ v`**, reading by reading. -/
theorem R.le_of_cos_eqv {u v : R} (hu2 : R.Le u (R.ofQ 2)) (hv1 : R.Le (R.ofQ 1) v)
    (hc : R.Eqv (R.cos u) (R.cos v)) : R.Le u v := fun n => by
  cases (inferInstance : Decidable (Q.Le (u.seq n) (v.seq n + (invSucc n + invSucc n)))) with
  | isTrue h => exact h
  | isFalse h =>
    exfalso
    have hlt := Q.le_of_not_le' h
    have a1 : R.Le v (R.ofQ (v.seq n + invSucc n)) :=
      R.le_of_le_of_eqv (R.le_of_abs_add (R.abs_sub_reading v n)) (RE.eqv []
        (e1 := .add (.const _) (.const _)) (e2 := .const _) fun _ => Q.eqv_refl _)
    have a2 : R.Le (R.ofQ (u.seq n + -invSucc n)) u := by
      have g := R.ge_of_abs_add (R.abs_sub_reading u n)
      refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (u.seq n + -invSucc n))
        (e2 := .add (.const (u.seq n)) (.neg (.const (invSucc n)))) fun _ => Q.eqv_refl _)
        (R.le_of_le_of_eqv (R.add_le_add g (R.le_refl _)) (RE.eqv [u]
          (e1 := .add (.add (.var 0) (.const (invSucc n))) (.neg (.const (invSucc n))))
          (e2 := .var 0) fun v => by qring))
    have mid : Q.Le (v.seq n + invSucc n) (u.seq n + -invSucc n) :=
      Q.le_trans (Q.le_of_eqv (show Q.Eqv (v.seq n + invSucc n)
        ((v.seq n + (invSucc n + invSucc n)) + -invSucc n) by
          unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring))
        (Q.add_le_add hlt (Q.le_refl _))
    have hvu : R.Le v u := R.le_trans a1 (R.le_trans (R.ofQ_le mid) a2)
    have sl := R.cos_slope_real hv1 hvu hu2
    -- `(u − v)/3 ≤ cos v − cos u = 0`
    have k : R.Le (R.ofQ qthird * (u + -v)) (R.ofQ 0) :=
      R.le_of_eqv_of_le (RE.eqv [R.cos u, R.ofQ qthird * (u + -v)] (e1 := .var 1)
        (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) fun v => by qring)
        (R.le_of_le_of_eqv (R.add_le_add sl (R.le_refl _)) (R.eqv_trans (R.add_respects
          (R.eqv_symm hc) (R.eqv_refl _)) (R.sub_self_eqv _)))
    have k3 : R.Le (u + -v) (R.ofQ 0) :=
      R.le_of_eqv_of_le (RE.eqv [u + -v] (e1 := .var 0)
        (e2 := .mul (.const 3) (.mul (.const qthird) (.var 0))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv qthird; simp only [mul_num, mul_den, Int.natCast_mul,
            show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]; iring)
        (R.le_of_le_of_eqv (R.mul_le_mul_ofQ (by unfold Q.Le; decide) k) (RE.eqv []
          (e1 := .mul (.const 3) (.const 0)) (e2 := .const 0) fun v => by
            simp only [RE.ev]; unfold Q.Eqv; decide))
    have huv : R.Le u v := R.le_of_eqv_of_le (RE.eqv [u, v] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring)
      (R.le_of_le_of_eqv (R.add_le_add k3 (R.le_refl v)) (RE.eqv [v]
        (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
          simp only [RE.ev]; exact Q.zero_add_eqv _))
    have r := R.ofQ_le_reflect (R.le_trans a2 (R.le_trans huv a1))
    exact h (Q.le_trans (Q.le_of_eqv (show Q.Eqv (u.seq n) ((u.seq n + -invSucc n) + invSucc n) by
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring))
      (Q.le_trans (Q.add_le_add r (Q.le_refl _)) (Q.le_of_eqv (by
        unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring))))

/-- **`π/2` is the only zero of `cos` in `[1, 2]`.** -/
theorem R.cos_zero_unique {w : R} (h1 : R.Le (R.ofQ 1) w) (h2 : R.Le w (R.ofQ 2))
    (hc : R.Eqv (R.cos w) (R.ofQ 0)) : R.Eqv w R.piHalf :=
  R.le_antisymm (R.le_of_cos_eqv h2 R.one_le_piHalf (R.eqv_trans hc (R.eqv_symm R.cos_piHalf)))
    (R.le_of_cos_eqv R.piHalf_le_two h1 (R.eqv_trans R.cos_piHalf (R.eqv_symm hc)))

end TDLean.Constructive
