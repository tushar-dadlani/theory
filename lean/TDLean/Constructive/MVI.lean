/-
  TDLean.Constructive.MVI -- the mean value inequality.

  If `F' = G` on `[−M, M]` (Bishop's derivative at real points, the modulus `ω` as data),
  `F` respects equality, and `|G| ≤ B` there, then for `|x|, |y| ≤ M`

      |F y − F x| ≤ B |y − x|.

  No mean value point is needed (constructively there is none to find). For each `k`, cut
  `[x, y]` into `n = N + 1` equal steps `h = (y − x)/n` with `N = 2M(ω k + 1) + 1`, so that
  `|h| ≤ 1/(ω k + 1)`; the points `pᵢ = x + (i/n)(y − x)` stay in `[−M, M]` (each is
  `(1 − i/n) x + (i/n) y`); the derivative bound at each step telescopes to
  `|F(pᵢ) − F x| ≤ i (B + 1/(k+1)) |h|`, hence `|F y − F x| ≤ (B + 1/(k+1)) |y − x|`, and `k` is
  free. Corollaries: a zero derivative gives a constant, and `sin`, `cos` are Lipschitz.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.TrigDeriv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## The partition points -/

/-- The `i`-th of `N + 1` equal steps from `x` to `y`: `x + (i/(N+1)) (y − x)`. -/
def R.mvPt (x y : R) (N i : Nat) : R := x + R.ofQ (ofInt (i : Int) * invSucc N) * (y + -x)

/-- The step `(y − x)/(N+1)`. -/
def R.mvStep (x y : R) (N : Nat) : R := R.ofQ (invSucc N) * (y + -x)

theorem R.mvPt_zero (x y : R) (N : Nat) : R.Eqv (R.mvPt x y N 0) x :=
  RE.eqv [x, y] (e1 := .add (.var 0) (.mul (.const (ofInt ((0 : Nat) : Int) * invSucc N))
      (.add (.var 1) (.neg (.var 0))))) (e2 := .var 0) fun v => by
    simp only [RE.ev]
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, ofInt,
      invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem R.mvPt_last (x y : R) (N : Nat) : R.Eqv (R.mvPt x y N (N + 1)) y :=
  RE.eqv [x, y] (e1 := .add (.var 0) (.mul (.const (ofInt ((N + 1 : Nat) : Int) * invSucc N))
      (.add (.var 1) (.neg (.var 0))))) (e2 := .var 1) fun v => by
    simp only [RE.ev]
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, ofInt,
      invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem R.mvPt_succ (x y : R) (N i : Nat) :
    R.Eqv (R.mvPt x y N (i + 1)) (R.mvPt x y N i + R.mvStep x y N) :=
  RE.eqv [x, y] (e1 := .add (.var 0) (.mul (.const (ofInt ((i + 1 : Nat) : Int) * invSucc N))
      (.add (.var 1) (.neg (.var 0)))))
    (e2 := .add (.add (.var 0) (.mul (.const (ofInt ((i : Nat) : Int) * invSucc N))
      (.add (.var 1) (.neg (.var 0))))) (.mul (.const (invSucc N)) (.add (.var 1) (.neg (.var 0)))))
    fun v => by
    simp only [RE.ev]
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, ofInt,
      invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

/-! ## The points stay in `[−M, M]` -/

/-- `|c x| ≤ c M` for a nonnegative rational `c` and `|x| ≤ M`. -/
theorem R.abs_ofQ_mul_le {c : Q} (hc : Q.Le 0 c) {x : R} {M : Q}
    (hx : R.Le (R.abs x) (R.ofQ M)) :
    R.Le (R.abs (R.ofQ c * x)) (R.ofQ c * R.ofQ M) :=
  R.le_trans (R.abs_mul_le_of hc (R.abs_ofQ_le (Q.le_of_eqv (Q.abs_of_nonneg hc))))
    (R.mul_le_mul_ofQ hc hx)

theorem ofInt_mul_invSucc_nonneg (i N : Nat) : Q.Le 0 (ofInt (i : Int) * invSucc N) :=
  Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)

/-- **Convexity**: `pᵢ = (d/n) x + (i/n) y` with `i + d = n`, so `|pᵢ| ≤ M`. -/
theorem R.mvPt_bound {x y : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    (hy : R.Le (R.abs y) (R.ofQ (mq M))) {N i : Nat} (hi : i ≤ N + 1) :
    R.Le (R.abs (R.mvPt x y N i)) (R.ofQ (mq M)) := by
  obtain ⟨d, hd⟩ : ∃ d, d = N + 1 - i := ⟨_, rfl⟩
  have hd' : ((d : Nat) : Int) = (N : Int) + 1 - (i : Int) := by omega
  have e : R.Eqv (R.mvPt x y N i)
      (R.ofQ (ofInt (d : Int) * invSucc N) * x + R.ofQ (ofInt (i : Int) * invSucc N) * y) :=
    RE.eqv [x, y] (e1 := .add (.var 0) (.mul (.const (ofInt ((i : Nat) : Int) * invSucc N))
        (.add (.var 1) (.neg (.var 0)))))
      (e2 := .add (.mul (.const (ofInt ((d : Nat) : Int) * invSucc N)) (.var 0))
        (.mul (.const (ofInt ((i : Nat) : Int) * invSucc N)) (.var 1))) fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, ofInt,
        invSucc, Int.natCast_mul]; push_cast; rw [hd']; iring
  have e2 : R.Eqv (R.ofQ (ofInt (d : Int) * invSucc N) * R.ofQ (mq M) +
      R.ofQ (ofInt (i : Int) * invSucc N) * R.ofQ (mq M)) (R.ofQ (mq M)) :=
    RE.eqv [] (e1 := .add (.mul (.const (ofInt ((d : Nat) : Int) * invSucc N)) (.const (mq M)))
        (.mul (.const (ofInt ((i : Nat) : Int) * invSucc N)) (.const (mq M))))
      (e2 := .const (mq M)) fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; push_cast; rw [hd']; iring
  exact R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _)
    (R.le_of_le_of_eqv (R.add_le_add (R.abs_ofQ_mul_le (ofInt_mul_invSucc_nonneg _ _) hx)
      (R.abs_ofQ_mul_le (ofInt_mul_invSucc_nonneg _ _) hy)) e2))

/-! ## The step is small -/

/-- The number of steps, less one: `N = 2M(ω k + 1) + 1`. -/
def mvN (M : Nat) (ω : Nat → Nat) (k : Nat) : Nat := 2 * M * (ω k + 1) + 1

theorem R.abs_sub_le_two {x y : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    (hy : R.Le (R.abs y) (R.ofQ (mq M))) : R.Le (R.abs (y + -x)) (R.ofQ (mq (2 * M))) :=
  R.le_trans (R.abs_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add hy
    (R.le_of_eqv_of_le (R.abs_neg_eqv x) hx))
    (RE.eqv [] (e1 := .add (.const (mq M)) (.const (mq M))) (e2 := .const (mq (2 * M)))
      fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)))

theorem R.mvStep_small {x y : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    (hy : R.Le (R.abs y) (R.ofQ (mq M))) (ω : Nat → Nat) (k : Nat) :
    R.Le (R.abs (R.mvStep x y (mvN M ω k))) (R.ofQ (invSucc (ω k))) :=
  R.le_trans (R.abs_ofQ_mul_le (invSucc_nonneg _) (R.abs_sub_le_two hx hy))
    (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (invSucc (mvN M ω k))) (.const (mq (2 * M))))
      (e2 := .const (ofInt ((2 * M : Nat) : Int) * invSucc (mvN M ω k))) fun v => by
        simp only [RE.ev]; exact Q.mul_comm _ _))
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ_of_le (Nat.le_succ _)))))

theorem R.mvStep_le {x y : R} {M : Nat} (hM : 1 ≤ M) (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    (hy : R.Le (R.abs y) (R.ofQ (mq M))) (ω : Nat → Nat) (k : Nat) :
    R.Le (R.abs (R.mvStep x y (mvN M ω k))) (R.ofQ (mq M)) :=
  R.le_trans (R.mvStep_small hx hy ω k)
    (R.ofQ_le (Q.le_trans (invSucc_le_one _) (ofInt_le (Int.ofNat_le.2 hM))))

/-! ## Telescoping -/

theorem abs_self_sub_eqv (a X : Q) : Q.Eqv (Q.abs (a + -a)) (ofInt ((0 : Nat) : Int) * X) := by
  refine Q.eqv_trans (Q.abs_respects (show Q.Eqv (a + -a) 0 by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)) ?_
  unfold Q.Eqv
  change ((0 : Int).natAbs : Int) * _ = (0 : Int) * X.num * _
  simp only [Int.natAbs_zero, Int.natCast_zero, Int.zero_mul]

/-- **The telescoped estimate**: `|F(pᵢ) − F x| ≤ i (B + 1/(k+1)) |h|`. -/
theorem R.mv_steps {F G : R → R} {M : Nat} {ω : Nat → Nat} {B : Q}
    (hD : R.HasDerivOnR F G M ω) (hF : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v))
    (hG : ∀ z, R.Le (R.abs z) (R.ofQ (mq M)) → R.Le (R.abs (G z)) (R.ofQ B)) (hB : Q.Le 0 B)
    (hM : 1 ≤ M) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    (hy : R.Le (R.abs y) (R.ofQ (mq M))) (k : Nat) : ∀ i, i ≤ mvN M ω k + 1 →
    R.Le (R.abs (F (R.mvPt x y (mvN M ω k) i) + -F x))
      (R.ofQ (ofInt (i : Int)) * ((R.ofQ B + R.ofQ (invSucc k)) *
        R.abs (R.mvStep x y (mvN M ω k))))
  | 0, _ => R.le_of_eqv_of_le (R.abs_respects (R.add_respects (hF (R.mvPt_zero x y _))
      (R.eqv_refl _))) (R.le_of_eqv (RE.eqv [F x, R.mvStep x y (mvN M ω k)]
        (e1 := .abs (.add (.var 0) (.neg (.var 0))))
        (e2 := .mul (.const (ofInt ((0 : Nat) : Int))) (.mul (.add (.const B)
          (.const (invSucc k))) (.abs (.var 1)))) fun v => by
        simp only [RE.ev]; exact abs_self_sub_eqv _ _))
  | i + 1, hi => by
    have hpi := R.mvPt_bound hx hy (N := mvN M ω k) (i := i) (by omega)
    have D := hD k (R.mvPt x y (mvN M ω k) i) (R.mvStep x y (mvN M ω k)) hpi
      (R.mvStep_le hM hx hy ω k) (R.mvStep_small hx hy ω k)
    have Gh := R.abs_mul_le_of (v := R.mvStep x y (mvN M ω k)) hB (hG _ hpi)
    have P := R.mv_steps hD hF hG hB hM hx hy k i (by omega)
    have e : R.Eqv (F (R.mvPt x y (mvN M ω k) (i + 1)) + -F x)
        ((F (R.mvPt x y (mvN M ω k) i + R.mvStep x y (mvN M ω k)) +
            -F (R.mvPt x y (mvN M ω k) i) +
            -(G (R.mvPt x y (mvN M ω k) i) * R.mvStep x y (mvN M ω k))) +
          (G (R.mvPt x y (mvN M ω k) i) * R.mvStep x y (mvN M ω k) +
            (F (R.mvPt x y (mvN M ω k) i) + -F x))) :=
      R.eqv_trans (R.add_respects (hF (R.mvPt_succ x y _ i)) (R.eqv_refl _))
        (RE.eqv [F (R.mvPt x y (mvN M ω k) i + R.mvStep x y (mvN M ω k)),
            F (R.mvPt x y (mvN M ω k) i),
            G (R.mvPt x y (mvN M ω k) i) * R.mvStep x y (mvN M ω k), F x]
          (e1 := .add (.var 0) (.neg (.var 3)))
          (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2)))
            (.add (.var 2) (.add (.var 1) (.neg (.var 3))))) fun v => by
          simp only [RE.ev]
          unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring)
    have col : R.Eqv (R.ofQ (invSucc k) * R.abs (R.mvStep x y (mvN M ω k)) +
        (R.ofQ B * R.abs (R.mvStep x y (mvN M ω k)) + R.ofQ (ofInt (i : Int)) *
          ((R.ofQ B + R.ofQ (invSucc k)) * R.abs (R.mvStep x y (mvN M ω k)))))
        (R.ofQ (ofInt ((i + 1 : Nat) : Int)) * ((R.ofQ B + R.ofQ (invSucc k)) *
          R.abs (R.mvStep x y (mvN M ω k)))) :=
      RE.eqv [R.mvStep x y (mvN M ω k)]
        (e1 := .add (.mul (.const (invSucc k)) (.abs (.var 0)))
          (.add (.mul (.const B) (.abs (.var 0))) (.mul (.const (ofInt ((i : Nat) : Int)))
            (.mul (.add (.const B) (.const (invSucc k))) (.abs (.var 0))))))
        (e2 := .mul (.const (ofInt ((i + 1 : Nat) : Int)))
          (.mul (.add (.const B) (.const (invSucc k))) (.abs (.var 0)))) fun v => by
        simp only [RE.ev]
        generalize Q.abs (v 0) = A
        unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc,
          Int.natCast_mul]; first | iring | (push_cast; iring)
    exact R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _)
      (R.le_trans (R.add_le_add D (R.le_trans (R.abs_add_le _ _) (R.add_le_add Gh P)))
        (R.le_of_eqv col)))

/-! ## The mean value inequality -/

/-- **The mean value inequality**: `F' = G` on `[−M, M]` (`1 ≤ M`), `F` respecting equality,
  `|G| ≤ B` there: `|F y − F x| ≤ B |y − x|` for `|x|, |y| ≤ M`. -/
theorem R.mean_value_le {F G : R → R} {M : Nat} {ω : Nat → Nat} {B : Q}
    (hD : R.HasDerivOnR F G M ω) (hF : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v))
    (hG : ∀ z, R.Le (R.abs z) (R.ofQ (mq M)) → R.Le (R.abs (G z)) (R.ofQ B)) (hB : Q.Le 0 B)
    (hM : 1 ≤ M) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    (hy : R.Le (R.abs y) (R.ofQ (mq M))) :
    R.Le (R.abs (F y + -F x)) (R.ofQ B * R.abs (y + -x)) :=
  R.le_of_le_add_small (c := 2 * M) fun k => by
    have S := R.mv_steps hD hF hG hB hM hx hy k (mvN M ω k + 1) (Nat.le_refl _)
    have e1 := R.abs_respects (R.add_respects (hF (R.mvPt_last x y (mvN M ω k)))
      (R.eqv_refl (-F x)))
    have e2 : R.Eqv (R.ofQ (ofInt ((mvN M ω k + 1 : Nat) : Int)) *
        ((R.ofQ B + R.ofQ (invSucc k)) * R.abs (R.mvStep x y (mvN M ω k))))
        (R.ofQ B * R.abs (y + -x) + R.ofQ (invSucc k) * R.abs (y + -x)) :=
      RE.eqv [x, y]
        (e1 := .mul (.const (ofInt ((mvN M ω k + 1 : Nat) : Int)))
          (.mul (.add (.const B) (.const (invSucc k)))
            (.abs (.mul (.const (invSucc (mvN M ω k))) (.add (.var 1) (.neg (.var 0)))))))
        (e2 := .add (.mul (.const B) (.abs (.add (.var 1) (.neg (.var 0)))))
          (.mul (.const (invSucc k)) (.abs (.add (.var 1) (.neg (.var 0)))))) fun v => by
        simp only [RE.ev]
        refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (Q.mul_respects (Q.eqv_refl _)
          (Q.eqv_trans (abs_mul _ _) (Q.mul_respects (Q.abs_of_nonneg (invSucc_nonneg _))
            (Q.eqv_refl _))))) ?_
        generalize Q.abs (v 1 + -v 0) = A
        unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc,
          Int.natCast_mul]; first | iring | (push_cast; iring)
    have e3 : R.Le (R.ofQ (invSucc k) * R.abs (y + -x))
        (R.ofQ (ofInt ((2 * M : Nat) : Int) * invSucc k)) :=
      R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg _) (R.abs_sub_le_two hx hy))
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc k)) (.const (mq (2 * M))))
          (e2 := .const (ofInt ((2 * M : Nat) : Int) * invSucc k)) fun v => by
          simp only [RE.ev]; exact Q.mul_comm _ _))
    exact R.le_of_eqv_of_le (R.eqv_symm e1)
      (R.le_trans S (R.le_of_eqv_of_le e2 (R.add_le_add (R.le_refl _) e3)))

/-! ## Corollaries -/

theorem R.eqv_zero_of_abs_le {z : R} (h : R.Le (R.abs z) (R.ofQ 0)) : R.Eqv z (R.ofQ 0) :=
  fun n => Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv (z.seq n) (z.seq n + -0) by
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring))
    (Q.le_of_le_of_eqv (h n) (Q.zero_add_eqv _))

/-- **A zero derivative gives a constant**: `F' = 0` on `[−M, M]` gives `F y = F x`. -/
theorem R.const_of_deriv_zero {F : R → R} {M : Nat} {ω : Nat → Nat}
    (hD : R.HasDerivOnR F (fun _ => R.ofQ 0) M ω)
    (hF : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v)) (hM : 1 ≤ M) {x y : R}
    (hx : R.Le (R.abs x) (R.ofQ (mq M))) (hy : R.Le (R.abs y) (R.ofQ (mq M))) :
    R.Eqv (F y) (F x) := by
  have m := R.mean_value_le hD hF (B := 0)
    (fun _ _ => R.abs_ofQ_le (by unfold Q.Le; decide)) (Q.le_refl 0) hM hx hy
  have z := R.eqv_zero_of_abs_le (R.le_of_le_of_eqv m (RE.eqv [y + -x]
    (e1 := .mul (.const 0) (.abs (.var 0))) (e2 := .const 0) fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl, Int.zero_mul]))
  refine R.eqv_trans (RE.eqv [F y, F x] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by
      simp only [RE.ev]
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring)
    (R.eqv_trans (R.add_respects z (R.eqv_refl _)) (RE.eqv [F x]
      (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
        simp only [RE.ev]; exact Q.zero_add_eqv _))

/-- **`sin` is Lipschitz** on `[−M, M]`: `|sin y − sin x| ≤ C |y − x|`, `C = Cbd (M+2)`. -/
theorem R.sin_lip {M : Nat} (hM : 1 ≤ M) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    (hy : R.Le (R.abs y) (R.ofQ (mq M))) :
    R.Le (R.abs (R.sin y + -R.sin x)) (R.ofQ (ofInt (Cbd (M + 2) : Int)) * R.abs (y + -x)) :=
  R.mean_value_le (R.sin_hasDerivR M) R.sin_respects
    (fun _ hz => R.ofSeries_abs_le bdd_cos hz) (ofInt_nonneg _) hM hx hy

/-- **`cos` is Lipschitz** on `[−M, M]`. -/
theorem R.cos_lip {M : Nat} (hM : 1 ≤ M) {x y : R} (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    (hy : R.Le (R.abs y) (R.ofQ (mq M))) :
    R.Le (R.abs (R.cos y + -R.cos x)) (R.ofQ (ofInt (Cbd (M + 2) : Int)) * R.abs (y + -x)) :=
  R.mean_value_le (R.cos_hasDerivR M) R.cos_respects
    (fun _ hz => R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.ofSeries_abs_le bdd_sin hz))
    (ofInt_nonneg _) hM hx hy

end TDLean.Constructive
