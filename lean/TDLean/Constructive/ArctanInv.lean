/-
  TDLean.Constructive.ArctanInv -- `arctan (tan y) = y` for `cos y > 0`, `|y| ≤ 2`.

  * `R.le_of_le_imp`: if `y ≤ x` forces `x ≤ y`, then `x ≤ y` — readings are compared
    (decidably), and a gap would give `y ≤ x` with room to spare.
  * `cos x ≥ 0` and `|x| ≤ 2` give `|x| ≤ π/2`; `π/2 ≤ 8/5` (`cos (8/5) < 0`).
  * **`|arctan t| ≤ π/2`**: along small steps from `0`, each value stays within `2`, where
    `cos (arctan) ≥ 0` brings it back under `π/2`.
  * `sin e = 0`, `|e| ≤ 2` give `e = 0` (`|sin q| ≥ |q|/3` on `[−2, 2]`); `sin d = 0`,
    `cos d ≥ 0`, `|d| ≤ 4` give `d = 0` (halve: `sin (d/2) cos (d/2) = 0`, `|cos (d/2)| ≥ 1/2`).
  * **`arctan (tan y) = y`**: `d = arctan (tan y) − y` has `sin d = 0`, `cos d ≥ 0`, `|d| ≤ 4`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.ComplexLog
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## Comparing through readings -/

/-- **If `y ≤ x` forces `x ≤ y`, then `x ≤ y`.** -/
theorem R.le_of_le_imp {x y : R} (h : R.Le y x → R.Le x y) : R.Le x y := fun n => by
  cases (inferInstance : Decidable (Q.Le (x.seq n) (y.seq n + (invSucc n + invSucc n)))) with
  | isTrue hn => exact hn
  | isFalse hn =>
    exfalso
    have hlt := Q.le_of_not_le' hn
    have a1 : R.Le y (R.ofQ (y.seq n + invSucc n)) :=
      R.le_of_le_of_eqv (R.le_of_abs_add (R.abs_sub_reading y n)) (RE.eqv []
        (e1 := .add (.const _) (.const _)) (e2 := .const _) fun _ => Q.eqv_refl _)
    have a2 : R.Le (R.ofQ (x.seq n + -invSucc n)) x := by
      have g := R.ge_of_abs_add (R.abs_sub_reading x n)
      refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (x.seq n + -invSucc n))
        (e2 := .add (.const (x.seq n)) (.neg (.const (invSucc n)))) fun _ => Q.eqv_refl _)
        (R.le_of_le_of_eqv (R.add_le_add g (R.le_refl _)) (RE.eqv [x]
          (e1 := .add (.add (.var 0) (.const (invSucc n))) (.neg (.const (invSucc n))))
          (e2 := .var 0) fun v => by qring))
    have mid : Q.Le (y.seq n + invSucc n) (x.seq n + -invSucc n) :=
      Q.le_trans (Q.le_of_eqv (show Q.Eqv (y.seq n + invSucc n)
        ((y.seq n + (invSucc n + invSucc n)) + -invSucc n) by
          unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring))
        (Q.add_le_add hlt (Q.le_refl _))
    have hxy := h (R.le_trans a1 (R.le_trans (R.ofQ_le mid) a2))
    have r := R.ofQ_le_reflect (R.le_trans a2 (R.le_trans hxy a1))
    exact hn (Q.le_trans (Q.le_of_eqv (show Q.Eqv (x.seq n) ((x.seq n + -invSucc n) + invSucc n) by
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring))
      (Q.le_trans (Q.add_le_add r (Q.le_refl _)) (Q.le_of_eqv (by
        unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring))))

/-- **`cos` is decreasing on `[1, 2]`**: `cos v ≤ cos u` (with `u ≤ 2`, `1 ≤ v`) gives `u ≤ v`. -/
theorem R.le_of_cos_le {u v : R} (hu2 : R.Le u (R.ofQ 2)) (hv1 : R.Le (R.ofQ 1) v)
    (hc : R.Le (R.cos v) (R.cos u)) : R.Le u v :=
  R.le_of_le_imp fun hvu => by
    have sl := R.cos_slope_real hv1 hvu hu2
    have k : R.Le (R.ofQ qthird * (u + -v)) (R.ofQ 0) :=
      R.le_of_eqv_of_le (RE.eqv [R.cos u, R.ofQ qthird * (u + -v)] (e1 := .var 1)
        (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) fun v => by qring)
        (R.le_trans (R.add_le_add (R.le_trans sl hc) (R.le_refl _)) (R.le_of_eqv
          (R.sub_self_eqv _)))
    have k3 : R.Le (u + -v) (R.ofQ 0) :=
      R.le_of_eqv_of_le (RE.eqv [u + -v] (e1 := .var 0)
        (e2 := .mul (.const 3) (.mul (.const qthird) (.var 0))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv qthird; simp only [mul_num, mul_den, Int.natCast_mul,
            show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]; iring)
        (R.le_of_le_of_eqv (R.mul_le_mul_ofQ (by unfold Q.Le; decide) k) (RE.eqv []
          (e1 := .mul (.const 3) (.const 0)) (e2 := .const 0) fun v => by
            simp only [RE.ev]; unfold Q.Eqv; decide))
    exact R.le_of_eqv_of_le (RE.eqv [u, v] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring)
      (R.le_of_le_of_eqv (R.add_le_add k3 (R.le_refl v)) (RE.eqv [v]
        (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
          simp only [RE.ev]; exact Q.zero_add_eqv _))

def q85 : Q := ⟨8, 5, by decide⟩

/-- **`π/2 ≤ 8/5`**, from `cos (8/5) < 0`. -/
theorem R.piHalf_le_85 : R.Le R.piHalf (R.ofQ q85) :=
  R.le_of_cos_le R.piHalf_le_two (R.ofQ_le (by unfold Q.Le q85; decide))
    (R.le_trans (R.le_trans (R.ofSeries_ofQ_le cosSeries (by unfold Q.Le q85; decide) (K := 16)
      (by decide)) (R.ofQ_le (by unfold Q.Le q85; decide :
        Q.Le (cosT q85 16 + tm (mq 2) 16) 0))) (R.le_of_eqv (R.eqv_symm R.cos_piHalf)))

/-- **`cos x ≥ 0` and `x ≤ 2` give `x ≤ π/2`.** -/
theorem R.le_piHalf_of_cos {x : R} (hx : R.Le x (R.ofQ 2)) (hc : R.Le (R.ofQ 0) (R.cos x)) :
    R.Le x R.piHalf :=
  R.le_of_cos_le hx R.one_le_piHalf (R.le_trans (R.le_of_eqv R.cos_piHalf) hc)

/-- **`cos x ≥ 0` and `|x| ≤ 2` give `|x| ≤ π/2`.** -/
theorem R.abs_le_piHalf_of_cos {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq 2)))
    (hc : R.Le (R.ofQ 0) (R.cos x)) : R.Le (R.abs x) R.piHalf :=
  R.abs_le_of_both (R.le_piHalf_of_cos (R.le_trans (R.le_abs_self' _) hx) hc)
    (R.le_piHalf_of_cos (R.le_trans (R.le_abs_self' _) (R.abs_neg_mq hx))
      (R.le_of_le_of_eqv hc (R.eqv_symm (R.cos_neg x))))

/-! ## `|arctan t| ≤ π/2` -/

theorem R.piHalf_add_third_le : R.Le (R.piHalf + R.ofQ qthird) (R.ofQ (mq 2)) :=
  R.le_trans (R.add_le_add R.piHalf_le_85 (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const q85) (.const qthird)) (e2 := .const (q85 + qthird)) fun _ =>
      Q.eqv_refl _)) (R.ofQ_le (by unfold Q.Le q85 qthird; decide)))

/-- **`|arctan t| ≤ π/2`** on `[−M, M]`: steps of length `≤ 1/3` from `0`. -/
theorem R.abs_arctan_le_piHalf_on {M : Nat} (hM : 1 ≤ M) {y : R}
    (hy : R.Le (R.abs y) (R.ofQ (mq M))) : R.Le (R.abs (R.arctan y)) R.piHalf := by
  obtain ⟨ω, hA⟩ := R.arctan_hasDeriv hM
  have hx0 := R.abs_zero_le M
  have hstep : R.Le (R.ofQ (mq 1) * R.abs (R.mvStep (R.ofQ 0) y (3 * M)))
      (R.ofQ qthird) := by
    have hs : R.Le (R.abs (R.mvStep (R.ofQ 0) y (3 * M))) (R.ofQ (invSucc (3 * M) * mq M)) :=
      R.le_trans (R.abs_ofQ_mul_le (invSucc_nonneg _) (R.le_of_eqv_of_le (R.abs_respects
        (RE.eqv [y] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
            Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
          iring)) hy)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const _) (.const _))
            (e2 := .const _) fun _ => Q.eqv_refl _))
    refine R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hs) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq 1)) (.const (invSucc (3 * M) * mq M)))
      (e2 := .const (ofInt ((M : Nat) : Int) * invSucc (3 * M))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
          Int.natCast_mul]; first | iring | (push_cast; iring)))
      (R.ofQ_le (Q.le_trans (ofInt_mul_invSucc_le (m := 2) (by omega))
        (by unfold Q.Le invSucc qthird; decide))))
  have claim : ∀ i, i ≤ 3 * M + 1 →
      R.Le (R.abs (R.arctan (R.mvPt (R.ofQ 0) y (3 * M) i))) R.piHalf := by
    intro i
    induction i with
    | zero =>
      exact fun _ => R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans
          (R.arctan_respects (R.mvPt_zero _ _ _)) R.arctan_zero))
        (R.le_trans (R.le_of_eqv R.abs_zero_eqv) (R.le_trans (R.ofQ_le (by unfold Q.Le; decide))
          R.one_le_piHalf))
    | succ i ih =>
      intro hi
      have hp := R.mvPt_bound hx0 hy (N := 3 * M) (i := i) (by omega)
      have hp' := R.mvPt_bound hx0 hy (N := 3 * M) (i := i + 1) hi
      have lip := R.mean_value_le hA (fun h => R.arctan_respects h) (B := mq 1)
        (fun z _ => R.atanF_bound z) (ofInt_nonneg _) hM hp hp'
      have d : R.Eqv (R.abs (R.mvPt (R.ofQ 0) y (3 * M) (i + 1) +
          -R.mvPt (R.ofQ 0) y (3 * M) i)) (R.abs (R.mvStep (R.ofQ 0) y (3 * M))) :=
        R.abs_respects (R.eqv_trans (R.add_respects (R.mvPt_succ _ _ _ i) (R.eqv_refl _))
          (RE.eqv [R.mvPt (R.ofQ 0) y (3 * M) i, R.mvStep (R.ofQ 0) y (3 * M)]
            (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1)
            fun v => by qring))
      have L := R.le_trans lip (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) d)) hstep)
      have prev := ih (by omega)
      have hc := R.le_trans (R.ofQ_le (invSucc_nonneg _))
        (R.cos_arctan_ge (R.mvPt (R.ofQ 0) y (3 * M) (i + 1)))
      generalize R.arctan (R.mvPt (R.ofQ 0) y (3 * M) (i + 1)) = X at L hc ⊢
      generalize R.arctan (R.mvPt (R.ofQ 0) y (3 * M) i) = Y at L prev
      -- `|X| ≤ |Y| + 1/3 ≤ π/2 + 1/3 ≤ 2`
      have hX : R.Le (R.abs X) (R.ofQ (mq 2)) :=
        R.le_trans (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [X, Y] (e1 := .var 0)
          (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring))
          (R.abs_add_le _ _)) (R.le_trans (R.le_of_le_of_eqv (R.add_le_add L prev)
            (RE.eqv [R.piHalf] (e1 := .add (.const qthird) (.var 0))
              (e2 := .add (.var 0) (.const qthird)) fun v => by qring)) R.piHalf_add_third_le)
      exact R.abs_le_piHalf_of_cos hX hc
  exact R.le_of_eqv_of_le (R.abs_respects (R.arctan_respects (R.eqv_symm (R.mvPt_last _ _ _))))
    (claim _ (Nat.le_refl _))

/-- **`|arctan t| ≤ π/2`** for every real `t`. -/
theorem R.abs_arctan_le_piHalf (y : R) : R.Le (R.abs (R.arctan y)) R.piHalf :=
  R.abs_arctan_le_piHalf_on (M := R.bound y + 1) (by omega) (R.abs_le_bound1 y)

/-! ## The zeros of `sin` near `0` -/

theorem R.sin_ofQ_ge_third_mul {q : Q} (h0 : Q.Le 0 q) (h2 : Q.Le q 2) :
    R.Le (R.ofQ (q * qthird)) (R.abs (R.sin (R.ofQ q))) := by
  have hc : Q.Le (q * q) 4 :=
    Q.le_of_le_of_eqv (Q.mul_le_mul h0 h2 h0 h2) (by unfold Q.Eqv; decide)
  refine R.le_trans (R.ofQ_le ?_) (R.le_trans (R.sin_ofQ_ge h0 h2) (R.le_abs_self' _))
  refine Q.le_trans (Q.le_of_eqv ?_) (sinT_one_ge h0 hc)
  unfold Q.Eqv qthird; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    Int.natCast_mul, show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; iring

/-- **`|sin q| ≥ |q|/3`** at rational `q ∈ [−2, 2]`. -/
theorem R.abs_sin_ofQ_ge {q : Q} (hq : Q.Le (Q.abs q) (mq 2)) :
    R.Le (R.ofQ (Q.abs q * qthird)) (R.abs (R.sin (R.ofQ q))) := by
  cases (inferInstance : Decidable (Q.Le 0 q)) with
  | isTrue h =>
    have e : Q.Eqv (Q.abs q * qthird) (q * qthird) :=
      Q.mul_respects (Q.abs_of_nonneg (c := q) h) (Q.eqv_refl _)
    exact R.le_of_eqv_of_le (R.ofQ_eqv e) (R.sin_ofQ_ge_third_mul h
      (Q.le_trans (le_abs_self q) hq))
  | isFalse h =>
    have hn : Q.Le 0 (-q) := by
      have := Q.le_of_not_le' h; unfold Q.Le at *; simp only [neg_num, neg_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.zero_mul,
        Int.neg_mul] at *; omega
    have k := R.sin_ofQ_ge_third_mul hn (Q.le_trans (le_abs_self _)
      (Q.le_of_eqv_of_le (Q.eqv_symm (abs_neg q)) hq))
    have e : Q.Eqv (Q.abs q * qthird) (-q * qthird) :=
      Q.mul_respects (Q.eqv_trans (Q.eqv_symm (abs_neg q)) (Q.abs_of_nonneg (c := -q) hn))
        (Q.eqv_refl _)
    refine R.le_of_eqv_of_le (R.ofQ_eqv e) (R.le_of_le_of_eqv k ?_)
    refine R.eqv_trans (R.abs_respects (R.eqv_trans (R.sin_respects (RE.eqv []
      (e1 := .const (-q)) (e2 := .neg (.const q)) fun _ => Q.eqv_refl _)) (R.sin_neg _)))
      (R.abs_neg_eqv _)

/-- **`sin e = 0` and `|e| ≤ 2` give `e = 0`.** -/
theorem R.eqv_zero_of_sin {e : R} (he : R.Le (R.abs e) (R.ofQ (mq 2)))
    (hs : R.Eqv (R.sin e) (R.ofQ 0)) : R.Eqv e (R.ofQ 0) := by
  refine R.eqv_zero_of_abs_le (R.le_of_le_add_small (c := 9 * Cbd (2 + 2) + 3) fun n => ?_)
  have hq := Q.abs_clampK_le 2 (e.seq n)
  have near := R.nearK he n
  have lip := R.sin_lip (M := 2) (by decide) (x := R.ofQ (Q.clampK 2 (e.seq n)))
    (R.abs_ofQ_le hq) he
  have lo := R.abs_sin_ofQ_ge hq
  have zs : R.Eqv (R.abs (R.sin e)) (R.ofQ 0) := R.eqv_trans (R.abs_respects hs) R.abs_zero_eqv
  generalize Q.clampK 2 (e.seq n) = q at hq near lip lo
  -- `|sin q| ≤ |sin q − sin e| + |sin e| ≤ C · 3/(n+1)`
  have up : R.Le (R.abs (R.sin (R.ofQ q))) (R.ofQ (ofInt (Cbd (2 + 2) : Int) *
      (invSucc n + (invSucc n + invSucc n)))) := by
    refine R.le_trans (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [R.sin e, R.sin (R.ofQ q)]
      (e1 := .var 1) (e2 := .add (.neg (.add (.var 0) (.neg (.var 1)))) (.var 0)) fun v => by
        qring)) (R.abs_add_le _ _)) ?_
    refine R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.le_trans lip
      (R.mul_le_mul_ofQ (ofInt_nonneg _) near))) (R.le_of_eqv zs)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.mul (.const _) (.const _)) (.const 0)) (e2 := .const _)
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring
  have qb := R.ofQ_le_reflect (R.le_trans lo up)
  -- `|e| ≤ |e − q| + |q|`
  refine R.le_trans (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [e]
    (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.const q))) (.const q)) fun v => by qring))
    (R.abs_add_le _ _)) (R.le_trans (R.add_le_add near (R.abs_ofQ_le (Q.le_refl _)))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const _) (.const _))
        (e2 := .const (invSucc n + (invSucc n + invSucc n) + Q.abs q))
        fun _ => Q.eqv_refl _)) <| R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (RE.eqv []
        (e1 := .const (ofInt ((9 * Cbd (2 + 2) + 3 : Nat) : Int) * invSucc n))
        (e2 := .add (.const 0) (.const (ofInt ((9 * Cbd (2 + 2) + 3 : Nat) : Int) * invSucc n)))
        fun v => by simp only [RE.ev]; exact Q.eqv_symm (Q.zero_add_eqv _)))))
  -- `3/(n+1) + |q| ≤ (9C + 3)/(n+1)`, from `|q|/3 ≤ 3C/(n+1)`
  have q3 := Q.mul_le_mul_left' (q := 3) (by unfold Q.Le; decide) qb
  refine Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.le_trans (Q.le_of_eqv ?_) q3))
    (Q.le_of_eqv ?_)
  · unfold Q.Eqv qthird; simp only [mul_num, mul_den, Int.natCast_mul,
      show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]; iring
  · unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc, Int.natCast_mul,
      show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- **`sin d = 0`, `cos d ≥ 0` and `|d| ≤ 4` give `d = 0`**, through `e = d/2`. -/
theorem R.eqv_zero_of_sin_cos {d : R} (hd : R.Le (R.abs d) (R.ofQ (mq 4)))
    (hs : R.Eqv (R.sin d) (R.ofQ 0)) (hc : R.Le (R.ofQ 0) (R.cos d)) : R.Eqv d (R.ofQ 0) := by
  have de : R.Eqv d (R.ofQ qhalf * d + R.ofQ qhalf * d) :=
    RE.eqv [d] (e1 := .var 0) (e2 := .add (.mul (.const qhalf) (.var 0))
      (.mul (.const qhalf) (.var 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv qhalf; simp only [add_num, add_den, mul_num, mul_den,
        Int.natCast_mul]; iring
  have he : R.Le (R.abs (R.ofQ qhalf * d)) (R.ofQ (mq 2)) :=
    R.le_trans (R.abs_ofQ_mul_le (by unfold Q.Le qhalf; decide) hd) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const qhalf) (.const (mq 4))) (e2 := .const (mq 2)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv qhalf; decide))
  have s2 := R.eqv_trans (R.eqv_symm (R.sin_respects de)) hs
  have s2' := R.eqv_trans (R.eqv_symm (R.sin_two _)) s2
  have c2 := R.le_of_le_of_eqv hc (R.eqv_trans (R.cos_respects de) (R.cos_two_cos _))
  generalize R.ofQ qhalf * d = e at de he s2' c2
  have sc0 : R.Eqv (R.sin e * R.cos e) (R.ofQ 0) :=
    R.eqv_trans (RE.eqv [R.sin e * R.cos e] (e1 := .var 0)
      (e2 := .mul (.const qhalf) (.mul (.const 2) (.var 0))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv qhalf; simp only [mul_num, mul_den, Int.natCast_mul,
          show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; iring)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) s2') (RE.eqv []
        (e1 := .mul (.const qhalf) (.const 0)) (e2 := .const 0) fun v => by
          simp only [RE.ev]; unfold Q.Eqv qhalf; decide))
  -- `cos² e ≥ 1/2 ≥ 1/4`, so `|cos e| ≥ 1/2`
  have cc : R.Le (R.ofQ (invSucc 1 * invSucc 1)) (R.abs (R.cos e) * R.abs (R.cos e)) := by
    refine R.le_trans ?_ (R.le_of_eqv (RE.eqv [R.cos e]
      (e1 := .mul (.var 0) (.var 0)) (e2 := .mul (.abs (.var 0)) (.abs (.var 0))) fun v => by
        simp only [RE.ev]
        exact Q.eqv_symm (Q.eqv_trans (Q.eqv_symm (abs_mul _ _))
          (Q.abs_of_nonneg (Q.mul_self_nonneg _)))))
    have k := R.mul_le_mul_ofQ (q := qhalf) (by unfold Q.Le qhalf; decide)
      (R.add_le_add c2 (R.le_refl (R.ofQ 1)))
    refine R.le_trans (R.ofQ_le (show Q.Le (invSucc 1 * invSucc 1) qhalf by
      unfold Q.Le qhalf invSucc; decide)) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .const qhalf) (e2 := .mul (.const qhalf) (.add (.const 0) (.const 1)))
        fun v => by simp only [RE.ev]; unfold Q.Eqv qhalf; decide)) (R.le_trans k
          (R.le_of_eqv (RE.eqv [R.cos e * R.cos e]
            (e1 := .mul (.const qhalf) (.add (.add (.mul (.const 2) (.var 0)) (.neg (.const 1)))
              (.const 1))) (e2 := .var 0) fun v => by
              simp only [RE.ev]; unfold Q.Eqv qhalf; simp only [add_num, add_den, neg_num,
                neg_den, mul_num, mul_den, Int.natCast_mul, show (2 : Q).num = 2 from rfl,
                show (2 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
                show (1 : Q).den = 1 from rfl]; iring))))
  have hce := R.ge_of_sq (R.abs_nonneg _) cc
  -- `|sin e|/2 ≤ |cos e| |sin e| = |sin e cos e| = 0`
  have p := R.mul_le_mul_nonneg hce (R.abs_nonneg (R.sin e))
  have z : R.Eqv (R.abs (R.cos e) * R.abs (R.sin e)) (R.ofQ 0) :=
    R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.eqv_trans (R.abs_respects
      (R.eqv_trans (R.mul_comm _ _) sc0)) R.abs_zero_eqv)
  have s0 : R.Le (R.abs (R.sin e)) (R.ofQ 0) :=
    R.le_of_eqv_of_le (RE.eqv [R.sin e] (e1 := .abs (.var 0))
      (e2 := .mul (.const 2) (.mul (.const (invSucc 1)) (.abs (.var 0)))) fun v => by
        simp only [RE.ev]; generalize Q.abs (v 0) = A; unfold Q.Eqv
        simp only [mul_num, mul_den, invSucc, Int.natCast_mul, show (2 : Q).num = 2 from rfl,
          show (2 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))
      (R.le_of_le_of_eqv (R.mul_le_mul_ofQ (by unfold Q.Le; decide) (R.le_of_le_of_eqv p z))
        (RE.eqv [] (e1 := .mul (.const 2) (.const 0)) (e2 := .const 0) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; decide))
  have e0 := R.eqv_zero_of_sin he (R.eqv_zero_of_abs_le s0)
  exact R.eqv_trans de (R.eqv_trans (R.add_respects e0 e0) (RE.eqv []
    (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide))

/-! ## `arctan (tan y) = y` -/

/-- `tan y = sin y / cos y`, for `cos y > 0`. -/
def R.tan (y : R) (hc : R.PosBound (R.cos y)) : R := R.sin y * R.inv (R.cos y) hc

theorem R.tan_mul_cos (y : R) (hc : R.PosBound (R.cos y)) :
    R.Eqv (R.tan y hc * R.cos y) (R.sin y) :=
  R.eqv_trans (R.mul_comm _ _) (R.mul_div_cancel hc (R.sin y))

/-- **`arctan (tan y) = y`** for `cos y > 0` and `|y| ≤ 2`: `d = arctan (tan y) − y` has
  `sin d = 0`, `cos d = cos a cos y (1 + tan² y) ≥ 0` and `|d| ≤ π/2 + 2 ≤ 4`. -/
theorem R.arctan_tan {y : R} (hy : R.Le (R.abs y) (R.ofQ (mq 2))) (hc : R.PosBound (R.cos y)) :
    R.Eqv (R.arctan (R.tan y hc)) y := by
  have hts := R.tan_mul_cos y hc
  have sa := R.sin_arctan (R.tan y hc)
  have ca0 := R.le_trans (R.ofQ_le (invSucc_nonneg _)) (R.cos_arctan_ge (R.tan y hc))
  have cy0 := hc.nonneg
  have ha := R.abs_arctan_le_piHalf (R.tan y hc)
  have sd := R.sin_sub (R.arctan (R.tan y hc)) y
  have cd := R.cos_sub (R.arctan (R.tan y hc)) y
  generalize R.arctan (R.tan y hc) = a at sa ca0 ha sd cd ⊢
  generalize R.tan y hc = t at hts sa
  generalize R.sin a = sa' at sa sd cd
  generalize R.cos a = ca at sa ca0 sd cd
  generalize R.sin y = sy at hts sd cd
  generalize R.cos y = cy at hts cy0 sd cd
  -- `sin d = 0`
  have s0 : R.Eqv (R.sin (a + -y)) (R.ofQ 0) := by
    refine R.eqv_trans sd (R.eqv_trans (R.add_respects (R.mul_respects sa (R.eqv_refl _))
      (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm hts)))) ?_)
    exact RE.eqv [t, ca, cy] (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.var 2))
      (.neg (.mul (.var 1) (.mul (.var 0) (.var 2))))) (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring
  -- `cos d ≥ 0`
  have c0 : R.Le (R.ofQ 0) (R.cos (a + -y)) := by
    refine R.le_of_le_of_eqv (R.mul_nonneg (R.mul_nonneg ca0 cy0)
      (R.le_trans (R.ofQ_le (by unfold Q.Le; decide : Q.Le 0 1)) (R.le_of_eqv_of_le
        (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 1) (.const 0)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; decide)
        (R.add_le_add (R.le_refl _) (R.mul_self_nonneg t))))) (R.eqv_symm ?_)
    refine R.eqv_trans cd (R.eqv_trans (R.add_respects (R.eqv_refl _)
      (R.mul_respects sa (R.eqv_symm hts))) ?_)
    exact RE.eqv [t, ca, cy] (e1 := .add (.mul (.var 1) (.var 2))
      (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))))
      (e2 := .mul (.mul (.var 1) (.var 2)) (.add (.const 1) (.mul (.var 0) (.var 0)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
          Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring
  -- `|d| ≤ 4`
  have hd : R.Le (R.abs (a + -y)) (R.ofQ (mq 4)) :=
    R.le_mq_up (R.abs_add_mq (A := 2) (B := 2) (R.le_trans ha R.piHalf_le_two) (R.abs_neg_mq hy))
      (by decide)
  have d0 := R.eqv_zero_of_sin_cos hd s0 c0
  exact R.eqv_trans (RE.eqv [a, y] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring)
    (R.eqv_trans (R.add_respects d0 (R.eqv_refl _)) (RE.eqv [y]
      (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
        simp only [RE.ev]; exact Q.zero_add_eqv _))

end TDLean.Constructive
