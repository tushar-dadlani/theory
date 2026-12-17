/-
  TDLean.Constructive.LogAgree -- the three logarithms agree where their half-planes overlap.

  * **`arctan t ≥ 0` for `t ≥ 0`**: the comparison mean value inequality with `F = G = arctan`
    (`|arctan'| = arctan'`) gives `|arctan y| ≤ arctan y`.
  * **`arctan (b/a) + arctan (a/b) = π/2`** for `a, b > 0`: with `u, v` the two values,
    `d = u + v − π/2` has `sin d = −cos (u + v) = 0` (as `sin u sin v = cos u cos v`),
    `cos d = sin (u + v) = cos u cos v (b/a + a/b) ≥ 0`, and `|d| ≤ π/2` since `u, v ∈ [0, π/2]`;
    so `d = 0` (`R.eqv_zero_of_sin_cos`).
  * **`log = logUp`** on `re z > 0, im z > 0`, and **`log = logDown`** on `re z > 0, im z < 0`
    (through `conj` and `arctan (−t) = −arctan t`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.LogExp
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## `arctan t ≥ 0` for `t ≥ 0` -/

theorem R.arctan_nonneg_on {M : Nat} (hM : 1 ≤ M) {y : R} (hy : R.Le (R.abs y) (R.ofQ (mq M)))
    (h0 : R.Le (R.ofQ 0) y) : R.Le (R.ofQ 0) (R.arctan y) := by
  obtain ⟨ω, hA⟩ := R.arctan_hasDeriv hM
  have c := R.mean_value_cmp (F := R.arctan) (F' := R.atanF) (G := R.arctan) (G' := R.atanF)
    hA hA (fun h => R.arctan_respects h) (fun h => R.arctan_respects h)
    (fun t _ _ => R.le_of_eqv (R.abs_of_nonneg (R.atanF_nonneg t))) hM (R.abs_zero_le M) hy h0
  have z := R.arctan_zero
  generalize R.arctan y = A at c ⊢
  generalize R.arctan (R.ofQ 0) = A0 at c z
  have k := R.le_trans (R.abs_nonneg _) c
  exact R.le_of_le_of_eqv k (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects z))
    (RE.eqv [A] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring))

/-- **`arctan t ≥ 0` for `t ≥ 0`.** -/
theorem R.arctan_nonneg {y : R} (h0 : R.Le (R.ofQ 0) y) : R.Le (R.ofQ 0) (R.arctan y) :=
  R.arctan_nonneg_on (M := R.bound y + 1) (by omega) (R.abs_le_bound1 y) h0

/-! ## `arctan (b/a) + arctan (a/b) = π/2` -/

theorem R.div_nonneg {a b : R} (ha : R.PosBound a) (hb : R.Le (R.ofQ 0) b) :
    R.Le (R.ofQ 0) (b * R.inv a ha) := R.mul_nonneg hb (R.inv_nonneg a ha)

/-- The algebra: `u + v − π/2` from `sin u = t cos u`, `sin v = s cos v`, `t s = 1`. -/
theorem R.arctan_add_alg {u v t s : R} (hts : R.Eqv (t * s) (R.ofQ 1))
    (su : R.Eqv (R.sin u) (t * R.cos u)) (sv : R.Eqv (R.sin v) (s * R.cos v))
    (cu : R.Le (R.ofQ 0) (R.cos u)) (cv : R.Le (R.ofQ 0) (R.cos v))
    (t0 : R.Le (R.ofQ 0) t) (s0 : R.Le (R.ofQ 0) s)
    (u0 : R.Le (R.ofQ 0) u) (v0 : R.Le (R.ofQ 0) v)
    (u1 : R.Le (R.abs u) R.piHalf) (v1 : R.Le (R.abs v) R.piHalf) :
    R.Eqv (u + v) R.piHalf := by
  have sd := R.sin_sub (u + v) R.piHalf
  have cd := R.cos_sub (u + v) R.piHalf
  have sa := R.sin_add u v
  have ca := R.cos_add u v
  -- `cos (u + v) = 0`, `sin (u + v) = cos u cos v (t + s)`
  have c0 : R.Eqv (R.cos (u + v)) (R.ofQ 0) := by
    refine R.eqv_trans ca (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects
      (R.mul_respects su sv))) ?_)
    refine R.eqv_trans (RE.eqv [R.cos u, R.cos v, t, s]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.mul (.var 2) (.var 0))
        (.mul (.var 3) (.var 1)))))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.mul (.var 0) (.var 1))
        (.mul (.var 2) (.var 3))))) fun v => by qring) ?_
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects
      (R.eqv_refl _) hts))) ?_
    exact RE.eqv [R.cos u * R.cos v] (e1 := .add (.var 0) (.neg (.mul (.var 0) (.const 1))))
      (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring
  have s0' : R.Le (R.ofQ 0) (R.sin (u + v)) := by
    refine R.le_of_le_of_eqv (R.mul_nonneg (R.mul_nonneg cu cv) (R.le_of_eqv_of_le
      (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide) (R.add_le_add t0 s0))) (R.eqv_symm ?_)
    refine R.eqv_trans sa (R.eqv_trans (R.add_respects (R.mul_respects su (R.eqv_refl _))
      (R.mul_respects (R.eqv_refl _) sv)) ?_)
    exact RE.eqv [R.cos u, R.cos v, t, s]
      (e1 := .add (.mul (.mul (.var 2) (.var 0)) (.var 1)) (.mul (.var 0) (.mul (.var 3) (.var 1))))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.add (.var 2) (.var 3))) fun v => by qring
  -- `d = u + v − π/2`
  have sd0 : R.Eqv (R.sin (u + v + -R.piHalf)) (R.ofQ 0) := by
    refine R.eqv_trans sd (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _)
      R.cos_piHalf) (R.neg_respects (R.mul_respects c0 R.sin_piHalf))) ?_)
    generalize R.sin (u + v) = S
    exact RE.eqv [S] (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.const 0) (.const 1))))
      (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring
  have cd0 : R.Le (R.ofQ 0) (R.cos (u + v + -R.piHalf)) := by
    refine R.le_of_le_of_eqv s0' (R.eqv_symm (R.eqv_trans cd (R.eqv_trans (R.add_respects
      (R.mul_respects c0 R.cos_piHalf) (R.mul_respects (R.eqv_refl _) R.sin_piHalf)) ?_)))
    generalize R.sin (u + v) = S
    exact RE.eqv [S] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.var 0) (.const 1)))
      (e2 := .var 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
          Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring
  -- `|d| ≤ π/2 ≤ 4`
  have hu := R.le_trans (R.le_abs_self' u) u1
  have hv := R.le_trans (R.le_abs_self' v) v1
  have P2 : R.Le R.piHalf (R.ofQ (mq 2)) := R.piHalf_le_two
  generalize R.piHalf = P at hu hv u1 v1 sd0 cd0 P2 ⊢
  have hd : R.Le (R.abs (u + v + -P)) (R.ofQ (mq 4)) := by
    refine R.le_trans (R.abs_le_of_both (u := u + v + -P) (B := P) ?_ ?_)
      (R.le_mq_up P2 (by decide))
    · exact R.le_of_le_of_eqv (R.add_le_add (R.add_le_add hu hv) (R.le_refl _))
        (RE.eqv [P] (e1 := .add (.add (.var 0) (.var 0)) (.neg (.var 0))) (e2 := .var 0)
          fun v => by qring)
    · refine R.le_of_eqv_of_le (RE.eqv [u, v, P] (e1 := .neg (.add (.add (.var 0) (.var 1))
          (.neg (.var 2)))) (e2 := .add (.var 2) (.neg (.add (.var 0) (.var 1)))) fun v => by
            qring) ?_
      refine R.le_trans (R.add_le_add (R.le_refl P) (R.neg_le_neg (R.add_le_add u0 v0)))
        (R.le_of_eqv ?_)
      exact RE.eqv [P] (e1 := .add (.var 0) (.neg (.add (.const 0) (.const 0)))) (e2 := .var 0)
        fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
            Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring
  have d0 := R.eqv_zero_of_sin_cos hd sd0 cd0
  exact R.eqv_trans (RE.eqv [u + v, P] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring)
    (R.eqv_trans (R.add_respects d0 (R.eqv_refl _)) (RE.eqv [P]
      (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
        simp only [RE.ev]; exact Q.zero_add_eqv _))

/-- **`arctan (b/a) + arctan (a/b) = π/2`** for `a, b > 0`. -/
theorem R.arctan_add_inv {a b : R} (ha : R.PosBound a) (hb : R.PosBound b) :
    R.Eqv (R.arctan (b * R.inv a ha) + R.arctan (a * R.inv b hb)) R.piHalf := by
  have hts : R.Eqv (b * R.inv a ha * (a * R.inv b hb)) (R.ofQ 1) :=
    R.eqv_trans (RE.eqv [a, b, R.inv a ha, R.inv b hb]
      (e1 := .mul (.mul (.var 1) (.var 2)) (.mul (.var 0) (.var 3)))
      (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) fun v => by qring)
      (R.eqv_trans (R.mul_respects (R.mul_inv a ha) (R.mul_inv b hb)) (RE.eqv []
        (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; decide))
  exact R.arctan_add_alg hts (R.sin_arctan _) (R.sin_arctan _)
    (R.le_trans (R.ofQ_le (invSucc_nonneg _)) (R.cos_arctan_ge _))
    (R.le_trans (R.ofQ_le (invSucc_nonneg _)) (R.cos_arctan_ge _))
    (R.div_nonneg ha hb.nonneg) (R.div_nonneg hb ha.nonneg)
    (R.arctan_nonneg (R.div_nonneg ha hb.nonneg)) (R.arctan_nonneg (R.div_nonneg hb ha.nonneg))
    (R.abs_arctan_le_piHalf _) (R.abs_arctan_le_piHalf _)

/-! ## The logarithms agree -/

theorem R.half_log_comm {a b : R} (h : R.PosBound (a * a + b * b))
    (h' : R.PosBound (b * b + a * a)) :
    R.Eqv (R.ofQ qhalf * R.log (a * a + b * b) h) (R.ofQ qhalf * R.log (b * b + a * a) h') :=
  R.mul_respects (R.eqv_refl _) (R.log_respects h h' (RE.eqv [a, b]
    (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
    (e2 := .add (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0))) fun v => by qring))

/-- **`log = logUp`** on `re z > 0`, `im z > 0`. -/
theorem Cx.log_eqv_logUp (z : Cx) (ha : R.PosBound z.re) (hb : R.PosBound z.im) :
    Cx.Eqv (Cx.log z ha) (Cx.logUp z hb) := by
  refine ⟨R.half_log_comm _ _, ?_⟩
  change R.Eqv (R.arctan (z.im * R.inv z.re ha)) (R.piHalf + -R.arctan (z.re * R.inv z.im hb))
  have h := R.arctan_add_inv ha hb
  generalize R.arctan (z.im * R.inv z.re ha) = A at h ⊢
  generalize R.arctan (z.re * R.inv z.im hb) = B at h ⊢
  exact R.eqv_trans (RE.eqv [A, B] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) fun v => by qring)
    (R.add_respects h (R.eqv_refl _))

/-- **`log = logDown`** on `re z > 0`, `im z < 0`. -/
theorem Cx.log_eqv_logDown (z : Cx) (ha : R.PosBound z.re) (hb : R.PosBound (-z.im)) :
    Cx.Eqv (Cx.log z ha) (Cx.logDown z hb) := by
  refine ⟨R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.log_respects _ (hb.sumSq z.re)
    (RE.eqv [z.re, z.im]
      (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (e2 := .add (.mul (.neg (.var 1)) (.neg (.var 1))) (.mul (.var 0) (.var 0)))
      fun v => by qring))) (R.eqv_refl _), ?_⟩
  change R.Eqv (R.arctan (z.im * R.inv z.re ha))
    (-(R.piHalf + -R.arctan (z.re * R.inv (-z.im) hb)))
  have h := R.arctan_add_inv ha hb
  have odd : R.Eqv (R.arctan (-z.im * R.inv z.re ha)) (-R.arctan (z.im * R.inv z.re ha)) :=
    R.eqv_trans (R.arctan_respects (RE.eqv [z.im, R.inv z.re ha]
      (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by
        qring)) (R.arctan_neg (M := R.bound (z.im * R.inv z.re ha) + 1) (by omega)
          (R.abs_le_bound1 _))
  have h' := R.eqv_trans (R.add_respects (R.eqv_symm odd) (R.eqv_refl _)) h
  generalize R.arctan (z.im * R.inv z.re ha) = A at h' ⊢
  generalize R.arctan (z.re * R.inv (-z.im) hb) = B at h' ⊢
  generalize R.piHalf = P at h' ⊢
  refine R.eqv_trans (RE.eqv [A, B] (e1 := .var 0)
    (e2 := .neg (.add (.add (.neg (.var 0)) (.var 1)) (.neg (.var 1)))) fun v => by qring)
    (R.neg_respects (R.add_respects h' (R.eqv_refl _)))

end TDLean.Constructive
