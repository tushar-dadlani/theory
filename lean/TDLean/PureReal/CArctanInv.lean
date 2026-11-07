/-
  TDLean.PureReal.CArctanInv -- **H59: `|arctan t| ≤ π/2` and the logarithm off the real axis, with no axioms at all**
  (the parts of `TDLean.Constructive.ArctanInv`, `PiFacts` and `LogExp` the RH chain uses).

  * `π/2` is the tower's `PiT.z` (`R.piHalf`, `cos (π/2) = 0`), with `1 ≤ π/2 ≤ 2` and `π/2 ≤ 8/5` from the certified
    brackets `qpiL2 ≤ π/2 ≤ qpiU2` (`R.piHalf_le_85`, in place of the constructive `cos (8/5) < 0`).
  * `sin t ≥ 1/3` on the real interval `[1, 2]` (`R.sin_ge_third_realP`, from the rational bound and readings clamped into
    `[1, 2]`), hence **`cos` drops with slope `≥ 1/3` on `[1, 2]`** (`R.cos_slope_real`) and `cos v ≤ cos u` forces
    `u ≤ v` there (`R.le_of_cos_le`); `cos x ≥ 0`, `|x| ≤ 2` give `|x| ≤ π/2` (`R.abs_le_piHalf_of_cos`).
  * **`|arctan t| ≤ π/2`** (`R.abs_arctan_le_piHalf`), by steps of length `≤ 1/3` from `0` with `cos (arctan) > 0`.
  * `sin (π/2) = 1`; the logarithm on `im z > 0` (`C.logUp`, `exp (logUp z) = z`) and on `im z < 0` (`C.logDown`).

  Guards: `TDLean/Audit/PureRealWave99.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CLogC

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### `π/2` -/

/-- `π/2`. -/
abbrev R.piHalf : R := PiT.z

theorem R.cos_piHalf : R.Eqv (R.cos R.piHalf) (R.ofQ 0) := PiT.cos_z

theorem R.one_le_piHalf : R.Le (R.ofQ 1) R.piHalf := R.le_trans (R.ofQ_le (by decide)) PiT.z_lo

theorem R.piHalf_le_two : R.Le R.piHalf (R.ofQ 2) := R.le_trans PiT.z_hi (R.ofQ_le (by decide))

/-- `8/5`. -/
def q85 : Q := Q.frac 8 4

/-- **`π/2 ≤ 8/5`.** -/
theorem R.piHalf_le_85 : R.Le R.piHalf (R.ofQ q85) := R.le_trans PiT.z_hi (R.ofQ_le (by decide))

/-! ### `sin ≥ 1/3` on `[1, 2]` -/

/-- The clamp into `[1, 2]`. -/
def Q.clamp12 (c : Q) : Q := Q.min (Q.max c 1) 2

theorem Q.clamp12_ge (c : Q) : Q.Le 1 (Q.clamp12 c) := Q.le_min (Q.le_max_right c 1) (by decide)

theorem Q.clamp12_le (c : Q) : Q.Le (Q.clamp12 c) 2 := Q.min_le_right _ _

theorem Q.clamp12_close {c e : Q} (he : Q.Le 0 e) (h1 : Q.Le 1 (c + e)) (h2 : Q.Le c (2 + e)) : Q.Le (Q.abs (Q.clamp12 c - c)) e := by
  unfold Q.clamp12 Q.max
  cases Q.decLe 1 c with
  | isTrue hc =>
    show Q.Le (Q.abs (Q.min c 2 - c)) e
    unfold Q.min
    cases Q.decLe c 2 with
    | isTrue _ => exact Q.abs_sub_self_le he
    | isFalse hn => exact Q.abs_sub_le_of (Q.le_trans (Q.le_of_not_le hn) (Q.le_add_of_nonneg_right he)) h2
  | isFalse hc =>
    show Q.Le (Q.abs (Q.min 1 2 - c)) e
    unfold Q.min
    cases Q.decLe (1 : Q) 2 with
    | isTrue _ => exact Q.abs_sub_le_of h1 (Q.le_trans (Q.le_of_not_le hc) (Q.le_add_of_nonneg_right he))
    | isFalse hn => exact absurd (by decide) hn

theorem R.near12 {t : R} (h1 : R.Le (R.ofQ 1) t) (h2 : R.Le t (R.ofQ 2)) (n : Nat) :
    R.Le (R.abs (t + -R.ofQ (Q.clamp12 (t.seq n)))) (R.ofQ (invSucc n + (invSucc n + invSucc n))) := by
  have c := Q.clamp12_close (Q.two_inv_nonneg n) (h1 n) (h2 n)
  refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [t] (e1 := .add (.var 0) (.neg (.const (Q.clamp12 (t.seq n)))))
    (e2 := .add (.add (.var 0) (.neg (.const (t.seq n)))) (.const (t.seq n + -Q.clamp12 (t.seq n)))) fun v => by
      show Q.Eqv (v 0 + -Q.clamp12 (t.seq n)) (v 0 + -t.seq n + (t.seq n + -Q.clamp12 (t.seq n)))
      generalize v 0 = a; generalize t.seq n = b; generalize Q.clamp12 (t.seq n) = d; pring)) ?_
  refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.abs_sub_reading t n)
    (R.abs_ofQ_le (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) c))) (R.le_of_eqv R.ofQ_add))

theorem R.abs_le_two_of {t : R} (h1 : R.Le (R.ofQ 1) t) (h2 : R.Le t (R.ofQ 2)) : R.Le (R.abs t) (R.ofQ (qn 2)) :=
  R.abs_le_of_two (R.le_trans (R.ofQ_le (by decide)) h1) (R.le_trans h2 (R.ofQ_le (by decide)))

/-- **`sin t ≥ 1/3`** for real `t ∈ [1, 2]`. -/
theorem R.sin_ge_third_realP {t : R} (h1 : R.Le (R.ofQ 1) t) (h2 : R.Le t (R.ofQ 2)) : R.Le (R.ofQ (Q.frac 1 2)) (R.sin t) := by
  refine R.le_of_le_add_small (c := 3) fun n => ?_
  have hq1 := Q.clamp12_ge (t.seq n)
  have hq2 := Q.clamp12_le (t.seq n)
  have hs := R.sin_ge_third hq1 hq2
  have L := R.sin_lip1 (M := 2) (by decide) (R.abs_le_two_of h1 h2) (R.abs_le_two_of (R.ofQ_le hq1) (R.ofQ_le hq2))
  have N := R.near12 h1 h2 n
  have L' : R.Le (R.abs (R.sin t + -R.sin (R.ofQ (Q.clamp12 (t.seq n))))) (R.ofQ (invSucc n + (invSucc n + invSucc n))) :=
    R.le_trans (R.le_of_eqv_of_le (C.R.abs_sub_comm' _ _) L) (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (R.ofQ (Q.clamp12 (t.seq n)) + -t)]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
        show Q.Eqv (1 * v 0) (v 0)
        generalize v 0 = a; pring)) (R.le_of_eqv_of_le (C.R.abs_sub_comm' _ _) N))
  refine R.le_trans hs (R.le_trans (R.ge_of_abs_add' L') (R.add_le_add (R.le_refl _) (R.le_of_eqv (R.ofQ_eqv ?_))))
  generalize invSucc n = i; pring

/-! ### `cos` is decreasing on `[1, 2]` -/

/-- **`cos y + (y − x)/3 ≤ cos x`** for `1 ≤ x ≤ y ≤ 2`. -/
theorem R.cos_slope_real {x y : R} (hx1 : R.Le (R.ofQ 1) x) (hxy : R.Le x y) (hy2 : R.Le y (R.ofQ 2)) :
    R.Le (R.cos y + R.ofQ (Q.frac 1 2) * (y + -x)) (R.cos x) := by
  have hx2 : R.Le x (R.ofQ 2) := R.le_trans hxy hy2
  have hy1 : R.Le (R.ofQ 1) y := R.le_trans hx1 hxy
  have hc23 : R.Le (R.abs (R.ofQ (Q.frac 2 2))) (R.ofQ 1) := R.abs_ofQ_le (by decide)
  have hc13 : R.Le (R.abs (R.ofQ (Q.frac 1 2))) (R.ofQ 1) := R.abs_ofQ_le (by decide)
  have hF := R.HasDerivOnR.add (R.cos_hasDerivR 2) (R.HasDerivOnR.cmul (R.HasDerivOnR.id 2 (fun _ => 0)) hc23)
  have hG := R.HasDerivOnR.cmul (R.HasDerivOnR.id 2 (fun _ => 0)) hc13
  have hFG : ∀ t, R.Le (R.abs t) (R.ofQ (qn 2)) → R.Le x t →
      R.Le (R.abs (-R.sin t + R.ofQ (Q.frac 2 2) * R.ofQ 1)) (R.ofQ (Q.frac 1 2) * R.ofQ 1) := by
    intro t ht hxt
    have t1 := R.le_trans hx1 hxt
    have t2 : R.Le t (R.ofQ 2) := R.le_trans (R.le_abs_self' t) (R.le_trans ht (R.ofQ_le (by decide)))
    have lo := R.sin_ge_third_realP t1 t2
    have hi : R.Le (R.sin t) (R.ofQ 1) := R.le_trans (R.le_abs_self' _) (R.abs_sin_le_one t)
    refine R.abs_le_of_both' (R.le_trans (R.add_le_add (R.neg_le_neg lo) (R.le_refl _)) (R.le_of_eqv ?_))
      (R.le_trans (R.le_of_eqv (RE.eqv [R.sin t] (e1 := .neg (.add (.neg (.var 0)) (.mul (.const (Q.frac 2 2)) (.const 1))))
        (e2 := .add (.var 0) (.neg (.mul (.const (Q.frac 2 2)) (.const 1)))) fun v => by
          show Q.Eqv (-(-v 0 + Q.frac 2 2 * 1)) (v 0 + -(Q.frac 2 2 * 1))
          generalize v 0 = a; pring)) (R.le_trans (R.add_le_add hi (R.le_refl _)) (R.le_of_eqv ?_)))
    · exact RE.eqv [] (e1 := .add (.neg (.const (Q.frac 1 2))) (.mul (.const (Q.frac 2 2)) (.const 1)))
        (e2 := .mul (.const (Q.frac 1 2)) (.const 1)) fun _ => show Q.Eqv (-Q.frac 1 2 + Q.frac 2 2 * 1) (Q.frac 1 2 * 1) by decide
    · exact RE.eqv [] (e1 := .add (.const 1) (.neg (.mul (.const (Q.frac 2 2)) (.const 1))))
        (e2 := .mul (.const (Q.frac 1 2)) (.const 1)) fun _ => show Q.Eqv (1 + -(Q.frac 2 2 * 1)) (Q.frac 1 2 * 1) by decide
  have c := R.mean_value_cmp (F := fun t => R.cos t + R.ofQ (Q.frac 2 2) * t) (F' := fun t => -R.sin t + R.ofQ (Q.frac 2 2) * R.ofQ 1)
    (G := fun t => R.ofQ (Q.frac 1 2) * t) (G' := fun _ => R.ofQ (Q.frac 1 2) * R.ofQ 1) hF hG
    (fun h => R.add_respects (R.cos_respects h) (R.mul_respects (R.eqv_refl _) h)) (fun h => R.mul_respects (R.eqv_refl _) h) hFG (by decide)
    (R.abs_le_two_of hx1 hx2) (R.abs_le_two_of hy1 hy2) hxy
  refine R.le_of_eqv_of_le ?_ (R.le_trans (R.add_le_add (R.le_trans (R.le_abs_self' _) c)
    (R.le_refl (R.cos x + -(R.ofQ (Q.frac 1 2) * y + -(R.ofQ (Q.frac 1 2) * x))))) (R.le_of_eqv ?_))
  · exact RE.eqv [R.cos y, R.cos x, y, x] (e1 := .add (.var 0) (.mul (.const (Q.frac 1 2)) (.add (.var 2) (.neg (.var 3)))))
      (e2 := .add (.add (.add (.var 0) (.mul (.const (Q.frac 2 2)) (.var 2))) (.neg (.add (.var 1) (.mul (.const (Q.frac 2 2)) (.var 3)))))
        (.add (.var 1) (.neg (.add (.mul (.const (Q.frac 1 2)) (.var 2)) (.neg (.mul (.const (Q.frac 1 2)) (.var 3))))))) fun v => by
      show Q.Eqv (v 0 + Q.frac 1 2 * (v 2 + -v 3))
        (v 0 + Q.frac 2 2 * v 2 + -(v 1 + Q.frac 2 2 * v 3) + (v 1 + -(Q.frac 1 2 * v 2 + -(Q.frac 1 2 * v 3))))
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; generalize v 3 = f; pring
  · exact RE.eqv [R.cos x, R.ofQ (Q.frac 1 2) * y, R.ofQ (Q.frac 1 2) * x]
      (e1 := .add (.add (.var 1) (.neg (.var 2))) (.add (.var 0) (.neg (.add (.var 1) (.neg (.var 2)))))) (e2 := .var 0) fun v => by
        show Q.Eqv (v 1 + -v 2 + (v 0 + -(v 1 + -v 2))) (v 0)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; pring

/-- **`cos v ≤ cos u`** (with `u ≤ 2`, `1 ≤ v`) gives `u ≤ v`. -/
theorem R.le_of_cos_le {u v : R} (hu2 : R.Le u (R.ofQ 2)) (hv1 : R.Le (R.ofQ 1) v) (hc : R.Le (R.cos v) (R.cos u)) : R.Le u v :=
  R.le_of_le_imp fun hvu => by
    have sl := R.cos_slope_real hv1 hvu hu2
    have k : R.Le (R.ofQ (Q.frac 1 2) * (u + -v)) (R.ofQ 0) :=
      R.le_of_eqv_of_le (RE.eqv [R.cos u, R.ofQ (Q.frac 1 2) * (u + -v)] (e1 := .var 1) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 0)))
        fun w => by
          show Q.Eqv (w 1) (w 0 + w 1 + -w 0)
          generalize w 0 = a; generalize w 1 = b; pring)
        (R.le_trans (R.add_le_add (R.le_trans sl hc) (R.le_refl _)) (R.le_of_eqv (R.sub_self_eqv _)))
    have k3 : R.Le (u + -v) (R.ofQ 0) :=
      R.le_of_eqv_of_le (RE.eqv [u + -v] (e1 := .var 0) (e2 := .mul (.const 3) (.mul (.const (Q.frac 1 2)) (.var 0))) fun w => by
          show Q.Eqv (w 0) (3 * (Q.frac 1 2 * w 0))
          generalize w 0 = a; pring)
        (R.le_of_le_of_eqv (R.mul_le_mul_left (R.ofQ_le (by decide)) k) (RE.eqv [] (e1 := .mul (.const 3) (.const 0)) (e2 := .const 0)
          fun _ => show Q.Eqv (3 * 0) 0 by decide))
    exact R.le_of_eqv_of_le (RE.eqv [u, v] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun w => by
        show Q.Eqv (w 0) (w 0 + -w 1 + w 1)
        generalize w 0 = a; generalize w 1 = b; pring)
      (R.le_of_le_of_eqv (R.add_le_add k3 (R.le_refl v)) (RE.eqv [v] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun w => by
        show Q.Eqv (0 + w 0) (w 0)
        generalize w 0 = a; pring))

/-- **`cos x ≥ 0` and `x ≤ 2` give `x ≤ π/2`.** -/
theorem R.le_piHalf_of_cos {x : R} (hx : R.Le x (R.ofQ 2)) (hc : R.Le (R.ofQ 0) (R.cos x)) : R.Le x R.piHalf :=
  R.le_of_cos_le hx R.one_le_piHalf (R.le_trans (R.le_of_eqv R.cos_piHalf) hc)

/-- **`cos x ≥ 0` and `|x| ≤ 2` give `|x| ≤ π/2`.** -/
theorem R.abs_le_piHalf_of_cos {x : R} (hx : R.Le (R.abs x) (R.ofQ (qn 2))) (hc : R.Le (R.ofQ 0) (R.cos x)) : R.Le (R.abs x) R.piHalf :=
  R.abs_le_of_both' (R.le_piHalf_of_cos (R.le_trans (R.le_abs_self' _) (R.le_trans hx (R.ofQ_le (by decide)))) hc)
    (R.le_piHalf_of_cos (R.le_trans (R.le_abs_self' _) (R.le_trans (R.abs_neg_mq hx) (R.ofQ_le (by decide))))
      (R.le_of_le_of_eqv hc (R.eqv_symm (R.cos_neg x))))

theorem R.piHalf_add_third_le : R.Le (R.piHalf + R.ofQ (Q.frac 1 2)) (R.ofQ (qn 2)) :=
  R.le_trans (R.add_le_add R.piHalf_le_85 (R.le_refl _)) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (by decide)))

/-! ### `|arctan t| ≤ π/2` -/

theorem R.abs_arctan_le_piHalf_on {M : Nat} (hM : 1 ≤ M) {y : R} (hy : R.Le (R.abs y) (R.ofQ (qn M))) :
    R.Le (R.abs (R.arctan y)) R.piHalf := by
  obtain ⟨ω, hA⟩ := R.arctan_hasDeriv hM
  have hx0 := R.abs_zero_le M
  have hstep : R.Le (R.ofQ (qn 1) * R.abs (R.mvStep (R.ofQ 0) y (3 * M))) (R.ofQ (Q.frac 1 2)) := by
    have hs : R.Le (R.abs (R.mvStep (R.ofQ 0) y (3 * M))) (R.ofQ (invSucc (3 * M)) * R.ofQ (qn M)) :=
      R.abs_ofQ_mul_le (Q.invSucc_nonneg _) (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [y] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
        fun v => by
          show Q.Eqv (v 0 + -0) (v 0)
          generalize v 0 = a; pring)) hy)
    have h3 : M * (2 + 1) ≤ 3 * M + 1 := Nat.le_trans (Nat.le_of_eq (Nat.mul_comm M 3)) (Nat.le_succ _)
    refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hs) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (qn 1)) (.mul (.const (invSucc (3 * M))) (.const (qn M)))) (e2 := .const (qn M * invSucc (3 * M))) fun _ => by
        show Q.Eqv (qn 1 * (invSucc (3 * M) * qn M)) (qn M * invSucc (3 * M))
        generalize invSucc (3 * M) = i; pring))
      (R.ofQ_le (Q.le_trans (Q.ofNat_mul_invSucc_le (m := 2) h3) (by decide))))
  have claim : ∀ i, i ≤ 3 * M + 1 → R.Le (R.abs (R.arctan (R.mvPt (R.ofQ 0) y (3 * M) i))) R.piHalf := by
    intro i
    induction i with
    | zero =>
      exact fun _ => R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (R.arctan_respects (R.mvPt_zero _ _ _)) R.arctan_zero))
        (R.le_trans (R.le_of_eqv R.abs_zero_eqv) (R.le_trans (R.ofQ_le (by decide)) R.one_le_piHalf))
    | succ i ih =>
      intro hi
      have hi' : i ≤ 3 * M + 1 := Nat.le_trans (Nat.le_succ i) hi
      have hp := R.mvPt_bound hx0 hy (N := 3 * M) (i := i) hi'
      have hp' := R.mvPt_bound hx0 hy (N := 3 * M) (i := i + 1) hi
      have lip := R.mean_value_le hA (fun h => R.arctan_respects h) (B := qn 1) (fun z _ => R.atanF_bound z) (Q.ofNat_nonneg _) hM hp hp'
      have d : R.Eqv (R.abs (R.mvPt (R.ofQ 0) y (3 * M) (i + 1) + -R.mvPt (R.ofQ 0) y (3 * M) i)) (R.abs (R.mvStep (R.ofQ 0) y (3 * M))) :=
        R.abs_respects (R.eqv_trans (R.add_respects (R.mvPt_succ _ _ _ i) (R.eqv_refl _))
          (RE.eqv [R.mvPt (R.ofQ 0) y (3 * M) i, R.mvStep (R.ofQ 0) y (3 * M)] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1)
            fun v => by
              show Q.Eqv (v 0 + v 1 + -v 0) (v 1)
              generalize v 0 = a; generalize v 1 = b; pring))
      have L := R.le_trans lip (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) d)) hstep)
      have prev := ih hi'
      have hc := R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) (R.cos_arctan_ge (R.mvPt (R.ofQ 0) y (3 * M) (i + 1)))
      generalize R.arctan (R.mvPt (R.ofQ 0) y (3 * M) (i + 1)) = X at L hc ⊢
      generalize R.arctan (R.mvPt (R.ofQ 0) y (3 * M) i) = Y at L prev
      have hX : R.Le (R.abs X) (R.ofQ (qn 2)) :=
        R.le_trans (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [X, Y] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by
            show Q.Eqv (v 0) (v 0 + -v 1 + v 1)
            generalize v 0 = a; generalize v 1 = b; pring)) (R.abs_add_le _ _))
          (R.le_trans (R.le_of_le_of_eqv (R.add_le_add L prev) (RE.eqv [R.piHalf] (e1 := .add (.const (Q.frac 1 2)) (.var 0))
            (e2 := .add (.var 0) (.const (Q.frac 1 2))) fun v => by
              show Q.Eqv (Q.frac 1 2 + v 0) (v 0 + Q.frac 1 2)
              generalize v 0 = a; pring)) R.piHalf_add_third_le)
      exact R.abs_le_piHalf_of_cos hX hc
  exact R.le_of_eqv_of_le (R.abs_respects (R.arctan_respects (R.eqv_symm (R.mvPt_last _ _ _)))) (claim _ (Nat.le_refl _))

/-- **`|arctan t| ≤ π/2`** for every real `t`. -/
theorem R.abs_arctan_le_piHalf (y : R) : R.Le (R.abs (R.arctan y)) R.piHalf :=
  R.abs_arctan_le_piHalf_on (M := R.bound y + 1) (Nat.le_add_left 1 _) (R.abs_le_bound1 y)

/-! ### The logarithm off the real axis -/

/-- **`sin (π/2) = 1`.** -/
theorem R.sin_piHalf : R.Eqv (R.sin R.piHalf) (R.ofQ 1) := by
  have h0 : R.Le (R.ofQ 0) (R.sin R.piHalf) :=
    R.le_trans (R.ofQ_le (by decide)) (R.sin_ge_third_realP R.one_le_piHalf R.piHalf_le_two)
  have py := R.cos_sq_add_sin_sq R.piHalf
  have hss : R.Eqv (R.sin R.piHalf * R.sin R.piHalf) (R.ofQ 1) := by
    refine R.eqv_trans ?_ py
    refine R.eqv_trans (RE.eqv [R.sin R.piHalf] (e1 := .mul (.var 0) (.var 0)) (e2 := .add (.mul (.const 0) (.const 0)) (.mul (.var 0) (.var 0)))
      fun v => by
        show Q.Eqv (v 0 * v 0) (0 * 0 + v 0 * v 0)
        generalize v 0 = a; pring) ?_
    exact R.add_respects (R.mul_respects (R.eqv_symm R.cos_piHalf) (R.eqv_symm R.cos_piHalf)) (R.eqv_refl _)
  exact C.R.eq_one_of_sq h0 hss

theorem R.cos_piHalf_sub (φ : R) : R.Eqv (R.cos (R.piHalf + -φ)) (R.sin φ) := by
  refine R.eqv_trans (R.cos_add _ _) (R.eqv_trans (R.add_respects (R.mul_respects R.cos_piHalf (R.eqv_refl _))
    (R.neg_respects (R.mul_respects R.sin_piHalf (R.sin_neg φ)))) ?_)
  exact RE.eqv [R.cos (-φ), R.sin φ] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.neg (.var 1))))) (e2 := .var 1) fun v => by
    show Q.Eqv (0 * v 0 + -(1 * -v 1)) (v 1)
    generalize v 0 = a; generalize v 1 = b; pring

theorem R.sin_piHalf_sub (φ : R) : R.Eqv (R.sin (R.piHalf + -φ)) (R.cos φ) := by
  refine R.eqv_trans (R.sin_add _ _) (R.eqv_trans (R.add_respects (R.mul_respects R.sin_piHalf (R.cos_neg φ))
    (R.mul_respects R.cos_piHalf (R.eqv_refl _))) ?_)
  exact RE.eqv [R.cos φ, R.sin (-φ)] (e1 := .add (.mul (.const 1) (.var 0)) (.mul (.const 0) (.var 1))) (e2 := .var 0) fun v => by
    show Q.Eqv (1 * v 0 + 0 * v 1) (v 0)
    generalize v 0 = a; generalize v 1 = b; pring

namespace C

/-- **The logarithm on `im z > 0`**: `½ log |z|² + i (π/2 − arctan (re/im))`. -/
def logUp (z : C) (hb : R.PosBound z.im) : C :=
  ⟨R.ofQ qhalf * R.log (z.im * z.im + z.re * z.re) (hb.sumSq z.re), R.piHalf + -R.arctan (z.re * R.inv z.im hb)⟩

/-- **`exp (logUp z) = z`** for `im z > 0`. -/
theorem exp_logUp (z : C) (hb : R.PosBound z.im) : Eqv (cexp (logUp z hb)) z := by
  refine eqv_trans (cexp_parts _) ?_
  have hρ := R.exp_half_log_sq (hb.sumSq z.re)
  have hat := R.mul_div_cancel hb z.re
  have hc := R.cos_arctan_sq (z.re * R.inv z.im hb)
  have hc0 := R.le_trans (R.ofQ_le (Q.invSucc_nonneg _)) (R.cos_arctan_ge (z.re * R.inv z.im hb))
  have hs := R.sin_arctan (z.re * R.inv z.im hb)
  have hρ0 := (R.expPosBound (R.ofQ (invSucc 1) * R.log (z.im * z.im + z.re * z.re) (hb.sumSq z.re))).nonneg
  have hge := hb.ge
  have cθ := R.cos_piHalf_sub (R.arctan (z.re * R.inv z.im hb))
  have sθ := R.sin_piHalf_sub (R.arctan (z.re * R.inv z.im hb))
  show Eqv ⟨R.exp (R.ofQ (invSucc 1) * R.log (z.im * z.im + z.re * z.re) (hb.sumSq z.re)) * R.cos (R.piHalf + -R.arctan (z.re * R.inv z.im hb)),
    R.exp (R.ofQ (invSucc 1) * R.log (z.im * z.im + z.re * z.re) (hb.sumSq z.re)) * R.sin (R.piHalf + -R.arctan (z.re * R.inv z.im hb))⟩ z
  generalize R.exp (R.ofQ (invSucc 1) * R.log (z.im * z.im + z.re * z.re) (hb.sumSq z.re)) = ρ at hρ hρ0 ⊢
  generalize R.cos (R.piHalf + -R.arctan (z.re * R.inv z.im hb)) = cT at cθ ⊢
  generalize R.sin (R.piHalf + -R.arctan (z.re * R.inv z.im hb)) = sT at sθ ⊢
  generalize R.sin (R.arctan (z.re * R.inv z.im hb)) = sn at hs cθ
  generalize R.cos (R.arctan (z.re * R.inv z.im hb)) = c at hc hc0 hs sθ
  generalize z.re * R.inv z.im hb = t at hat hc hs
  have sq := R.log_re_sq hρ hat hc
  have ρc := R.eqv_symm (R.eqv_of_sq_eqv hge (R.mul_nonneg hρ0 hc0) (R.eqv_symm sq))
  refine ⟨?_, R.eqv_trans (R.mul_respects (R.eqv_refl _) sθ) ρc⟩
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans cθ hs)) (R.eqv_trans (RE.eqv [ρ, t, c]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) fun v => by
      show Q.Eqv (v 0 * (v 1 * v 2)) (v 0 * v 2 * v 1)
      generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; pring) ?_)
  show R.Eqv (ρ * c * t) z.re
  exact R.eqv_trans (R.mul_respects ρc (R.eqv_refl _)) hat

/-- **The logarithm on `im z < 0`**: `conj (logUp (conj z))`. -/
def logDown (z : C) (hb : R.PosBound (-z.im)) : C := conj (logUp (conj z) hb)

/-- **`exp (logDown z) = z`** for `im z < 0`. -/
theorem exp_logDown (z : C) (hb : R.PosBound (-z.im)) : Eqv (cexp (logDown z hb)) z :=
  eqv_trans (exp_conj _) (eqv_trans (conj_respects (exp_logUp (conj z) hb)) (conj_conj z))

end C

end TDLean.PureReal
