/-
  TDLean.Constructive.CxNewmanEst -- **pointwise bounds on Newman's contour**.

  Right of `Re s = 1`: `x ‖F(s)‖ ≤ 48 e` for `x = Re s − 1 ∈ [1/(j+1), n+1]` (`Cx.nF_right`),
  from the tail bound `x ‖Φ(s)/s − F_{n+1}‖ ≤ 24 (n+2)^{−x}` and `‖N^{s−1}‖ ≤ 2 (n+3)^x`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTruncBound
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem rs_alg (A K F1 Fn : Cx) :
    Eqv ((A + -K) + -(F1 + -K) + -(Fn + -F1)) (A + -Fn) :=
  ⟨RE.eqv [A.re, A.im, K.re, K.im, F1.re, F1.im, Fn.re, Fn.im]
    (e1 := (.add (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 4) (.neg (.var 2)))))
      (.neg (.add (.var 6) (.neg (.var 4))))))
    (e2 := (.add (.var 0) (.neg (.var 6))))
    fun v => by qring,
  RE.eqv [A.re, A.im, K.re, K.im, F1.re, F1.im, Fn.re, Fn.im]
    (e1 := (.add (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.var 5) (.neg (.var 3)))))
      (.neg (.add (.var 7) (.neg (.var 5))))))
    (e2 := (.add (.var 1) (.neg (.var 7))))
    fun v => by qring⟩

/-- `g̃ − tsum = Φ(s)/s − F_{n+1}` on `Re s > 1`. -/
theorem gt_sub_tsum {T X n j : Nat} {s : Cx} (hs : (nwR T X).In s) (h0 : ZHalf j s)
    (a : Apart0 s) :
    Eqv (gTot T X s + -hd s + -tsum s n)
      (Ls isPrimeB j s h0 * inv s a + -Fk s a ⟨j, pdom_of_zhalf h0⟩ (n + 1)) := by
  have g := gTot_phi (nwR_in_wide hs) h0
  have hh := hd_eq s a ⟨j, pdom_of_zhalf h0⟩
  have ht := tsum_eq s a ⟨j, pdom_of_zhalf h0⟩ n
  have hi : Eqv (inv s ⟨1, (nwReg T X).half s (nwR_in_wide hs)⟩) (inv s a) :=
    inv_respects (eqv_refl s) _ a
  exact eqv_trans (add_respects (add_respects (eqv_trans g (add_respects (mul_respects
    (eqv_refl _) hi) (eqv_refl _))) (neg_respects hh)) (neg_respects ht)) (rs_alg _ _ _ _)

/-- `‖N^{s−1}‖ ≤ 2 e^{(Re s − 1) log N}`. -/
theorem eN_bd (n : Nat) (s : Cx) :
    R.Le (norm (eN n s)) (R.ofQ (mq 2) * R.exp ((s.re + -R.ofQ 1) * R.lnat (n + 2))) :=
  R.le_trans (norm_exp_le2 _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv
    (R.exp_respects (RE.eqv [s.re, s.im, R.lnat (n + 2)]
      (e1 := .add (.mul (.add (.var 0) (.neg (.const 1))) (.var 2))
        (.neg (.mul (.add (.var 1) (.neg (.const 0))) (.const 0))))
      (e2 := .mul (.add (.var 0) (.neg (.const 1))) (.var 2)) fun v => by qringc))))

/-- **Right of `Re s = 1`**: `x ‖F(s)‖ ≤ 48 e` for `1/(j+1) ≤ x = Re s − 1 ≤ n + 1`. -/
theorem nF_right {T X n j : Nat} {s : Cx} (hs : (nwR T X).In s) (h0 : ZHalf j s)
    (hxn : R.Le (s.re + -R.ofQ 1) (R.ofQ (mq (n + 1)))) :
    R.Le ((s.re + -R.ofQ 1) * norm (nF T X n s)) (R.ofQ (mq 48) * R.exp (R.ofQ 1)) := by
  have hx0 : R.Le (R.ofQ 0) (s.re + -R.ofQ 1) := R.le_trans (R.ofQ_le (invSucc_nonneg j))
    (x_ge h0)
  have ha : R.Le (R.ofQ (invSucc 0)) (norm s) :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0))
      (e2 := .add (.const 1) (.const 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) (R.add_le_add (R.le_refl _)
        (R.ofQ_le (invSucc_nonneg j)))) (R.le_trans h0 (R.le_trans (R.le_abs_self' _)
          (abs_re_le s)))
  have tb := tail_bound s ⟨0, ha⟩ ⟨j, pdom_of_zhalf h0⟩ h0 hxn (M := n + 1) (by omega)
  have e1 := gt_sub_tsum (n := n) hs h0 ⟨0, ha⟩
  have hE := eN_bd n s
  have hr0 := R.rpow_nonneg (s.re + -R.ofQ 1) (n + 1)
  -- `x ‖(g̃ − tsum) N^{s−1}‖ ≤ (x ‖g̃ − tsum‖) ‖N^{s−1}‖`
  have hn : R.Le ((s.re + -R.ofQ 1) * norm (nF T X n s))
      (((s.re + -R.ofQ 1) * norm (Ls isPrimeB j s h0 * inv s ⟨0, ha⟩ +
        -Fk s ⟨0, ha⟩ ⟨j, pdom_of_zhalf h0⟩ (n + 1))) * norm (eN n s)) := by
    refine R.le_trans (R.mul_le_mul_left' hx0 (R.le_trans (norm_mul_le _ _)
      (R.mul_le_mul_nonneg (R.le_of_eqv (norm_respects e1)) (norm_nonneg _)))) (R.le_of_eqv ?_)
    exact RE.eqv [s.re + -R.ofQ 1, norm (Ls isPrimeB j s h0 * inv s ⟨0, ha⟩ +
        -Fk s ⟨0, ha⟩ ⟨j, pdom_of_zhalf h0⟩ (n + 1)), norm (eN n s)]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      fun v => by qring
  refine R.le_trans hn (R.le_trans (rmul_le2 tb hE (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
    hr0) (norm_nonneg _)) ?_)
  -- `(n+2)^{−x} (n+3)^x ≤ e^{x/(n+2)} ≤ e`
  have hgap := R.lnat_gap_up (n + 1)
  have hy1 : R.Le ((s.re + -R.ofQ 1) * (R.lnat (n + 1 + 1) + -R.lnat (n + 1))) (R.ofQ 1) :=
    R.le_trans (rmul_le2 hxn hgap (R.ofQ_le (ofInt_nonneg _)) (R.sub_nonneg (R.lnat_le
      (Nat.le_succ _)))) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (n + 1)))
        (.const (invSucc (n + 1)))) (e2 := .const (ofInt ((n + 1 : Nat) : Int) * invSucc (n + 1)))
        fun _ => Q.eqv_refl _)) (R.ofQ_le (Q.le_trans (ofInt_mul_invSucc_le (m := 0)
          (by omega)) (by unfold Q.Le invSucc; decide))))
  have p3 : R.Le (R.rpowNeg (s.re + -R.ofQ 1) (n + 1) *
      R.exp ((s.re + -R.ofQ 1) * R.lnat (n + 2))) (R.exp (R.ofQ 1)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.exp_respects (RE.eqv
      [s.re + -R.ofQ 1, R.lnat (n + 1), R.lnat (n + 1 + 1)]
      (e1 := .add (.neg (.mul (.var 0) (.var 1))) (.mul (.var 0) (.var 2)))
      (e2 := .mul (.var 0) (.add (.var 2) (.neg (.var 1)))) fun v => by qring))))
      (R.exp_mono hy1)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.rpowNeg (s.re + -R.ofQ 1) (n + 1),
      R.exp ((s.re + -R.ofQ 1) * R.lnat (n + 2))]
    (e1 := .mul (.mul (.const (mq 24)) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
    (e2 := .mul (.const (mq 48)) (.mul (.var 0) (.var 1))) fun v => by qr2)) ?_
  exact R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) p3

/-! ## Bounds on the sides right of `Re s = 1` (Newman's rectangle with `X = T + 1`, `R = T + 1`) -/

theorem x_le_of_in {T : Nat} {s : Cx} (hs : (nwR T (T + 1)).In s) :
    R.Le (s.re + -R.ofQ 1) (R.ofQ (mq (T + 1))) :=
  R.le_trans (R.add_le_add hs.1.2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (mq (T + 1 + 1))) (.neg (.const 1))) (e2 := .const (mq (T + 1)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mq, ofInt,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
      first | iring | (push_cast; iring)))

theorem mq_mul_inv_le (B : Nat) : Q.Le (mq B * invSucc B) 1 :=
  Q.le_trans (ofInt_mul_invSucc_le (m := 0) (by omega)) (by unfold Q.Le invSucc; decide)

/-- **The top and bottom right of `Re s = 1`**: `‖F N‖ ≤ (144 e + 3)/R²`. -/
theorem nFk_topB {T n : Nat} (hTn : T ≤ n) {s : Cx} (hs : (nwR T (T + 1)).In s)
    (hx0 : R.Le (R.ofQ 0) (s.re + -R.ofQ 1))
    (habs : R.Eqv (R.abs (s.im + -R.ofQ 0)) (R.ofQ (mq (T + 1))))
    (hsq : R.Eqv ((s.im + -R.ofQ 0) * (s.im + -R.ofQ 0)) (R.ofQ (mq ((T + 1) * (T + 1))))) :
    R.Le (norm (nF T (T + 1) n s * nkern T (nkm T) s))
      (R.ofQ (nq T) * (R.ofQ (mq 144) * R.exp (R.ofQ 1) + R.ofQ (mq 3))) := by
  have hxT := x_le_of_in hs
  have hax : R.Eqv (R.abs (s.re + -R.ofQ 1)) (s.re + -R.ofQ 1) := R.abs_of_nonneg hx0
  have hfar : Far 1 0 0 s := Or.inr (R.le_trans (R.ofQ_le (Q.le_trans (invSucc_le_one 0)
    one_le_mq)) (R.le_of_eqv (R.eqv_symm habs)))
  have hk := nkern_top (Rp := T) (E' := nE0 T) (Nat.zero_le _) hfar hsq (R.le_of_eqv habs)
    (R.le_trans (R.le_of_eqv hax) hxT)
  have hk' : R.Le (norm (nkern T (nkm T) s)) ((s.re + -R.ofQ 1) * R.ofQ (mq 3 * nq T)) :=
    R.le_trans hk (R.mul_le_mul_nonneg (R.le_of_eqv hax) (R.ofQ_le (Q.mul_nonneg
      (ofInt_nonneg _) (invSucc_nonneg _))))
  have hq0 : R.Le (R.ofQ 0) (R.ofQ (nq T)) := R.ofQ_le (invSucc_nonneg _)
  have he := R.exp_nonneg (R.ofQ 1)
  have hfin : R.Le (R.ofQ (nq T) * (R.ofQ (mq 144) * R.exp (R.ofQ 1)))
      (R.ofQ (nq T) * (R.ofQ (mq 144) * R.exp (R.ofQ 1) + R.ofQ (mq 3))) :=
    R.mul_le_mul_left' hq0 (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq 144) * R.exp (R.ofQ 1)]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2)) (R.add_le_add
        (R.le_refl _) (R.ofQ_le (ofInt_nonneg _))))
  obtain ⟨_, _, BF, _, _, hb, _⟩ := holo_nF T (T + 1) n
  rcases R.Lt.cotrans (R.gapLt BF) (s.re + -R.ofQ 1) with h | h
  · have hz : ZHalf (4 * BF + 3) s := R.le_trans (R.add_le_add (R.le_refl _) (R.le_of_lt h))
      (R.le_of_eqv (RE.eqv [s.re] (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1))))
        (e2 := .var 0) fun v => by qringc))
    have nr := nF_right (n := n) hs hz (R.le_trans hxT (R.ofQ_le (ofInt_le (Int.ofNat_le.2
      (by omega)))))
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg _) hk')
      (R.le_trans (R.le_of_eqv (RE.eqv [norm (nF T (T + 1) n s), s.re + -R.ofQ 1]
        (e1 := .mul (.var 0) (.mul (.var 1) (.const (mq 3 * nq T))))
        (e2 := .mul (.mul (.var 1) (.var 0)) (.const (mq 3 * nq T))) fun v => by qring))
        (R.le_trans (R.mul_le_mul_nonneg nr (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
          (invSucc_nonneg _)))) (R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.ofQ 1)]
            (e1 := .mul (.mul (.const (mq 48)) (.var 0)) (.const (mq 3 * nq T)))
            (e2 := .mul (.const (nq T)) (.mul (.const (mq 144)) (.var 0))) fun v => by
              simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num,
                mul_den, mq, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring))) hfin))))
  · have hxs : R.Le (s.re + -R.ofQ 1) (R.ofQ (invSucc BF)) := R.le_of_lt h
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (hb s hs) (R.le_trans hk'
      (R.mul_le_mul_nonneg hxs (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))))
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq BF)) (.mul (.const (invSucc BF)) (.const (mq 3 * nq T))))
      (e2 := .mul (.const (mq BF * invSucc BF)) (.const (mq 3 * nq T))) fun v => by qr2))
      (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (mq_mul_inv_le BF)) (R.ofQ_le (Q.mul_nonneg
        (ofInt_nonneg _) (invSucc_nonneg _)))) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (mq 3 * nq T)))
      (e2 := .mul (.const (nq T)) (.const (mq 3))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
        first | iring | (push_cast; iring))) (R.mul_le_mul_left' hq0 ?_)
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 3))
      (e2 := .add (.const 0) (.const (mq 3))) fun v => by qr2)) (R.add_le_add
        (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) he) (R.le_refl _))

/-- **The right side**: `‖F N‖ ≤ 144 e/R²`. -/
theorem nFk_rightB {T n : Nat} (hTn : T ≤ n) {s : Cx} (hs : (nwR T (T + 1)).In s)
    (hre : R.Eqv s.re (R.ofQ (mq (T + 1 + 1))))
    (him : R.Le (R.abs (s.im + -R.ofQ 0)) (R.ofQ (mq (T + 1)))) :
    R.Le (norm (nF T (T + 1) n s * nkern T (nkm T) s))
      (R.ofQ (nq T) * (R.ofQ (mq 144) * R.exp (R.ofQ 1))) := by
  have hx : R.Eqv (s.re + -R.ofQ 1) (R.ofQ (mq (T + 1))) :=
    R.eqv_trans (R.add_respects hre (R.eqv_refl _)) (RE.eqv []
      (e1 := .add (.const (mq (T + 1 + 1))) (.neg (.const 1))) (e2 := .const (mq (T + 1)))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mq,
          ofInt, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
        first | iring | (push_cast; iring))
  have hax : R.Eqv (R.abs (s.re + -R.ofQ 1)) (R.ofQ (mq (T + 1))) :=
    R.eqv_trans (R.abs_respects hx) (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _)))
  have hsq : R.Eqv ((s.re + -R.ofQ 1) * (s.re + -R.ofQ 1)) (R.ofQ (mq ((T + 1) * (T + 1)))) :=
    R.eqv_trans (R.mul_respects hx hx) (RE.eqv []
      (e1 := .mul (.const (mq (T + 1))) (.const (mq (T + 1))))
      (e2 := .const (mq ((T + 1) * (T + 1)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
          Int.natCast_mul]; first | iring | (push_cast; iring))
  have hfar : Far 1 0 0 s := Or.inl (R.le_trans (R.ofQ_le (Q.le_trans (invSucc_le_one 0)
    one_le_mq)) (R.le_of_eqv (R.eqv_symm hax)))
  have hk := nkern_right (Rp := T) (E' := nE0 T) (Nat.zero_le _) hfar hsq (R.le_of_eqv hax) him
  have hz : ZHalf 0 s := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const 1) (.const (invSucc 0))) (e2 := .const (1 + invSucc 0))
    fun _ => Q.eqv_refl _)) (R.ofQ_le (by
      unfold Q.Le invSucc mq ofInt; simp only [add_num, add_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)))
    (R.le_of_eqv (R.eqv_symm hre))
  have nr := nF_right (n := n) hs hz (R.le_trans (R.le_of_eqv hx) (R.ofQ_le (ofInt_le (Int.ofNat_le.2
    (by omega)))))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg _) hk) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm (nF T (T + 1) n s)]
    (e1 := .mul (.var 0) (.const (mq 3 * (mq (T + 1) * nq T))))
    (e2 := .mul (.mul (.const (mq (T + 1))) (.var 0)) (.const (mq 3 * nq T))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num, mul_den, mq,
        ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring))) ?_
  refine R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv
    (R.eqv_symm hx)) (norm_nonneg _)) nr) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
      (invSucc_nonneg _)))) (R.le_of_eqv ?_)
  exact RE.eqv [R.exp (R.ofQ 1)]
    (e1 := .mul (.mul (.const (mq 48)) (.var 0)) (.const (mq 3 * nq T)))
    (e2 := .mul (.const (nq T)) (.mul (.const (mq 144)) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num, mul_den, mq,
        ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

/-! ## Bounds left of `Re s = 1` -/

theorem abs_of_nonpos' {x : R} (hx : R.Le x (R.ofQ 0)) : R.Eqv (R.abs x) (-x) :=
  R.eqv_trans (R.eqv_symm (R.eqv_trans (R.abs_respects (RE.eqv [x] (e1 := .neg (.neg (.var 0)))
    (e2 := .var 0) fun v => by qring)) (R.eqv_refl _)) |> fun h => R.eqv_trans
      (R.eqv_symm (R.abs_neg_eqv (-x)) |> fun h' => R.eqv_trans (R.abs_respects (RE.eqv [x]
        (e1 := .var 0) (e2 := .neg (.neg (.var 0))) fun v => by qring)) (R.abs_neg_eqv _))
      (R.eqv_refl _)) (R.abs_of_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
        (e2 := .neg (.const 0)) fun v => by qr2)) (R.neg_le_neg hx)))

/-- **`|x| e^{xL} ≤ 1/(J+1) + e^{−L/(4J+4)}`** for `−1 ≤ x ≤ 0`, `L ≥ 0`. -/
theorem small_xe {x L : R} (hx : R.Le x (R.ofQ 0)) (hx1 : R.Le (-x) (R.ofQ 1))
    (hL : R.Le (R.ofQ 0) L) (J : Nat) :
    R.Le (R.abs x * R.exp (x * L))
      (R.ofQ (invSucc J) + R.exp (-(R.ofQ (invSucc (4 * J + 3)) * L))) := by
  have ha := abs_of_nonpos' hx
  have hE := R.exp_nonneg (x * L)
  have hE' := R.exp_nonneg (-(R.ofQ (invSucc (4 * J + 3)) * L))
  have hJ := R.ofQ_le (invSucc_nonneg J)
  rcases R.Lt.cotrans (R.gapLt J) (-x) with h | h
  · have hxe : R.Le (R.exp (x * L)) (R.exp (-(R.ofQ (invSucc (4 * J + 3)) * L))) := by
      refine R.exp_mono (R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.le_of_eqv (RE.eqv [x]
        (e1 := .var 0) (e2 := .neg (.neg (.var 0))) fun v => by qring)) (R.neg_le_neg
          (R.le_of_lt h))) hL) (R.le_of_eqv (RE.eqv [L]
        (e1 := .mul (.neg (.const (invSucc (4 * J + 3)))) (.var 0))
        (e2 := .neg (.mul (.const (invSucc (4 * J + 3))) (.var 0))) fun v => by qring)))
    refine R.le_trans (rmul_le2 (R.le_trans (R.le_of_eqv ha) hx1) hxe (R.ofQ_le (by
      unfold Q.Le; decide)) hE) ?_
    exact R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-(R.ofQ (invSucc (4 * J + 3)) * L))]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .add (.const 0) (.var 0)) fun v => by qr2))
      (R.add_le_add hJ (R.le_refl _))
  · have hxe : R.Le (R.exp (x * L)) (R.ofQ 1) :=
      R.le_trans (R.exp_mono (R.le_trans (R.mul_le_mul_nonneg hx hL) (R.le_of_eqv (RE.eqv [L]
        (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun v => by qr2))))
        (R.le_of_eqv R.exp_zero)
    refine R.le_trans (rmul_le2 (R.le_trans (R.le_of_eqv ha) (R.le_of_lt h)) hxe hJ hE) ?_
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc J)) (.const 1))
      (e2 := .add (.const (invSucc J)) (.const 0)) fun v => by qr2))
      (R.add_le_add (R.le_refl _) hE')

/-- `g̃ = g − hd`. -/
abbrev gH (T X : Nat) (s : Cx) : Cx := gTot T X s + -hd s

/-- **The top and bottom left of `Re s = 1`, the `g̃` part**. -/
theorem gH_topA {T n BG : Nat} {s : Cx} (hs : (nwR T (T + 1)).In s)
    (hBG : R.Le (norm (gH T (T + 1) s)) (R.ofQ (mq BG)))
    (hx0 : R.Le (s.re + -R.ofQ 1) (R.ofQ 0))
    (habs : R.Eqv (R.abs (s.im + -R.ofQ 0)) (R.ofQ (mq (T + 1))))
    (hsq : R.Eqv ((s.im + -R.ofQ 0) * (s.im + -R.ofQ 0)) (R.ofQ (mq ((T + 1) * (T + 1)))))
    (J : Nat) :
    R.Le (norm (gH T (T + 1) s * eN n s * nkern T (nkm T) s))
      (R.ofQ (mq 6 * mq BG * nq T) * (R.ofQ (invSucc J) +
        R.exp (-(R.ofQ (invSucc (4 * J + 3)) * R.lnat (n + 2))))) := by
  have hx1 : R.Le (-(s.re + -R.ofQ 1)) (R.ofQ 1) :=
    R.le_trans (R.neg_le_neg (R.add_le_add hs.1.1 (R.le_refl _))) (R.le_of_eqv_of_le
      (RE.eqv [] (e1 := .neg (.add (.const (1 + -invSucc (nwE T))) (.neg (.const 1))))
        (e2 := .const (invSucc (nwE T))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
            invSucc, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
            Int.natCast_mul]; first | iring | (push_cast; iring)) (R.ofQ_le (invSucc_le_one _)))
  have ha := abs_of_nonpos' hx0
  have hax : R.Le (R.abs (s.re + -R.ofQ 1)) (R.ofQ (mq (T + 1))) :=
    R.le_trans (R.le_of_eqv ha) (R.le_trans hx1 (R.ofQ_le one_le_mq))
  have hfar : Far 1 0 0 s := Or.inr (R.le_trans (R.ofQ_le (Q.le_trans (invSucc_le_one 0)
    one_le_mq)) (R.le_of_eqv (R.eqv_symm habs)))
  have hk := nkern_top (Rp := T) (E' := nE0 T) (Nat.zero_le _) hfar hsq (R.le_of_eqv habs) hax
  have hE := eN_bd n s
  have hL : R.Le (R.ofQ 0) (R.lnat (n + 2)) := R.lnat_nonneg _
  have sx := small_xe hx0 hx1 hL J
  have hq := Q.mul_nonneg (ofInt_nonneg 3) (invSucc_nonneg (T * T + 2 * T))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_trans (norm_mul_le _ _)
    (rmul_le2 hBG hE (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))) hk (R.mul_nonneg
      (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)))
    (norm_nonneg _)) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp ((s.re + -R.ofQ 1) * R.lnat (n + 2)),
      R.abs (s.re + -R.ofQ 1)]
    (e1 := .mul (.mul (.const (mq BG)) (.mul (.const (mq 2)) (.var 0)))
      (.mul (.var 1) (.const (mq 3 * nq T))))
    (e2 := .mul (.const (mq 6 * mq BG * nq T)) (.mul (.var 1) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv; simp only [mul_num,
        mul_den, mq, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring))) ?_
  exact R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _)
    (ofInt_nonneg _)) (invSucc_nonneg _))) sx

/-- **The left side, the `g̃` part**: `≤ 2 BG N^{−ε} (2(E+1) + T + 2)`. -/
theorem gH_leftA {T n BG : Nat} {s : Cx}
    (hBG : R.Le (norm (gH T (T + 1) s)) (R.ofQ (mq BG)))
    (hre : R.Eqv s.re (R.ofQ (1 + -invSucc (nwE T))))
    (him : R.Le (R.abs (s.im + -R.ofQ 0)) (R.ofQ (mq (T + 1)))) :
    R.Le (norm (gH T (T + 1) s * eN n s * nkern T (nkm T) s))
      (R.ofQ (mq 2 * mq BG * mq (2 * (nwE T + 1) + (T + 2))) *
        R.exp (-(R.ofQ (invSucc (nwE T)) * R.lnat (n + 2)))) := by
  have hx : R.Eqv (s.re + -R.ofQ 1) (-R.ofQ (invSucc (nwE T))) :=
    R.eqv_trans (R.add_respects hre (R.eqv_refl _)) (RE.eqv []
      (e1 := .add (.const (1 + -invSucc (nwE T))) (.neg (.const 1)))
      (e2 := .neg (.const (invSucc (nwE T)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          invSucc, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          Int.natCast_mul]; first | iring | (push_cast; iring))
  have hax : R.Eqv (R.abs (s.re + -R.ofQ 1)) (R.ofQ (invSucc (nwE T))) :=
    R.eqv_trans (R.abs_respects hx) (R.eqv_trans (R.abs_neg_eqv _) (R.abs_of_nonneg
      (R.ofQ_le (invSucc_nonneg _))))
  have hfar : Far 1 0 (nwE T) s := Or.inl (R.le_of_eqv (R.eqv_symm hax))
  have hk := nkern_far (Rp := T) (E' := nE0 T) (Nat.le_succ _) hfar
  have hn1 : R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (mq (T + 2))) := by
    change R.Le (R.abs (s.re + -R.ofQ 1) + R.abs (s.im + -R.ofQ 0)) _
    exact R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv hax) (R.ofQ_le (invSucc_le_one _)))
      him) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (mq (T + 1))))
        (e2 := .const (mq (T + 2))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt,
            show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
          first | iring | (push_cast; iring)))
  have hk' : R.Le (norm (nkern T (nkm T) s)) (R.ofQ (mq (2 * (nwE T + 1) + (T + 2)))) :=
    R.le_trans hk (R.le_trans (R.add_le_add (R.le_refl _) (rmul_le2 hn1 (R.ofQ_le
      (invSucc_le_one _)) (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _))))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (2 * (nwE T + 1))))
        (.mul (.const (mq (T + 2))) (.const 1)))
        (e2 := .const (mq (2 * (nwE T + 1) + (T + 2)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq,
            ofInt, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
            Int.natCast_mul]; first | iring | (push_cast; iring))))
  have hE : R.Le (norm (eN n s)) (R.ofQ (mq 2) *
      R.exp (-(R.ofQ (invSucc (nwE T)) * R.lnat (n + 2)))) :=
    R.le_trans (eN_bd n s) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv
      (R.exp_respects (R.eqv_trans (R.mul_respects hx (R.eqv_refl _)) (RE.eqv [R.lnat (n + 2)]
        (e1 := .mul (.neg (.const (invSucc (nwE T)))) (.var 0))
        (e2 := .neg (.mul (.const (invSucc (nwE T))) (.var 0))) fun v => by qring)))))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_trans (norm_mul_le _ _)
    (rmul_le2 hBG hE (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))) hk' (R.mul_nonneg
      (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)))
    (norm_nonneg _)) (R.le_of_eqv ?_))
  exact RE.eqv [R.exp (-(R.ofQ (invSucc (nwE T)) * R.lnat (n + 2)))]
    (e1 := .mul (.mul (.const (mq BG)) (.mul (.const (mq 2)) (.var 0)))
      (.const (mq (2 * (nwE T + 1) + (T + 2)))))
    (e2 := .mul (.const (mq 2 * mq BG * mq (2 * (nwE T + 1) + (T + 2)))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv; simp only [mul_num, mul_den, mq,
        ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **The top and bottom of the far-left rectangle, the `tsum` part**: `≤ 240 e (e+1)/R²`. -/
theorem tsum_topW {T n : Nat} (hTn : T ≤ n + 2) {s : Cx}
    (hx0 : R.Le (s.re + -R.ofQ 1) (R.ofQ 0))
    (hxT : R.Le (-(s.re + -R.ofQ 1)) (R.ofQ (mq (T + 1))))
    (habs : R.Eqv (R.abs (s.im + -R.ofQ 0)) (R.ofQ (mq (T + 1))))
    (hsq : R.Eqv ((s.im + -R.ofQ 0) * (s.im + -R.ofQ 0)) (R.ofQ (mq ((T + 1) * (T + 1))))) :
    R.Le (norm (tsum s n * eN n s * nkern T (nkm T) s))
      (R.ofQ (mq 3 * nq T) * (R.ofQ (mq 80) * (R.exp (R.ofQ 1) * (R.exp (R.ofQ 1) +
        R.ofQ 1)))) := by
  have ha := abs_of_nonpos' hx0
  have hy : R.Eqv (yL s) (-(s.re + -R.ofQ 1)) :=
    RE.eqv [s.re] (e1 := .add (.const 1) (.neg (.var 0)))
      (e2 := .neg (.add (.var 0) (.neg (.const 1)))) fun v => by qringc
  have hy0 : R.Le (R.ofQ 0) (yL s) := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by qr2)) (R.neg_le_neg hx0))
    (R.le_of_eqv (R.eqv_symm hy))
  have hyN : R.Le (yL s) (R.ofQ (mq (n + 3))) := R.le_trans (R.le_of_eqv hy) (R.le_trans hxT
    (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (by omega)))))
  have tl := tsum_left s n hy0 hyN
  have hfar : Far 1 0 0 s := Or.inr (R.le_trans (R.ofQ_le (Q.le_trans (invSucc_le_one 0)
    one_le_mq)) (R.le_of_eqv (R.eqv_symm habs)))
  have hk := nkern_top (Rp := T) (E' := nE0 T) (Nat.zero_le _) hfar hsq (R.le_of_eqv habs)
    (R.le_trans (R.le_of_eqv ha) hxT)
  have hk' : R.Le (norm (nkern T (nkm T) s)) (yL s * R.ofQ (mq 3 * nq T)) :=
    R.le_trans hk (R.le_of_eqv (R.mul_respects (R.eqv_trans ha (R.eqv_symm hy)) (R.eqv_refl _)))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg _) hk')
    (R.le_trans (R.le_trans (R.mul_le_mul_nonneg (norm_mul_le _ _) (R.mul_nonneg hy0
      (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))))) (R.le_of_eqv (RE.eqv
        [norm (tsum s n), norm (eN n s), yL s]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.const (mq 3 * nq T))))
        (e2 := .mul (.const (mq 3 * nq T)) (.mul (.var 2) (.mul (.var 0) (.var 1))))
        fun v => by qring))) (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
          (invSucc_nonneg _))) tl)))

/-- **The left side of the far-left rectangle, the `tsum` part**: `≤ 240 e (e+1)/R²`. -/
theorem tsum_leftW {T n : Nat} (hTn : T ≤ n + 2) {s : Cx}
    (hre : R.Eqv s.re (R.ofQ (-mq T)))
    (him : R.Le (R.abs (s.im + -R.ofQ 0)) (R.ofQ (mq (T + 1)))) :
    R.Le (norm (tsum s n * eN n s * nkern T (nkm T) s))
      (R.ofQ (mq 3 * nq T) * (R.ofQ (mq 80) * (R.exp (R.ofQ 1) * (R.exp (R.ofQ 1) +
        R.ofQ 1)))) := by
  have hx : R.Eqv (s.re + -R.ofQ 1) (-R.ofQ (mq (T + 1))) :=
    R.eqv_trans (R.add_respects hre (R.eqv_refl _)) (RE.eqv []
      (e1 := .add (.const (-mq T)) (.neg (.const 1))) (e2 := .neg (.const (mq (T + 1))))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mq,
          ofInt, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, Int.natCast_mul]
        first | iring | (push_cast; iring))
  have hy : R.Eqv (yL s) (R.ofQ (mq (T + 1))) :=
    R.eqv_trans (RE.eqv [s.re] (e1 := .add (.const 1) (.neg (.var 0)))
      (e2 := .neg (.add (.var 0) (.neg (.const 1)))) fun v => by qringc)
      (R.eqv_trans (R.neg_respects hx) (RE.eqv [] (e1 := .neg (.neg (.const (mq (T + 1)))))
        (e2 := .const (mq (T + 1))) fun v => by qr2))
  have hax : R.Eqv (R.abs (s.re + -R.ofQ 1)) (R.ofQ (mq (T + 1))) :=
    R.eqv_trans (R.abs_respects hx) (R.eqv_trans (R.abs_neg_eqv _) (R.abs_of_nonneg
      (R.ofQ_le (ofInt_nonneg _))))
  have hsq : R.Eqv ((s.re + -R.ofQ 1) * (s.re + -R.ofQ 1)) (R.ofQ (mq ((T + 1) * (T + 1)))) :=
    R.eqv_trans (R.mul_respects hx hx) (RE.eqv []
      (e1 := .mul (.neg (.const (mq (T + 1)))) (.neg (.const (mq (T + 1)))))
      (e2 := .const (mq ((T + 1) * (T + 1)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, neg_num, neg_den, mq,
          ofInt, Int.natCast_mul]; first | iring | (push_cast; iring))
  have hy0 : R.Le (R.ofQ 0) (yL s) := R.le_trans (R.ofQ_le (ofInt_nonneg _))
    (R.le_of_eqv (R.eqv_symm hy))
  have hyN : R.Le (yL s) (R.ofQ (mq (n + 3))) := R.le_trans (R.le_of_eqv hy)
    (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (by omega))))
  have tl := tsum_left s n hy0 hyN
  have hfar : Far 1 0 0 s := Or.inl (R.le_trans (R.ofQ_le (Q.le_trans (invSucc_le_one 0)
    one_le_mq)) (R.le_of_eqv (R.eqv_symm hax)))
  have hk := nkern_right (Rp := T) (E' := nE0 T) (Nat.zero_le _) hfar hsq (R.le_of_eqv hax) him
  have hk' : R.Le (norm (nkern T (nkm T) s)) (yL s * R.ofQ (mq 3 * nq T)) :=
    R.le_trans hk (R.le_of_eqv (R.eqv_trans (RE.eqv []
      (e1 := .const (mq 3 * (mq (T + 1) * nq T)))
      (e2 := .mul (.const (mq (T + 1))) (.const (mq 3 * nq T))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc,
          Int.natCast_mul]; first | iring | (push_cast; iring)) (R.mul_respects (R.eqv_symm hy) (R.eqv_refl _))))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg _) hk')
    (R.le_trans (R.le_trans (R.mul_le_mul_nonneg (norm_mul_le _ _) (R.mul_nonneg hy0
      (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))))) (R.le_of_eqv (RE.eqv
        [norm (tsum s n), norm (eN n s), yL s]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.const (mq 3 * nq T))))
        (e2 := .mul (.const (mq 3 * nq T)) (.mul (.var 2) (.mul (.var 0) (.var 1))))
        fun v => by qring))) (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
          (invSucc_nonneg _))) tl)))

end Cx

end TDLean.Constructive
