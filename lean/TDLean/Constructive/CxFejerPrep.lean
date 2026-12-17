/-
  TDLean.Constructive.CxFejerPrep -- **tools for Fejér's theorem**: comparison of integrals
  `|∫ f| ≤ ∫ g` for `|f| ≤ g`, and lower bounds of `sin` at real points.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGaussShift
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- **Comparison**: `|∫ₚ^q f| ≤ ∫ₚ^q g` for `|f| ≤ g` on `[−M, M]`, `p ≤ q`. -/
theorem R.integral_abs_le_int {f g : R → R} {M : Nat} {ω ω' : Nat → Nat} (hf : R.UCOn f M ω)
    (hg : R.UCOn g M ω') (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq M)) → R.Le (R.abs (f y)) (g y))
    {p q : Q} (hpq : Q.Le p q) (hp : Q.Le (Q.abs p) (mq M)) (hq : Q.Le (Q.abs q) (mq M)) :
    R.Le (R.abs (R.integral hf hp hq)) (R.integral hg hp hq) :=
  R.le_of_le_add_small (c := 2) fun i => by
    have hm := mesh_le p q (N := ceilQ (Q.abs (q - p)) *
      (ω (2 * (ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + ω' (2 * (ceilQ (Q.abs (q - p)) * (i + 1)) + 1)
        + 1)) (d := ω (2 * (ceilQ (Q.abs (q - p)) * (i + 1)) + 1) +
          ω' (2 * (ceilQ (Q.abs (q - p)) * (i + 1)) + 1)) (Nat.le_succ _)
    have sf := R.integral_spec hf hp hq (ceilQ (Q.abs (q - p)) * (i + 1)) _
      (Q.le_trans hm (invSucc_anti (Nat.le_add_right _ _)))
    have sg := R.integral_spec hg hp hq (ceilQ (Q.abs (q - p)) * (i + 1)) _
      (Q.le_trans hm (invSucc_anti (Nat.le_add_left _ _)))
    generalize ceilQ (Q.abs (q - p)) * (ω (2 * (ceilQ (Q.abs (q - p)) * (i + 1)) + 1) +
      ω' (2 * (ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1) = N at sf sg
    have hs0 : Q.Le 0 (R.step p q N) := step_nonneg hpq N
    have hRS : R.Le (R.abs (R.RS f p q N)) (R.RS g p q N) := by
      refine R.le_trans (R.abs_sumR_le _ N) (R.sumR_le fun j hj => ?_)
      exact R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_nonneg
        (hB _ (R.abs_ofQ_le (pt_le hp hq (by omega)))) (R.abs_nonneg _))
        (R.mul_le_mul_left' (R.le_trans (R.abs_nonneg _) (hB _ (R.abs_ofQ_le
          (pt_le hp hq (by omega))))) (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le hs0)))))
    have hc' : Q.Le (Q.abs (q - p)) (ofInt ((ceilQ (Q.abs (q - p)) : Nat) : Int)) := Q.le_ceil _
    have t : Q.Le (invSucc (ceilQ (Q.abs (q - p)) * (i + 1)) * Q.abs (q - p)) (invSucc i) :=
      Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg _) hc') (Q.le_trans (Q.le_of_eqv
        (Q.mul_comm _ _)) (ofInt_mul_invSucc_le (Nat.le_succ _)))
    generalize R.integral hf hp hq = I at sf ⊢
    generalize R.integral hg hp hq = J at sg ⊢
    generalize R.RS f p q N = S at sf hRS
    generalize R.RS g p q N = T at sg hRS
    -- `|I| ≤ |I − S| + |S| ≤ ε + T ≤ ε + J + |T − J|`
    refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [I, S] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring))
      (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans sf (R.ofQ_le t))
        (R.le_trans hRS (R.le_of_eqv_of_le (RE.eqv [J, T] (e1 := .var 1)
          (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qring)
          (R.add_le_add (R.le_refl J) (R.le_trans (R.le_abs_self' _) (R.le_trans (R.le_of_eqv
            (R.abs_neg_eqv _)) (R.le_trans sg (R.ofQ_le t)))))))) (R.le_of_eqv ?_)))
    exact RE.eqv [J] (e1 := .add (.const (invSucc i)) (.add (.var 0) (.const (invSucc i))))
      (e2 := .add (.var 0) (.const (ofInt ((2 : Nat) : Int) * invSucc i))) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv ofInt invSucc
        simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)

/-! ## `sin` at real points -/

/-- The clamp of a rational into `[a, b]`. -/
def Q.clampAB (a b c : Q) : Q := Q.min (Q.max c a) b

theorem Q.clampAB_ge {a b : Q} (hab : Q.Le a b) (c : Q) : Q.Le a (Q.clampAB a b c) := by
  unfold Q.clampAB Q.min Q.max
  by_cases h1 : Q.Le c a
  · rw [if_pos h1]; by_cases h2 : Q.Le a b
    · rw [if_pos h2]; exact Q.le_refl _
    · rw [if_neg h2]; exact hab
  · rw [if_neg h1]; by_cases h2 : Q.Le c b
    · rw [if_pos h2]; exact Q.le_of_not_le' h1
    · rw [if_neg h2]; exact hab

theorem Q.clampAB_le {a b : Q} (c : Q) : Q.Le (Q.clampAB a b c) b := by
  unfold Q.clampAB Q.min Q.max
  by_cases h1 : Q.Le c a
  · rw [if_pos h1]; by_cases h2 : Q.Le a b
    · rw [if_pos h2]; exact h2
    · rw [if_neg h2]; exact Q.le_refl _
  · rw [if_neg h1]; by_cases h2 : Q.Le c b
    · rw [if_pos h2]; exact h2
    · rw [if_neg h2]; exact Q.le_refl _

theorem Q.clampAB_close {a b c e : Q} (hab : Q.Le a b) (he : Q.Le 0 e) (h1 : Q.Le a (c + e))
    (h2 : Q.Le c (b + e)) : Q.Le (Q.abs (Q.clampAB a b c - c)) e := by
  unfold Q.clampAB Q.min Q.max
  by_cases ha : Q.Le c a
  · rw [if_pos ha]; by_cases hb : Q.Le a b
    · rw [if_pos hb]; exact abs_sub_le_of h1 (Q.le_trans ha (Q.le_add_of_nonneg_right he))
    · exact absurd hab hb
  · rw [if_neg ha]; by_cases hb : Q.Le c b
    · rw [if_pos hb]; exact abs_sub_self_le he
    · rw [if_neg hb]
      exact abs_sub_le_of (Q.le_trans (Q.le_of_not_le' hb) (Q.le_add_of_nonneg_right he)) h2

/-- A real point of `[a, b]` is within `3/(n+1)` of a rational point of `[a, b]`. -/
theorem R.nearAB {a b : Q} (hab : Q.Le a b) {t : R} (h1 : R.Le (R.ofQ a) t)
    (h2 : R.Le t (R.ofQ b)) (n : Nat) :
    R.Le (R.abs (t + -R.ofQ (Q.clampAB a b (t.seq n))))
      (R.ofQ (invSucc n + (invSucc n + invSucc n))) := by
  have c := Q.clampAB_close hab (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)) (h1 n) (h2 n)
  refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [t]
    (e1 := .add (.var 0) (.neg (.const (Q.clampAB a b (t.seq n)))))
    (e2 := .add (.add (.var 0) (.neg (.const (t.seq n))))
      (.const (t.seq n + -Q.clampAB a b (t.seq n)))) fun v => by qring)) ?_
  refine R.le_trans (R.abs_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add (R.abs_sub_reading t n)
    (R.abs_ofQ_le (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) c))) ?_)
  exact RE.eqv [] (e1 := .add (.const _) (.const _)) (e2 := .const _) fun v => Q.eqv_refl _

theorem R.abs_le_two_ab {a : Q} (ha : Q.Le 0 a) {b : Q} (hb : Q.Le b 2) {t : R}
    (h1 : R.Le (R.ofQ a) t) (h2 : R.Le t (R.ofQ b)) : R.Le (R.abs t) (R.ofQ (mq 2)) :=
  R.abs_le_of_both (R.le_trans h2 (R.ofQ_le (Q.le_trans hb (by unfold Q.Le mq ofInt; decide))))
    (R.le_trans (R.neg_le_neg (R.le_trans (R.ofQ_le ha) h1)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2)) (R.ofQ_le (ofInt_nonneg _))))

/-- **`sin t ≥ a/2` at real points of `[a, 1]`.** -/
theorem R.sin_ge_half_real {a : Q} (ha0 : Q.Le 0 a) (ha1 : Q.Le a 1) {t : R}
    (h1 : R.Le (R.ofQ a) t) (h2 : R.Le t (R.ofQ 1)) :
    R.Le (R.ofQ (a * qhalf)) (R.sin t) :=
  R.le_of_le_add_small (c := 3 * Cbd (2 + 2)) fun n => by
    have hq1 := Q.clampAB_ge ha1 (t.seq n)
    have hq2 := Q.clampAB_le (a := a) (b := 1) (t.seq n)
    have hq0 : Q.Le 0 (Q.clampAB a 1 (t.seq n)) := Q.le_trans ha0 hq1
    have L := R.sin_lip (M := 2) (by decide) (x := R.ofQ (Q.clampAB a 1 (t.seq n)))
      (R.abs_ofQ_le (Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_of_nonneg hq0))
        (Q.le_trans hq2 (by unfold Q.Le mq ofInt; decide))))
      (R.abs_le_two_ab ha0 (by unfold Q.Le; decide) h1 h2)
    have hs : R.Le (R.ofQ (a * qhalf)) (R.sin (R.ofQ (Q.clampAB a 1 (t.seq n)))) :=
      R.le_trans (R.ofQ_le (Q.mul_le_mul ha0 hq1 (by unfold Q.Le qhalf; decide) (Q.le_refl _)))
        (R.sin_ge_half hq0 hq2)
    refine R.le_trans hs (R.le_trans (R.ge_of_abs_add' L) (R.add_le_add (R.le_refl _)
      (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.nearAB ha1 h1 h2 n)) (R.le_of_eqv ?_))))
    exact RE.eqv [] (e1 := .mul (.const (ofInt (Cbd (2 + 2) : Int)))
        (.const (invSucc n + (invSucc n + invSucc n))))
      (e2 := .const (ofInt ((3 * Cbd (2 + 2) : Nat) : Int) * invSucc n)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem R.le_of_sub_nonpos' {x c : R} (h : R.Le (x + -c) (R.ofQ 0)) : R.Le x c :=
  R.le_trans (R.le_of_eqv (RE.eqv [x, c] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1)))
    (.var 1)) fun v => by qring)) (R.le_trans (R.add_le_add h (R.le_refl c)) (R.le_of_eqv
      (RE.eqv [c] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qringc)))

theorem R.ge_of_sub_nonneg' {x c : R} (h : R.Le (R.ofQ 0) (x + -c)) : R.Le c x :=
  R.le_trans (R.le_of_eqv (RE.eqv [c] (e1 := .var 0) (e2 := .add (.const 0) (.var 0))
    fun v => by qringc)) (R.le_trans (R.add_le_add h (R.le_refl c)) (R.le_of_eqv
      (RE.eqv [x, c] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (e2 := .var 0)
        fun v => by qring)))

/-- **`sin t ≥ a/2` on `[a, π − a]`** for rational `0 ≤ a ≤ 1/2`. -/
theorem R.sin_ge_mid {a : Q} (ha0 : Q.Le 0 a) (ha : Q.Le a qhalf) {t : R}
    (h1 : R.Le (R.ofQ a) t) (h2 : R.Le t (R.pi + -R.ofQ a)) : R.Le (R.ofQ (a * qhalf)) (R.sin t) := by
  have ha1 : Q.Le a 1 := Q.le_trans ha (by unfold Q.Le qhalf; decide)
  have hth : Q.Le (a * qhalf) qthird :=
    Q.le_trans (Q.mul_le_mul ha0 ha (by unfold Q.Le qhalf; decide) (Q.le_refl _))
      (by unfold Q.Le qhalf qthird; decide)
  have mid : ∀ s : R, R.Le (R.ofQ a) s → R.Le s (R.ofQ 2) → R.Le (R.ofQ (a * qhalf)) (R.sin s) :=
    fun s hs1 hs2 => R.le_cases (s + -R.ofQ 1)
      (fun h => R.sin_ge_half_real ha0 ha1 hs1 (R.le_of_sub_nonpos' h))
      (fun h => R.le_trans (R.ofQ_le hth) (R.sin_ge_third_real (R.ge_of_sub_nonneg' h) hs2))
  refine R.le_cases (t + -R.ofQ 2) (fun h => mid t h1 (R.le_of_sub_nonpos' h)) (fun h => ?_)
  have h2' := R.ge_of_sub_nonneg' h
  have t1 : R.Le (R.ofQ a) (R.pi + -t) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.pi, t] (e1 := .const a)
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.add (.var 0) (.neg (.const a)))
        (.neg (.var 1))))) fun v => by qring)) (R.le_trans (R.add_le_add (R.le_refl _)
          (R.neg_le_neg (R.sub_nonneg h2))) (R.le_of_eqv (RE.eqv [R.pi + -t]
            (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qringc)))
  have t2 : R.Le (R.pi + -t) (R.ofQ 2) :=
    R.le_trans (R.add_le_add R.pi_le_four (R.neg_le_neg h2')) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 4) (.neg (.const 2))) (e2 := .const 2) fun v => by qr2))
  exact R.le_trans (mid _ t1 t2) (R.le_of_eqv (R.sin_pi_sub t))

end TDLean.Constructive
