/-
  TDLean.Constructive.ExpInj -- `exp` is injective on strips of width `6` (`< 2π`).

  * **`cos t ≥ −9/20` on `[−2, 2]`**: the alternating bound
    `cos q ≥ 1 − q²/2 + q⁴/24 − q⁶/720` (the terms decrease from the second on), and with
    `x = q² ≤ 4` this polynomial is `−9/20 + 1/36 + (4 − x)(1/6 + (4 − x)/24 + (x² + 4x + 16)/720)`.
  * **`cis d = 1` and `|d| ≤ 6` give `d = 0`**: with `f = d/3`, `|f| ≤ 2`, the triple angle gives
    `4c³ − 3c = 1`, i.e. `(c − 1)(2c + 1)² = 0` with `2c + 1 ≥ 1/10`, so `c = 1`; then
    `sin 3f = s (4c² − 1) = 3s = 0`, and `sin f = 0` with `|f| ≤ 2` gives `f = 0`.
  * **`Cx.exp_inj`**: `exp w₁ = exp w₂` with `|im w₁ − im w₂| ≤ 6` gives `w₁ = w₂` — the moduli
    give `re w₁ = re w₂`, and dividing by `e^{re}` gives `cis (im w₁ − im w₂) = 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.LogAgree
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## `cos q ≥ −9/20` on `[−2, 2]` -/

theorem cosT_odd_ge {q : Q} (hq0 : Le 0 q) (hq2 : Le q 2) :
    ∀ j, Le (cosT q 3) (cosT q (3 + 2 * j))
  | 0 => Q.le_refl _
  | j + 1 => by
    change Le _ ((cosT q (3 + 2 * j) + sgn (3 + 2 * j + 1) (tm q (2 * (3 + 2 * j + 1)))) +
      sgn (3 + 2 * j + 1 + 1) (tm q (2 * (3 + 2 * j + 1 + 1))))
    unfold sgn
    rw [if_pos (by omega), if_neg (by omega)]
    exact Q.le_trans (cosT_odd_ge hq0 hq2 j) (le_add_sub_of_le
      (tm_step2_le hq0 hq2 (n := 2 * (3 + 2 * j + 1)) (by omega)))

theorem cosT_ge3 {q : Q} (hq0 : Le 0 q) (hq2 : Le q 2) {K : Nat} (hK : 3 ≤ K) :
    Le (cosT q 3) (cosT q K) := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, K = 3 + 2 * j ∨ K = 3 + 2 * j + 1 := ⟨(K - 3) / 2, by omega⟩
  · exact cosT_odd_ge hq0 hq2 j
  · change Le _ (cosT q (3 + 2 * j) + sgn (3 + 2 * j + 1) (tm q (2 * (3 + 2 * j + 1))))
    unfold sgn
    rw [if_pos (by omega)]
    exact Q.le_trans (cosT_odd_ge hq0 hq2 j) (Q.le_add_of_nonneg_right (tm_nonneg_of hq0 _))

def qm920 : Q := ⟨-9, 20, by decide⟩

theorem Q.le_of_nonneg_add {a c : Q} (h : Le 0 (a + c)) : Le (-c) a :=
  Q.le_trans (Q.le_of_eqv (show Eqv (-c) (-c + 0) by
    unfold Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring))
    (Q.le_trans (Q.add_le_add (Q.le_refl _) h) (Q.le_of_eqv (by
      unfold Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring)))

/-- **`cosT q 3 ≥ −9/20`** for `0 ≤ q ≤ 2`. -/
theorem cosT3_ge {q : Q} (hq0 : Le 0 q) (hq2 : Le q 2) : Le qm920 (cosT q 3) := by
  have hx0 : Le 0 (q * q) := Q.mul_self_nonneg q
  have hx4 : Le (q * q) 4 := Q.le_of_le_of_eqv (Q.mul_le_mul hq0 hq2 hq0 hq2)
    (by unfold Eqv; decide)
  have h4 : Le 0 (4 + -(q * q)) := Q.nonneg_add_neg hx4
  have e : Eqv (cosT q 3 + ⟨9, 20, by decide⟩) (⟨1, 36, by decide⟩ + (4 + -(q * q)) *
      ((⟨1, 6, by decide⟩ + (4 + -(q * q)) * ⟨1, 24, by decide⟩) +
        (q * q * (q * q) + 4 * (q * q) + 16) * ⟨1, 720, by decide⟩)) := by
    change Eqv ((((1 + -(1 * q * invSucc 0 * q * invSucc 1)) +
      1 * q * invSucc 0 * q * invSucc 1 * q * invSucc 2 * q * invSucc 3) +
      -(1 * q * invSucc 0 * q * invSucc 1 * q * invSucc 2 * q * invSucc 3 * q * invSucc 4 * q *
        invSucc 5)) + ⟨9, 20, by decide⟩) _
    unfold Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
      show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl,
      show (16 : Q).num = 16 from rfl, show (16 : Q).den = 1 from rfl, Int.natCast_mul]
    iring
  have nn : Le 0 (⟨1, 36, by decide⟩ + (4 + -(q * q)) *
      ((⟨1, 6, by decide⟩ + (4 + -(q * q)) * ⟨1, 24, by decide⟩) +
        (q * q * (q * q) + 4 * (q * q) + 16) * ⟨1, 720, by decide⟩)) := by
    refine add_nonneg (by unfold Le; decide) (Q.mul_nonneg h4 (add_nonneg (add_nonneg
      (by unfold Le; decide) (Q.mul_nonneg h4 (by unfold Le; decide))) (Q.mul_nonneg ?_
        (by unfold Le; decide))))
    exact add_nonneg (add_nonneg (Q.mul_nonneg hx0 hx0) (Q.mul_nonneg (by unfold Le; decide) hx0))
      (by unfold Le; decide)
  exact Q.le_trans (Q.le_of_eqv (by unfold Eqv qm920; decide))
    (Q.le_of_nonneg_add (Q.le_of_le_of_eqv nn (Q.eqv_symm e)))

/-- At a rational point `q ∈ [0, 2]`: `cos q ≥ cosT q 3`. -/
theorem R.cos_ofQ_ge3 {q : Q} (hq0 : Q.Le 0 q) (hq2 : Q.Le q 2) :
    R.Le (R.ofQ (cosT q 3)) (R.cos (R.ofQ q)) := fun n =>
  Q.le_trans (cosT_ge3 hq0 hq2 (show 3 ≤ deg (R.bound (R.ofQ q)) n by
    unfold deg; have : 2 ≤ R.bound (R.ofQ q) := Nat.le_add_left 2 _; omega))
    (Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

/-- **`cos q ≥ −9/20`** at rational `q ∈ [−2, 2]`. -/
theorem R.cos_ofQ_ge {q : Q} (hq : Q.Le (Q.abs q) (mq 2)) :
    R.Le (R.ofQ qm920) (R.cos (R.ofQ q)) := by
  cases (inferInstance : Decidable (Q.Le 0 q)) with
  | isTrue h =>
    exact R.le_trans (R.ofQ_le (cosT3_ge h (Q.le_trans (le_abs_self q) hq))) (R.cos_ofQ_ge3 h
      (Q.le_trans (le_abs_self q) hq))
  | isFalse h =>
    have hn : Q.Le 0 (-q) := by
      have := Q.le_of_not_le' h; unfold Q.Le at *; simp only [neg_num, neg_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.zero_mul,
        Int.neg_mul] at *; omega
    have h2 : Q.Le (-q) 2 :=
      Q.le_trans (le_abs_self _) (Q.le_of_eqv_of_le (Q.eqv_symm (abs_neg q)) hq)
    refine R.le_trans (R.ofQ_le (cosT3_ge hn h2)) (R.le_trans (R.cos_ofQ_ge3 hn h2) (R.le_of_eqv
      (R.eqv_trans (R.cos_respects (RE.eqv [] (e1 := .const (-q)) (e2 := .neg (.const q))
        fun _ => Q.eqv_refl _)) (R.cos_neg _))))

/-- **`cos t ≥ −9/20`** at real `t ∈ [−2, 2]`. -/
theorem R.cos_ge_real {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq 2))) :
    R.Le (R.ofQ qm920) (R.cos t) :=
  R.le_of_le_add_small (c := 3 * Cbd (2 + 2)) fun n => by
    have hq := Q.abs_clampK_le 2 (t.seq n)
    have L := R.cos_lip (M := 2) (by decide) (x := R.ofQ (Q.clampK 2 (t.seq n)))
      (R.abs_ofQ_le hq) ht
    refine R.le_trans (R.cos_ofQ_ge hq) (R.le_trans (R.ge_of_abs_add' L)
      (R.add_le_add (R.le_refl _) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
        (R.nearK ht n)) (R.le_of_eqv ?_))))
    exact RE.eqv [] (e1 := .mul (.const (ofInt (Cbd (2 + 2) : Int)))
        (.const (invSucc n + (invSucc n + invSucc n))))
      (e2 := .const (ofInt ((3 * Cbd (2 + 2) : Nat) : Int) * invSucc n)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

/-! ## `cis d = 1` and `|d| ≤ 6` give `d = 0` -/

/-- **`d w = 0` with `w ≥ ε` gives `d = 0`.** -/
theorem R.eqv_zero_of_mul_pos {d w : R} {e : Nat} (hw : R.Le (R.ofQ (invSucc e)) w)
    (h : R.Eqv (d * w) (R.ofQ 0)) : R.Eqv d (R.ofQ 0) := by
  have p := R.mul_le_mul_nonneg (R.le_trans hw (R.le_abs_self' w)) (R.abs_nonneg d)
  have z : R.Eqv (R.abs w * R.abs d) (R.ofQ 0) :=
    R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.eqv_trans (R.abs_respects
      (R.eqv_trans (R.mul_comm _ _) h)) R.abs_zero_eqv)
  have q := R.mul_le_mul_ofQ (q := ofInt ((e + 1 : Nat) : Int)) (ofInt_nonneg _)
    (R.le_of_le_of_eqv p z)
  refine R.eqv_zero_of_abs_le (R.le_of_eqv_of_le (RE.eqv [d] (e1 := .abs (.var 0))
    (e2 := .mul (.const (ofInt ((e + 1 : Nat) : Int))) (.mul (.const (invSucc e))
      (.abs (.var 0)))) fun v => by
        simp only [RE.ev]; generalize Q.abs (v 0) = A; unfold Q.Eqv
        simp only [mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring))
    (R.le_of_le_of_eqv q (RE.eqv [] (e1 := .mul (.const (ofInt ((e + 1 : Nat) : Int)))
      (.const 0)) (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den,
          show (0 : Q).num = 0 from rfl, Int.mul_zero, Int.zero_mul])))

/-- The triple-angle algebra: `(c − 1)(2c + 1)² = (Re − 1) + 3c (s² + c² − 1)` and
  `s (4c² − 1) = Im + s (s² + c² − 1)`, for `cis f³ = Re + i Im`. -/
theorem R.triple_cos {c s : R} (py : R.Eqv (s * s + c * c) (R.ofQ 1))
    (hre : R.Eqv (c * (c * c + -(s * s)) + -(s * (c * s + s * c))) (R.ofQ 1)) :
    R.Eqv ((c + -R.ofQ 1) * ((R.ofQ 2 * c + R.ofQ 1) * (R.ofQ 2 * c + R.ofQ 1))) (R.ofQ 0) := by
  refine R.eqv_trans (RE.eqv [c, s]
    (e1 := .mul (.add (.var 0) (.neg (.const 1))) (.mul (.add (.mul (.const 2) (.var 0))
      (.const 1)) (.add (.mul (.const 2) (.var 0)) (.const 1))))
    (e2 := .add (.add (.add (.mul (.var 0) (.add (.mul (.var 0) (.var 0))
        (.neg (.mul (.var 1) (.var 1))))) (.neg (.mul (.var 1) (.add (.mul (.var 0) (.var 1))
        (.mul (.var 1) (.var 0)))))) (.neg (.const 1)))
      (.mul (.mul (.const 3) (.var 0)) (.add (.add (.mul (.var 1) (.var 1))
        (.mul (.var 0) (.var 0))) (.neg (.const 1))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
        show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]; iring) ?_
  refine R.eqv_trans (R.add_respects (R.eqv_trans (R.add_respects hre (R.eqv_refl _))
    (R.sub_self_eqv _)) (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.add_respects py
      (R.eqv_refl _)) (R.sub_self_eqv _)))) ?_
  exact RE.eqv [c] (e1 := .add (.const 0) (.mul (.mul (.const 3) (.var 0)) (.const 0)))
    (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring

theorem R.triple_sin {c s : R} (py : R.Eqv (s * s + c * c) (R.ofQ 1))
    (him : R.Eqv (c * (c * s + s * c) + s * (c * c + -(s * s))) (R.ofQ 0))
    (hc1 : R.Eqv c (R.ofQ 1)) : R.Eqv s (R.ofQ 0) := by
  have k : R.Eqv (s * (R.ofQ 4 * (c * c) + -R.ofQ 1)) (R.ofQ 0) := by
    refine R.eqv_trans (RE.eqv [c, s]
      (e1 := .mul (.var 1) (.add (.mul (.const 4) (.mul (.var 0) (.var 0))) (.neg (.const 1))))
      (e2 := .add (.add (.mul (.var 0) (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))))
          (.mul (.var 1) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))))
        (.mul (.var 1) (.add (.add (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0)))
          (.neg (.const 1))))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; iring) ?_
    refine R.eqv_trans (R.add_respects him (R.mul_respects (R.eqv_refl _) (R.eqv_trans
      (R.add_respects py (R.eqv_refl _)) (R.sub_self_eqv _)))) ?_
    exact RE.eqv [s] (e1 := .add (.const 0) (.mul (.var 0) (.const 0))) (e2 := .const 0)
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
          Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring
  have k3 : R.Eqv (s * R.ofQ 3) (R.ofQ 0) := R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (R.eqv_symm (R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _)
      (R.mul_respects hc1 hc1)) (R.eqv_refl _)) (RE.eqv []
        (e1 := .add (.mul (.const 4) (.mul (.const 1) (.const 1))) (.neg (.const 1)))
        (e2 := .const 3) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)))) k
  exact R.eqv_zero_of_mul_pos (e := 0) (R.ofQ_le (by unfold Q.Le invSucc; decide)) k3

def q13 : Q := ⟨1, 3, by decide⟩

/-- **`cos d = 1`, `sin d = 0` and `|d| ≤ 6` give `d = 0`**, through `f = d/3`. -/
theorem R.eqv_zero_of_cis_one {d : R} (hd : R.Le (R.abs d) (R.ofQ (mq 6)))
    (hc : R.Eqv (R.cos d) (R.ofQ 1)) (hs : R.Eqv (R.sin d) (R.ofQ 0)) : R.Eqv d (R.ofQ 0) := by
  have de : R.Eqv d (R.ofQ q13 * d + (R.ofQ q13 * d + R.ofQ q13 * d)) :=
    RE.eqv [d] (e1 := .var 0) (e2 := .add (.mul (.const q13) (.var 0))
      (.add (.mul (.const q13) (.var 0)) (.mul (.const q13) (.var 0)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv q13; simp only [add_num, add_den, mul_num, mul_den,
        Int.natCast_mul]; iring
  have hf : R.Le (R.abs (R.ofQ q13 * d)) (R.ofQ (mq 2)) :=
    R.le_trans (R.abs_ofQ_mul_le (by unfold Q.Le q13; decide) hd) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const q13) (.const (mq 6))) (e2 := .const (mq 2)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv q13; decide))
  have H : Cx.Eqv (Cx.cis d) (Cx.cis (R.ofQ q13 * d) * (Cx.cis (R.ofQ q13 * d) *
      Cx.cis (R.ofQ q13 * d))) :=
    Cx.eqv_trans (Cx.cis_respects de) (Cx.eqv_trans (Cx.cis_add _ _)
      (Cx.mul_respects (Cx.eqv_refl _) (Cx.cis_add _ _)))
  have hre := R.eqv_trans (R.eqv_symm H.1) hc
  have him := R.eqv_trans (R.eqv_symm H.2) hs
  have py := R.pyth (R.ofQ q13 * d)
  have hcf := R.cos_ge_real hf
  have f0 : R.Eqv (R.sin (R.ofQ q13 * d)) (R.ofQ 0) := by
    change R.Eqv (R.cos (R.ofQ q13 * d) * (R.cos (R.ofQ q13 * d) * R.cos (R.ofQ q13 * d) +
      -(R.sin (R.ofQ q13 * d) * R.sin (R.ofQ q13 * d))) + -(R.sin (R.ofQ q13 * d) *
      (R.cos (R.ofQ q13 * d) * R.sin (R.ofQ q13 * d) + R.sin (R.ofQ q13 * d) *
        R.cos (R.ofQ q13 * d)))) (R.ofQ 1) at hre
    change R.Eqv (R.cos (R.ofQ q13 * d) * (R.cos (R.ofQ q13 * d) * R.sin (R.ofQ q13 * d) +
      R.sin (R.ofQ q13 * d) * R.cos (R.ofQ q13 * d)) + R.sin (R.ofQ q13 * d) *
      (R.cos (R.ofQ q13 * d) * R.cos (R.ofQ q13 * d) + -(R.sin (R.ofQ q13 * d) *
        R.sin (R.ofQ q13 * d)))) (R.ofQ 0) at him
    generalize R.cos (R.ofQ q13 * d) = c at hre him py hcf
    generalize R.sin (R.ofQ q13 * d) = s at hre him py ⊢
    -- `2c + 1 ≥ 1/10`, so `(2c + 1)² ≥ 1/100`
    have h21 : R.Le (R.ofQ ⟨1, 10, by decide⟩) (R.ofQ 2 * c + R.ofQ 1) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ⟨1, 10, by decide⟩)
        (e2 := .add (.mul (.const 2) (.const qm920)) (.const 1)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv qm920; decide))
        (R.add_le_add (R.mul_le_mul_ofQ (by unfold Q.Le; decide) hcf) (R.le_refl _))
    have w := R.mul_ge (by unfold Q.Le; decide) (by unfold Q.Le; decide) h21 h21
    have c1 := R.eqv_trans (R.eqv_trans (RE.eqv [c] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.const 1))) (.const 1)) fun v => by qring)
      (R.add_respects (R.eqv_zero_of_mul_pos (e := 99) (R.le_trans (R.ofQ_le
        (by unfold Q.Le invSucc; decide)) w) (R.triple_cos py hre)) (R.eqv_refl _)))
      (RE.eqv [] (e1 := .add (.const 0) (.const 1)) (e2 := .const 1) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide)
    exact R.triple_sin py him c1
  have z := R.eqv_zero_of_sin hf f0
  exact R.eqv_trans de (R.eqv_trans (R.add_respects z (R.add_respects z z)) (RE.eqv []
    (e1 := .add (.const 0) (.add (.const 0) (.const 0))) (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide))

/-! ## `exp` is injective on strips -/

/-- `E x = E y` with `E ≥ ε` gives `x = y`. -/
theorem R.eqv_of_mul_eqv {E x y : R} {e : Nat} (hE : R.Le (R.ofQ (invSucc e)) E)
    (h : R.Eqv (E * x) (E * y)) : R.Eqv x y := by
  have z : R.Eqv ((x + -y) * E) (R.ofQ 0) :=
    R.eqv_trans (RE.eqv [E, x, y] (e1 := .mul (.add (.var 1) (.neg (.var 2))) (.var 0))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))) fun v => by qring)
      (R.eqv_trans (R.add_respects h (R.eqv_refl _)) (R.sub_self_eqv _))
  have d := R.eqv_zero_of_mul_pos hE z
  exact R.eqv_trans (RE.eqv [x, y] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring)
    (R.eqv_trans (R.add_respects d (R.eqv_refl _)) (RE.eqv [y]
      (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
        simp only [RE.ev]; exact Q.zero_add_eqv _))

/-- **`exp` is injective on strips of width `6`**: `exp w₁ = exp w₂` and
  `|im w₁ − im w₂| ≤ 6` give `w₁ = w₂`. -/
theorem Cx.exp_inj {w₁ w₂ : Cx} (hd : R.Le (R.abs (w₁.im + -w₂.im)) (R.ofQ (mq 6)))
    (h : Cx.Eqv (Cx.exp w₁) (Cx.exp w₂)) : Cx.Eqv w₁ w₂ := by
  -- the real parts, through the moduli
  have mod : R.Eqv (R.exp (w₁.re + w₁.re)) (R.exp (w₂.re + w₂.re)) :=
    R.eqv_trans (R.eqv_symm (R.exp_sq_norm w₁.re w₁.im)) (R.eqv_trans
      (R.add_respects (R.mul_respects h.1 h.1) (R.mul_respects h.2 h.2))
      (R.exp_sq_norm w₂.re w₂.im))
  have re2 := R.eqv_of_exp_eqv mod
  have re : R.Eqv w₁.re w₂.re := R.eqv_trans (RE.eqv [w₁.re] (e1 := .var 0)
    (e2 := .mul (.const qhalf) (.add (.var 0) (.var 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv qhalf; simp only [add_num, add_den, mul_num, mul_den,
        Int.natCast_mul]; iring) (R.eqv_trans (R.mul_respects (R.eqv_refl _) re2) (RE.eqv [w₂.re]
      (e1 := .mul (.const qhalf) (.add (.var 0) (.var 0))) (e2 := .var 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv qhalf; simp only [add_num, add_den, mul_num, mul_den,
          Int.natCast_mul]; iring))
  refine ⟨re, ?_⟩
  -- divide by `e^{re}`
  have hE := (R.expPosBound w₁.re).ge
  have E12 := R.exp_respects re
  have c12 : R.Eqv (R.cos w₁.im) (R.cos w₂.im) := R.eqv_of_mul_eqv hE
    (R.eqv_trans h.1 (R.mul_respects (R.eqv_symm E12) (R.eqv_refl _)))
  have s12 : R.Eqv (R.sin w₁.im) (R.sin w₂.im) := R.eqv_of_mul_eqv hE
    (R.eqv_trans h.2 (R.mul_respects (R.eqv_symm E12) (R.eqv_refl _)))
  -- `cis (im w₁ − im w₂) = 1`
  have py := R.pyth w₂.im
  have hc : R.Eqv (R.cos (w₁.im + -w₂.im)) (R.ofQ 1) := by
    refine R.eqv_trans (R.cos_sub _ _) (R.eqv_trans (R.add_respects (R.mul_respects c12
      (R.eqv_refl _)) (R.mul_respects s12 (R.eqv_refl _))) (R.eqv_trans ?_ py))
    exact RE.eqv [R.sin w₂.im, R.cos w₂.im]
      (e1 := .add (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0)))
      (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qring
  have hs : R.Eqv (R.sin (w₁.im + -w₂.im)) (R.ofQ 0) := by
    refine R.eqv_trans (R.sin_sub _ _) (R.eqv_trans (R.add_respects (R.mul_respects s12
      (R.eqv_refl _)) (R.neg_respects (R.mul_respects c12 (R.eqv_refl _)))) ?_)
    exact RE.eqv [R.sin w₂.im, R.cos w₂.im]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 1) (.var 0)))) (e2 := .const 0)
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring
  have d0 := R.eqv_zero_of_cis_one hd hc hs
  exact R.eqv_trans (RE.eqv [w₁.im, w₂.im] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring)
    (R.eqv_trans (R.add_respects d0 (R.eqv_refl _)) (RE.eqv [w₂.im]
      (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
        simp only [RE.ev]; exact Q.zero_add_eqv _))

end TDLean.Constructive
