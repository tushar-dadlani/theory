/-
  TDLean.Constructive.FTCReal -- the integral and FTC part 1 at real points.

  For `f` uniformly continuous and bounded by `B` on `[−(K+1), K+1]` (respecting equality), with
  base point `a = −(K+1)`:

  * `|∫ₚ^q f| ≤ B |q − p|`, so `G(q) = ∫ₐ^q f` is `B`-Lipschitz at rational points;
  * **`R.Gr x`**: `G` at the readings of `x` (clamped into `[−K, K]`, which changes nothing on
    `|x| ≤ K − 2`) is a Cauchy sequence with modulus; `R.Gr x` is its limit, a function on `R`,
    and `|Gr x − G(x_r)| ≤ B/(r+1)`;
  * **`R.ftcR`**: `Gr' = f` at real points (`R.HasDerivOnR`), from the rational `R.ftc1` at a far
    reading index, the approximation, uniform continuity of `f`, and `|h − η| ≤ 3/(r+1)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.FTC1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## Clamping into `[−K, K]` -/

/-- `min a b`. -/
def Q.min (a b : Q) : Q := if Le a b then a else b

theorem Q.min_le_left (a b : Q) : Le (Q.min a b) a := by
  unfold Q.min; split
  · exact Q.le_refl _
  · next h => exact Q.le_of_lt (Q.lt_of_not_le h)

theorem Q.min_le_right (a b : Q) : Le (Q.min a b) b := by
  unfold Q.min; split
  · assumption
  · exact Q.le_refl _

theorem Q.min_le_side (a b q : Q) : Le (Q.min a q) (Q.min b q + abs (a - b)) := by
  unfold Q.min
  split
  · split
    · exact le_add_of_abs_sub_le (Q.le_refl _)
    · next h1 h2 => exact Q.le_trans h1 (Q.le_add_of_nonneg_right (abs_nonneg _))
  · split
    · next h1 h2 =>
      exact Q.le_trans (Q.le_of_lt (Q.lt_of_not_le h1)) (le_add_of_abs_sub_le (Q.le_refl _))
    · exact Q.le_add_of_nonneg_right (abs_nonneg _)

theorem Q.abs_min_sub_le (a b q : Q) : Le (abs (Q.min a q - Q.min b q)) (abs (a - b)) :=
  abs_sub_le_of (Q.min_le_side a b q)
    (Q.le_trans (Q.min_le_side b a q)
      (Q.add_le_add (Q.le_refl _) (Q.le_of_eqv (Q.abs_sub_comm' _ _))))

/-- The clamp into `[−K, K]`. -/
def Q.clampK (K : Nat) (t : Q) : Q := Q.max (Q.min t (mq K)) (-(mq K))

theorem Q.abs_clampK_sub (K : Nat) (s t : Q) :
    Le (abs (Q.clampK K s - Q.clampK K t)) (abs (s - t)) :=
  Q.le_trans (Q.abs_max_sub_le _ _ _) (Q.abs_min_sub_le _ _ _)

/-- A real clamped into `[−K, K]`, pointwise. -/
def R.clampK (K : Nat) (x : R) : R :=
  ⟨fun n => Q.clampK K (x.seq n), fun m n => Q.le_trans (Q.abs_clampK_sub K _ _) (x.reg m n)⟩

theorem Q.abs_le_of_bounds {t c : Q} (h1 : Le t c) (h2 : Le (-c) t) : Le (abs t) c := by
  unfold Q.Le at h1 h2 ⊢
  simp only [neg_num, neg_den] at h2
  change ((t.num.natAbs : Nat) : Int) * c.den ≤ c.num * t.den
  rw [Int.neg_mul] at h2
  cases Int.decLe 0 t.num with
  | isTrue h => rw [Int.natAbs_of_nonneg h]; exact h1
  | isFalse h => rw [Int.ofNat_natAbs_of_nonpos (by omega), Int.neg_mul]; omega

theorem Q.neg_mq_le (K : Nat) : Le (-(mq K)) (mq K) := by
  unfold Q.Le; change -(K : Int) * 1 ≤ (K : Int) * 1; omega

theorem Q.clampK_bounds (K : Nat) (t : Q) :
    Le (Q.clampK K t) (mq K) ∧ Le (-(mq K)) (Q.clampK K t) := by
  unfold Q.clampK
  refine ⟨?_, Q.le_max_right _ _⟩
  unfold Q.max; split
  · exact Q.neg_mq_le K
  · exact Q.min_le_right _ _

theorem Q.abs_clampK_le (K : Nat) (t : Q) : Le (abs (Q.clampK K t)) (mq K) :=
  Q.abs_le_of_bounds (Q.clampK_bounds K t).1 (Q.clampK_bounds K t).2

theorem Q.lt_clampK (K : Nat) (t : Q) : Lt (-(mq (K + 1))) (Q.clampK K t) :=
  Q.lt_of_lt_of_le (by unfold Q.Lt; change -((K + 1 : Nat) : Int) * 1 < -(K : Int) * 1; omega)
    (Q.clampK_bounds K t).2

theorem Q.le_antisymm' {a b : Q} (h1 : Le a b) (h2 : Le b a) : Q.Eqv a b := by
  unfold Q.Le at h1 h2; unfold Q.Eqv; omega

/-- On `|t| ≤ K` the clamp changes nothing. -/
theorem Q.clampK_eqv {K : Nat} {t : Q} (h : Le (abs t) (mq K)) : Q.Eqv (Q.clampK K t) t := by
  have h1 : Le t (mq K) := Q.le_trans (le_abs_self t) h
  have h2 : Le (-(mq K)) t := by
    have := Q.le_trans (le_abs_self (-t)) (Q.le_of_eqv_of_le (Q.eqv_symm (abs_neg t)) h)
    have s := Q.add_le_add this (Q.le_refl (t + -(mq K)))
    refine Q.le_of_eqv_of_le ?_ (Q.le_of_le_of_eqv s ?_)
    · unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring
    · unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring
  unfold Q.clampK Q.min
  rw [if_pos h1]
  unfold Q.max; split
  · next h3 => exact Q.eqv_symm (Q.le_antisymm' h3 h2)
  · exact Q.eqv_refl _

/-! ## Bounds for the integral -/

theorem total_eqvB (N : Nat) (B : Nat) (a b : Q) :
    Q.Eqv (ofInt ((N + 1 : Nat) : Int) * (mq B * Q.abs (R.step a b N))) (mq B * Q.abs (b - a)) := by
  have e : Q.Eqv (Q.abs (R.step a b N)) (Q.abs (b - a) * invSucc N) :=
    Q.eqv_trans (abs_mul _ _) (Q.mul_respects (Q.eqv_refl _) (abs_invSucc N))
  refine Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) (Q.mul_respects (Q.eqv_refl _) e)) ?_
  generalize Q.abs (b - a) = A
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **`|∫ₚ^q f| ≤ B |q − p|`** for `f` bounded by `B`. -/
theorem R.integral_abs_le {f : R → R} {M : Nat} {ω : Nat → Nat} {B : Nat} (hf : R.UCOn f M ω)
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq M)) → R.Le (R.abs (f y)) (R.ofQ (mq B))) {p q : Q}
    (hp : Q.Le (Q.abs p) (mq M)) (hq : Q.Le (Q.abs q) (mq M)) :
    R.Le (R.abs (R.integral hf hp hq)) (R.ofQ (mq B * Q.abs (q - p))) :=
  R.le_of_le_add_all fun i => by
    have sp := R.integral_spec hf hp hq (ceilQ (Q.abs (q - p)) * (i + 1))
      (ceilQ (Q.abs (q - p)) * (ω (2 * (ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1))
      (mesh_le p q (Nat.le_succ _))
    generalize ceilQ (Q.abs (q - p)) * (ω (2 * (ceilQ (Q.abs (q - p)) * (i + 1)) + 1) + 1) = N
      at sp
    have hRS : R.Le (R.abs (R.RS f p q N)) (R.ofQ (mq B * Q.abs (q - p))) := by
      refine R.le_trans (R.abs_sumR_le _ N) (R.le_trans (R.sumR_le
        (c := fun _ => R.ofQ (mq B * Q.abs (R.step p q N))) fun i hi => ?_)
        (R.le_of_eqv (R.eqv_trans (R.sumR_const _ N) (R.ofQ_eqv (total_eqvB N B p q)))))
      refine R.le_trans (R.abs_mul_le_of (ofInt_nonneg _)
        (hB _ (R.abs_ofQ_le (pt_le hp hq (by omega))))) (R.le_of_eqv ?_)
      exact RE.eqv [] (e1 := .mul (.const (mq B)) (.abs (.const (R.step p q N))))
        (e2 := .const (mq B * Q.abs (R.step p q N))) fun _ => Q.eqv_refl _
    generalize R.integral hf hp hq = I at sp ⊢
    generalize R.RS f p q N = S at sp hRS
    have e : R.Eqv I ((I + -S) + S) :=
      RE.eqv [I, S] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
        fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          Int.natCast_mul]; iring
    refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _)
      (R.le_trans (R.add_le_add sp hRS) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le ?_))))
    have hc : Q.Le (Q.abs (q - p)) (ofInt ((ceilQ (Q.abs (q - p)) : Nat) : Int)) := Q.le_ceil _
    have t : Q.Le (invSucc (ceilQ (Q.abs (q - p)) * (i + 1)) * Q.abs (q - p)) (invSucc i) :=
      Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg _) hc) (Q.le_trans (Q.le_of_eqv
        (Q.mul_comm _ _)) (ofInt_mul_invSucc_le (Nat.le_succ _)))
    exact Q.le_of_le_of_eqv (Q.add_le_add t (Q.le_refl _)) (Q.add_comm _ _)

theorem Q.le_of_not_lt {a b : Q} (h : ¬ Q.Lt a b) : Q.Le b a := by
  unfold Q.Lt at h; unfold Q.Le; omega

/-- **`G` is `B`-Lipschitz** at rational points right of `a`. -/
theorem R.Gq_lip {f : R → R} {M : Nat} {ω : Nat → Nat} {B : Nat} (hf : R.UCOn f M ω)
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y))
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq M)) → R.Le (R.abs (f y)) (R.ofQ (mq B))) {a p q : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hp : Q.Le (Q.abs p) (mq M)) (hq : Q.Le (Q.abs q) (mq M))
    (hap : Q.Lt a p) (haq : Q.Lt a q) :
    R.Le (R.abs (R.integral hf ha hq + -R.integral hf ha hp)) (R.ofQ (mq B * Q.abs (q - p))) := by
  cases Q.instDecidableLt p q with
  | isTrue hpq =>
    have add := R.integral_add hf hfe ha hp hq hap hpq
    have e : R.Eqv (R.integral hf ha hq + -R.integral hf ha hp) (R.integral hf hp hq) :=
      R.eqv_trans (R.add_respects add (R.eqv_refl _))
        (RE.eqv [R.integral hf ha hp, R.integral hf hp hq]
          (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
            Int.natCast_mul]; iring)
    exact R.le_of_eqv_of_le (R.abs_respects e) (R.integral_abs_le hf hB hp hq)
  | isFalse hpq =>
    cases Q.instDecidableLt q p with
    | isTrue hqp =>
      have add := R.integral_add hf hfe ha hq hp haq hqp
      have e : R.Eqv (R.abs (R.integral hf ha hq + -R.integral hf ha hp))
          (R.abs (R.integral hf hq hp)) :=
        R.eqv_trans (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects add)))
          (RE.eqv [R.integral hf ha hq, R.integral hf hq hp]
            (e1 := .abs (.add (.var 0) (.neg (.add (.var 0) (.var 1))))) (e2 := .abs (.var 1))
            fun v => by
            simp only [RE.ev]
            refine Q.eqv_trans (Q.abs_respects ?_) (abs_neg _)
            unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring)
      exact R.le_of_eqv_of_le e (R.le_trans (R.integral_abs_le hf hB hq hp) (R.ofQ_le
        (Q.le_of_eqv (Q.mul_respects (Q.eqv_refl _) (Q.abs_sub_comm' _ _)))))
    | isFalse hqp =>
      have hpq' : Q.Eqv p q := Q.le_antisymm' (Q.le_of_not_lt hqp) (Q.le_of_not_lt hpq)
      have cg := R.integral_congr hf hfe ha hp hq hpq'
      have e : R.Eqv (R.integral hf ha hq + -R.integral hf ha hp) (R.ofQ 0) :=
        R.eqv_trans (R.add_respects (R.eqv_symm cg) (R.eqv_refl _))
          (RE.eqv [R.integral hf ha hp] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
            fun v => by
            simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
              show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natCast_mul]; iring)
      exact R.le_of_eqv_of_le (R.abs_respects e) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
        (abs_nonneg _)))

/-! ## The integral with a real end point -/

theorem abs_base_le (K : Nat) : Q.Le (Q.abs (-(mq (K + 1)))) (mq (K + 1)) :=
  Q.le_of_eqv (Q.eqv_trans (abs_neg _) (Q.abs_of_nonneg (ofInt_nonneg _)))

theorem abs_clamp_le' (K : Nat) (t : Q) : Q.Le (Q.abs (Q.clampK K t)) (mq (K + 1)) :=
  Q.le_trans (Q.abs_clampK_le K t) (ofInt_le (Int.ofNat_le.2 (Nat.le_succ K)))

/-- `G` at the clamped reading `r` of `x`: `∫_{−(K+1)}^{clamp xᵣ} f`. -/
def R.Gq {f : R → R} {K : Nat} {ω : Nat → Nat} (hf : R.UCOn f (K + 1) ω) (x : R) (r : Nat) : R :=
  R.integral hf (abs_base_le K) (abs_clamp_le' K (x.seq r))

/-- The reading index of stage `m`: `ψ m = (2B + 2)(m + 1)`. -/
def gψ (B m : Nat) : Nat := (2 * B + 2) * (m + 1)

theorem R.Gq_close {f : R → R} {K B : Nat} {ω : Nat → Nat} (hf : R.UCOn f (K + 1) ω)
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y))
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq (K + 1))) → R.Le (R.abs (f y)) (R.ofQ (mq B)))
    (x : R) (r s : Nat) :
    R.Le (R.abs (R.Gq hf x r + -R.Gq hf x s)) (R.ofQ (mq B * (invSucc r + invSucc s))) :=
  R.le_trans (R.Gq_lip hf hfe hB (abs_base_le K) (abs_clamp_le' K (x.seq s))
    (abs_clamp_le' K (x.seq r)) (Q.lt_clampK K _) (Q.lt_clampK K _))
    (R.ofQ_le (Q.mul_le_mul_left' (ofInt_nonneg _) (Q.le_trans (Q.abs_clampK_sub K _ _)
      (x.reg r s))))

theorem gψ_err (B k : Nat) {i : Nat} (hi : k ≤ i) :
    Q.Le (mq B * (invSucc (gψ B i) + invSucc (gψ B i))) (invSucc k) := by
  refine Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _) (Q.add_le_add
    (invSucc_anti (show gψ B k ≤ gψ B i from Nat.mul_le_mul_left _ (Nat.succ_le_succ hi)))
    (invSucc_anti (show gψ B k ≤ gψ B i from Nat.mul_le_mul_left _ (Nat.succ_le_succ hi))))) ?_
  refine Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le (S := 2 * B) (p := gψ B k) (m := k)
    (by unfold gψ; have := Nat.mul_le_mul_right (k + 1) (show 2 * B ≤ 2 * B + 2 by omega)
        omega))
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
    Int.natCast_mul]; first | iring | (push_cast; iring)

/-- `G` at the readings of `x`, as a Cauchy sequence with modulus `μ k = k`. -/
def R.GrSeq {f : R → R} {K B : Nat} {ω : Nat → Nat} (hf : R.UCOn f (K + 1) ω)
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y))
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq (K + 1))) → R.Le (R.abs (f y)) (R.ofQ (mq B)))
    (x : R) : CauchySeq where
  xs m := R.Gq hf x (gψ B m)
  μ k := k
  cauchy k i j hi hj := fun n => by
    refine Q.le_trans (R.near_of_le (R.Gq_close hf hfe hB x (gψ B i) (gψ B j)) n)
      (Q.add_le_add ?_ (Q.le_refl _))
    refine Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _) (Q.add_le_add
      (invSucc_anti (show gψ B k ≤ gψ B i from Nat.mul_le_mul_left _ (Nat.succ_le_succ hi)))
      (invSucc_anti (show gψ B k ≤ gψ B j from Nat.mul_le_mul_left _ (Nat.succ_le_succ hj)))))
      (gψ_err B k (Nat.le_refl k))

/-- **`∫_{−(K+1)}^x f` at a real end point `x`**: the limit of `G` at the readings of `x`. -/
def R.Gr {f : R → R} {K B : Nat} {ω : Nat → Nat} (hf : R.UCOn f (K + 1) ω)
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y))
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq (K + 1))) → R.Le (R.abs (f y)) (R.ofQ (mq B)))
    (x : R) : R :=
  (R.GrSeq hf hfe hB x).lim

/-- **The approximation**: `|Gr x − G(x_r)| ≤ B/(r+1)`. -/
theorem R.Gr_approx {f : R → R} {K B : Nat} {ω : Nat → Nat} (hf : R.UCOn f (K + 1) ω)
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y))
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq (K + 1))) → R.Le (R.abs (f y)) (R.ofQ (mq B)))
    (x : R) (r : Nat) :
    R.Le (R.abs (R.Gr hf hfe hB x + -R.Gq hf x r)) (R.ofQ (mq B * invSucc r)) :=
  R.le_of_le_add_all fun j => by
    have ls := R.le_of_near ((R.GrSeq hf hfe hB x).lim_spec (2 * j + 1) (2 * j + 1)
      (Nat.le_refl _))
    change R.Le (R.abs (R.Gq hf x (gψ B (2 * j + 1)) + -R.Gr hf hfe hB x))
      (R.ofQ (invSucc (2 * j + 1))) at ls
    have cl := R.Gq_close hf hfe hB x (gψ B (2 * j + 1)) r
    generalize R.Gr hf hfe hB x = L at ls ⊢
    generalize R.Gq hf x (gψ B (2 * j + 1)) = X at ls cl
    have eD : R.Eqv (L + -R.Gq hf x r) (-(X + -L) + (X + -R.Gq hf x r)) :=
      RE.eqv [L, R.Gq hf x r, X] (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.var 2) (.neg (.var 1))))
        fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          Int.natCast_mul]; iring
    have eN : R.Eqv (R.abs (-(X + -L))) (R.abs (X + -L)) :=
      RE.eqv [X + -L] (e1 := .abs (.neg (.var 0))) (e2 := .abs (.var 0)) fun _ => by
        simp only [RE.ev]; exact abs_neg _
    refine R.le_of_eqv_of_le (R.abs_respects eD) (R.le_trans (R.abs_add_le _ _)
      (R.le_trans (R.add_le_add (R.le_of_eqv_of_le eN ls) cl)
        (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le ?_))))
    -- `1/(2j+2) + B (1/(ψ+1) + 1/(r+1)) ≤ B/(r+1) + 1/(j+1)`
    have hψ : B * (2 * j + 1 + 1) ≤ gψ B (2 * j + 1) + 1 := by
      unfold gψ
      have := Nat.mul_le_mul_right (2 * j + 1 + 1) (show B ≤ 2 * B + 2 by omega)
      omega
    have t : Q.Le (mq B * invSucc (gψ B (2 * j + 1))) (invSucc (2 * j + 1)) :=
      ofInt_mul_invSucc_le hψ
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.add_le_add (Q.le_refl (mq B * invSucc r))
      (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl _) t) (invSucc_double j)))
    generalize mq B = b
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring

/-! ## FTC part 1 at real points -/

theorem four_im (m j : Nat) (h : 4 * (2 * j + 1 + 1) ≤ m + 1) :
    Q.Le ((invSucc m + invSucc m) + (invSucc m + invSucc m)) (invSucc (2 * j + 1)) := by
  refine Q.le_trans (Q.le_of_eqv ?_) (ofInt_mul_invSucc_le (S := 4) h)
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]
  first | iring | (push_cast; iring)

/-- `X ≤ Y + c/(n+1)` for every `n` gives `X ≤ Y`. -/
theorem R.le_of_le_add_small {X Y : R} {c : Nat}
    (h : ∀ n, R.Le X (Y + R.ofQ (ofInt (c : Int) * invSucc n))) : R.Le X Y :=
  R.le_of_eventually _ _ (fun j => 8 * (j + 1)) fun j m hm => by
    dsimp only at hm
    have h1 : Q.Le (X.seq m) ((Y.seq (2 * m + 1) +
        ofInt (c : Int) * invSucc (c * (2 * j + 1 + 1))) + (invSucc m + invSucc m)) :=
      h (c * (2 * j + 1 + 1)) m
    have h2 := le_add_of_abs_sub_le (Y.reg (2 * m + 1) m)
    have hc : Q.Le (ofInt (c : Int) * invSucc (c * (2 * j + 1 + 1))) (invSucc (2 * j + 1)) :=
      ofInt_mul_invSucc_le (Nat.le_succ _)
    have s := Q.le_trans h1 (Q.add_le_add (Q.add_le_add h2 (Q.le_refl _)) (Q.le_refl _))
    have e : Q.Eqv (((Y.seq m + (invSucc (2 * m + 1) + invSucc m)) +
        ofInt (c : Int) * invSucc (c * (2 * j + 1 + 1))) + (invSucc m + invSucc m))
        (Y.seq m + (ofInt (c : Int) * invSucc (c * (2 * j + 1 + 1)) +
          ((invSucc (2 * m + 1) + invSucc m) + (invSucc m + invSucc m)))) := by
      unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring
    refine Q.le_trans (Q.le_of_le_of_eqv s e) (Q.add_le_add (Q.le_refl _) ?_)
    refine Q.le_trans (Q.add_le_add hc (Q.le_trans (Q.add_le_add (Q.add_le_add
      (invSucc_anti (show m ≤ 2 * m + 1 by omega)) (Q.le_refl _)) (Q.le_refl _))
      (four_im m j (by omega)))) (Q.le_of_eqv (invSucc_double j))

theorem R.abs_sub_reading (z : R) (r : Nat) :
    R.Le (R.abs (z + -R.ofQ (z.seq r))) (R.ofQ (invSucc r)) := fun m => by
  change Q.Le (Q.abs (z.seq (2 * m + 1) + -z.seq r)) (invSucc r + (invSucc m + invSucc m))
  refine Q.le_trans (z.reg (2 * m + 1) r) (Q.le_of_le_of_eqv (Q.add_le_add
    (Q.le_trans (invSucc_anti (show m ≤ 2 * m + 1 by omega))
      (Q.le_add_of_nonneg_right (invSucc_nonneg m))) (Q.le_refl _)) (Q.add_comm _ _))

theorem Q.abs5 (d t1 t2 u v : Q) :
    Le (abs (((d + t1) + -t2) + -(u + v)))
      ((((abs d + abs t1) + abs t2) + abs u) + abs v) := by
  refine Q.le_trans (Q.abs_add_le _ _) (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_trans
    (Q.abs_add_le _ _) (Q.add_le_add (Q.abs_add_le _ _) (Q.le_of_eqv (abs_neg _))))
    (Q.le_of_eqv_of_le (Q.eqv_symm (abs_neg _)) (Q.abs_add_le _ _))) ?_)
  unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring

theorem ftcR_const (k B n r : Nat) (hrn : n ≤ r) (v : Q) :
    Le ((((invSucc (2 * k + 1) * Q.abs v + invSucc (2 * k + 1) *
        ((invSucc r + invSucc r) + invSucc r)) + mq B * invSucc r) + mq B * invSucc r) +
        invSucc (2 * k + 1) * Q.abs v + mq B * ((invSucc r + invSucc r) + invSucc r))
      (invSucc k * Q.abs v + ofInt ((3 + 5 * B : Nat) : Int) * invSucc n) := by
  have e1 : Q.Eqv ((((invSucc (2 * k + 1) * Q.abs v + invSucc (2 * k + 1) *
        ((invSucc r + invSucc r) + invSucc r)) + mq B * invSucc r) + mq B * invSucc r) +
        invSucc (2 * k + 1) * Q.abs v + mq B * ((invSucc r + invSucc r) + invSucc r))
      ((invSucc (2 * k + 1) + invSucc (2 * k + 1)) * Q.abs v +
        (invSucc (2 * k + 1) * ((invSucc r + invSucc r) + invSucc r) +
          ofInt ((5 * B : Nat) : Int) * invSucc r)) := by
    generalize invSucc (2 * k + 1) = c
    generalize Q.abs v = w
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
      Int.natCast_mul]; first | iring | (push_cast; iring)
  refine Q.le_of_eqv_of_le (Q.eqv_symm e1) (Q.add_le_add (Q.le_of_eqv (Q.mul_respects
    (invSucc_double k) (Q.eqv_refl _))) ?_)
  have hδ : Q.Le (invSucc (2 * k + 1) * ((invSucc r + invSucc r) + invSucc r))
      ((invSucc r + invSucc r) + invSucc r) :=
    Q.le_of_le_of_eqv (Q.mul_le_mul (invSucc_nonneg _) (invSucc_le_one _)
      (add_nonneg (add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) (invSucc_nonneg _))
      (Q.le_refl _)) (one_mul' _)
  refine Q.le_trans (Q.add_le_add hδ (Q.le_refl _)) ?_
  refine Q.le_trans (Q.le_of_eqv ?_) (Q.mul_le_mul_left' (ofInt_nonneg _) (invSucc_anti hrn))
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]
  first | iring | (push_cast; iring)

/-- **FTC part 1 at real points**: `Gr' = f` on `[−M, M]` (`R.HasDerivOnR`), for `f` uniformly
  continuous and bounded by `B` on `[−(K+1), K+1]`, `K ≥ 2M + 4`. At a far reading index `r`, the
  remainder is `D + (Gr(x+h) − G(p')) − (Gr x − G(p)) − (f x − f p) h − f(p)(h − η)`, `D` the
  rational remainder at `p = x_r`, `η = p' − p`. -/
theorem R.ftcR {f : R → R} {K B M : Nat} {ω : Nat → Nat} (hf : R.UCOn f (K + 1) ω)
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y))
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq (K + 1))) → R.Le (R.abs (f y)) (R.ofQ (mq B)))
    (hK : 2 * M + 4 ≤ K) :
    R.HasDerivOnR (R.Gr hf hfe hB) f M (fun k => 2 * ftcω ω (2 * k + 1) + 1) := by
  intro k x h hx hh hsm
  refine R.le_of_le_add_small (c := 3 + 5 * B) fun n => ?_
  obtain ⟨r, hr⟩ : ∃ r, r = n + (10 * (ftcω ω (2 * k + 1) + 1) + ω (2 * k + 1) + 1) := ⟨_, rfl⟩
  have hrn : n ≤ r := by omega
  -- the readings and their clamps
  have bxK : Q.Le (Q.abs (x.seq r)) (mq K) :=
    Q.le_trans (read_le hx r) (ofInt_le (Int.ofNat_le.2 (by omega)))
  have bxhK : Q.Le (Q.abs ((x + h).seq r)) (mq K) := by
    change Q.Le (Q.abs (x.seq (2 * r + 1) + h.seq (2 * r + 1))) (mq K)
    refine Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.le_of_le_of_eqv (Q.add_le_add
      (read_le hx _) (read_le hh _)) (mq_add _ _)) (ofInt_le (Int.ofNat_le.2 (by omega))))
  have ep := Q.clampK_eqv bxK
  have ep' := Q.clampK_eqv bxhK
  have hP := abs_clamp_le' K (x.seq r)
  have hP' := abs_clamp_le' K ((x + h).seq r)
  have eη : Q.Eqv (Q.clampK K (x.seq r) + (Q.clampK K ((x + h).seq r) - Q.clampK K (x.seq r)))
      (Q.clampK K ((x + h).seq r)) := add_sub_cancel' _ _
  have hPη := Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm eη)) hP'
  have haxη := Q.lt_of_lt_of_le (Q.lt_clampK K ((x + h).seq r)) (Q.le_of_eqv (Q.eqv_symm eη))
  -- `η = h_{2r+1} + (x_{2r+1} − x_r)`, so `|η| ≤ 1/(W+1)` and `|h − η| ≤ 3/(r+1)`
  have eηr : Q.Eqv (Q.clampK K ((x + h).seq r) - Q.clampK K (x.seq r))
      (h.seq (2 * r + 1) + (x.seq (2 * r + 1) - x.seq r)) := by
    refine Q.eqv_trans (Q.add_respects ep' (Q.neg_respects ep)) ?_
    change Q.Eqv (x.seq (2 * r + 1) + h.seq (2 * r + 1) + -x.seq r) _
    unfold Q.Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring
  have hxd : Q.Le (Q.abs (x.seq (2 * r + 1) - x.seq r)) (invSucc r + invSucc r) :=
    Q.le_trans (x.reg _ _) (Q.add_le_add (invSucc_anti (by omega)) (Q.le_refl _))
  have hη : Q.Le (Q.abs (Q.clampK K ((x + h).seq r) - Q.clampK K (x.seq r)))
      (invSucc (ftcω ω (2 * k + 1))) := by
    have hh1 : Q.Le (Q.abs (h.seq (2 * r + 1)))
        (invSucc (2 * ftcω ω (2 * k + 1) + 1) + (invSucc (2 * r + 1) + invSucc (2 * r + 1))) :=
      hsm (2 * r + 1)
    refine Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_respects eηr)) (Q.le_trans (Q.abs_add_le _ _)
      (Q.le_trans (Q.add_le_add hh1 hxd) ?_))
    refine Q.le_trans (Q.le_of_eqv (Q.add_assoc _ _ _)) (Q.le_trans (Q.add_le_add (Q.le_refl _)
      (Q.le_trans (Q.add_le_add (Q.add_le_add (invSucc_anti (show r ≤ 2 * r + 1 by omega))
        (invSucc_anti (show r ≤ 2 * r + 1 by omega))) (Q.le_refl _))
        (four_im r (ftcω ω (2 * k + 1)) (by omega)))) (Q.le_of_eqv (invSucc_double _)))
  -- the rational remainder `D`
  have F1 := R.ftc1 hf hfe (abs_base_le K) hP hPη (Q.lt_clampK K _) haxη hη
  have cg := R.integral_congr hf hfe (abs_base_le K) hPη hP' eη
  have hD : R.Le (R.abs (R.Gq hf (x + h) r + -R.Gq hf x r +
      -(f (R.ofQ (Q.clampK K (x.seq r))) *
        R.ofQ (Q.clampK K ((x + h).seq r) - Q.clampK K (x.seq r)))))
      (R.ofQ (invSucc (2 * k + 1) *
        Q.abs (Q.clampK K ((x + h).seq r) - Q.clampK K (x.seq r)))) :=
    R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.add_respects (R.eqv_symm cg)
      (R.eqv_refl _)) (R.eqv_refl _))) F1
  -- the two approximations
  have T1 := R.Gr_approx hf hfe hB (x + h) r
  have T2 := R.Gr_approx hf hfe hB x r
  -- uniform continuity: `|f x − f p| ≤ 1/(k₁+1)`
  have hd : R.Le (R.abs (x + -R.ofQ (Q.clampK K (x.seq r)))) (R.ofQ (invSucc (ω (2 * k + 1)))) :=
    R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl x) (R.neg_respects
      (R.ofQ_eqv ep)))) (R.le_trans (R.abs_sub_reading x r) (R.ofQ_le (invSucc_anti (by omega))))
  have hxK1 : R.Le (R.abs x) (R.ofQ (mq (K + 1))) :=
    R.le_trans hx (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (by omega))))
  have uc := hf (2 * k + 1) x (R.ofQ (Q.clampK K (x.seq r))) hxK1 (R.abs_ofQ_le hP) hd
  have hU := R.abs_mul_le_of (v := h) (invSucc_nonneg _) uc
  -- `|h − η| ≤ 3/(r+1)`
  have hfP := hB (R.ofQ (Q.clampK K (x.seq r))) (R.abs_ofQ_le hP)
  generalize Q.clampK K ((x + h).seq r) - Q.clampK K (x.seq r) = η at hD eηr
  have hδ : R.Le (R.abs (h + -R.ofQ η)) (R.ofQ ((invSucc r + invSucc r) + invSucc r)) := by
    have e1 : R.Eqv (h + -R.ofQ η) ((h + -R.ofQ (h.seq (2 * r + 1))) +
        -R.ofQ (x.seq (2 * r + 1) - x.seq r)) :=
      R.eqv_trans (R.add_respects (R.eqv_refl h) (R.neg_respects (R.ofQ_eqv eηr)))
        (RE.eqv [h] (e1 := .add (.var 0) (.neg (.const (h.seq (2 * r + 1) +
            (x.seq (2 * r + 1) - x.seq r)))))
          (e2 := .add (.add (.var 0) (.neg (.const (h.seq (2 * r + 1)))))
            (.neg (.const (x.seq (2 * r + 1) - x.seq r)))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [sub_def, add_num, add_den, neg_num,
            neg_den, Int.natCast_mul]; iring)
    have e2 : R.Eqv (R.abs (-R.ofQ (x.seq (2 * r + 1) - x.seq r)))
        (R.ofQ (Q.abs (x.seq (2 * r + 1) - x.seq r))) :=
      RE.eqv [] (e1 := .abs (.neg (.const (x.seq (2 * r + 1) - x.seq r))))
        (e2 := .const (Q.abs (x.seq (2 * r + 1) - x.seq r))) fun _ => by
        simp only [RE.ev]; exact abs_neg _
    refine R.le_of_eqv_of_le (R.abs_respects e1) (R.le_trans (R.abs_add_le _ _)
      (R.le_trans (R.add_le_add (R.le_trans (R.abs_sub_reading h (2 * r + 1))
        (R.ofQ_le (invSucc_anti (show r ≤ 2 * r + 1 by omega))))
        (R.le_of_eqv_of_le e2 (R.ofQ_le hxd))) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le
          (Q.le_of_eqv ?_)))))
    unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring
  have hV := R.le_trans (R.abs_mul_le_of (ofInt_nonneg B) hfP)
    (R.mul_le_mul_ofQ (ofInt_nonneg B) hδ)
  -- `|η|/(k₁+1) ≤ |h|/(k₁+1) + δ/(k₁+1)`
  have hηr : R.Le (R.ofQ (invSucc (2 * k + 1) * Q.abs η))
      (R.ofQ (invSucc (2 * k + 1)) * R.abs h +
        R.ofQ (invSucc (2 * k + 1) * ((invSucc r + invSucc r) + invSucc r))) := by
    have t1 : R.Le (R.abs (R.ofQ η)) (R.abs h + R.abs (R.ofQ η + -h)) :=
      RE.le [h] (e1 := .abs (.const η))
        (e2 := .add (.abs (.var 0)) (.abs (.add (.const η) (.neg (.var 0))))) fun v =>
        RE.abs_le_add_sub _ _
    have t2 : R.Eqv (R.abs (R.ofQ η + -h)) (R.abs (h + -R.ofQ η)) :=
      RE.eqv [h] (e1 := .abs (.add (.const η) (.neg (.var 0))))
        (e2 := .abs (.add (.var 0) (.neg (.const η)))) fun v => by
        simp only [RE.ev]; exact Q.abs_sub_comm' _ _
    have t3 := R.le_trans t1 (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le t2 hδ))
    refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (invSucc (2 * k + 1) * Q.abs η))
      (e2 := .mul (.const (invSucc (2 * k + 1))) (.abs (.const η))) fun _ => Q.eqv_refl _)
      (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg _) t3) (R.le_of_eqv ?_))
    exact RE.eqv [h] (e1 := .mul (.const (invSucc (2 * k + 1))) (.add (.abs (.var 0))
        (.const ((invSucc r + invSucc r) + invSucc r))))
      (e2 := .add (.mul (.const (invSucc (2 * k + 1))) (.abs (.var 0)))
        (.const (invSucc (2 * k + 1) * ((invSucc r + invSucc r) + invSucc r)))) fun v => by
      simp only [RE.ev]; exact Q.mul_add _ _ _
  -- the remainder identity, and the five bounds
  have eE : R.Eqv (R.Gr hf hfe hB (x + h) + -R.Gr hf hfe hB x + -(f x * h))
      (((((R.Gq hf (x + h) r + -R.Gq hf x r) + -(f (R.ofQ (Q.clampK K (x.seq r))) * R.ofQ η)) +
        (R.Gr hf hfe hB (x + h) + -R.Gq hf (x + h) r)) + -(R.Gr hf hfe hB x + -R.Gq hf x r)) +
        -((f x + -f (R.ofQ (Q.clampK K (x.seq r)))) * h +
          f (R.ofQ (Q.clampK K (x.seq r))) * (h + -R.ofQ η))) :=
    RE.eqv [R.Gr hf hfe hB (x + h), R.Gr hf hfe hB x, R.Gq hf (x + h) r, R.Gq hf x r, f x,
        f (R.ofQ (Q.clampK K (x.seq r))), h]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 4) (.var 6))))
      (e2 := .add (.add (.add (.add (.add (.var 2) (.neg (.var 3)))
          (.neg (.mul (.var 5) (.const η)))) (.add (.var 0) (.neg (.var 2))))
          (.neg (.add (.var 1) (.neg (.var 3)))))
        (.neg (.add (.mul (.add (.var 4) (.neg (.var 5))) (.var 6))
          (.mul (.var 5) (.add (.var 6) (.neg (.const η))))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
        mul_den, Int.natCast_mul]; iring
  generalize R.Gq hf (x + h) r + -R.Gq hf x r + -(f (R.ofQ (Q.clampK K (x.seq r))) * R.ofQ η)
    = D at hD eE
  generalize R.Gr hf hfe hB (x + h) + -R.Gq hf (x + h) r = U1 at T1 eE
  generalize R.Gr hf hfe hB x + -R.Gq hf x r = U2 at T2 eE
  generalize (f x + -f (R.ofQ (Q.clampK K (x.seq r)))) * h = U3 at hU eE
  generalize f (R.ofQ (Q.clampK K (x.seq r))) * (h + -R.ofQ η) = U4 at hV eE
  have tri : R.Le (R.abs ((((D + U1) + -U2) + -(U3 + U4))))
      ((((R.abs D + R.abs U1) + R.abs U2) + R.abs U3) + R.abs U4) :=
    RE.le [D, U1, U2, U3, U4]
      (e1 := .abs (.add (.add (.add (.var 0) (.var 1)) (.neg (.var 2)))
        (.neg (.add (.var 3) (.var 4)))))
      (e2 := .add (.add (.add (.add (.abs (.var 0)) (.abs (.var 1))) (.abs (.var 2)))
        (.abs (.var 3))) (.abs (.var 4))) fun v => Q.abs5 _ _ _ _ _
  refine R.le_of_eqv_of_le (R.abs_respects eE) (R.le_trans tri (R.le_trans
    (R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add (R.le_trans hD hηr) T1) T2) hU) hV)
    ?_))
  exact RE.le [h]
    (e1 := .add (.add (.add (.add (.add (.mul (.const (invSucc (2 * k + 1))) (.abs (.var 0)))
        (.const (invSucc (2 * k + 1) * ((invSucc r + invSucc r) + invSucc r))))
        (.const (mq B * invSucc r))) (.const (mq B * invSucc r)))
        (.mul (.const (invSucc (2 * k + 1))) (.abs (.var 0))))
      (.mul (.const (mq B)) (.const ((invSucc r + invSucc r) + invSucc r))))
    (e2 := .add (.mul (.const (invSucc k)) (.abs (.var 0)))
      (.const (ofInt ((3 + 5 * B : Nat) : Int) * invSucc n))) fun v => ftcR_const k B n r hrn _

/-- **Consistency**: at a rational point `q ∈ [−K, K]`, `Gr` is the integral `∫_{−(K+1)}^q f`. -/
theorem R.Gr_ofQ {f : R → R} {K B : Nat} {ω : Nat → Nat} (hf : R.UCOn f (K + 1) ω)
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y))
    (hB : ∀ y, R.Le (R.abs y) (R.ofQ (mq (K + 1))) → R.Le (R.abs (f y)) (R.ofQ (mq B)))
    {q : Q} (hq : Q.Le (Q.abs q) (mq K)) (hq' : Q.Le (Q.abs q) (mq (K + 1))) :
    R.Eqv (R.Gr hf hfe hB (R.ofQ q)) (R.integral hf (abs_base_le K) hq') := by
  have cg : ∀ r, R.Eqv (R.Gq hf (R.ofQ q) r) (R.integral hf (abs_base_le K) hq') := fun r =>
    R.integral_congr hf hfe (abs_base_le K) _ hq' (Q.clampK_eqv hq)
  refine R.eqv_of_small (C := B) fun k => ?_
  exact R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _)
    (R.neg_respects (R.eqv_symm (cg k))))) (R.Gr_approx hf hfe hB (R.ofQ q) k)

end TDLean.Constructive
