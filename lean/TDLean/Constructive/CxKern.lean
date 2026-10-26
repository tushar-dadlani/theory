/-
  TDLean.Constructive.CxKern -- **P3b (Selberg): Hardy's kernel on a horizontal line, and extending intervals**.

  `|H(x + iy)| ≤ K e^{−|x|/4}` on the whole line `|x| ≤ A'` (`HT_line_bd`: `HT_decay` for `x ≥ 0`, evenness
  `H(−u) = H(u)` for `x ≤ 0`, since the decay bound does not care about the sign of `Im u`). Integrals over `[−S, S]` and
  `[−U, U]` differ by `≤ 4B(S − U)` when `‖f‖ ≤ B` on `U ≤ |x| ≤ S` (`intI_ext_close`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRShift
import TDLean.Constructive.CxHardyLam

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem rneg_le_of_abs_le {a c : R} (h : R.Le (R.abs a) c) : R.Le (-c) a :=
  R.le_trans (R.neg_le_neg (R.le_trans (R.le_trans (R.le_abs_self' (-a)) (R.le_of_eqv (R.abs_neg_eqv a))) h))
    (R.le_of_eqv (RE.eqv [a] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA))

section Line
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))
  (hy : Q.Le y0 2)

include hy in
/-- **`|H(x + iy)| ≤ K e^{−|x|/4}`** for `|x| ≤ A'`, `|y| ≤ y₁`. -/
theorem HT_line_bd {A' m : Nat} {y1 : Q} (hm : 3 ≤ m) (hA : A' + 1 ≤ A) (hy1 : Q.Le (y1 + mq 4 * rho m) y0)
    {x : R} {yq : Q} (hx : R.Le (R.abs x) (R.ofQ (mq A'))) (hyq : Q.Le (Q.abs yq) y1) :
    R.Le (norm (HT A hy0 hcos ⟨x, R.ofQ yq⟩))
      (R.ofQ (mq (bHD A C0 + bHT A C0)) * R.exp (R.ofQ (invSucc 3)) * R.exp (-(R.ofQ (invSucc 3) * R.abs x))) := by
  have h4 : Q.Le 0 (mq 4 * rho m) := by
    unfold Q.Le rho mq ofInt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hy10 : Q.Le y1 y0 := Q.le_trans (Q.le_add_of_nonneg_right h4) hy1
  have hA' : R.Le (R.ofQ (mq A')) (R.ofQ (mq A)) := R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega)
  have hyR : R.Le (R.abs (R.ofQ yq)) (R.ofQ y1) := R.le_of_eqv_of_le (rabs_ofQ yq) (R.ofQ_le hyq)
  have inbox : ∀ u : Cx, R.Le (R.abs u.re) (R.ofQ (mq A')) → R.Le (R.abs u.im) (R.ofQ y1) → sBox A y0 u := fun u h1 h2 =>
    ⟨⟨R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(mq A))) (e2 := .neg (.const (mq A))) fun _ => by
        simp only [RE.ev]; exact Q.eqv_refl _)) (rneg_le_of_abs_le (R.le_trans h1 hA')),
      R.le_trans (R.le_abs_self' _) (R.le_trans h1 hA')⟩,
     ⟨R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-y0)) (e2 := .neg (.const y0)) fun _ => by
        simp only [RE.ev]; exact Q.eqv_refl _)) (rneg_le_of_abs_le (R.le_trans h2 (R.ofQ_le hy10))),
      R.le_trans (R.le_abs_self' _) (R.le_trans h2 (R.ofQ_le hy10))⟩⟩
  have hb1 : R.Le (R.ofQ 1) (R.exp (R.ofQ (invSucc 3))) := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const 1) (e2 := .add (.const 1) (.const 0)) fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide)) (R.add_le_add (R.le_refl _)
      (R.ofQ_le (invSucc_nonneg 3)))) (R.one_add_le_exp (R.ofQ_le (invSucc_nonneg 3)))
  have hsum : ∀ c : Nat, c ≤ bHD A C0 + bHT A C0 → R.Le (R.ofQ (mq c)) (R.ofQ (mq (bHD A C0 + bHT A C0)) * R.exp (R.ofQ (invSucc 3))) :=
    fun c hc => R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq c)) (e2 := .mul (.const (mq c)) (.const 1)) fun _ => by
      simp only [RE.ev]; qeqA)) (rmul_le2 (mqle hc) hb1 (R.ofQ_le (ofInt_nonneg _))
        (R.ofQ_le (by decide)))
  have hE0 : R.Le (R.ofQ 0) (R.exp (-(R.ofQ (invSucc 3) * R.abs x))) := R.exp_nonneg _
  have hC0 : R.Le (R.ofQ 0) (R.ofQ (mq (bHD A C0 + bHT A C0)) * R.exp (R.ofQ (invSucc 3))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)
  -- `e^{−a/4} ≤ e^{−|x|/4}` when `|x| ≤ a`
  have expb : ∀ a : R, R.Le (R.abs x) a → R.Le (R.exp (-(R.ofQ (invSucc 3) * a))) (R.exp (-(R.ofQ (invSucc 3) * R.abs x))) :=
    fun a h => R.exp_mono (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) h))
  rcases R.dichQ x 0 1 with hle | hge
  · rcases R.dichQ x (-1) 1 with hle2 | hge2
    · -- `x ≤ 0`: evenness
      have hx0 : R.Le x (R.ofQ 0) := R.le_trans hle2 (R.ofQ_le (by decide))
      set u : Cx := ⟨-x, -R.ofQ yq⟩
      have hu : sBox A y0 u := inbox u (R.le_of_eqv_of_le (R.abs_neg_eqv x) hx) (R.le_of_eqv_of_le (R.abs_neg_eqv _) hyR)
      have hev := HT_even A hy0 hcos hy hm hA hy1 (u := u) (R.le_of_eqv_of_le (R.abs_neg_eqv x) hx) (R.le_of_eqv_of_le (R.abs_neg_eqv _) hyR)
      have hnn : Eqv (-u) ⟨x, R.ofQ yq⟩ := ⟨RE.eqv [x] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA,
        RE.eqv [R.ofQ yq] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA⟩
      have hre : R.Le (R.ofQ 0) u.re := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; decide)) (R.neg_le_neg hx0)
      have hd := HT_decay A hy0 hcos hu hre
      have hax : R.Le (R.abs x) (-x) := R.abs_le_of_both (R.le_trans hx0 (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
        (e2 := .neg (.const 0)) fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide)) (R.neg_le_neg hx0))) (R.le_refl _)
      refine R.le_of_eqv_of_le (norm_respects (eqv_trans (HT_resp A hy0 hcos (eqv_symm hnn)) hev)) (R.le_trans hd ?_)
      exact rmul_le2 (hsum _ (Nat.le_add_right _ _)) (expb _ hax) hC0 (R.exp_nonneg _)
    · -- `−1 ≤ x ≤ 1`: the box bound
      have hx1 : R.Le (R.abs x) (R.ofQ 1) := R.abs_le_of_both (R.le_trans hle (R.ofQ_le (by
        unfold Q.Le invSucc; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; decide)))
        (R.le_trans (R.neg_le_neg hge2) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-1))) (e2 := .const 1) fun _ => by
          simp only [RE.ev]; unfold Q.Eqv; decide)))
      have hb := HT_bd A hy0 hcos hy (inbox ⟨x, R.ofQ yq⟩ hx hyR)
      have he : R.Le (R.ofQ 1) (R.exp (R.ofQ (invSucc 3)) * R.exp (-(R.ofQ (invSucc 3) * R.abs x))) := by
        refine R.le_trans (R.le_of_eqv (R.eqv_symm R.exp_zero)) (R.le_trans (R.exp_mono ?_) (R.le_of_eqv (R.exp_add _ _)))
        refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const (invSucc 3)) (.neg (.mul (.const (invSucc 3)) (.const 1))))
          fun _ => by simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; decide))
          (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) hx1)))
      refine R.le_trans hb (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (bHT A C0))) (e2 := .mul (.const (mq (bHT A C0))) (.const 1))
        fun _ => by simp only [RE.ev]; qeqA)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) he) (R.le_trans
          (R.le_of_eqv (R.eqv_symm (R.mul_assoc _ _ _))) (R.mul_le_mul_nonneg (R.mul_le_mul_nonneg (mqle (Nat.le_add_left _ _))
            (R.exp_nonneg _)) hE0))))
  · -- `x ≥ 0`
    have hu : sBox A y0 ⟨x, R.ofQ yq⟩ := inbox _ hx hyR
    have hd := HT_decay A hy0 hcos hu hge
    have hax : R.Le (R.abs x) x := R.abs_le_of_both (R.le_refl _) (R.le_trans (R.neg_le_neg hge) (R.le_trans (R.le_of_eqv
      (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide)) hge))
    exact R.le_trans hd (rmul_le2 (hsum _ (Nat.le_add_right _ _)) (expb _ hax) hC0 (R.exp_nonneg _))

end Line

/-- **Extending the interval**: `‖∫_{−(U+D)}^{U+D} f − ∫_{−U}^{U} f‖ ≤ 4BD` when `‖f‖ ≤ B` on `U ≤ |x| ≤ U + D`. -/
theorem intI_ext_close {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) (hfe : ∀ x y, R.Eqv x y → Eqv (f x) (f y))
    {U D : Nat} (hU : 1 ≤ U) (hD : 1 ≤ D) (hM : U + D ≤ M) {B : R} (hB0 : R.Le (R.ofQ 0) B)
    (hB : ∀ y, R.Le (R.ofQ (mq U)) (R.abs y) → R.Le (R.abs y) (R.ofQ (mq (U + D))) → R.Le (norm (f y)) B) :
    R.Le (norm (intI f hf (negmq_abs_le' hM) (mq_abs_le' hM) + -intI f hf (negmq_abs_le' (show U ≤ M by omega))
      (mq_abs_le' (show U ≤ M by omega)))) (R.ofQ (mq 4) * (B * R.ofQ (mq D))) := by
  have qa := negmq_abs_le' hM
  have qb := mq_abs_le' hM
  have qc := negmq_abs_le' (show U ≤ M by omega)
  have qd := mq_abs_le' (show U ≤ M by omega)
  have l1 : Q.Lt (-mq (U + D)) (-mq U) := by unfold Q.Lt mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
  have l2 : Q.Lt (-mq U) (mq U) := by unfold Q.Lt mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
  have l3 : Q.Lt (mq U) (mq (U + D)) := by unfold Q.Lt mq ofInt; push_cast; omega
  have l23 : Q.Lt (-mq U) (mq (U + D)) := Q.lt_trans l2 l3
  have s1 := intI_split hf hfe qa qc qb l1 l23
  have s2 := intI_split hf hfe qc qd qb l2 l3
  have hU0 : R.Le (R.ofQ 0) (R.ofQ (mq U)) := R.ofQ_le (ofInt_nonneg _)
  have bR := intI_bound_on hf qd qb (Q.le_of_lt l3) hB0 fun y h1 h2 =>
    hB y (R.le_trans h1 (R.le_abs_self' y)) (R.abs_le_of_both h2 (R.le_trans (R.neg_le_neg (R.le_trans hU0 h1))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide))
        (R.ofQ_le (ofInt_nonneg _)))))
  have bL := intI_bound_on hf qa qc (Q.le_of_lt l1) hB0 fun y h1 h2 => by
    have hy : R.Le (R.ofQ (mq U)) (-y) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq U)) (e2 := .neg (.const (-mq U)))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; ring)) (R.neg_le_neg h2)
    have hy0 : R.Le y (R.ofQ 0) := R.le_trans h2 (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [neg_num, neg_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega))
    refine hB y (R.le_trans hy (R.le_trans (R.le_abs_self' (-y)) (R.le_of_eqv (R.abs_neg_eqv y))))
      (R.abs_le_of_both (R.le_trans hy0 (R.ofQ_le (ofInt_nonneg _))) (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .neg (.const (-mq (U + D)))) (e2 := .const (mq (U + D))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; ring
  have eR : R.Eqv (R.ofQ (Q.abs (mq (U + D) - mq U))) (R.ofQ (mq D)) := R.ofQ_eqv (mq_sub_abs U D)
  have eL : R.Eqv (R.ofQ (Q.abs (-mq U - -mq (U + D)))) (R.ofQ (mq D)) := R.ofQ_eqv (negmq_sub_abs U D)
  set X := intI f hf qa qc
  set Y := intI f hf qc qd
  set Z := intI f hf qd qb
  have alg : Eqv (X + (Y + Z) + -Y) (X + Z) :=
    ⟨RE.eqv [X.re, Y.re, Z.re] (e1 := .add (.add (.var 0) (.add (.var 1) (.var 2))) (.neg (.var 1))) (e2 := .add (.var 0) (.var 2))
      fun _ => by simp only [RE.ev]; qeqA,
     RE.eqv [X.im, Y.im, Z.im] (e1 := .add (.add (.var 0) (.add (.var 1) (.var 2))) (.neg (.var 1))) (e2 := .add (.var 0) (.var 2))
      fun _ => by simp only [RE.ev]; qeqA⟩
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_trans s1 (add_respects (eqv_refl _) s2)) (eqv_refl _)) alg))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add bL bR) (R.le_of_eqv ?_)))
  refine R.eqv_trans (R.add_respects (R.add_respects (R.mul_respects (R.eqv_refl _) eL) (R.mul_respects (R.eqv_refl _) eL))
    (R.add_respects (R.mul_respects (R.eqv_refl _) eR) (R.mul_respects (R.eqv_refl _) eR))) ?_
  exact RE.eqv [B, R.ofQ (mq D)] (e1 := .add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.add (.mul (.var 0) (.var 1))
    (.mul (.var 0) (.var 1)))) (e2 := .mul (.const (mq 4)) (.mul (.var 0) (.var 1))) fun _ => by simp only [RE.ev]; qeqA

end Cx

end TDLean.Constructive
