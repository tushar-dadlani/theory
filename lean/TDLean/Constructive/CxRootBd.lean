/-
  TDLean.Constructive.CxRootBd -- **the Cauchy bound**: every root `w` of a monic polynomial of degree
  `m + 1` has `|w|² ≤ T = 2C + 2`, `C = (m+1)² S² 6ᵐ`, `S` the sum of the coefficient norms
  (`Cx.root_bound`).

  `p(w) = A + B` with `A = w^{m+1}` and `B = Σ_{j ≤ m} aⱼ wʲ`; `|B|² ≤ C |w|^{2m}` once `|w|² ≥ 1`
  (`Cx.rb_B`), and `|A|² ≤ 2|p(w)|² + 2|B|²`, so `|w|² ≥ T` would force `|p(w)|² ≥ 1` (`Cx.rb_big`).
  "Not positive gives `≤ 0`" turns the refutation into the bound.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWindPoly
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- `qringc` with the numerals `2` and `6`. -/
macro "qr26" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (6 : Q).num = 6 from rfl,
    show (6 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))

namespace Cx

/-- `C = (m+1)² S² 6ᵐ`. -/
abbrev rbC (p : List Cx) (m : Nat) : R := R.ofQ (mq ((m + 1) * (m + 1))) * (pS p * pS p) * R.pw (R.ofQ 6) m
/-- `T = 2C + 2`. -/
abbrev rbT (p : List Cx) (m : Nat) : R := R.ofQ 2 * rbC p m + R.ofQ 2

theorem rbC_nonneg (p : List Cx) (m : Nat) : R.Le (R.ofQ 0) (rbC p m) :=
  R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_self_nonneg _))
    (R.pw_nonneg (R.ofQ_le (by unfold Q.Le; decide)) m)

theorem one_le_succ_nn {x : R} (hx : R.Le (R.ofQ 0) x) : R.Le (R.ofQ 1) (x + R.ofQ 1) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 0) (.const 1)) fun v => by qr2))
    (R.add_le_add hx (R.le_refl _))

/-- Each lower term: `|aⱼ wʲ| ≤ S (|w| + 1)ᵐ` for `j ≤ m`. -/
theorem rb_term (p : List Cx) (w : Cx) {m j : Nat} (hj : j ≤ m) :
    R.Le (norm (pcoef p j * pow w j)) (pS p * R.pw (norm w + R.ofQ 1) m) := by
  have h1 := one_le_succ_nn (norm_nonneg w)
  have h2 : R.Le (R.pw (norm w) j) (R.pw (norm w + R.ofQ 1) m) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    refine R.le_trans (R.pw_mono (norm_nonneg w) ?_ j) (R.pw_mono_exp h1 j d)
    exact R.le_trans (R.le_of_eqv (RE.eqv [norm w] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2))
      (R.add_le_add (R.le_refl _) (R.ofQ_le (by unfold Q.Le; decide)))
  exact R.le_trans (norm_mul_le _ _) (rmul_le2 (pcoef_le_S p j) (R.le_trans (norm_pow_le_pw w j) h2)
    (pS_nonneg p) (norm_nonneg _))

/-- `(|w| + 1)² ≤ 6|w|²` once `|w|² ≥ 1`. -/
theorem rb_sq {w : Cx} (ht : R.Le (R.ofQ 1) (normSq w)) :
    R.Le ((norm w + R.ofQ 1) * (norm w + R.ofQ 1)) (R.ofQ 6 * normSq w) := by
  have h2 := norm_sq_le_two w
  have hs := R.mul_self_nonneg (norm w + -R.ofQ 1)
  -- `(ν+1)² + (ν−1)² = 2ν² + 2`
  have e : R.Eqv ((norm w + R.ofQ 1) * (norm w + R.ofQ 1) + (norm w + -R.ofQ 1) * (norm w + -R.ofQ 1))
      (R.ofQ 2 * (norm w * norm w) + R.ofQ 2) :=
    RE.eqv [norm w] (e1 := .add (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 1)))
        (.mul (.add (.var 0) (.neg (.const 1))) (.add (.var 0) (.neg (.const 1)))))
      (e2 := .add (.mul (.const 2) (.mul (.var 0) (.var 0))) (.const 2)) fun v => by qr26
  have k1 : R.Le ((norm w + R.ofQ 1) * (norm w + R.ofQ 1)) (R.ofQ 2 * (norm w * norm w) + R.ofQ 2) :=
    R.le_trans (R.le_of_eqv (RE.eqv [(norm w + R.ofQ 1) * (norm w + R.ofQ 1)] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qr2)) (R.le_trans (R.add_le_add (R.le_refl _) hs) (R.le_of_eqv e))
  refine R.le_trans k1 (R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) h2)
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 2) (e2 := .mul (.const 2) (.const 1)) fun v => by qr2))
      (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) ht))) (R.le_of_eqv ?_))
  exact RE.eqv [normSq w] (e1 := .add (.mul (.const 2) (.mul (.const (mq 2)) (.var 0))) (.mul (.const 2) (.var 0)))
    (e2 := .mul (.const 6) (.var 0)) fun v => by qr26

/-- **The lower part**: `|B|² ≤ C |w|^{2m}` once `|w|² ≥ 1`. -/
theorem rb_B (p : List Cx) {w : Cx} (m : Nat) (ht : R.Le (R.ofQ 1) (normSq w)) :
    R.Le (normSq (dsum (fun j => pcoef p j * pow w j) m)) (rbC p m * R.pw (normSq w) m) := by
  have hB : R.Le (norm (dsum (fun j => pcoef p j * pow w j) m))
      (R.ofQ (mq (m + 1)) * (pS p * R.pw (norm w + R.ofQ 1) m)) :=
    dsum_norm_const (g := fun j => pcoef p j * pow w j) m fun j hj => rb_term p w hj
  have hν0 : R.Le (R.ofQ 0) (norm w + R.ofQ 1) :=
    R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) (one_le_succ_nn (norm_nonneg w))
  have hB0 : R.Le (R.ofQ 0) (R.ofQ (mq (m + 1)) * (pS p * R.pw (norm w + R.ofQ 1) m)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg (m + 1))) (R.mul_nonneg (pS_nonneg p) (R.pw_nonneg hν0 m))
  have h2 := rmul_le2 hB hB hB0 (norm_nonneg _)
  have e1 : R.Eqv ((R.ofQ (mq (m + 1)) * (pS p * R.pw (norm w + R.ofQ 1) m)) *
      (R.ofQ (mq (m + 1)) * (pS p * R.pw (norm w + R.ofQ 1) m)))
      ((R.ofQ (mq ((m + 1) * (m + 1))) * (pS p * pS p)) * (R.pw (norm w + R.ofQ 1) m * R.pw (norm w + R.ofQ 1) m)) :=
    RE.eqv [pS p, R.pw (norm w + R.ofQ 1) m]
      (e1 := .mul (.mul (.const (mq (m + 1))) (.mul (.var 0) (.var 1))) (.mul (.const (mq (m + 1))) (.mul (.var 0) (.var 1))))
      (e2 := .mul (.mul (.const (mq ((m + 1) * (m + 1)))) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1)))
      fun v => by qringc
  have e2 : R.Eqv (R.pw (norm w + R.ofQ 1) m * R.pw (norm w + R.ofQ 1) m)
      (R.pw ((norm w + R.ofQ 1) * (norm w + R.ofQ 1)) m) := R.eqv_symm (R.pw_mul _ _ m)
  have h3 : R.Le (R.pw ((norm w + R.ofQ 1) * (norm w + R.ofQ 1)) m) (R.pw (R.ofQ 6 * normSq w) m) :=
    R.pw_mono (R.mul_self_nonneg _) (rb_sq ht) m
  have e3 : R.Eqv (R.pw (R.ofQ 6 * normSq w) m) (R.pw (R.ofQ 6) m * R.pw (normSq w) m) := R.pw_mul _ _ m
  have hK0 : R.Le (R.ofQ 0) (R.ofQ (mq ((m + 1) * (m + 1))) * (pS p * pS p)) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg ((m + 1) * (m + 1)))) (R.mul_self_nonneg (pS p))
  have h4 : R.Le ((R.ofQ (mq ((m + 1) * (m + 1))) * (pS p * pS p)) *
      (R.pw (norm w + R.ofQ 1) m * R.pw (norm w + R.ofQ 1) m))
      ((R.ofQ (mq ((m + 1) * (m + 1))) * (pS p * pS p)) * (R.pw (R.ofQ 6) m * R.pw (normSq w) m)) :=
    R.mul_le_mul_left' hK0 (R.le_trans (R.le_of_eqv e2) (R.le_trans h3 (R.le_of_eqv e3)))
  have e4 : R.Eqv ((R.ofQ (mq ((m + 1) * (m + 1))) * (pS p * pS p)) * (R.pw (R.ofQ 6) m * R.pw (normSq w) m))
      (rbC p m * R.pw (normSq w) m) :=
    RE.eqv [R.ofQ (mq ((m + 1) * (m + 1))) * (pS p * pS p), R.pw (R.ofQ 6) m, R.pw (normSq w) m]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qringc
  exact R.le_trans (normSq_le_norm_sq _) (R.le_trans h2 (R.le_trans (R.le_of_eqv e1) (R.le_trans h4 (R.le_of_eqv e4))))

theorem R.le_of_add_le_add_r {X Y Z : R} (h : R.Le (X + Y) (Z + Y)) : R.Le X Z :=
  R.le_trans (R.le_of_eqv (RE.eqv [X, Y] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
    fun v => by qringc)) (R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv [Z, Y]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by qringc)))

/-- **Large points are not roots**: `|w|² ≥ T` gives `2 ≤ 2|p(w)|²`. -/
theorem rb_big {p : List Cx} {m : Nat} (hlen : p.length = m + 2) (hlead : Eqv (pcoef p (m + 1)) (ofR (R.ofQ 1)))
    {w : Cx} (ht : R.Le (rbT p m) (normSq w)) :
    R.Le (R.ofQ 2) (R.ofQ 2 * normSq (peval p w)) := by
  have hC := rbC_nonneg p m
  have hT2 : R.Le (R.ofQ 2) (rbT p m) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 2) (e2 := .add (.const 0) (.const 2)) fun v => by qr2))
      (R.add_le_add (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) hC) (R.le_refl _))
  have ht1 : R.Le (R.ofQ 1) (normSq w) := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) (R.le_trans hT2 ht)
  have hpm := R.pw_ge_one ht1 m
  have hP0 := R.pw_nonneg (normSq_nonneg w) m
  -- `p(w) = B + a_{m+1} w^{m+1}`, so `A = p(w) − B`
  have hd : Eqv (peval p w) (dsum (fun j => pcoef p j * pow w j) m + pcoef p (m + 1) * pow w (m + 1)) :=
    peval_dsum p w (m + 1) (by rw [hlen])
  have hF : Eqv (pcoef p (m + 1) * pow w (m + 1)) (pow w (m + 1)) :=
    eqv_trans (mul_respects hlead (eqv_refl _)) (one_mul_eqv' _)
  have hA : Eqv (pow w (m + 1)) (peval p w + -dsum (fun j => pcoef p j * pow w j) m) :=
    eqv_trans (eqv_symm (add_sub_cancel_left (dsum (fun j => pcoef p j * pow w j) m) (pow w (m + 1))))
      (eqv_trans (add_respects (add_respects (eqv_refl _) (eqv_symm hF)) (eqv_refl _))
        (add_respects (eqv_symm hd) (eqv_refl _)))
  have hnB : R.Le (normSq (-dsum (fun j => pcoef p j * pow w j) m)) (rbC p m * R.pw (normSq w) m) :=
    R.le_trans (R.le_of_eqv (normSq_neg _)) (rb_B p m ht1)
  have k1 : R.Le (R.pw (normSq w) (m + 1))
      (R.ofQ (mq 2) * normSq (peval p w) + R.ofQ (mq 2) * (rbC p m * R.pw (normSq w) m)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (normSq_pow w (m + 1))) (normSq_respects hA)))
      (R.le_trans (ns_add2 _ _) (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) hnB)))
  -- `(2C + 2) Pᵐ ≤ Pᵐ⁺¹`
  have k2 : R.Le (rbT p m * R.pw (normSq w) m) (R.pw (normSq w) (m + 1)) :=
    R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.mul_le_mul_left' hP0 ht)
  have k3 := R.le_trans k2 k1
  have k4 : R.Le (R.ofQ 2 * R.pw (normSq w) m + R.ofQ (mq 2) * (rbC p m * R.pw (normSq w) m))
      (R.ofQ 2 * normSq (peval p w) + R.ofQ (mq 2) * (rbC p m * R.pw (normSq w) m)) := by
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans k3 (R.le_of_eqv ?_))
    · exact RE.eqv [rbC p m, R.pw (normSq w) m]
        (e1 := .add (.mul (.const 2) (.var 1)) (.mul (.const (mq 2)) (.mul (.var 0) (.var 1))))
        (e2 := .mul (.add (.mul (.const 2) (.var 0)) (.const 2)) (.var 1)) fun v => by qr26
    · exact RE.eqv [normSq (peval p w), rbC p m * R.pw (normSq w) m]
        (e1 := .add (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
        (e2 := .add (.mul (.const 2) (.var 0)) (.mul (.const (mq 2)) (.var 1))) fun v => by qr26
  have k5 := R.le_of_add_le_add_r k4
  exact R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 2) (e2 := .mul (.const 2) (.const 1)) fun v => by qr2))
    (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) hpm)) k5

theorem R.nonneg_of_pos {x : R} (h : R.Pos x) : R.Le (R.ofQ 0) x :=
  R.le_trans (R.le_trans (R.ofQ_le (Q.sub_nonneg' (Q.le_of_lt h.witness))) (R.le_of_eqv (ofQ_sub _ _))) (R.lower_seq x h.n)

/-- **The Cauchy bound**: a root `w` of a monic polynomial of degree `m + 1` has `|w|² ≤ T`. -/
theorem root_bound {p : List Cx} {m : Nat} (hlen : p.length = m + 2) (hlead : Eqv (pcoef p (m + 1)) (ofR (R.ofQ 1)))
    {w : Cx} (hw : Eqv (peval p w) (ofR (R.ofQ 0))) : R.Le (normSq w) (rbT p m) := by
  have hneg := R.le_zero_of_not_pos (x := normSq w + -rbT p m) fun hpos => by
    have ht : R.Le (rbT p m) (normSq w) :=
      R.le_trans (R.le_of_eqv (RE.eqv [rbT p m] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qr2))
        (R.le_trans (R.add_le_add (R.nonneg_of_pos hpos) (R.le_refl _)) (R.le_of_eqv (RE.eqv [normSq w, rbT p m]
          (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) (e2 := .var 0) fun v => by qringc)))
    have h2 := rb_big hlen hlead ht
    have h0 : R.Eqv (normSq (peval p w)) (R.ofQ 0) :=
      R.eqv_trans (normSq_respects hw) (RE.eqv [] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.const 0)))
        (e2 := .const 0) fun v => by qr2)
    have h3 := R.le_trans h2 (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) h0)
      (RE.eqv [] (e1 := .mul (.const 2) (.const 0)) (e2 := .const 0) fun v => by qr2)))
    exact absurd (R.ofQ_le_reflect h3) (by unfold Q.Le; decide)
  exact R.le_trans (R.le_of_eqv (RE.eqv [normSq w, rbT p m] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qringc))
    (R.le_trans (R.add_le_add hneg (R.le_refl _)) (R.le_of_eqv (RE.eqv [rbT p m]
      (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qr2)))

end Cx

end TDLean.Constructive
