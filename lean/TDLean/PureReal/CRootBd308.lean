/-
  TDLean.PureReal.CRootBd308 -- **H173: the Cauchy bound for the roots of a polynomial, with no axioms at all** (the
  parts of `TDLean.Constructive.CxRootBd` the height-308 chain uses): every root `w` of a monic polynomial of degree
  `m + 1` has `|w|² ≤ T = 2C + 2`, `C = (m+1)² S² 6ᵐ`, `S` the sum of the coefficient norms (`C.root_bound`).
  `p(w) = A + B` with `A = w^{m+1}` and `B = Σ_{j ≤ m} aⱼ wʲ`; `|B|² ≤ C |w|^{2m}` once `|w|² ≥ 1` (`C.rb_B`), and
  `|A|² ≤ 2|p(w)|² + 2|B|²`, so `|w|² > T` would force `|p(w)|² ≥ 1` (`C.rb_big`); `R.le_of_not_lt` turns the
  refutation into the bound.

  Guards: `TDLean/Audit/PureRealWave213.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CWindPoly308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- `C = (m+1)² S² 6ᵐ`. -/
abbrev rbC (p : List C) (m : Nat) : R := R.ofQ (qn ((m + 1) * (m + 1))) * (pS p * pS p) * R.pw (R.ofQ 6) m
/-- `T = 2C + 2`. -/
abbrev rbT (p : List C) (m : Nat) : R := R.ofQ 2 * rbC p m + R.ofQ 2

theorem rbC_nonneg (p : List C) (m : Nat) : R.Le (R.ofQ 0) (rbC p m) :=
  R.mul_nonneg (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.mul_self_nonneg _))
    (R.pw_nonneg (R.ofQ_le (by decide)) m)

theorem one_le_succ_nn {x : R} (hx : R.Le (R.ofQ 0) x) : R.Le (R.ofQ 1) (x + R.ofQ 1) :=
  R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const 1) (e2 := .add (.const 0) (.const 1)) (by decide +kernel)))
    (R.add_le_add hx (R.le_refl _))

/-- Each lower term: `|aⱼ wʲ| ≤ S (|w| + 1)ᵐ` for `j ≤ m`. -/
theorem rb_term (p : List C) (w : C) {m j : Nat} (hj : j ≤ m) :
    R.Le (n1 (pcoef p j * pow w j)) (pS p * R.pw (n1 w + R.ofQ 1) m) := by
  have h1 := one_le_succ_nn (n1_nonneg w)
  have h2 : R.Le (R.pw (n1 w) j) (R.pw (n1 w + R.ofQ 1) m) := by
    obtain ⟨d, e⟩ := fta2_le_add hj
    rw [e]
    refine R.le_trans (R.pw_mono (n1_nonneg w) ?_ j) (R.pw_mono_exp h1 j d)
    exact R.le_trans (R.le_of_eqv (RE.eqvQ [n1 w] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) (by decide +kernel)))
      (R.add_le_add (R.le_refl _) (R.ofQ_le (by decide)))
  exact R.le_trans (n1_mul_le _ _) (rmul_le2 (pcoef_le_S p j) (R.le_trans (n1_pow_le_pw w j) h2)
    (pS_nonneg p) (n1_nonneg _))

/-- `(|w| + 1)² ≤ 6|w|²` once `|w|² ≥ 1`. -/
theorem rb_sq {w : C} (ht : R.Le (R.ofQ 1) (normSq w)) :
    R.Le ((n1 w + R.ofQ 1) * (n1 w + R.ofQ 1)) (R.ofQ 6 * normSq w) := by
  have h2 := norm_sq_le_two w
  have hs := R.mul_self_nonneg (n1 w + -R.ofQ 1)
  have e : R.Eqv ((n1 w + R.ofQ 1) * (n1 w + R.ofQ 1) + (n1 w + -R.ofQ 1) * (n1 w + -R.ofQ 1))
      (R.ofQ 2 * (n1 w * n1 w) + R.ofQ 2) :=
    RE.eqvQ [n1 w] (e1 := .add (.mul (.add (.var 0) (.const 1)) (.add (.var 0) (.const 1)))
        (.mul (.add (.var 0) (.neg (.const 1))) (.add (.var 0) (.neg (.const 1)))))
      (e2 := .add (.mul (.const 2) (.mul (.var 0) (.var 0))) (.const 2)) (by decide +kernel)
  have k1 : R.Le ((n1 w + R.ofQ 1) * (n1 w + R.ofQ 1)) (R.ofQ 2 * (n1 w * n1 w) + R.ofQ 2) :=
    R.le_trans (R.le_of_eqv (RE.eqvQ [(n1 w + R.ofQ 1) * (n1 w + R.ofQ 1)] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) (by decide +kernel))) (R.le_trans (R.add_le_add (R.le_refl _) hs) (R.le_of_eqv e))
  refine R.le_trans k1 (R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (by decide)) h2)
    (R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const 2) (e2 := .mul (.const 2) (.const 1)) (by decide +kernel)))
      (R.mul_le_mul_left' (R.ofQ_le (by decide)) ht))) (R.le_of_eqv ?_))
  exact RE.eqvQ [normSq w] (e1 := .add (.mul (.const 2) (.mul (.const (qn 2)) (.var 0))) (.mul (.const 2) (.var 0)))
    (e2 := .mul (.const 6) (.var 0)) (by decide +kernel)

theorem rb_re1 (a b : Q) (m : Nat) :
    Q.Eqv ((qn (m + 1) * (a * b)) * (qn (m + 1) * (a * b))) ((qn ((m + 1) * (m + 1)) * (a * a)) * (b * b)) := by pring

/-- **The lower part**: `|B|² ≤ C |w|^{2m}` once `|w|² ≥ 1`. -/
theorem rb_B (p : List C) {w : C} (m : Nat) (ht : R.Le (R.ofQ 1) (normSq w)) :
    R.Le (normSq (dsum (fun j => pcoef p j * pow w j) m)) (rbC p m * R.pw (normSq w) m) := by
  have hB : R.Le (n1 (dsum (fun j => pcoef p j * pow w j) m))
      (R.ofQ (qn (m + 1)) * (pS p * R.pw (n1 w + R.ofQ 1) m)) :=
    dsum_norm_const (g := fun j => pcoef p j * pow w j) m fun j hj => rb_term p w hj
  have hν0 : R.Le (R.ofQ 0) (n1 w + R.ofQ 1) :=
    R.le_trans (R.ofQ_le (by decide)) (one_le_succ_nn (n1_nonneg w))
  have hB0 : R.Le (R.ofQ 0) (R.ofQ (qn (m + 1)) * (pS p * R.pw (n1 w + R.ofQ 1) m)) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg (m + 1))) (R.mul_nonneg (pS_nonneg p) (R.pw_nonneg hν0 m))
  have h2 := rmul_le2 hB hB hB0 (n1_nonneg _)
  have e1 : R.Eqv ((R.ofQ (qn (m + 1)) * (pS p * R.pw (n1 w + R.ofQ 1) m)) *
      (R.ofQ (qn (m + 1)) * (pS p * R.pw (n1 w + R.ofQ 1) m)))
      ((R.ofQ (qn ((m + 1) * (m + 1))) * (pS p * pS p)) * (R.pw (n1 w + R.ofQ 1) m * R.pw (n1 w + R.ofQ 1) m)) :=
    RE.eqv [pS p, R.pw (n1 w + R.ofQ 1) m]
      (e1 := .mul (.mul (.const (qn (m + 1))) (.mul (.var 0) (.var 1))) (.mul (.const (qn (m + 1))) (.mul (.var 0) (.var 1))))
      (e2 := .mul (.mul (.const (qn ((m + 1) * (m + 1)))) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 1)))
      fun v => rb_re1 (v 0) (v 1) m
  have e2 : R.Eqv (R.pw (n1 w + R.ofQ 1) m * R.pw (n1 w + R.ofQ 1) m)
      (R.pw ((n1 w + R.ofQ 1) * (n1 w + R.ofQ 1)) m) := R.eqv_symm (R.pw_mul _ _ m)
  have h3 : R.Le (R.pw ((n1 w + R.ofQ 1) * (n1 w + R.ofQ 1)) m) (R.pw (R.ofQ 6 * normSq w) m) :=
    R.pw_mono (R.mul_self_nonneg _) (rb_sq ht) m
  have e3 : R.Eqv (R.pw (R.ofQ 6 * normSq w) m) (R.pw (R.ofQ 6) m * R.pw (normSq w) m) := R.pw_mul _ _ m
  have hK0 : R.Le (R.ofQ 0) (R.ofQ (qn ((m + 1) * (m + 1))) * (pS p * pS p)) :=
    R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg ((m + 1) * (m + 1)))) (R.mul_self_nonneg (pS p))
  have h4 : R.Le ((R.ofQ (qn ((m + 1) * (m + 1))) * (pS p * pS p)) *
      (R.pw (n1 w + R.ofQ 1) m * R.pw (n1 w + R.ofQ 1) m))
      ((R.ofQ (qn ((m + 1) * (m + 1))) * (pS p * pS p)) * (R.pw (R.ofQ 6) m * R.pw (normSq w) m)) :=
    R.mul_le_mul_left' hK0 (R.le_trans (R.le_of_eqv e2) (R.le_trans h3 (R.le_of_eqv e3)))
  have e4 : R.Eqv ((R.ofQ (qn ((m + 1) * (m + 1))) * (pS p * pS p)) * (R.pw (R.ofQ 6) m * R.pw (normSq w) m))
      (rbC p m * R.pw (normSq w) m) :=
    RE.eqvQ [R.ofQ (qn ((m + 1) * (m + 1))) * (pS p * pS p), R.pw (R.ofQ 6) m, R.pw (normSq w) m]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (by decide +kernel)
  exact R.le_trans (normSq_le_norm_sq _) (R.le_trans h2 (R.le_trans (R.le_of_eqv e1) (R.le_trans h4 (R.le_of_eqv e4))))

/-- **Large points are not roots**: `|w|² ≥ T` gives `2 ≤ 2|p(w)|²`. -/
theorem rb_big {p : List C} {m : Nat} (hlen : p.length = m + 2) (hlead : Eqv (pcoef p (m + 1)) (ofR (R.ofQ 1)))
    {w : C} (ht : R.Le (rbT p m) (normSq w)) :
    R.Le (R.ofQ 2) (R.ofQ 2 * normSq (peval p w)) := by
  have hC := rbC_nonneg p m
  have hT2 : R.Le (R.ofQ 2) (rbT p m) :=
    R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const 2) (e2 := .add (.const 0) (.const 2)) (by decide +kernel)))
      (R.add_le_add (R.mul_nonneg (R.ofQ_le (by decide)) hC) (R.le_refl _))
  have ht1 : R.Le (R.ofQ 1) (normSq w) := R.le_trans (R.ofQ_le (by decide)) (R.le_trans hT2 ht)
  have hpm := R.pw_ge_one ht1 m
  have hP0 := R.pw_nonneg (normSq_nonneg w) m
  have hd : Eqv (peval p w) (dsum (fun j => pcoef p j * pow w j) m + pcoef p (m + 1) * pow w (m + 1)) :=
    peval_dsum p w (m + 1) (by rw [hlen]; exact Nat.le_refl _)
  have hF : Eqv (pcoef p (m + 1) * pow w (m + 1)) (pow w (m + 1)) :=
    eqv_trans (mul_respects hlead (eqv_refl _)) (one_mul_eqv' _)
  have hA : Eqv (pow w (m + 1)) (peval p w + -dsum (fun j => pcoef p j * pow w j) m) :=
    eqv_trans (eqv_symm (fadd_sub_cancel_left (dsum (fun j => pcoef p j * pow w j) m) (pow w (m + 1))))
      (eqv_trans (add_respects (add_respects (eqv_refl _) (eqv_symm hF)) (eqv_refl _))
        (add_respects (eqv_symm hd) (eqv_refl _)))
  have hnB : R.Le (normSq (-dsum (fun j => pcoef p j * pow w j) m)) (rbC p m * R.pw (normSq w) m) :=
    R.le_trans (R.le_of_eqv (normSq_negK _)) (rb_B p m ht1)
  have k1 : R.Le (R.pw (normSq w) (m + 1))
      (R.ofQ (qn 2) * normSq (peval p w) + R.ofQ (qn 2) * (rbC p m * R.pw (normSq w) m)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (normSq_pow w (m + 1))) (normSq_respects hA)))
      (R.le_trans (ns_add2 _ _) (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (Q.ofNat_nonneg 2)) hnB)))
  have k2 : R.Le (rbT p m * R.pw (normSq w) m) (R.pw (normSq w) (m + 1)) :=
    R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.mul_le_mul_left' hP0 ht)
  have k3 := R.le_trans k2 k1
  have k4 : R.Le (R.ofQ 2 * R.pw (normSq w) m + R.ofQ (qn 2) * (rbC p m * R.pw (normSq w) m))
      (R.ofQ 2 * normSq (peval p w) + R.ofQ (qn 2) * (rbC p m * R.pw (normSq w) m)) := by
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans k3 (R.le_of_eqv ?_))
    · exact RE.eqvQ [rbC p m, R.pw (normSq w) m]
        (e1 := .add (.mul (.const 2) (.var 1)) (.mul (.const (qn 2)) (.mul (.var 0) (.var 1))))
        (e2 := .mul (.add (.mul (.const 2) (.var 0)) (.const 2)) (.var 1)) (by decide +kernel)
    · exact RE.eqvQ [normSq (peval p w), rbC p m * R.pw (normSq w) m]
        (e1 := .add (.mul (.const (qn 2)) (.var 0)) (.mul (.const (qn 2)) (.var 1)))
        (e2 := .add (.mul (.const 2) (.var 0)) (.mul (.const (qn 2)) (.var 1))) (by decide +kernel)
  have k5 := R.le_of_add_le_add_r k4
  exact R.le_trans (R.le_trans (R.le_of_eqv (RE.eqvQ [] (e1 := .const 2) (e2 := .mul (.const 2) (.const 1)) (by decide +kernel)))
    (R.mul_le_mul_left' (R.ofQ_le (by decide)) hpm)) k5

/-- **The Cauchy bound**: a root `w` of a monic polynomial of degree `m + 1` has `|w|² ≤ T`. -/
theorem root_bound {p : List C} {m : Nat} (hlen : p.length = m + 2) (hlead : Eqv (pcoef p (m + 1)) (ofR (R.ofQ 1)))
    {w : C} (hw : Eqv (peval p w) (ofR (R.ofQ 0))) : R.Le (normSq w) (rbT p m) :=
  R.le_of_not_lt fun hlt => by
    have h2 := rb_big hlen hlead (R.le_of_lt hlt)
    have h0 : R.Eqv (normSq (peval p w)) (R.ofQ 0) :=
      R.eqv_trans (normSq_respects hw) (RE.eqvQ [] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.const 0)))
        (e2 := .const 0) (by decide +kernel))
    have h3 := R.le_trans h2 (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) h0)
      (RE.eqvQ [] (e1 := .mul (.const 2) (.const 0)) (e2 := .const 0) (by decide +kernel))))
    exact absurd (R.le_of_ofQ_le h3) (by decide)

end C

end TDLean.PureReal
