/-
  TDLean.Constructive.CxSelErr -- **H2d (Selberg): the exponentials of the race as dyadic rationals** (W706).

  The pointwise errors of `lowE` (`ptE1`, `ptE2`) carry `e^{−(U+1)/4}`, `e^{−c₀/4}`, `e^{T}`, and the main term carries
  `κ₀ = G^{−1}·e^{−(¼log(T+1) + ½)}` (`G = kapG = 8`, W716; it was `6^{n_G}`). Here: `e^{−n} ≤ 2^{−n}` (`exp_neg_nat_le`), `eⁿ ≤ 5ⁿ` (`exp_nat_le`), so
  `e^{−¼·4u} ≤ 2^{−u}` (`exp_quarter_le`); and at the special heights `T = 2^{4n} − 1`, `log(T+1) = 4n·log 2`, so
  **`κ₀ ≥ G^{−1}·2^{−n}·½`** (`kap0_pow_ge`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSelPK
import TDLean.Constructive.CxPNTPi
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- `2^{−n}` as a rational. -/
abbrev q2i (n : Nat) : Q := invSucc (2 ^ n - 1)

theorem q2i_succ (n : Nat) : Q.Eqv (q2i n * invSucc 1) (q2i (n + 1)) := by
  have h1 := Nat.one_le_two_pow (n := n)
  have h2 := Nat.one_le_two_pow (n := n + 1)
  unfold q2i Q.Eqv invSucc; simp only [mul_num, mul_den]
  have e1 : 2 ^ n - 1 + 1 = 2 ^ n := by omega
  have e2 : 2 ^ (n + 1) - 1 + 1 = 2 ^ (n + 1) := by omega
  rw [e1, e2, Nat.pow_succ]; push_cast; iring

/-- **`e^{−n} ≤ 2^{−n}`.** -/
theorem exp_neg_nat_le : ∀ n : Nat, R.Le (R.exp (-R.ofQ (mq n))) (R.ofQ (q2i n))
  | 0 => R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.const (mq 0))) (e2 := .const 0) fun _ => by qfm))
      (R.eqv_trans R.exp_zero (R.ofQ_eqv (by decide))))
  | n + 1 => by
    have e : R.Eqv (R.exp (-R.ofQ (mq (n + 1)))) (R.exp (-R.ofQ (mq n)) * R.exp (R.ofQ (-1))) :=
      R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.const (mq (n + 1)))) (e2 := .add (.neg (.const (mq n))) (.const (-1)))
        fun _ => by unfold Q.Eqv mq ofInt; simp only [RE.ev, add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)) (R.exp_add _ _)
    refine R.le_trans (R.le_of_eqv e) (R.le_trans (rmul_le2 (exp_neg_nat_le n) exp_neg_one_le (R.ofQ_le (invSucc_nonneg _))
      (R.exp_nonneg _)) (R.le_of_eqv (R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (q2i_succ n)))))

/-- **`eⁿ ≤ 5ⁿ`.** -/
theorem exp_nat_le : ∀ n : Nat, R.Le (R.exp (R.ofQ (mq n))) (R.ofQ (mq (eN1 ^ n)))
  | 0 => R.le_of_eqv (R.eqv_trans (R.exp_respects (R.ofQ_eqv (by decide))) (R.eqv_trans R.exp_zero (R.ofQ_eqv (by decide))))
  | n + 1 => by
    have e : R.Eqv (R.exp (R.ofQ (mq (n + 1)))) (R.exp (R.ofQ (mq n)) * R.exp (R.ofQ 1)) :=
      R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .const (mq (n + 1))) (e2 := .add (.const (mq n)) (.const 1))
        fun _ => by unfold Q.Eqv mq ofInt; simp only [RE.ev, add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)) (R.exp_add _ _)
    refine R.le_trans (R.le_of_eqv e) (R.le_trans (rmul_le2 (exp_nat_le n) e_le (R.ofQ_le (ofInt_nonneg _))
      (R.exp_nonneg _)) (R.le_of_eqv (R.eqv_trans (mq_mulR _ _) (R.ofQ_eqv (by rw [Nat.pow_succ]; exact Q.eqv_refl _)))))

/-- **`e^{−¼·4u} ≤ 2^{−u}`.** -/
theorem exp_quarter_le (u : Nat) : R.Le (R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (4 * u))))) (R.ofQ (q2i u)) := by
  refine R.le_trans (R.le_of_eqv (R.exp_respects ?_)) (exp_neg_nat_le u)
  exact RE.eqv [] (e1 := .neg (.mul (.const (invSucc 3)) (.const (mq (4 * u))))) (e2 := .neg (.const (mq u))) fun _ => by
    unfold Q.Eqv mq ofInt invSucc; simp only [RE.ev, mul_num, mul_den, neg_num, neg_den]; push_cast; iring

/-- `e^{1/2} ≤ 2`, i.e. `e^{−½} ≥ ½`. -/
theorem exp_neg_half_ge : R.Le (R.ofQ (invSucc 1)) (R.exp (-R.ofQ (invSucc 1))) := by
  have h : R.Le (R.exp (R.ofQ (invSucc 1))) (R.ofQ (mq 2)) :=
    R.le_trans (R.exp_ofQ_le _ (K := 20) (by decide)) (R.ofQ_le (by decide +kernel))
  have hm := R.exp_mul_exp_neg (R.ofQ (invSucc 1))
  refine R.le_cancel (c := 0) (X := R.ofQ (mq 2)) (R.ofQ_le (by decide)) (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.le_of_eqv
    (R.eqv_symm hm)) (R.mul_le_mul_nonneg h (R.exp_nonneg _))))
  exact R.eqv_trans (ofQ_mulE _ _) (R.ofQ_eqv (by decide))

/-- **`κ₀` at the special heights**: `κ₀(2^{4n} − 1) ≥ G^{−1}·2^{−n}·½`. -/
theorem kap0_pow_ge (n : Nat) :
    R.Le (R.ofQ (invSucc (kapG - 1)) * (R.ofQ (q2i n) * R.ofQ (invSucc 1)))
      (kap0 (2 ^ (4 * n) - 1)) := by
  -- `¼log(2^{4n}) = log(2^n)`
  have hl : R.Eqv (R.ofQ (invSucc 3) * R.lnat (2 ^ (4 * n) - 1)) (R.lnat (2 ^ n - 1)) := by
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (lnat_pow2 (4 * n))) (R.eqv_trans ?_ (R.eqv_symm (lnat_pow2 n)))
    exact RE.eqv [R.lnat 1] (e1 := .mul (.const (invSucc 3)) (.mul (.const (mq (4 * n))) (.var 0)))
      (e2 := .mul (.const (mq n)) (.var 0)) fun v => by
        unfold Q.Eqv mq ofInt invSucc; simp only [RE.ev, mul_num, mul_den]; push_cast; iring
  have he : R.Eqv (R.exp (-(R.ofQ (invSucc 3) * R.lnat (2 ^ (4 * n) - 1) + R.ofQ (invSucc 1))))
      (R.exp (-R.lnat (2 ^ n - 1)) * R.exp (-R.ofQ (invSucc 1))) := by
    refine R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _)
    refine R.eqv_trans (R.neg_respects (R.add_respects hl (R.eqv_refl _))) ?_
    exact RE.eqv [R.lnat (2 ^ n - 1)] (e1 := .neg (.add (.var 0) (.const (invSucc 1))))
      (e2 := .add (.neg (.var 0)) (.neg (.const (invSucc 1)))) fun v => by qringc
  have h2 : R.Eqv (R.exp (-R.lnat (2 ^ n - 1))) (R.ofQ (q2i n)) := R.exp_neg_lnat _
  refine R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) (R.le_trans ?_ (R.le_of_eqv (R.eqv_symm he)))
  exact R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) exp_neg_half_ge)
    (R.mul_le_mul_nonneg (R.le_of_eqv (R.eqv_symm h2)) (R.exp_nonneg _))

/-- `e^{1/4} ≤ 2`, so `b_line ≤ 2b_HD`. -/
theorem bline_le (A C0 : Nat) : R.Le (bline A C0) (R.ofQ (mq (2 * bHD A C0))) := by
  have h : R.Le (R.exp (R.ofQ (invSucc 3))) (R.ofQ (mq 2)) :=
    R.le_trans (R.exp_ofQ_le _ (K := 20) (by decide)) (R.ofQ_le (by decide +kernel))
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) h) (R.le_of_eqv ?_)
  exact R.eqv_trans (mq_mulR _ _) (R.ofQ_eqv (by rw [Nat.mul_comm]; exact Q.eqv_refl _))

/-- The pair-truncation error with its exponentials bounded: `ε_pair ≤ 4·2B·2^{−u}·D + 4·2B·2^{−u′}·(R_b+1)`. -/
theorem epsPair_le {A C0 U D Rb u u' : Nat}
    (hE1 : R.Le (R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (U + 1))))) (R.ofQ (q2i u)))
    (hE2 : R.Le (R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (U + 1 + D - (Rb + 1) - Rb))))) (R.ofQ (q2i u'))) :
    R.Le (epsPair A C0 U D Rb)
      (R.ofQ (mq 4) * ((R.ofQ (mq 2) * (R.ofQ (mq (2 * bHD A C0)) * R.ofQ (q2i u))) * R.ofQ (mq D)) +
        R.ofQ (mq 4) * ((R.ofQ (mq 2) * (R.ofQ (mq (2 * bHD A C0)) * R.ofQ (q2i u'))) * R.ofQ (mq (Rb + 1)))) := by
  have hb := bline_le A C0
  have hb0 := bline_nonneg A C0
  have m1 := rmul_le2 hb hE1 (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)
  have m2 := rmul_le2 hb hE2 (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)
  have q4 : R.Le (R.ofQ 0) (R.ofQ (mq 4)) := R.ofQ_le (ofInt_nonneg 4)
  have q2 : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg 2)
  exact R.add_le_add (R.mul_le_mul_left' q4 (R.mul_le_mul_nonneg (R.mul_le_mul_left' q2 m1) (R.ofQ_le (ofInt_nonneg _))))
    (R.mul_le_mul_left' q4 (R.mul_le_mul_nonneg (R.mul_le_mul_left' q2 m2) (R.ofQ_le (ofInt_nonneg _))))

theorem epsPair_nn (A C0 U D Rb : Nat) : R.Le (R.ofQ 0) (epsPair A C0 U D Rb) := by
  have hb0 := bline_nonneg A C0
  have q4 : R.Le (R.ofQ 0) (R.ofQ (mq 4)) := R.ofQ_le (ofInt_nonneg 4)
  have q2 : R.Le (R.ofQ 0) (R.ofQ (mq 2)) := R.ofQ_le (ofInt_nonneg 2)
  exact R.add_nn (R.mul_nonneg q4 (R.mul_nonneg (R.mul_nonneg q2 (R.mul_nonneg hb0 (R.exp_nonneg _))) (R.ofQ_le (ofInt_nonneg _))))
    (R.mul_nonneg q4 (R.mul_nonneg (R.mul_nonneg q2 (R.mul_nonneg hb0 (R.exp_nonneg _))) (R.ofQ_le (ofInt_nonneg _))))

/-- **`ptE1` with its exponentials bounded**: the mollifier sums contribute `(N+1)²`. -/
theorem ptE1_le {A C0 U D Rb c0 Dt u u' u'' : Nat} {η : Q} (hη : Q.Le 0 η) {N : Nat}
    (hE1 : R.Le (R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (U + 1))))) (R.ofQ (q2i u)))
    (hE2 : R.Le (R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (U + 1 + D - (Rb + 1) - Rb))))) (R.ofQ (q2i u')))
    (hE3 : R.Le (R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq c0)))) (R.ofQ (q2i u''))) :
    R.Le (ptE1 A C0 U D Rb c0 Dt (cMol (betaM η N)) N)
      (R.ofQ (mq (N + 1)) * (R.ofQ (mq (N + 1)) * (R.ofQ (mq 1) *
        (R.ofQ (mq 4) * ((R.ofQ (mq 2) * (R.ofQ (mq (2 * bHD A C0)) * R.ofQ (q2i u))) * R.ofQ (mq D)) +
          R.ofQ (mq 4) * ((R.ofQ (mq 2) * (R.ofQ (mq (2 * bHD A C0)) * R.ofQ (q2i u'))) * R.ofQ (mq (Rb + 1)))))) +
        R.ofQ (mq 4) * ((R.ofQ (mq 2) * (R.ofQ (mq (N + 1)) * (R.ofQ (mq (N + 1)) * (R.ofQ (mq 1) *
          (R.ofQ (mq (2 * bHD A C0)) * R.ofQ (q2i u'')))))) * R.ofQ (mq Dt))) := by
  have hP := epsPair_le (A := A) (C0 := C0) (D := D) hE1 hE2
  have s1 := sum2_le_const (N := N) (F := fun a b => R.abs (cMol (betaM η N) a b) * epsPair A C0 U D Rb)
    (c := R.ofQ (mq 1) * epsPair A C0 U D Rb) fun a b _ _ =>
      R.mul_le_mul_nonneg (cMol_betaM_bd hη N a b) (epsPair_nn A C0 U D Rb)
  have hq0 : R.Le (R.ofQ 0) (R.ofQ (mq (N + 1))) := R.ofQ_le (ofInt_nonneg _)
  have s1' := R.le_trans s1 (R.mul_le_mul_left' hq0 (R.mul_le_mul_left' hq0 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 1)) hP)))
  have hX : R.Le (bline A C0 * R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq c0)))) (R.ofQ (mq (2 * bHD A C0)) * R.ofQ (q2i u'')) :=
    rmul_le2 (bline_le A C0) hE3 (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)
  have s2 := sum2_le_const (N := N) (F := fun a b => R.abs (cMol (betaM η N) a b) * (bline A C0 *
    R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq c0))))) (c := R.ofQ (mq 1) * (R.ofQ (mq (2 * bHD A C0)) * R.ofQ (q2i u''))) fun a b _ _ =>
      rmul_le2 (cMol_betaM_bd hη N a b) hX (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (bline_nonneg A C0) (R.exp_nonneg _))
  exact R.add_le_add s1' (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 4)) (R.mul_le_mul_nonneg
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) s2) (R.ofQ_le (ofInt_nonneg _))))

/-- **`ptE2` with its exponentials bounded**: `vC ≤ b_HD·2^{−u}·2·5^T`, `c_H ≤ 9·256·E₁·2^{−u}`, `|y| ≤ 2`. -/
theorem ptE2_le {A C0 T U u : Nat} {yq : Q} (hy0 : Q.Le 0 yq) (hy2 : Q.Le yq 2)
    (hE1 : R.Le (R.exp (-(R.ofQ (invSucc 3) * R.ofQ (mq (U + 1))))) (R.ofQ (q2i u))) :
    R.Le (ptE2 A C0 T U yq)
      (((R.ofQ (mq (bHD A C0)) * R.ofQ (q2i u) * (R.ofQ (mq 2) * R.ofQ (mq (eN1 ^ T)))) * R.ofQ 2 +
          (R.ofQ (mq (bHD A C0)) * R.ofQ (q2i u) * (R.ofQ (mq 2) * R.ofQ (mq (eN1 ^ T)))) * R.ofQ 2) +
        ((R.ofQ (mq (bHD A C0)) * R.ofQ (q2i u) * (R.ofQ (mq 2) * R.ofQ (mq (eN1 ^ T)))) * R.ofQ 2 +
          (R.ofQ (mq (bHD A C0)) * R.ofQ (q2i u) * (R.ofQ (mq 2) * R.ofQ (mq (eN1 ^ T)))) * R.ofQ 2) +
        (((R.ofQ (mq 2) * (R.ofQ (mq (9 * (256 * E1))) * R.ofQ (q2i u))) * R.ofQ (mq (0 + 2))) +
          ((R.ofQ (mq 2) * (R.ofQ (mq (9 * (256 * E1))) * R.ofQ (q2i u))) * R.ofQ (mq (0 + 2))))) := by
  have hv : R.Le (vC A C0 T U) (R.ofQ (mq (bHD A C0)) * R.ofQ (q2i u) * (R.ofQ (mq 2) * R.ofQ (mq (eN1 ^ T)))) :=
    rmul_le2 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hE1)
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (exp_nat_le T))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg _)))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.exp_nonneg _))
  have hya : Q.Le (Q.abs (yq - 0)) 2 := by
    have e : Q.Eqv (yq - 0) yq := by
      show Q.Eqv (yq + -0) yq
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring
    exact Q.le_trans (Q.le_of_eqv (Q.eqv_trans (Q.abs_of_nonneg (Q.le_trans hy0 (Q.le_of_eqv (Q.eqv_symm e)))) e)) hy2
  have hvy := rmul_le2 hv (R.ofQ_le hya) (R.le_trans (vC_nonneg A C0 T U) hv) (R.ofQ_le (Q.abs_nonneg _))
  have hc : R.Le (cH U) (R.ofQ (mq (9 * (256 * E1))) * R.ofQ (q2i u)) := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hE1
  have hc2 := R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) hc) (R.ofQ_le (ofInt_nonneg (0 + 2)))
  exact R.add_le_add (R.add_le_add (R.add_le_add hvy hvy) (R.add_le_add hvy hvy)) (R.add_le_add hc2 hc2)

end Cx

end TDLean.Constructive
