/-
  TDLean.PureReal.CNewmanApart308 -- **H386: a zero-free rectangle with explicit data, with no axioms at all** (the parts of `TDLean.Constructive.CxNewmanApart` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWaveW486.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CZetaNear308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

/-- `1/(4B+4) + 2/(8B+8) < 1/(B+1)`. -/
theorem Q.gap_lt (B : Nat) : Q.Lt (invSucc (4 * B + 3) + (invSucc (2 * (4 * B + 3) + 1) +
    invSucc (2 * (4 * B + 3) + 1))) (invSucc B) := by
  have e : Q.Eqv (invSucc (4 * B + 3) + (invSucc (2 * (4 * B + 3) + 1) + invSucc (2 * (4 * B + 3) + 1)))
      (qn 2 * invSucc (4 * B + 3)) := by pring
  refine Q.lt_of_le_of_lt (Q.le_of_eqv e) ?_
  have h1 : Q.Le (qn 2 * invSucc (4 * B + 3)) (invSucc (2 * B + 1)) :=
    Q.ofNat_mul_invSucc_le (Nat.le_of_eq (by nring))
  exact Q.lt_of_le_of_lt h1 (invSucc_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self B)
    (Nat.succ_le_succ (Nat.le_trans (Nat.le_add_left B B) (Nat.le_of_eq (Nat.two_mul B).symm)))))

/-- `1/(4B+4) < 1/(B+1)` as reals, as data. -/
def R.gapLt (B : Nat) : R.Lt (R.ofQ (invSucc (4 * B + 3))) (R.ofQ (invSucc B)) :=
  ⟨2 * (4 * B + 3) + 1, Q.gap_lt B⟩

theorem Q.mul_one_eqv (a : Q) : Q.Eqv (a * 1) a := by generalize a = x; pring

namespace C

/-! ## The disk around `s = 1` (from `TDLean.Constructive.CxPhiPole`) -/

theorem onesplit_alg (x : C) : Eqv (ofR (R.ofQ 1)) ((ofR (R.ofQ 1) + x) + -x) :=
  ⟨RE.eqvQ [x.re, x.im] (e1 := .const 1) (e2 := .add (.add (.const 1) (.var 0)) (.neg (.var 0))) (by decide +kernel),
   RE.eqvQ [x.re, x.im] (e1 := .const 0) (e2 := .add (.add (.const 0) (.var 1)) (.neg (.var 1))) (by decide +kernel)⟩

/-- `1 + x` is apart from `0` for `‖x‖ ≤ 1/2`. -/
def apartOneAdd {x : C} (hx : R.Le (n1 x) (R.ofQ (invSucc 1))) : Apart0 (ofR (R.ofQ 1) + x) where
  k := 1
  bound := by
    have h : R.Le (R.ofQ 1) (n1 (ofR (R.ofQ 1) + x) + R.ofQ (invSucc 1)) :=
      R.le_of_eqv_of_le (R.eqv_symm n1_ofR_one) (R.le_of_eqv_of_le (n1_respects
        (onesplit_alg x)) (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_refl _)
          (R.le_of_eqv_of_le (n1_neg _) hx))))
    generalize n1 (ofR (R.ofQ 1) + x) = Y at h ⊢
    exact R.le_of_eqv_of_le (RE.eqvQ [] (e1 := .const (invSucc 1))
      (e2 := .add (.const 1) (.neg (.const (invSucc 1)))) (by decide +kernel))
      (R.le_of_le_of_eqv (R.add_le_add h (R.le_refl (-R.ofQ (invSucc 1)))) (RE.eqvQ [Y]
        (e1 := .add (.add (.var 0) (.const (invSucc 1))) (.neg (.const (invSucc 1))))
        (e2 := .var 0) (by decide +kernel)))

/-- The radius `1/(2B+8)` with `B = etaB 1 2`. -/
abbrev poleR : Nat := 2 * etaB 1 2 + 7

theorem re_near_one {s : C} (hd : R.Le (n1 (s + -ofR (R.ofQ 1))) (R.ofQ (invSucc poleR))) :
    R.Le (R.abs (s.re + -R.ofQ 1)) (R.ofQ (invSucc 7)) :=
  R.le_trans (abs_re_le (s + -ofR (R.ofQ 1))) (R.le_trans hd (R.ofQ_le (Q.invSucc_anti
    (Nat.le_add_left 7 (2 * etaB 1 2)))))

theorem edom_pole {s : C} (hd : R.Le (n1 (s + -ofR (R.ofQ 1))) (R.ofQ (invSucc poleR))) :
    EDom 1 2 s :=
  ⟨near_lower_re (re_near_one hd), R.le_of_eqv_of_le (n1_respects (addback_alg s
    (ofR (R.ofQ 1)))) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans hd
      (R.ofQ_le (Q.invSucc_le_one _))) (R.le_of_eqv n1_ofR_one)) (R.le_of_eqv (RE.eqvQ []
        (e1 := .add (.const 1) (.const 1)) (e2 := .const (qn 2)) (by decide +kernel)))))⟩

theorem pole_q : Q.Le (invSucc poleR * qn (etaB 1 2)) (invSucc 1) := by
  refine Q.le_of_eqv_of_le (show Q.Eqv (qn (etaB 1 2) * invSucc poleR) (invSucc poleR * qn (etaB 1 2)) by
    generalize etaB 1 2 = B; pring) ?_
  exact Q.ofNat_mul_invSucc_le (S := etaB 1 2) (p := poleR) (m := 1)
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm (etaB 1 2) 2)) (Nat.le_trans (Nat.le_add_right _ 7) (Nat.le_succ _)))

theorem pole_small {s : C} (hd : R.Le (n1 (s + -ofR (R.ofQ 1))) (R.ofQ (invSucc poleR))) :
    R.Le (n1 ((s + -ofR (R.ofQ 1)) * eta 1 2 s (edom_pole hd).1 (edom_pole hd).2))
      (R.ofQ (invSucc 1)) :=
  R.le_trans (n1_mul_le_ofQ hd) (R.le_trans (R.mul_le_mul_ofQ (Q.invSucc_nonneg _)
    (eta_n1_le _ _)) (R.ofQ_le pole_q))

theorem lineLL_pos (m T : Nat) : 1 ≤ lineLL m T := by
  have hm : 0 < 2 * (m + 1) := Nat.mul_pos (Nat.succ_pos 1) (Nat.succ_pos m)
  show 1 ≤ 2 * (m + 1) * (2 * (m + 1)) + etaDB 0 (lineS T) + zpC 0 (lineS T) m
  exact Nat.le_trans (Nat.mul_pos hm hm) (Nat.le_trans (Nat.le_add_right (2 * (m + 1) * (2 * (m + 1))) (etaDB 0 (lineS T)))
    (Nat.le_add_right _ (zpC 0 (lineS T) m)))

theorem nsplit_alg (d e u : C) :
    Eqv ((ofR (R.ofQ 1) + d * e) * u) (u + d * u * e) :=
  ⟨RE.eqvQ [d.re, d.im, e.re, e.im, u.re, u.im]
    (e1 := (.add (.mul (.add (.const 1) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var
      3))))) (.var 4)) (.neg (.mul (.add (.const 0) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1)
      (.var 2)))) (.var 5)))))
    (e2 := (.add (.var 4) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var
      5)))) (.var 2)) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var
      3))))))
    (by decide +kernel),
  RE.eqvQ [d.re, d.im, e.re, e.im, u.re, u.im]
    (e1 := (.add (.mul (.add (.const 1) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var
      3))))) (.var 5)) (.mul (.add (.const 0) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var
      2)))) (.var 4))))
    (e2 := (.add (.var 5) (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var
      5)))) (.var 3)) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 2)))))
    (by decide +kernel)⟩

/-- The gap index `B = 2 poleR + 1`. -/
abbrev nB : Nat := 2 * poleR + 1

/-- The near-line index `m = 4B + 3`. -/
abbrev nm : Nat := 4 * nB + 3

/-- **The half-width** `δ(T) = ρ(m, T)/(2 poleR + 2)` of the rectangle. -/
def nδ (T : Nat) : Q := invSucc nB * nearRho nm T

/-- **The rate**: `‖1 + (s−1)η(s)‖ ≥ 1/(K+1)` on the rectangle. -/
def nK (T : Nat) : Nat := 4 * (nm + 1) * (lineX nm T + 1)

/-- **The rectangle** `|σ − 1| ≤ δ(T)`, `|t| ≤ T`. -/
abbrev NRect (T : Nat) (s : C) : Prop :=
  R.Le (R.abs (s.re + -R.ofQ 1)) (R.ofQ (nδ T)) ∧ R.Le (R.abs s.im) (R.ofQ (qn T))

theorem nearRho_nonneg (m T : Nat) : Q.Le 0 (nearRho m T) :=
  Q.mul_nonneg (lineC_nonneg m T) (Q.invSucc_nonneg _)

theorem nδ_le_rho (T : Nat) : Q.Le (nδ T) (nearRho nm T) :=
  Q.le_of_le_of_eqv (Q.mul_le_mul (Q.invSucc_nonneg _) (Q.invSucc_le_one _) (nearRho_nonneg _ _)
    (Q.le_refl _)) (show Q.Eqv (1 * nearRho nm T) (nearRho nm T) by generalize nearRho nm T = x; pring)

theorem nδ_le_B (T : Nat) : Q.Le (nδ T) (invSucc nB) :=
  Q.le_of_le_of_eqv (Q.mul_le_mul (Q.invSucc_nonneg _) (Q.le_refl _) (nearRho_nonneg _ _)
    (Q.le_trans (nearRho_le _ _) (Q.invSucc_le_one _))) (Q.mul_one_eqv _)

theorem nrect_x7 {T : Nat} {s : C} (hs : NRect T s) :
    R.Le (R.abs (s.re + -R.ofQ 1)) (R.ofQ (invSucc 7)) :=
  R.le_trans hs.1 (R.ofQ_le (Q.le_trans (nδ_le_rho T) (nearRho_le _ _)))

theorem nrect_edom {T : Nat} {s : C} (hs : NRect T s) : EDom 1 (lineS T) s :=
  ⟨near_lower_re (nrect_x7 hs), R.le_mq_upB (norm_mk_le (near_abs_le (nrect_x7 hs)) hs.2)
    (ls2 T)⟩

/-- `η` on the rectangle. -/
abbrev nEta (T : Nat) (s : C) (hs : NRect T s) : C :=
  eta 1 (lineS T) s (nrect_edom hs).1 (nrect_edom hs).2

/-- `1 + (s−1)η(s)` on the rectangle. -/
abbrev nDen (T : Nat) (s : C) (hs : NRect T s) : C :=
  ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * nEta T s hs

/-- The rate inequality `2(m+1)/(4(m+1)(X+1)+1) ≤ c(m, T)/2`. -/
theorem rate_q (m T : Nat) :
    Q.Le (invSucc (4 * (m + 1) * (lineX m T + 1)) * qn (2 * (m + 1))) (invSucc 1 * lineC m T) := by
  unfold lineC
  have hL := lineLL_pos m T
  generalize lineX m T = X
  generalize lineLL m T = L at hL
  have h1 : Q.Le (qn (2 * (m + 1)) * invSucc (4 * (m + 1) * (X + 1))) (invSucc (2 * X + 1)) :=
    Q.ofNat_mul_invSucc_le (Nat.le_trans (Nat.le_of_eq (by nring)) (Nat.le_succ _))
  refine Q.le_of_eqv_of_le (show Q.Eqv (qn (2 * (m + 1)) * invSucc (4 * (m + 1) * (X + 1)))
    (invSucc (4 * (m + 1) * (X + 1)) * qn (2 * (m + 1))) by
      generalize invSucc (4 * (m + 1) * (X + 1)) = i; pring) (Q.le_trans h1 ?_)
  refine Q.le_of_eqv_of_le (show Q.Eqv (invSucc 1 * (qn 1 * invSucc X)) (invSucc (2 * X + 1)) by pring) ?_
  exact Q.mul_le_mul (Q.invSucc_nonneg 1) (Q.le_refl _) (Q.mul_nonneg (Q.ofNat_nonneg 1) (Q.invSucc_nonneg X))
    (Q.mul_le_mul (Q.ofNat_nonneg 1) (Q.ofZ_le (Z.ofNat_le hL)) (Q.invSucc_nonneg X) (Q.le_refl _))

/-- From `c ≤ Y · 2(k+1)` and `2(k+1)/(K+1) ≤ c`: `1/(K+1) ≤ Y`. -/
theorem cnewma_re1  (K k : Nat) :
    Q.Eqv (invSucc K) ((invSucc K * qn (2 * (k + 1))) * (invSucc (2 * k + 1))) := by pring

theorem cnewma_re2 (v0 : Q) (k : Nat) :
    Q.Eqv (((v0) * (qn (2 * (k + 1)))) * (invSucc (2 * k + 1))) (v0) := by pring

theorem div_out {Y : R} {c : Q} {k K : Nat} (h : R.Le (R.ofQ c) (Y * R.ofQ (qn (2 * (k + 1)))))
    (hc : Q.Le (invSucc K * qn (2 * (k + 1))) c) : R.Le (R.ofQ (invSucc K)) Y :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc K))
    (e2 := .mul (.const (invSucc K * qn (2 * (k + 1)))) (.const (invSucc (2 * k + 1))))
    fun v => cnewma_re1 K k))
    (R.le_trans (R.mul_le_mul_right_r (R.le_trans (R.ofQ_le hc) h)
      (R.ofQ_le (Q.invSucc_nonneg _))) (R.le_of_eqv (RE.eqv [Y]
        (e1 := .mul (.mul (.var 0) (.const (qn (2 * (k + 1))))) (.const (invSucc (2 * k + 1))))
        (e2 := .var 0) fun v => cnewma_re2 (v 0) k)))

theorem nK_pos (T : Nat) : 1 ≤ nK T :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)

/-- Near the pole: `‖s − 1‖ ≤ 1/(poleR+1)` when `|t| ≤ 1/(B+1)`. -/
theorem cnewma_re3  :
    Q.Eqv ((invSucc nB) + (invSucc nB)) (invSucc poleR) := by
  show Q.Eqv (invSucc (2 * poleR + 1) + invSucc (2 * poleR + 1)) (invSucc poleR)
  generalize poleR = P; pring

theorem nrect_pole {T : Nat} {s : C} (hs : NRect T s)
    (ht : R.Le (R.abs s.im) (R.ofQ (invSucc nB))) :
    R.Le (n1 (s + -ofR (R.ofQ 1))) (R.ofQ (invSucc poleR)) := by
  change R.Le (R.abs (s.re + -R.ofQ 1) + R.abs (s.im + -R.ofQ 0)) _
  refine R.le_trans (R.add_le_add (R.le_trans hs.1 (R.ofQ_le (nδ_le_B T)))
    (R.le_of_eqv_of_le (abs_sub_zero s.im) ht)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc nB)) (.const (invSucc nB))) (e2 := .const (invSucc poleR))
      fun v => cnewma_re3 ))

/-- **The zero-free rectangle**: `‖1 + (s−1)η(s)‖ ≥ 1/(K(T)+1)` on `|σ − 1| ≤ δ(T)`,
  `|t| ≤ T`. -/
theorem nden_apart (T : Nat) (s : C) (hs : NRect T s) :
    R.Le (R.ofQ (invSucc (nK T))) (n1 (nDen T s hs)) := by
  cases (R.gapLt nB).cotrans (R.abs s.im) with
  | inl h1 =>
    have hm : R.Le (R.ofQ (invSucc nm)) (R.abs s.im) := R.le_of_lt h1
    have hσ : R.Le (R.abs (s.re + -R.ofQ 1)) (R.ofQ (nearRho nm T)) :=
      R.le_trans hs.1 (R.ofQ_le (nδ_le_rho T))
    have lower := zeta_near_lower hm hs.2 hσ
    have e : Eqv (nDen T s hs * invA (s + -ofR (R.ofQ 1)) ⟨nm, (near_dom hm hs.2 hσ).2⟩)
        (zetaNear hm hs.2 hσ) :=
      eqv_trans (nsplit_alg _ _ _) (add_respects (eqv_refl _) (eqv_trans (mul_respects
        (mul_invA _ _) (eqv_refl _)) (one_mul_eqv _)))
    have up : R.Le (n1 (zetaNear hm hs.2 hσ))
        (n1 (nDen T s hs) * R.ofQ (qn (2 * (nm + 1)))) :=
      R.le_of_eqv_of_le (n1_respects (eqv_symm e)) (R.le_trans (n1_mul_le _ _)
        (R.mul_le_mul_left (n1_nonneg _) (n1_invA_le _ _)))
    exact div_out (R.le_trans lower up) (rate_q nm T)
  | inr h2 =>
    have hd := nrect_pole hs (R.le_of_lt h2)
    have hb := (apartOneAdd (pole_small hd)).bound
    have e : Eqv (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) *
        eta 1 2 s (edom_pole hd).1 (edom_pole hd).2) (nDen T s hs) :=
      add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eta_eqv _ _ _ _ (eqv_refl _)))
    exact R.le_trans (R.ofQ_le (Q.invSucc_anti (nK_pos T))) (R.le_of_le_of_eqv hb (n1_respects e))

end C

end TDLean.PureReal
