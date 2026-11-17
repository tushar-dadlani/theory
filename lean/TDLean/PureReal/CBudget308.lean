/-
  TDLean.PureReal.CBudget308 -- **H358: the budget tools of the holomorphic Hurwitz chain, with no axioms at all**
  (the parts of `TDLean.Constructive.CxZetaLow`, `CxAvgReal`, `CxZetaBelow`, `CxBudgetTools`, `CxBudgetRest`,
  `CxBudgetNat`, `CxZetaT`, `CxASize` and `CxZetaLowL` that the Hurwitz chain uses): the bit length `C.blen`
  (here `NLog.blen n + 1`, with `C.lt_blen`, `C.blen_le_of_lt`, `C.blen_mono`), Bernoulli's inequality, exact
  rational budget checks, and the elementary bounds on `η` and on samples of the circle used by the budget.

  Guards: `TDLean/Audit/PureRealWave458.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CPigeon308
import TDLean.PureReal.LogBits

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## From `CxZetaLow` -/

theorem zbu_zetalow_re1 (v0 : Q) :
    Q.Eqv ((v0) * ((1) + (1))) ((qn 2) * (v0)) := by pring

theorem norm_ωpt_le (m : Nat) {r : R} (hr : R.Le (R.ofQ 0) r) (j : Nat) :
    R.Le (n1 (ofR r * pow (ωm m) j)) (R.ofQ (qn 2) * r) :=
  R.le_of_eqv_of_le (norm_ofR_mulE _ _) (R.le_of_eqv_of_le (R.mul_respects (R.abs_of_nonneg' hr) (R.eqv_refl _))
    (R.le_of_le_of_eqv (R.mul_le_mul_left hr (R.add_le_add (ωpow_re_le m j) (ωpow_im_le m j)))
      (RE.eqv [r] (e1 := .mul (.var 0) (.add (.const 1) (.const 1))) (e2 := .mul (.const (qn 2)) (.var 0)) fun v => zbu_zetalow_re1 (v 0))))

theorem eta_mul_eqv (Kη : Nat) (P : C) :
    Eqv (ofR (R.ofQ (qn (Kη + 1))) * (ofR (R.ofQ (invSucc Kη)) * P)) P :=
  eqv_trans (bc_assoc _ _ _) (eqv_trans (mul_respects (eqv_trans (mul_comm _ _) (eta_k Kη)) (eqv_refl _)) (one_mul_eqv' _))

theorem norm_eta (Kη : Nat) (P : C) :
    R.Eqv (n1 P) (R.ofQ (qn (Kη + 1)) * n1 (ofR (R.ofQ (invSucc Kη)) * P)) :=
  R.eqv_trans (n1_respects (eqv_symm (eta_mul_eqv Kη P))) (R.eqv_trans (norm_ofR_mulE _ _)
    (R.mul_respects (R.abs_of_nonneg' (R.ofQ_le (Q.ofNat_nonneg _))) (R.eqv_refl _)))

theorem eta_up {Kη : Nat} {P : C} {X : R} (h : R.Le (n1 (ofR (R.ofQ (invSucc Kη)) * P)) X) :
    R.Le (normSq P) ((R.ofQ (qn (Kη + 1)) * X) * (R.ofQ (qn (Kη + 1)) * X)) := by
  have h1 : R.Le (n1 P) (R.ofQ (qn (Kη + 1)) * X) :=
    R.le_of_eqv_of_le (norm_eta Kη P) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) h)
  exact R.le_trans (normSq_le_norm_sq P) (rmul_le2 h1 h1 (R.le_trans (n1_nonneg _) h1) (n1_nonneg _))

theorem eta_low {Kη : Nat} {P : C} {Y : R} (hY0 : R.Le (R.ofQ 0) Y) (h : R.Le Y (n1 (ofR (R.ofQ (invSucc Kη)) * P))) :
    R.Le (R.ofQ (invSucc 1) * ((R.ofQ (qn (Kη + 1)) * Y) * (R.ofQ (qn (Kη + 1)) * Y))) (normSq P) := by
  have hm := R.ofQ_le (Q.ofNat_nonneg (Kη + 1))
  have h1 : R.Le (R.ofQ (qn (Kη + 1)) * Y) (n1 P) :=
    R.le_of_le_of_eqv (R.mul_le_mul_left hm h) (R.eqv_symm (norm_eta Kη P))
  exact R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) (rmul_le2 h1 h1 (n1_nonneg _)
    (R.mul_nonneg hm hY0))) (pl_normSq_ge_half P)

theorem ns_eta (Kη : Nat) (P : C) :
    R.Eqv (normSq (ofR (R.ofQ (invSucc Kη)) * P)) (R.ofQ (invSucc Kη) * R.ofQ (invSucc Kη) * normSq P) :=
  R.eqv_trans (normSq_mul _ _) (R.mul_respects (jc_nsofR _) (R.eqv_refl _))

theorem negabs_le (x : R) : R.Le (-R.abs x) x :=
  R.le_of_le_of_eqv (R.neg_le_neg (R.neg_le_abs x)) (RE.eqvQ [x] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
    (by decide +kernel))


/-! ## From `CxAvgReal` -/











theorem pow_ge_sq_aux : ∀ k : Nat, 4 * ((k + 11) * (k + 11)) ≤ 2 ^ (k + 10)
  | 0 => by decide
  | k + 1 => by
    have ih := pow_ge_sq_aux k
    have e1 : (k + 1 + 11) * (k + 1 + 11) = (k + 11) * (k + 11) + (2 * k + 23) := by nring
    have e2 : (k + 11) * (k + 11) = (2 * k + 23) + (k * k + 20 * k + 98) := by nring
    have h1 : 2 * k + 23 ≤ (k + 11) * (k + 11) := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq e2.symm)
    have h2 : 4 * ((k + 1 + 11) * (k + 1 + 11)) ≤ 4 * ((k + 11) * (k + 11)) + 4 * ((k + 11) * (k + 11)) := by
      rw [e1]
      exact Nat.le_trans (Nat.le_of_eq (Nat.mul_add 4 _ _)) (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h1) _)
    exact Nat.le_trans h2 (Nat.le_trans (Nat.add_le_add ih ih) (Nat.le_of_eq (Nat.mul_two _).symm))

theorem pow_ge_sq : ∀ u, 10 ≤ u → 4 * ((u + 1) * (u + 1)) ≤ 2 ^ u := by
  intro u hu
  obtain ⟨k, hk⟩ : ∃ k, u = k + 10 := ⟨u - 10, ((TDLean.Factor.Pure.add_sub_of_le' hu).symm.trans (Nat.add_comm _ _))⟩
  subst hk
  exact Nat.le_trans (Nat.le_of_eq (by nring)) (pow_ge_sq_aux k)

/-! ## From `CxZetaBelow` -/

theorem le_add_sub {a b : C} {e : R} (h : R.Le (n1 (a + -b)) e) : R.Le (n1 b) (n1 a + e) :=
  R.le_of_eqv_of_le (n1_respects (show Eqv b (a + -(a + -b)) from
    ⟨RE.eqvQ [a.re, b.re] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) (by decide +kernel),
     RE.eqvQ [a.im, b.im] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) (by decide +kernel)⟩))
    (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (n1_neg _) h)))

theorem sub_le_norm {a b : C} {e : R} (h : R.Le (n1 (a + -b)) e) : R.Le (n1 b + -e) (n1 a) :=
  R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg (le_add_sub h)) (RE.eqvQ [n1 a, n1 b, e]
    (e1 := .add (.add (.var 0) (.var 2)) (.neg (.var 1))) (e2 := .add (.var 0) (.neg (.add (.var 1) (.neg (.var 2)))))
    (by decide +kernel)))

theorem nsub_comm (a b : C) : R.Eqv (n1 (a + -b)) (n1 (b + -a)) :=
  R.eqv_trans (R.eqv_symm (n1_neg _)) (n1_respects
    ⟨RE.eqvQ [a.re, b.re] (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0))) (by decide +kernel),
     RE.eqvQ [a.im, b.im] (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0))) (by decide +kernel)⟩)

/-- The lower bound `κ` of `C.poly_line`. -/
abbrev zκ (lam0 : R) (nθ : Nat) : R :=
  R.ofQ (invSucc 1) * ((R.ofQ (invSucc 3) * R.exp (-((R.ofQ (qn 4) * (lam0 + R.ofQ 2)) * R.ofQ (qn (nθ + 1))))) *
    (R.ofQ (invSucc 3) * R.exp (-((R.ofQ (qn 4) * (lam0 + R.ofQ 2)) * R.ofQ (qn (nθ + 1))))))






/-! ## From `CxBudgetTools` -/

/-- Bit length: `blen n = ⌊log₂ n⌋ + 1` (`blen 0 = 1`), from `NLog.blen`. -/
abbrev blen (n : Nat) : Nat := NLog.blen n + 1

theorem bu_lt_two_pow : ∀ k : Nat, k < 2 ^ k
  | 0 => Nat.zero_lt_succ 0
  | k + 1 => Nat.lt_of_lt_of_le (Nat.succ_lt_succ (bu_lt_two_pow k))
      (Nat.le_trans (Nat.add_le_add_left (ru_two_pow_pos k) (2 ^ k)) (Nat.le_of_eq (Nat.mul_two (2 ^ k)).symm))

theorem lt_blen (n : Nat) : n < 2 ^ blen n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (ru_two_pow_pos _)
  · exact (NLog.blen_spec h).2

theorem zbu_budgettools_re2  :
    Q.Eqv (qn 2) ((1) + (1)) := by pring

theorem exp_ge_two_pow (L : Nat) : R.Le (R.ofQ (qn (2 ^ L))) (R.exp (R.ofQ (qn L))) := by
  have h2 : R.Le (R.ofQ (qn 2)) (R.exp (R.ofQ 1)) := R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (qn 2))
    (e2 := .add (.const 1) (.const 1)) fun v => zbu_budgettools_re2)
    (R.one_add_le_exp (R.ofQ_le (by decide)))
  exact R.le_of_eqv_of_le (mq_pow 2 L) (R.le_of_le_of_eqv (R.pw_mono (R.ofQ_le (Q.ofNat_nonneg _)) h2 L)
    (R.eqv_symm (exp_mq_eqv L)))

/-- **Bernoulli above**: `(1+ε)ⁿ(1 − nε) ≤ 1` for `ε ≥ 0`. -/
theorem zbu_budgettools_re3 (v0 : Q) :
    Q.Eqv ((1) * ((1) + (-((qn 0) * (v0))))) (1) := by pring

theorem bern {ε : R} (hε : R.Le (R.ofQ 0) ε) : ∀ n,
    R.Le (R.pw (R.ofQ 1 + ε) n * (R.ofQ 1 + -(R.ofQ (qn n) * ε))) (R.ofQ 1)
  | 0 => R.le_of_eqv (RE.eqv [ε] (e1 := .mul (.const 1) (.add (.const 1) (.neg (.mul (.const (qn 0)) (.var 0)))))
      (e2 := .const 1) fun v => zbu_budgettools_re3 (v 0))
  | n + 1 => by
    have ih := bern hε n
    have hP := R.pw_nonneg (R.add_nn (R.ofQ_le (show Q.Le 0 1 by decide)) hε) n
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left hP (show R.Le ((R.ofQ 1 + -(R.ofQ (qn n) * ε)) +
      -(R.ofQ (qn (n + 1)) * (ε * ε))) (R.ofQ 1 + -(R.ofQ (qn n) * ε)) from R.le_of_le_of_eqv (R.add_le_add (R.le_refl _)
        (R.neg_le_neg (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) (R.mul_self_nonneg ε)))) (RE.eqvQ [R.ofQ 1 + -(R.ofQ (qn n) * ε)]
          (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (by decide +kernel)))) ih)
    show R.Eqv (R.pw (R.ofQ 1 + ε) n * (R.ofQ 1 + ε) * (R.ofQ 1 + -(R.ofQ (qn (n + 1)) * ε))) _
    exact RE.eqv [R.pw (R.ofQ 1 + ε) n, ε]
      (e1 := .mul (.mul (.var 0) (.add (.const 1) (.var 1))) (.add (.const 1) (.neg (.mul (.const (qn (n + 1))) (.var 1)))))
      (e2 := .mul (.var 0) (.add (.add (.const 1) (.neg (.mul (.const (qn n)) (.var 1))))
        (.neg (.mul (.const (qn (n + 1))) (.mul (.var 1) (.var 1)))))) fun vv => by show Q.Eqv (((vv 0) * ((1) + (vv 1))) * ((1) + (-((qn (n + 1)) * (vv 1))))) ((vv 0) * (((1) + (-((qn n) * (vv 1)))) + (-((qn (n + 1)) * ((vv 1) * (vv 1)))))); generalize vv 0 = v0; generalize vv 1 = v1; pring

/-- `(1+ε)ⁿ − 1 ≤ ½` when `nε ≤ 1/3`. -/
theorem zbu_budgettools_re4  :
    Q.Eqv (qn 2 * invSucc 2) ((1) + (-(invSucc 2))) := by pring

theorem zbu_budgettools_re5 (v0 : Q) :
    Q.Eqv (((invSucc 1 * qn 3) * (1)) + (-((invSucc 1 * qn 3) * ((qn 2 * invSucc 2) * (v0))))) ((invSucc 1) + (-((v0) + (-(1))))) := by pring

theorem bern_half {ε : R} (hε : R.Le (R.ofQ 0) ε) {n : Nat} (hn : R.Le (R.ofQ (qn n) * ε) (R.ofQ (invSucc 2))) :
    R.Le (R.pw (R.ofQ 1 + ε) n + -R.ofQ 1) (R.ofQ (invSucc 1)) := by
  have hb := bern hε n
  have hP := R.pw_nonneg (R.add_nn (R.ofQ_le (show Q.Le 0 1 by decide)) hε) n
  have h23 : R.Le (R.ofQ (qn 2 * invSucc 2)) (R.ofQ 1 + -(R.ofQ (qn n) * ε)) :=
    R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (qn 2 * invSucc 2)) (e2 := .add (.const 1) (.neg (.const (invSucc 2))))
      fun v => zbu_budgettools_re4)
      (R.add_le_add (R.le_refl _) (R.neg_le_neg hn))
  have h1 : R.Le (R.ofQ (qn 2 * invSucc 2) * R.pw (R.ofQ 1 + ε) n) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans (R.mul_le_mul_left hP h23) hb)
  have h2 := R.mul_le_mul_left (R.ofQ_le (show Q.Le 0 (invSucc 1 * qn 3) by decide)) h1
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg h2) ?_)
  exact RE.eqv [R.pw (R.ofQ 1 + ε) n] (e1 := .add (.mul (.const (invSucc 1 * qn 3)) (.const 1))
    (.neg (.mul (.const (invSucc 1 * qn 3)) (.mul (.const (qn 2 * invSucc 2)) (.var 0)))))
    (e2 := .add (.const (invSucc 1)) (.neg (.add (.var 0) (.neg (.const 1))))) fun v => zbu_budgettools_re5 (v 0)

theorem bu_pow_pos (a : Nat) : ∀ m, 1 ≤ (a + 1) ^ m
  | 0 => Nat.le_refl 1
  | m + 1 => Nat.le_trans (bu_pow_pos a m) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.mul_le_mul_left _ (Nat.le_add_left 1 a)))

/-- `(1/(a+1))^m = 1/(a+1)^m`. -/
theorem inv_pow (a : Nat) : ∀ m, R.Eqv (R.pw (R.ofQ (invSucc a)) m) (R.ofQ (invSucc ((a + 1) ^ m - 1)))
  | 0 => R.ofQ_eqv (show Q.Eqv 1 (invSucc 0) by decide)
  | m + 1 => by
    refine R.eqv_trans (R.mul_respects (inv_pow a m) (R.eqv_refl _)) (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv ?_))
    have h1 := ru_sub1 _ (bu_pow_pos a m)
    have h2 : (a + 1) ^ m * (a + 1) - 1 + 1 = (a + 1) ^ m * (a + 1) := ru_sub1 _ (bu_pow_pos a (m + 1))
    show Q.Eqv (invSucc ((a + 1) ^ m - 1) * invSucc a) (invSucc ((a + 1) ^ m * (a + 1) - 1))
    generalize (a + 1) ^ m = P at h1 h2 ⊢
    generalize P - 1 = p at h1 ⊢
    subst h1
    generalize (p + 1) * (a + 1) - 1 = r at h2 ⊢
    have er : r = p * a + p + a := Nat.succ.inj (h2.trans (by nring))
    subst er
    pring

/-! ## From `CxBudgetRest` -/

/-- `ρ = 33/20`. -/
def ρc : Q := Q.frac (Z.ofNat 33) 19

/-- `m₀ = (K_η+1)²/(8G²)`, `G = 2z + 2` (`z` stands for `z_K`; it is never evaluated); the denominator
  `8G² = 32z² + 64z + 32` is written without subtraction. -/
abbrev m0c (z Kη : Nat) : Q := qn ((Kη + 1) * (Kη + 1)) * invSucc (32 * (z * z) + 64 * z + 31)

/-- `a + 1/M ≤ b/M` from `Ma + 1 ≤ b`. -/
theorem frac_add_le {a b M : Nat} (hM : 1 ≤ M) (h : M * a + 1 ≤ b) :
    Q.Le (qn a + invSucc (M - 1)) (qn b * invSucc (M - 1)) := by
  have hm := ru_sub1 M hM
  generalize M - 1 = M' at hm ⊢
  subst hm
  refine Q.le_of_eqv_of_le (show Q.Eqv (qn ((M' + 1) * a + 1) * invSucc M') (qn a + invSucc M') by pring) ?_
  exact Q.mul_le_mul (Q.ofNat_nonneg _) (mq_le_of h) (Q.invSucc_nonneg _) (Q.le_refl _)

theorem hm0r_ok (z : Nat) {Kη Ee : Nat} (hE : 2 * (2 * z + 2) ≤ Ee + 1) :
    R.Le (R.ofQ (m0c z Kη)) (R.ofQ (invSucc 1) * ((R.ofQ (qn (Kη + 1)) * (R.ofQ (invSucc (2 * z + 1)) + -R.ofQ (invSucc Ee))) *
      (R.ofQ (qn (Kη + 1)) * (R.ofQ (invSucc (2 * z + 1)) + -R.ofQ (invSucc Ee))))) := by
  have hE' : 4 * z + 3 ≤ Ee := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq (by nring)) hE)
  have h1 : R.Le (R.ofQ (invSucc (4 * z + 3))) (R.ofQ (invSucc (2 * z + 1)) + -R.ofQ (invSucc Ee)) := by
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (Q.invSucc_anti hE'))))
    exact RE.eqv [] (e1 := .const (invSucc (4 * z + 3)))
      (e2 := .add (.const (invSucc (2 * z + 1))) (.neg (.const (invSucc (4 * z + 3))))) fun _ => by
        dsimp only [RE.ev]; pring
  have h0 : R.Le (R.ofQ 0) (R.ofQ (invSucc (4 * z + 3))) := R.ofQ_le (Q.invSucc_nonneg _)
  have hK := R.ofQ_le (Q.ofNat_nonneg (Kη + 1))
  have h2 := R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) (rmul_le2 (R.mul_le_mul_left hK h1) (R.mul_le_mul_left hK h1)
    (R.mul_nonneg hK (R.le_trans h0 h1)) (R.mul_nonneg hK h0))
  refine R.le_trans (R.le_of_eqv ?_) h2
  exact RE.eqv [] (e1 := .const (m0c z Kη)) (e2 := .mul (.const (invSucc 1)) (.mul (.mul (.const (qn (Kη + 1))) (.const (invSucc (4 * z + 3))))
    (.mul (.const (qn (Kη + 1))) (.const (invSucc (4 * z + 3)))))) fun _ => by
      dsimp only [RE.ev]; unfold m0c; pring

theorem mq22 : R.Eqv (R.ofQ (qn 2) * R.ofQ (qn 2)) (R.ofQ (qn 4)) := lq_mul_eqv 2 2

theorem rho_sq_le : R.Le (R.ofQ ρc * R.ofQ ρc) (R.ofQ (qn 3)) :=
  R.le_of_eqv_of_le (R.ofQ_mulE _ _) (R.ofQ_le (by decide))









/-- `a ≤ b/M` from `Ma ≤ b`. -/
theorem frac_le2 {a b M : Nat} (hM : 1 ≤ M) (h : M * a ≤ b) : R.Le (R.ofQ (qn a)) (R.ofQ (qn b * invSucc (M - 1))) := by
  refine R.ofQ_le ?_
  have hm := ru_sub1 M hM
  generalize M - 1 = M' at hm ⊢
  subst hm
  refine Q.le_of_eqv_of_le (show Q.Eqv (qn ((M' + 1) * a) * invSucc M') (qn a) by pring) ?_
  exact Q.mul_le_mul (Q.ofNat_nonneg _) (mq_le_of h) (Q.invSucc_nonneg _) (Q.le_refl _)

/-- `((2 − ρ)²)^B ≈ 49^B/400^B`. -/
theorem qpw_gap (B : Nat) : R.Eqv (R.ofQ (qpw ((qn 2 + -ρc) * (qn 2 + -ρc)) B))
    (R.ofQ (qn (49 ^ B)) * R.ofQ (invSucc ((399 + 1) ^ B - 1))) := by
  have hq : R.Eqv (R.ofQ ((qn 2 + -ρc) * (qn 2 + -ρc))) (R.ofQ (qn 49) * R.ofQ (invSucc 399)) :=
    R.eqv_trans (R.ofQ_eqv (show Q.Eqv _ (qn 49 * invSucc 399) by decide)) (R.eqv_symm (R.ofQ_mulE _ _))
  exact R.eqv_trans (R.eqv_symm (pw_ofQc _ B)) (R.eqv_trans (R.pw_respects hq B) (R.eqv_trans (R.pw_mul _ _ B)
    (R.mul_respects (R.eqv_symm (mq_pow 49 B)) (inv_pow 399 B))))





/-- `q = θ = 9/10`. -/
def q910 : Q := Q.frac (Z.ofNat 9) 9

/-- **The polynomial-factor inequality** `(1+ε)^len − 1 ≤ ½`, from `K + 1 = 7w` and `3·len·4e_B ≤ 2^w`. -/
theorem zbu_budgetrest_re7 (b : Nat) (I : Q) : Q.Eqv (qn (2 * b) * I + qn (2 * b) * I) (qn (4 * b) * I) := by pring

theorem bu_heps_q {len b p : Nat} (hw : 3 * (len * (4 * b)) ≤ p + 1) :
    Q.Le (qn len * (qn (4 * b) * invSucc p)) (invSucc 2) :=
  Q.le_of_eqv_of_le (show Q.Eqv (qn (len * (4 * b)) * invSucc p) (qn len * (qn (4 * b) * invSucc p)) by
    generalize invSucc p = I; pring) (Q.ofNat_mul_invSucc_le (Nat.le_trans (Nat.le_of_eq (by nring)) hw))

theorem bu_heps_q2 {len w b : Nat} (hw : 3 * (len * (4 * b)) ≤ 2 ^ w) :
    Q.Le (qn len * (qn (4 * b) * invSucc (2 ^ w - 1))) (invSucc 2) := by
  have hp := ru_sub1 _ (ru_two_pow_pos w)
  generalize 2 ^ w = P at hp hw ⊢
  generalize P - 1 = p at hp ⊢
  subst hp
  exact bu_heps_q hw

theorem heps_ok {K w len : Nat} (hK : K + 1 = 7 * w) (hw : 3 * (len * (4 * eB (9 + 1))) ≤ 2 ^ w) :
    R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ 9 q910 K)) len + -R.ofQ 1) (R.ofQ (invSucc 1)) := by
  have hq0 : Q.Le 0 q910 := by decide
  -- `q^{K+1} ≤ 2^{−w}`
  have h7 : R.Le (R.pw (R.ofQ q910) 7) (R.ofQ (invSucc 1)) :=
    R.le_of_eqv_of_le (pw_ofQc _ 7) (R.ofQ_le (by decide))
  have hqK : R.Le (R.ofQ (qpw q910 (K + 1))) (R.ofQ (invSucc (2 ^ w - 1))) := by
    rw [hK]
    refine R.le_of_eqv_of_le (R.eqv_trans (R.eqv_symm (pw_ofQc _ _)) (R.eqv_symm (R.pw_pw _ 7 w)))
      (R.le_of_le_of_eqv (R.pw_mono (R.pw_nonneg (R.ofQ_le hq0) 7) h7 w) (inv_pow 1 w))
  have hb0 : R.Le (R.ofQ 0) (R.ofQ (qn (2 * eB (9 + 1)))) := R.ofQ_le (Q.ofNat_nonneg _)
  have hε : R.Le (R.ofQ (lεQ 9 q910 K)) (R.ofQ (qn (4 * eB (9 + 1)) * invSucc (2 ^ w - 1))) := by
    have h1 := R.mul_le_mul_left hb0 hqK
    refine R.le_of_eqv_of_le (R.eqv_trans (RE.eqv [] (e1 := .const (lεQ 9 q910 K))
      (e2 := .add (.mul (.const (qn (2 * eB (9 + 1)))) (.const (qpw q910 (K + 1)))) (.mul (.const (qn (2 * eB (9 + 1)))) (.const (qpw q910 (K + 1)))))
        fun _ => Q.eqv_refl' _) (R.eqv_refl _)) (R.le_trans (R.add_le_add h1 h1) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .add (.mul (.const (qn (2 * eB (9 + 1)))) (.const (invSucc (2 ^ w - 1)))) (.mul (.const (qn (2 * eB (9 + 1)))) (.const (invSucc (2 ^ w - 1)))))
      (e2 := .const (qn (4 * eB (9 + 1)) * invSucc (2 ^ w - 1))) fun v => zbu_budgetrest_re7 (eB (9 + 1)) (invSucc (2 ^ w - 1))
  have hε0 : R.Le (R.ofQ 0) (R.ofQ (lεQ 9 q910 K)) :=
    R.ofQ_le (Q.add_nonneg (Q.mul_nonneg (Q.ofNat_nonneg _) (qpw_nonneg' hq0 _)) (Q.mul_nonneg (Q.ofNat_nonneg _) (qpw_nonneg' hq0 _)))
  refine bern_half hε0 (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hε) (R.le_of_eqv_of_le (R.ofQ_mulE _ _) (R.ofQ_le ?_)))
  exact bu_heps_q2 hw

theorem hge_ok (z : Nat) {Ee : Nat} (hE : 2 * (2 * z + 2) ≤ Ee + 1) :
    R.Le (R.ofQ (invSucc Ee)) (R.ofQ (invSucc (2 * z + 1))) :=
  R.ofQ_le (Q.invSucc_anti (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_trans (Nat.le_add_right (2 * z + 2) (2 * z + 2)) (Nat.le_of_eq (by nring))) hE)))


/-! ## From `CxBudgetNat` -/

theorem blen_pos (n : Nat) : 1 ≤ blen n := Nat.le_add_left 1 _

theorem blen_le (n : Nat) : blen n ≤ n + 1 := by
  refine Nat.succ_le_succ ?_
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; exact Nat.le_refl _
  · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (bu_lt_two_pow _) (NLog.blen_spec h).1)

/-! ### The parameters -/

/-! ### The Nat hypotheses -/

/-- `E₁ < 2^{blen E₁}` (`bE = blen E₁` is written out: the names `C.bE`, `C.bE_spec` are taken). -/
theorem bE_specB : E1 < 2 ^ blen E1 := lt_blen E1

theorem bu_pow_add (n a : Nat) : ∀ b, n ^ (a + b) = n ^ a * n ^ b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show n ^ (a + b) * n = n ^ a * (n ^ b * n)
    rw [bu_pow_add n a b]; generalize n ^ a = A; generalize n ^ b = B; nring

theorem bu_pow_mul (n b : Nat) : ∀ k, n ^ (b * k) = (n ^ b) ^ k
  | 0 => rfl
  | k + 1 => by
    show n ^ (b * k + b) = (n ^ b) ^ k * n ^ b
    rw [bu_pow_add, bu_pow_mul n b k]

theorem mul_pow_le (C E b k : Nat) (hE : E < 2 ^ b) : C * E ^ k ≤ 2 ^ (blen C + b * k) := by
  rw [bu_pow_add, bu_pow_mul]
  exact Nat.mul_le_mul (Nat.le_of_lt (lt_blen C)) (Nat.pow_le_pow_left (Nat.le_of_lt hE) _)

/-! ### The master parameter -/

theorem lin_pow (a b : Nat) : a * (a + b + 10) + b ≤ 2 ^ (a + b + 10) := by
  have h := pow_ge_sq (a + b + 10) (Nat.le_add_left 10 _)
  generalize hm : a + b + 10 = m at h ⊢
  have hb1 : 1 ≤ m := by rw [← hm]; exact Nat.le_add_left 1 _
  have h1 : a * m + b ≤ m * m := by
    have t1 : b ≤ b * m := Nat.le_trans (Nat.le_of_eq (Nat.mul_one b).symm) (Nat.mul_le_mul_left b hb1)
    have t2 : (a + b) * m ≤ m * m := Nat.mul_le_mul_right _ (by rw [← hm]; exact Nat.le_add_right _ _)
    exact Nat.le_trans (Nat.add_le_add_left t1 _) (Nat.le_trans (Nat.le_of_eq (by nring)) t2)
  have h2 : m * m ≤ 4 * ((m + 1) * (m + 1)) :=
    Nat.le_trans (Nat.mul_le_mul (Nat.le_succ m) (Nat.le_succ m)) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right _ (by decide)))
  exact Nat.le_trans h1 (Nat.le_trans h2 h)

/-! ## From `CxZetaT` -/

/-- A constant comparison: both sides are definitionally constant sequences. -/
theorem cle {x y : R} {a b : Q} (hx : ∀ n, x.seq n = a) (hy : ∀ n, y.seq n = b) (h : Q.Le a b) : R.Le x y := by
  intro n; rw [hx, hy]; exact Q.le_trans h (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)))

def σc : Q := Q.frac (Z.ofNat 9) 7
def τc : Q := Q.frac (Z.ofNat 21) 7
def cfc : Q := Q.frac (Z.ofNat 5) 1
theorem m0c_pos (z Kη : Nat) : Z.Lt 0 (m0c z Kη).num := by
  show Z.Lt 0 (Z.ofNat ((Kη + 1) * (Kη + 1)) * 1)
  rw [show (Kη + 1) * (Kη + 1) = (Kη * Kη + 2 * Kη) + 1 by nring]
  exact Z.mul_pos (Z.ofNat_succ_pos _) (by decide)

/-! ## From `CxASize` -/


/-! ### The parameters, polynomially -/

/-- `n < 2^k` gives `blen n ≤ k` (for `k ≥ 1`). -/
theorem blen_le_of_lt {n k : Nat} (hk : 1 ≤ k) (h : n < 2 ^ k) : blen n ≤ k := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; exact hk
  · rcases Nat.lt_or_ge (NLog.blen n) k with h1 | h1
    · exact h1
    · exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) h1)
        (NLog.blen_spec h0).1) h) (Nat.lt_irrefl _)

theorem blen_mono {a b : Nat} (h : a ≤ b) : blen a ≤ blen b :=
  blen_le_of_lt (Nat.le_add_left 1 _) (Nat.lt_of_le_of_lt h (lt_blen b))

/-! ## From `CxZetaLowL` -/

/-- **The domination inequality** from `4·3^B·8G²·(32E₁)^{2B}·32·E₁^{2n} ≤ (E+1)²`, `n = 40(L₀+2)` (with `λ₀ = L₀`, `n_θ = 9`). -/
theorem zbu_zetalowl_re1  (L0 : Nat) :
    Q.Eqv (((qn 4) * ((qn L0) + (2))) * (qn (9 + 1))) (qn (40 * (L0 + 2))) := by pring

theorem bu_qle_cross {a b c d : Nat} (h : a * (d + 1) ≤ c * (b + 1)) : Q.Le (qn a * invSucc b) (qn c * invSucc d) := by
  have e1 : Q.Eqv (qn a * invSucc b) ((qn (a * (d + 1)) * invSucc b) * invSucc d) := by pring
  have e2 : Q.Eqv ((qn (c * (b + 1)) * invSucc b) * invSucc d) (qn c * invSucc d) := by pring
  refine Q.le_of_eqv_of_le (Q.eqv_symm' e1) (Q.le_trans ?_ (Q.le_of_eqv e2))
  exact Q.mul_le_mul (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _))
    (Q.mul_le_mul (Q.ofNat_nonneg _) (mq_le_of h) (Q.invSucc_nonneg _) (Q.le_refl _)) (Q.invSucc_nonneg _) (Q.le_refl _)

theorem bu_comb (x y : Nat) : Q.Eqv (invSucc x * invSucc y) (invSucc (x * y + x + y)) := by pring

theorem bu_comb_r {X : Q} {x : Nat} (h : Q.Eqv X (invSucc x)) (y : Nat) :
    Q.Eqv (X * invSucc y) (invSucc (x * y + x + y)) :=
  Q.eqv_trans' (Q.mul_respects h (Q.eqv_refl' _)) (bu_comb x y)

theorem bu_k (K : Nat) : Q.Eqv (qn ((K + 1) * (K + 1)) * invSucc K * invSucc K) 1 := by pring

theorem bu_powb_pos {b : Nat} (hb : 1 ≤ b) : ∀ n, 1 ≤ b ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.le_trans (bu_powb_pos hb n) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hb))

/-- The rational core of `C.hdom_okF`. -/
theorem bu_dom_q {z Kη Ee pp w T : Nat}
    (hN : 4 * T * (8 * (2 * z + 2) * (2 * z + 2)) * ((pp + 1) * (pp + 1)) * 32 * ((w + 1) * (w + 1)) ≤ (Ee + 1) * (Ee + 1)) :
    Q.Le (qn 2 * invSucc Ee * (qn 2 * invSucc Ee) * qn T)
      (invSucc Kη * invSucc Kη * (invSucc pp * invSucc pp * (m0c z Kη * (invSucc 1 * (invSucc 3 * invSucc w *
        (invSucc 3 * invSucc w)))))) := by
  have eL : Q.Eqv (qn 2 * invSucc Ee * (qn 2 * invSucc Ee) * qn T) (qn (4 * T) * (invSucc Ee * invSucc Ee)) := by
    generalize invSucc Ee = I; pring
  have eL2 : Q.Eqv (qn 2 * invSucc Ee * (qn 2 * invSucc Ee) * qn T) (qn (4 * T) * invSucc (Ee * Ee + Ee + Ee)) :=
    Q.eqv_trans' eL (Q.mul_respects (Q.eqv_refl' _) (bu_comb Ee Ee))
  have hc : Q.Eqv (invSucc pp * invSucc pp * invSucc (32 * (z * z) + 64 * z + 31) * invSucc 1 * invSucc 3 * invSucc w * invSucc 3 * invSucc w)
      (invSucc (((((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) * w + ((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) + w) * 3 + (((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) * w + ((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) + w) + 3) * w + ((((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) * w + ((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) + w) * 3 + (((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) * w + ((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) + w) + 3) + w)) :=
    bu_comb_r (bu_comb_r (bu_comb_r (bu_comb_r (bu_comb_r (bu_comb_r (bu_comb pp pp) _) 1) 3) w) 3) w
  have eR1 : Q.Eqv (invSucc Kη * invSucc Kη * (invSucc pp * invSucc pp * (m0c z Kη * (invSucc 1 * (invSucc 3 * invSucc w *
        (invSucc 3 * invSucc w))))))
      ((qn ((Kη + 1) * (Kη + 1)) * invSucc Kη * invSucc Kη) *
        (invSucc pp * invSucc pp * invSucc (32 * (z * z) + 64 * z + 31) * invSucc 1 * invSucc 3 * invSucc w * invSucc 3 * invSucc w)) := by
    unfold m0c
    generalize invSucc Kη = a; generalize invSucc pp = b; generalize invSucc (32 * (z * z) + 64 * z + 31) = d; generalize invSucc 1 = e
    generalize invSucc 3 = f; generalize invSucc w = h; generalize qn ((Kη + 1) * (Kη + 1)) = k; pring
  have eR : Q.Eqv (invSucc Kη * invSucc Kη * (invSucc pp * invSucc pp * (m0c z Kη * (invSucc 1 * (invSucc 3 * invSucc w *
        (invSucc 3 * invSucc w)))))) (qn 1 * invSucc (((((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) * w + ((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) + w) * 3 + (((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) * w + ((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) + w) + 3) * w + ((((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) * w + ((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) + w) * 3 + (((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) * w + ((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) + w) + 3) + w)) :=
    Q.eqv_trans' eR1 (Q.eqv_trans' (Q.mul_respects (bu_k Kη) hc) (by generalize invSucc (((((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) * w + ((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) + w) * 3 + (((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) * w + ((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) + w) + 3) * w + ((((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) * w + ((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) + w) * 3 + (((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) * w + ((((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) * 3 + (((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) * 1 + ((pp * pp + pp + pp) * (32 * (z * z) + 64 * z + 31) + (pp * pp + pp + pp) + (32 * (z * z) + 64 * z + 31)) + 1) + 3) + w) + 3) + w) = I; pring))
  refine Q.le_of_eqv_of_le (Q.eqv_symm' eL2) (Q.le_trans (bu_qle_cross ?_) (Q.le_of_eqv (Q.eqv_symm' eR)))
  exact Nat.le_trans (Nat.le_of_eq (by nring)) (Nat.le_trans hN (Nat.le_of_eq (by nring)))

theorem bu_dom_q' {z Kη Ee P W T : Nat} (hP : 1 ≤ P) (hW : 1 ≤ W)
    (hN : 4 * T * (8 * (2 * z + 2) * (2 * z + 2)) * (P * P) * 32 * (W * W) ≤ (Ee + 1) * (Ee + 1)) :
    Q.Le (qn 2 * invSucc Ee * (qn 2 * invSucc Ee) * qn T)
      (invSucc Kη * invSucc Kη * (invSucc (P - 1) * invSucc (P - 1) * (m0c z Kη * (invSucc 1 * (invSucc 3 * invSucc (W - 1) *
        (invSucc 3 * invSucc (W - 1))))))) := by
  have h1 := ru_sub1 P hP
  have h2 := ru_sub1 W hW
  generalize P - 1 = pp at h1 ⊢
  generalize W - 1 = w at h2 ⊢
  subst h1 h2
  exact bu_dom_q hN

theorem hdom_okF (F z : Nat) {Kη B Ee L0 : Nat}
    (hN : 4 * 3 ^ B * (8 * (2 * z + 2) * (2 * z + 2)) * (((F + 1)) ^ B * ((F + 1)) ^ B) * 32 *
      (E1 ^ (40 * (L0 + 2)) * E1 ^ (40 * (L0 + 2))) ≤ (Ee + 1) * (Ee + 1)) :
    R.Le (R.ofQ (qn 2 * invSucc Ee) * R.ofQ (qn 2 * invSucc Ee) * R.ofQ (TDLean.PureReal.qpw (ρc * ρc) B))
      (R.ofQ (invSucc Kη) * R.ofQ (invSucc Kη) * ((R.pw (R.ofQ (invSucc ((F + 1) - 1))) B *
        R.pw (R.ofQ (invSucc ((F + 1) - 1))) B) * (R.ofQ (m0c z Kη) * zκ (R.ofQ (qn L0)) 9))) := by
  -- the exponential factor
  have hx : R.Eqv ((R.ofQ (qn 4) * (R.ofQ (qn L0) + R.ofQ 2)) * R.ofQ (qn (9 + 1))) (R.ofQ (qn (40 * (L0 + 2)))) :=
    RE.eqv [] (e1 := .mul (.mul (.const (qn 4)) (.add (.const (qn L0)) (.const 2))) (.const (qn (9 + 1))))
      (e2 := .const (qn (40 * (L0 + 2)))) fun v => zbu_zetalowl_re1 L0
  have hexp := R.le_of_le_of_eqv (exp_neg_ge (40 * (L0 + 2))) (R.exp_respects (R.neg_respects (R.eqv_symm hx)))
  have i3 := R.ofQ_le (Q.invSucc_nonneg 3)
  have hA := R.mul_le_mul_left i3 hexp
  have hAA := rmul_le2 hA hA (R.mul_nonneg i3 (R.exp_nonneg _)) (R.mul_nonneg i3 (R.ofQ_le (Q.invSucc_nonneg _)))
  have hz := R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) hAA
  have hm0 : R.Le (R.ofQ 0) (R.ofQ (m0c z Kη)) := R.ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg _))
  have hm := R.mul_le_mul_left hm0 hz
  have hc : R.Eqv (R.pw (R.ofQ (invSucc ((F + 1) - 1))) B) (R.ofQ (invSucc ((F + 1) ^ B - 1))) := inv_pow F B
  have hP := R.mul_le_mul_left (R.mul_self_nonneg (R.ofQ (invSucc (((F + 1)) ^ B - 1)))) hm
  have hK := R.mul_le_mul_left (R.mul_self_nonneg (R.ofQ (invSucc Kη))) hP
  refine R.le_trans ?_ (R.le_trans hK (R.le_of_eqv (R.mul_respects (R.eqv_refl _)
    (R.mul_respects (R.mul_respects (R.eqv_symm hc) (R.eqv_symm hc)) (R.eqv_refl _)))))
  -- the left side
  have hr : R.Le (R.ofQ (TDLean.PureReal.qpw (ρc * ρc) B)) (R.ofQ (qn (3 ^ B))) := by
    refine R.le_of_eqv_of_le (R.eqv_symm (pw_ofQc _ B)) (R.le_of_le_of_eqv (R.pw_mono (R.ofQ_le ?_) (R.ofQ_le ?_) B) (R.eqv_symm (mq_pow 3 B)))
    · show Q.Le 0 (ρc * ρc); decide
    · show Q.Le (ρc * ρc) (qn 3); decide
  refine R.le_trans (R.mul_le_mul_left (R.mul_self_nonneg _) hr) (R.le_trans (R.le_of_eqv
    (R.mul_respects (R.ofQ_mulE _ _) (R.eqv_refl _))) (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.le_trans (R.ofQ_le ?_)
      (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc Kη * invSucc Kη * (invSucc (((F + 1)) ^ B - 1) * invSucc (((F + 1)) ^ B - 1) *
          (m0c z Kη * (invSucc 1 * (invSucc 3 * invSucc (E1 ^ (40 * (L0 + 2)) - 1) * (invSucc 3 * invSucc (E1 ^ (40 * (L0 + 2)) - 1))))))))
        (e2 := .mul (.mul (.const (invSucc Kη)) (.const (invSucc Kη))) (.mul (.mul (.const (invSucc (((F + 1)) ^ B - 1)))
          (.const (invSucc (((F + 1)) ^ B - 1)))) (.mul (.const (m0c z Kη)) (.mul (.const (invSucc 1))
            (.mul (.mul (.const (invSucc 3)) (.const (invSucc (E1 ^ (40 * (L0 + 2)) - 1))))
              (.mul (.const (invSucc 3)) (.const (invSucc (E1 ^ (40 * (L0 + 2)) - 1)))))))))
        fun _ => Q.eqv_refl' _)))))
  exact bu_dom_q' (P := (F + 1) ^ B) (W := E1 ^ (40 * (L0 + 2))) (T := 3 ^ B) (bu_pow_pos F B) (bu_powb_pos one_le_E1 _) hN

end C

end TDLean.PureReal
