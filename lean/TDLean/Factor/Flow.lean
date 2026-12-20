/-
  TDLean.Factor.Flow -- **e from a normalised multiplicative flow** (handoff §9).

  Additional structure, listed explicitly (none of it follows from factorisation): the constructive
  reals `R` (Cauchy completion of `ℚ`, `TDLean.Constructive`), and a **normalised differentiable
  multiplicative flow** `F : R → R`:
  * `resp`: `F` respects equality of reals;
  * `hom`: `F(s + t) = F(s)·F(t)`;
  * `d0`: `F(h) = 1 + h + o(h)` at `0`, with an explicit modulus `ω` (this is `F(0) = 1` and `F'(0) = 1`).

  Results:
  * `MulFlow.zero`: `F(0) = 1`; `MulFlow.bound`: `F` is bounded on `[−M, M]` (from `F(x) = F(x/N)^N`);
  * `MulFlow.deriv`: `F' = F` everywhere;
  * **`MulFlow.eq_exp`: every normalised flow is `exp`** (`F(t)e^{−t}` has derivative `0`, so it is
    constant, by the mean value comparison);
  * `expFlow`: `exp` is one, so normalised flows exist and are unique; `MulFlow.e_eq`: `F(1) = e`.
  The normalisation `F'(0) = 1` is a choice: `F'(0) = c` would give `exp(ct)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.TaylorLeft
import TDLean.Constructive.DirichletTerm
import TDLean.Constructive.ExpPos
import TDLean.Constructive.CxZetaDeriv
import TDLean.Constructive.CxWindVal
import TDLean.Constructive.CxPolyLow

namespace TDLean.Factor

open TDLean.Constructive TDLean.Constructive.Cx Q

theorem fmq_le {a b : Nat} (h : a ≤ b) : R.Le (R.ofQ (mq a)) (R.ofQ (mq b)) :=
  R.ofQ_le (by unfold Q.Le mq ofInt; simp only [show ((1 : Nat) : Int) = 1 from rfl]; push_cast; omega)

/-- **A normalised differentiable multiplicative flow.** -/
structure MulFlow where
  F : R → R
  resp : ∀ {u v : R}, R.Eqv u v → R.Eqv (F u) (F v)
  hom : ∀ s t, R.Eqv (F (s + t)) (F s * F t)
  ω : Nat → Nat
  d0 : ∀ k h, R.Le (R.abs h) (R.ofQ (invSucc (ω k))) →
    R.Le (R.abs (F h + -R.ofQ 1 + -h)) (R.ofQ (invSucc k) * R.abs h)

namespace MulFlow

variable (Φ : MulFlow)

theorem zero : R.Eqv (Φ.F (R.ofQ 0)) (R.ofQ 1) := by
  have h0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (invSucc (Φ.ω 0))) := R.le_trans (R.le_of_eqv R.abs_zero_eqv) (R.ofQ_le (invSucc_nonneg _))
  have hd := R.le_trans (Φ.d0 0 (R.ofQ 0) h0) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) R.abs_zero_eqv)
    (RE.eqv [] (e1 := .mul (.const (invSucc 0)) (.const 0)) (e2 := .const 0) fun v => by
      show Q.Eqv (invSucc 0 * 0) 0; decide)))
  have e := R.eqv_zero_of_abs_le hd
  exact R.eqv_trans (RE.eqv [Φ.F (R.ofQ 0)] (e1 := .var 0) (e2 := .add (.add (.add (.var 0) (.neg (.const 1))) (.neg (.const 0))) (.const 1))
    fun v => by qringc) (R.eqv_trans (R.add_respects e (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const 0) (.const 1)) (e2 := .const 1)
      fun v => by show Q.Eqv (0 + 1) 1; decide))

/-- `|F(h)| ≤ 3` near `0`. -/
theorem near (h : R) (hh : R.Le (R.abs h) (R.ofQ (invSucc (Φ.ω 0)))) : R.Le (R.abs (Φ.F h)) (R.ofQ (mq 3)) := by
  have h1 : R.Le (R.abs h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (invSucc_le_one _))
  have hd := R.le_trans (Φ.d0 0 h hh) (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg 0) h1)
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 0)) (.const 1)) (e2 := .const 1) fun v => by
      show Q.Eqv (invSucc 0 * 1) 1; decide)))
  have e : R.Eqv (Φ.F h) ((Φ.F h + -R.ofQ 1 + -h) + R.ofQ 1 + h) :=
    RE.eqv [Φ.F h, h] (e1 := .var 0) (e2 := .add (.add (.add (.add (.var 0) (.neg (.const 1))) (.neg (.var 1))) (.const 1)) (.var 1))
      fun v => by qringc
  refine R.le_trans (R.le_of_eqv (R.abs_respects e)) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add
    (R.abs_add_le _ _) h1) (R.le_trans (R.add_le_add (R.add_le_add hd (R.le_of_eqv (R.abs_ofQ_eqv 1))) (R.le_refl _))
      (R.le_of_eqv ?_))))
  exact RE.eqv [] (e1 := .add (.add (.const 1) (.const (Q.abs 1))) (.const 1)) (e2 := .const (mq 3)) fun v => by
    show Q.Eqv (1 + Q.abs 1 + 1) (mq 3); decide

/-- `n` copies of `y`. -/
def nsm (y : R) : Nat → R
  | 0 => R.ofQ 0
  | n + 1 => nsm y n + y

theorem F_nsm (y : R) : ∀ n, R.Eqv (Φ.F (nsm y n)) (R.pw (Φ.F y) n)
  | 0 => Φ.zero
  | n + 1 => R.eqv_trans (Φ.hom _ _) (R.mul_respects (F_nsm y n) (R.eqv_refl _))

theorem nsm_eqv (y : R) : ∀ n, R.Eqv (nsm y n) (R.ofQ (mq n) * y)
  | 0 => RE.eqv [y] (e1 := .const 0) (e2 := .mul (.const (mq 0)) (.var 0)) fun v => by qringc
  | n + 1 => R.eqv_trans (R.add_respects (nsm_eqv y n) (R.eqv_refl _)) (RE.eqv [y]
      (e1 := .add (.mul (.const (mq n)) (.var 0)) (.var 0)) (e2 := .mul (.const (mq (n + 1))) (.var 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]; push_cast; iring)

theorem pw_bound {a : R} (ha : R.Le (R.abs a) (R.ofQ (mq 3))) : ∀ n, R.Le (R.abs (R.pw a n)) (R.ofQ (mq (3 ^ n)))
  | 0 => R.le_of_eqv (R.eqv_trans (R.abs_ofQ_eqv 1) (R.ofQ_eqv (by show Q.Eqv (Q.abs 1) (mq (3 ^ 0)); decide)))
  | n + 1 => by
    refine R.le_trans (R.abs_mul_le_of (ofInt_nonneg _) (pw_bound ha n)) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) ha)
      (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (mq (3 ^ n))) (.const (mq 3))) (e2 := .const (mq (3 ^ (n + 1)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; push_cast; iring

/-- The bound of `F` on `[−M, M]`. -/
def fB (M : Nat) : Nat := 3 ^ ((M + 1) * (Φ.ω 0 + 1))

/-- **`F` is bounded on `[−M, M]`**, by `F(x) = F(x/N)^N`. -/
theorem bound {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) : R.Le (R.abs (Φ.F x)) (R.ofQ (mq (Φ.fB M))) := by
  have hN1 : 1 ≤ (M + 1) * (Φ.ω 0 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  generalize hN : (M + 1) * (Φ.ω 0 + 1) = N at hN1
  have hfb : Φ.fB M = 3 ^ N := by unfold fB; rw [hN]
  -- `y = x/N` is near `0`
  have hy : R.Le (R.abs (R.ofQ (invSucc (N - 1)) * x)) (R.ofQ (invSucc (Φ.ω 0))) := by
    refine R.le_trans (R.abs_mul_le_of (invSucc_nonneg _) (R.abs_ofQ_le (Q.le_of_eqv (Q.abs_of_nonneg (invSucc_nonneg _))))) ?_
    refine R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg _) hx) (R.le_of_eqv_of_le (ofQ_mulE _ _) (R.ofQ_le ?_))
    unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast
    rw [Int.natCast_sub hN1]; push_cast
    have hk : M * (Φ.ω 0 + 1) ≤ N := by rw [← hN]; exact Nat.mul_le_mul_right _ (Nat.le_succ M)
    have hk' := Int.ofNat_le.mpr hk; push_cast at hk'
    exact Int.le_trans (Int.le_of_eq (by iring)) (Int.le_trans hk' (Int.le_of_eq (by iring)))
  have hx' : R.Eqv x (nsm (R.ofQ (invSucc (N - 1)) * x) N) := by
    refine R.eqv_symm (R.eqv_trans (nsm_eqv _ N) (RE.eqv [x] (e1 := .mul (.const (mq N)) (.mul (.const (invSucc (N - 1))) (.var 0)))
      (e2 := .var 0) fun v => ?_))
    simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast
    rw [Int.natCast_sub hN1]; push_cast; iring
  rw [hfb]
  exact R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_trans (Φ.resp hx') (Φ.F_nsm _ N)))) (pw_bound (Φ.near _ hy) N)

/-- **`F' = F` everywhere**: `F(x+h) − F(x) − F(x)h = F(x)(F(h) − 1 − h)`. -/
theorem deriv (M : Nat) : R.HasDerivOnR Φ.F Φ.F M (fun k => Φ.ω (Φ.fB M * (k + 1))) := by
  intro k x h hx _ hsm
  have hd := Φ.d0 (Φ.fB M * (k + 1)) h hsm
  have e : R.Eqv (Φ.F (x + h) + -Φ.F x + -(Φ.F x * h)) (Φ.F x * (Φ.F h + -R.ofQ 1 + -h)) :=
    R.eqv_trans (R.add_respects (R.add_respects (Φ.hom x h) (R.eqv_refl _)) (R.eqv_refl _))
      (RE.eqv [Φ.F x, Φ.F h, h] (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.var 0))) (.neg (.mul (.var 0) (.var 2))))
        (e2 := .mul (.var 0) (.add (.add (.var 1) (.neg (.const 1))) (.neg (.var 2)))) fun v => by qringc)
  refine R.le_trans (R.le_of_eqv (R.abs_respects e)) (R.le_trans (R.abs_mul_le_of (ofInt_nonneg _) (Φ.bound hx))
    (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hd) ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs h] (e1 := .mul (.const (mq (Φ.fB M))) (.mul (.const (invSucc (Φ.fB M * (k + 1)))) (.var 0)))
    (e2 := .mul (.const (mq (Φ.fB M) * invSucc (Φ.fB M * (k + 1)))) (.var 0)) fun v => by qringc))
    (R.mul_le_mul_nonneg (R.ofQ_le ?_) (R.abs_nonneg h))
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast
  generalize Φ.fB M = B
  have : ((B : Int) * ((k : Int) + 1)) ≤ (B : Int) * ((k : Int) + 1) + 1 := by omega
  exact Int.le_trans (Int.le_of_eq (by iring)) (Int.le_trans this (Int.le_of_eq (by iring)))

/-- `t ↦ F(t)e^{−t}`. -/
abbrev P (t : R) : R := Φ.F t * R.exp (-t)

theorem P_resp {u v : R} (h : R.Eqv u v) : R.Eqv (Φ.P u) (Φ.P v) :=
  R.mul_respects (Φ.resp h) (R.exp_respects (R.neg_respects h))

/-- **`(F e^{−t})' = 0`.** -/
theorem P_deriv (M : Nat) : ∃ ω, R.HasDerivOnR Φ.P (fun _ => R.ofQ 0) M ω := by
  have hE := R.HasDerivOnR.comp_neg (R.exp_hasDerivR M) (fun h => R.exp_respects h)
  have hB1 : ∀ x : R, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs x) (R.ofQ (mq (M + M))) :=
    fun x hx => R.le_trans hx (fmq_le (Nat.le_add_right _ _))
  have hFb : ∀ x : R, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs (Φ.F x)) (R.ofQ (mq (Φ.fB (M + M) + Cbd (M + 2)))) :=
    fun x hx => R.le_trans (Φ.bound (hB1 x hx)) (fmq_le (Nat.le_add_right _ _))
  have hEb : ∀ x : R, R.Le (R.abs x) (R.ofQ (mq M)) → R.Le (R.abs (R.exp (-x))) (R.ofQ (mq (Φ.fB (M + M) + Cbd (M + 2)))) :=
    fun x hx => R.le_trans (R.exp_bounded M (-x) (R.abs_neg_mq hx)) (fmq_le (Nat.le_add_left _ _))
  have hm := R.HasDerivOnR.mul (Φ.deriv M) hE
    (fun x h hx hh => R.le_trans (Φ.bound (M := M + M) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx hh)
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq M)) (.const (mq M))) (e2 := .const (mq (M + M))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt]; push_cast; iring)))))
      (fmq_le (Nat.le_add_right _ _)))
    hEb hFb (fun x hx => R.le_of_eqv_of_le (TDLean.Constructive.R.abs_neg_eqv _) (hEb x hx))
  exact ⟨_, R.HasDerivOnR.congr hm fun t => RE.eqv [Φ.F t, R.exp (-t)]
    (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.neg (.var 1)))) (e2 := .const 0) fun v => by qringc⟩

/-- `F(t)e^{−t}` is constant on `[−M, M]`. -/
theorem P_const {M : Nat} (hM : 1 ≤ M) {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq M))) :
    R.Eqv (Φ.P t) (Φ.P (R.ofQ (-mq M))) := by
  obtain ⟨ω, hP⟩ := Φ.P_deriv M
  have hx : R.Le (R.abs (R.ofQ (-mq M))) (R.ofQ (mq M)) :=
    R.abs_ofQ_le (Q.le_of_eqv (Q.eqv_trans (Q.abs_neg _) (Q.abs_of_nonneg (ofInt_nonneg _))))
  have c := R.mean_value_cmp (F := Φ.P) (F' := fun _ => R.ofQ 0) (G := fun _ => R.ofQ 0) (G' := fun _ => R.ofQ 0)
    hP (R.HasDerivOnR.const (R.ofQ 0) M (fun _ => 0)) (fun h => Φ.P_resp h) (fun _ => R.eqv_refl _)
    (fun _ _ _ => R.le_of_eqv R.abs_zero_eqv) hM hx ht (R.neg_le_of_abs_le ht)
  have h0 : R.Le (R.abs (Φ.P t + -Φ.P (R.ofQ (-mq M)))) (R.ofQ 0) :=
    R.le_trans c (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by
      show Q.Eqv (0 + -0) 0; decide))
  have e := R.eqv_zero_of_abs_le h0
  exact R.eqv_trans (RE.eqv [Φ.P t, Φ.P (R.ofQ (-mq M))] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    fun v => by qringc) (R.eqv_trans (R.add_respects e (R.eqv_refl _)) (RE.eqv [Φ.P (R.ofQ (-mq M))]
      (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qringc))

/-- **Every normalised multiplicative flow is `exp`.** -/
theorem eq_exp (t : R) : R.Eqv (Φ.F t) (R.exp t) := by
  have ht : R.Le (R.abs t) (R.ofQ (mq (R.bound t + 1))) := R.le_trans (R.abs_le_bound t) (fmq_le (Nat.le_succ _))
  have h0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq (R.bound t + 1))) := R.le_trans (R.le_of_eqv R.abs_zero_eqv) (R.ofQ_le (ofInt_nonneg _))
  have hPt := Φ.P_const (Nat.succ_pos _) ht
  have hP0 := Φ.P_const (Nat.succ_pos _) h0
  have hP01 : R.Eqv (Φ.P (R.ofQ 0)) (R.ofQ 1) :=
    R.eqv_trans (R.mul_respects Φ.zero (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
      fun v => by show Q.Eqv (-0) 0; decide)) R.exp_zero)) (RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1)
        fun v => by show Q.Eqv (1 * 1) 1; decide)
  have hP1 : R.Eqv (Φ.P t) (R.ofQ 1) := R.eqv_trans hPt (R.eqv_trans (R.eqv_symm hP0) hP01)
  refine R.eqv_trans (RE.eqv [Φ.F t, R.exp t, R.exp (-t)] (e1 := .var 0) (e2 := .add (.mul (.var 0) (.add (.const 1) (.neg (.mul (.var 1) (.var 2)))))
    (.mul (.mul (.var 0) (.var 2)) (.var 1))) fun v => by qringc) ?_
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (R.neg_respects (R.exp_mul_exp_neg t))))
    (R.mul_respects hP1 (R.eqv_refl _))) ?_
  exact RE.eqv [Φ.F t, R.exp t] (e1 := .add (.mul (.var 0) (.add (.const 1) (.neg (.const 1)))) (.mul (.const 1) (.var 1)))
    (e2 := .var 1) fun v => by qringc

/-- **`e = F(1)`** for any normalised flow. -/
theorem e_eq : R.Eqv (Φ.F (R.ofQ 1)) (R.exp (R.ofQ 1)) := Φ.eq_exp _

/-- Normalised flows are unique. -/
theorem unique (Ψ : MulFlow) (t : R) : R.Eqv (Φ.F t) (Ψ.F t) := R.eqv_trans (Φ.eq_exp t) (R.eqv_symm (Ψ.eq_exp t))

end MulFlow

/-- **`exp` is a normalised flow**, so normalised flows exist. -/
def expFlow : MulFlow where
  F := R.exp
  resp h := R.exp_respects h
  hom := R.exp_add
  ω := fun k => TDLean.Constructive.dC 1 * TDLean.Constructive.dC 1 * (k + 1)
  d0 k h hh := by
    have h1 : R.Le (R.abs h) (R.ofQ (mq 1)) := R.le_trans hh (R.ofQ_le (invSucc_le_one _))
    have h0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq 1)) := R.le_trans (R.le_of_eqv R.abs_zero_eqv) (R.ofQ_le (ofInt_nonneg _))
    have D := R.exp_hasDerivR 1 k (R.ofQ 0) h h0 h1 hh
    refine R.le_of_eqv_of_le (R.abs_respects ?_) D
    refine R.add_respects (R.add_respects (R.exp_respects (RE.eqv [h] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qringc))
      (R.neg_respects (R.eqv_symm R.exp_zero))) (R.neg_respects (R.eqv_symm (R.eqv_trans (R.mul_respects R.exp_zero (R.eqv_refl _))
        (RE.eqv [h] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc))))

end TDLean.Factor
