/-
  TDLean.Factor.PureFlow -- **R7: e from a normalised multiplicative flow, with no axioms at all**
  (the port of `TDLean.Factor.Flow` onto `TDLean.PureReal`).

  Additional structure, listed explicitly (none of it follows from factorisation): the axiom-free
  reals `R` (regular sequences of rationals, `TDLean.PureReal`), and a **normalised differentiable
  multiplicative flow** `F : R → R`:
  * `resp`: `F` respects equality of reals;
  * `hom`: `F(s + t) = F(s)·F(t)`;
  * `d0`: `F(h) = 1 + h + o(h)` at `0`, with an explicit modulus `ω` (this is `F(0) = 1` and `F'(0) = 1`).

  Results:
  * `MulFlow.zero`: `F(0) = 1`; `MulFlow.bound`: `F` is bounded on `[−M, M]` (from `F(x) = F(x/N)^N`);
  * `MulFlow.deriv`: `F' = F` everywhere;
  * **`MulFlow.eq_exp`: every normalised flow is `exp`** (`F(t)e^{−t}` has derivative `0`, so it is
    constant);
  * `expFlow`: `exp` is one, so normalised flows exist and are unique; `MulFlow.e_eq`: `F(1) = e`.
  The normalisation `F'(0) = 1` is a choice: `F'(0) = c` would give `exp(ct)`.

  Changed from the original: `x/N` is `x/(N'+1)` with `N' = M(ω₀+1) + ω₀` (no `Nat` subtraction);
  `F e^{−t}` is compared with its value at `0` by "zero derivative ⇒ constant", not the general mean
  value comparison.

  Guards: `TDLean/Audit/PureRealWave7.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.ExpDeriv

namespace TDLean.Factor.Pure

open TDLean.PureReal
open TDLean.PureReal.Q (invSucc)
open TDLean.PureReal.R (qn)

theorem fmq_le {a b : Nat} (h : a ≤ b) : R.Le (R.ofQ (qn a)) (R.ofQ (qn b)) :=
  R.ofQ_le (Q.ofZ_le (Z.ofNat_le h))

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
  have h0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (invSucc (Φ.ω 0))) :=
    R.le_trans (R.le_of_eqv R.abs_zero_eqv) (R.ofQ_le (Q.invSucc_nonneg _))
  have hd := R.le_trans (Φ.d0 0 (R.ofQ 0) h0) (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _) R.abs_zero_eqv)
    (RE.eqv [] (e1 := .mul (.const (invSucc 0)) (.const 0)) (e2 := .const 0) fun _ => by pring)))
  have e := R.eqv_zero_of_abs_le hd
  exact R.eqv_trans (RE.eqv [Φ.F (R.ofQ 0)] (e1 := .var 0)
    (e2 := .add (.add (.add (.var 0) (.neg (.const 1))) (.neg (.const 0))) (.const 1)) fun _ => by pring)
    (R.eqv_trans (R.add_respects e (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const 0) (.const 1)) (e2 := .const 1)
      fun _ => by pring))

/-- `|F(h)| ≤ 3` near `0`. -/
theorem near (h : R) (hh : R.Le (R.abs h) (R.ofQ (invSucc (Φ.ω 0)))) : R.Le (R.abs (Φ.F h)) (R.ofQ (qn 3)) := by
  have h1 : R.Le (R.abs h) (R.ofQ 1) := R.le_trans hh (R.ofQ_le (Q.invSucc_le_one _))
  have hd := R.le_trans (Φ.d0 0 h hh) (R.le_trans (R.mul_le_mul_ofQ (Q.invSucc_nonneg 0) h1)
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 0)) (.const 1)) (e2 := .const 1) fun _ => by pring)))
  have e : R.Eqv (Φ.F h) ((Φ.F h + -R.ofQ 1 + -h) + R.ofQ 1 + h) :=
    RE.eqv [Φ.F h, h] (e1 := .var 0)
      (e2 := .add (.add (.add (.add (.var 0) (.neg (.const 1))) (.neg (.var 1))) (.const 1)) (.var 1))
      fun _ => by pring
  refine R.le_trans (R.le_of_eqv (R.abs_respects e)) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add
    (R.abs_add_le _ _) h1) (R.le_trans (R.add_le_add (R.add_le_add hd (R.le_of_eqv (R.abs_ofQ_eqv 1))) (R.le_refl _))
      (R.le_of_eqv ?_))))
  exact RE.eqv [] (e1 := .add (.add (.const 1) (.const (Q.abs 1))) (.const 1)) (e2 := .const (qn 3)) fun _ => by
    show Q.Eqv (1 + Q.abs 1 + 1) (qn 3); decide

/-- `n` copies of `y`. -/
def nsm (y : R) : Nat → R
  | 0 => R.ofQ 0
  | n + 1 => nsm y n + y

theorem F_nsm (y : R) : ∀ n, R.Eqv (Φ.F (nsm y n)) (R.pw (Φ.F y) n)
  | 0 => Φ.zero
  | n + 1 => R.eqv_trans (Φ.hom _ _) (R.mul_respects (F_nsm y n) (R.eqv_refl _))

theorem nsm_eqv (y : R) : ∀ n, R.Eqv (nsm y n) (R.ofQ (qn n) * y)
  | 0 => RE.eqv [y] (e1 := .const 0) (e2 := .mul (.const (qn 0)) (.var 0)) fun _ => by pring
  | n + 1 => R.eqv_trans (R.add_respects (nsm_eqv y n) (R.eqv_refl _)) (RE.eqv [y]
      (e1 := .add (.mul (.const (qn n)) (.var 0)) (.var 0)) (e2 := .mul (.const (qn (n + 1))) (.var 0))
      fun _ => by pring)

theorem pw_bound {a : R} (ha : R.Le (R.abs a) (R.ofQ (qn 3))) : ∀ n, R.Le (R.abs (R.pw a n)) (R.ofQ (qn (3 ^ n)))
  | 0 => R.le_of_eqv (R.eqv_trans (R.abs_ofQ_eqv 1) (R.ofQ_eqv (by show Q.Eqv (Q.abs 1) (qn 1); decide)))
  | n + 1 => by
    refine R.le_trans (R.abs_mul_le_of (Q.ofNat_nonneg _) (pw_bound ha n)) (R.le_trans
      (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) ha) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (qn (3 ^ n))) (.const (qn 3))) (e2 := .const (qn (3 ^ n * 3)))
      fun _ => show Q.Eqv (qn (3 ^ n) * qn 3) (qn (3 ^ n * 3)) by pring

/-- `N − 1` for the number of pieces `N = (M+1)(ω₀+1)`. -/
def pieces (M : Nat) : Nat := M * (Φ.ω 0 + 1) + Φ.ω 0

/-- The bound of `F` on `[−M, M]`. -/
def fB (M : Nat) : Nat := 3 ^ (Φ.pieces M + 1)

/-- **`F` is bounded on `[−M, M]`**, by `F(x) = F(x/N)^N`. -/
theorem bound {M : Nat} {x : R} (hx : R.Le (R.abs x) (R.ofQ (qn M))) : R.Le (R.abs (Φ.F x)) (R.ofQ (qn (Φ.fB M))) := by
  -- `y = x/N` is near `0`
  have hy : R.Le (R.abs (R.ofQ (invSucc (Φ.pieces M)) * x)) (R.ofQ (invSucc (Φ.ω 0))) := by
    refine R.le_trans (R.abs_ofQ_mul_le (Q.invSucc_nonneg _) hx) (R.le_of_eqv_of_le (R.ofQ_mulE _ _) (R.ofQ_le ?_))
    refine Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.ofNat_mul_invSucc_le ?_)
    show M * (Φ.ω 0 + 1) ≤ M * (Φ.ω 0 + 1) + Φ.ω 0 + 1
    exact Nat.le_succ_of_le (Nat.le_add_right _ _)
  have hx' : R.Eqv x (nsm (R.ofQ (invSucc (Φ.pieces M)) * x) (Φ.pieces M + 1)) :=
    R.eqv_symm (R.eqv_trans (nsm_eqv _ _) (RE.eqv [x]
      (e1 := .mul (.const (qn (Φ.pieces M + 1))) (.mul (.const (invSucc (Φ.pieces M))) (.var 0)))
      (e2 := .var 0) fun _ => by pring))
  exact R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_trans (Φ.resp hx') (Φ.F_nsm _ _))))
    (pw_bound (Φ.near _ hy) _)

/-- **`F' = F` everywhere**: `F(x+h) − F(x) − F(x)h = F(x)(F(h) − 1 − h)`. -/
theorem deriv (M : Nat) : R.HasDerivOnR Φ.F Φ.F M (fun k => Φ.ω (Φ.fB M * (k + 1))) := by
  intro k x h hx _ hsm
  have hd := Φ.d0 (Φ.fB M * (k + 1)) h hsm
  have e : R.Eqv (Φ.F (x + h) + -Φ.F x + -(Φ.F x * h)) (Φ.F x * (Φ.F h + -R.ofQ 1 + -h)) :=
    R.eqv_trans (R.add_respects (R.add_respects (Φ.hom x h) (R.eqv_refl _)) (R.eqv_refl _))
      (RE.eqv [Φ.F x, Φ.F h, h] (e1 := .add (.add (.mul (.var 0) (.var 1)) (.neg (.var 0))) (.neg (.mul (.var 0) (.var 2))))
        (e2 := .mul (.var 0) (.add (.add (.var 1) (.neg (.const 1))) (.neg (.var 2)))) fun _ => by pring)
  refine R.le_trans (R.le_of_eqv (R.abs_respects e)) (R.le_trans (R.abs_mul_le_of (Q.ofNat_nonneg _) (Φ.bound hx))
    (R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg _) hd) ?_))
  refine R.le_trans (R.le_of_eqv (RE.eqv [h]
    (e1 := .mul (.const (qn (Φ.fB M))) (.mul (.const (invSucc (Φ.fB M * (k + 1)))) (.abs (.var 0))))
    (e2 := .mul (.const (qn (Φ.fB M) * invSucc (Φ.fB M * (k + 1)))) (.abs (.var 0))) fun _ => by pring))
    (R.const_abs_le h (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))

/-- `t ↦ F(t)e^{−t}`. -/
abbrev P (t : R) : R := Φ.F t * R.exp (-t)

theorem P_resp {u v : R} (h : R.Eqv u v) : R.Eqv (Φ.P u) (Φ.P v) :=
  R.mul_respects (Φ.resp h) (R.exp_respects (R.neg_respects h))

/-- **`(F e^{−t})' = 0`.** -/
theorem P_deriv (M : Nat) : ∃ ω, R.HasDerivOnR Φ.P (fun _ => R.ofQ 0) M ω := by
  have hE := R.HasDerivOnR.comp_neg (R.exp_hasDerivR M) (fun h => R.exp_respects h)
  have hB1 : ∀ x : R, R.Le (R.abs x) (R.ofQ (qn M)) → R.Le (R.abs x) (R.ofQ (qn (M + M))) :=
    fun x hx => R.le_trans hx (fmq_le (Nat.le_add_right _ _))
  have hFb : ∀ x : R, R.Le (R.abs x) (R.ofQ (qn M)) →
      R.Le (R.abs (Φ.F x)) (R.ofQ (qn (Φ.fB (M + M) + Cbd (M + 2)))) :=
    fun x hx => R.le_trans (Φ.bound (hB1 x hx)) (fmq_le (Nat.le_add_right _ _))
  have hEb : ∀ x : R, R.Le (R.abs x) (R.ofQ (qn M)) →
      R.Le (R.abs (R.exp (-x))) (R.ofQ (qn (Φ.fB (M + M) + Cbd (M + 2)))) :=
    fun x hx => R.le_trans (R.exp_bounded M (-x) (R.abs_neg_mq hx)) (fmq_le (Nat.le_add_left _ _))
  have hm := R.HasDerivOnR.mul (Φ.deriv M) hE
    (fun x h hx hh => R.le_trans (Φ.bound (M := M + M) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx hh)
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (qn M)) (.const (qn M))) (e2 := .const (qn (M + M)))
        fun _ => by pring)))))
      (fmq_le (Nat.le_add_right _ _)))
    hEb hFb (fun x hx => R.le_of_eqv_of_le (R.abs_neg_eqv _) (hEb x hx))
  exact ⟨_, R.HasDerivOnR.congr hm fun t => RE.eqv [Φ.F t, R.exp (-t)]
    (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.neg (.var 1)))) (e2 := .const 0) fun _ => by pring⟩

/-- `F(t)e^{−t}` is constant on `[−M, M]`: it equals its value at `0`. -/
theorem P_const {M : Nat} (hM : 1 ≤ M) {t : R} (ht : R.Le (R.abs t) (R.ofQ (qn M))) :
    R.Eqv (Φ.P t) (Φ.P (R.ofQ 0)) :=
  match Φ.P_deriv M with
  | ⟨_, hP⟩ => R.const_of_deriv_zero hP (fun h => Φ.P_resp h) hM
      (R.le_trans (R.le_of_eqv R.abs_zero_eqv) (R.ofQ_le (Q.ofNat_nonneg _))) ht

/-- **Every normalised multiplicative flow is `exp`.** -/
theorem eq_exp (t : R) : R.Eqv (Φ.F t) (R.exp t) := by
  have ht : R.Le (R.abs t) (R.ofQ (qn (R.bound t + 1))) := R.le_trans (R.abs_le_bound t) (fmq_le (Nat.le_succ _))
  have hP01 : R.Eqv (Φ.P (R.ofQ 0)) (R.ofQ 1) :=
    R.eqv_trans (R.mul_respects Φ.zero (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
      fun _ => by pring)) R.exp_zero)) (RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1)
        fun _ => by pring)
  have hP1 : R.Eqv (Φ.P t) (R.ofQ 1) := R.eqv_trans (Φ.P_const (Nat.succ_pos _) ht) hP01
  refine R.eqv_trans (RE.eqv [Φ.F t, R.exp t, R.exp (-t)] (e1 := .var 0)
    (e2 := .add (.mul (.var 0) (.add (.const 1) (.neg (.mul (.var 1) (.var 2)))))
    (.mul (.mul (.var 0) (.var 2)) (.var 1))) fun _ => by pring) ?_
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _)
    (R.neg_respects (R.exp_mul_exp_neg t)))) (R.mul_respects hP1 (R.eqv_refl _))) ?_
  exact RE.eqv [Φ.F t, R.exp t] (e1 := .add (.mul (.var 0) (.add (.const 1) (.neg (.const 1)))) (.mul (.const 1) (.var 1)))
    (e2 := .var 1) fun _ => by pring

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
  ω := fun k => dC 1 * dC 1 * (k + 1)
  d0 k h hh := by
    have h1 : R.Le (R.abs h) (R.ofQ (qn 1)) := R.le_trans hh (R.ofQ_le (Q.invSucc_le_one _))
    have h0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (qn 1)) :=
      R.le_trans (R.le_of_eqv R.abs_zero_eqv) (R.ofQ_le (Q.ofNat_nonneg _))
    have D := R.exp_hasDerivR 1 k (R.ofQ 0) h h0 h1 hh
    refine R.le_of_eqv_of_le (R.abs_respects ?_) D
    refine R.add_respects (R.add_respects (R.exp_respects (RE.eqv [h] (e1 := .var 0) (e2 := .add (.const 0) (.var 0))
      fun _ => by pring)) (R.neg_respects (R.eqv_symm R.exp_zero))) (R.neg_respects (R.eqv_symm
        (R.eqv_trans (R.mul_respects R.exp_zero (R.eqv_refl _))
          (RE.eqv [h] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun _ => by pring))))

end TDLean.Factor.Pure
