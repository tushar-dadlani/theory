/-
  TDLean.PureReal.Character -- **C8: `n^{−s}` as a character of the factor graph, with no axioms at all.**

  The factor graph of `n` is its exponent vector `v` (`TDLean.Factor.Pure.Vec`, `n = ∏ pᵢ^{vᵢ}`).
  * `log` at the primes (`logP i = log pᵢ`, C6) and **the log-height** `ℓ v = Σ vᵢ log pᵢ` (`ell`), a
    linear functional on the lattice: **`ℓ(v · w) = ℓ v + ℓ w`** (`ell_mul`, exponent vectors add),
    `ℓ` respects graph equality, and **`exp (ℓ v) = eval v`** (`exp_ell`: `exp(e log p) = pᵉ`);
  * **the character** `χ_s(v) = exp(−σ ℓ v) · rot(−t ℓ v)` for `s = σ + it` (`npow`): every lattice point
    is an arrow of length `e^{−σℓ}` and angle `−tℓ`; **`χ_s(v · w) = χ_s(v) χ_s(w)`** (`npow_mul`, from
    `exp_add` and `rot_add`), `χ_s(1) = 1`, `|χ_s(v)|² = exp(−σℓ)²`;
  * on the integers, `n^{−s} = χ_s(graph of n)` (`cpow`), **completely multiplicative**:
    `(mn)^{−s} = m^{−s} n^{−s}` (`cpow_mul`, by unique factorisation: the graphs of `mn` and of
    `m · n` agree, `eval` being injective), with `exp (ℓ (graph of n)) = n`.

  Guards: `TDLean/Audit/PureRealWave16.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.RotAdd
import TDLean.Factor.PureUnique

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)
open TDLean.Factor.Pure (Vec nthPrime nthPrime_pos evalFrom eval)

namespace Chi

/-- A natural `n ≥ 1` is at least `1/(0+1)`. -/
def natPos {n : Nat} (h : 0 < n) : R.PosBound (R.ofQ (qn n)) where
  K := 0
  c := 0
  bound _ _ := Q.ofZ_le (Z.ofNat_le h)

/-- **`log pᵢ`.** -/
def logP (i : Nat) : R := R.log (R.ofQ (qn (nthPrime i))) (natPos (nthPrime_pos i))

theorem exp_logP (i : Nat) : R.Eqv (R.exp (logP i)) (R.ofQ (qn (nthPrime i))) := R.exp_log _ _

/-- **The log-height** `ℓ_j v = Σₖ vₖ log p_{j+k}`. -/
def ellFrom : Nat → Vec → R
  | _, [] => R.ofQ 0
  | i, e :: v => R.ofQ (qn e) * logP i + ellFrom (i + 1) v

def ell (v : Vec) : R := ellFrom 0 v

/-- **`ℓ` is additive**: `ℓ(v · w) = ℓ v + ℓ w`. -/
theorem ellFrom_mul : ∀ i (v w : Vec), R.Eqv (ellFrom i (TDLean.Factor.Pure.mul v w)) (ellFrom i v + ellFrom i w)
  | _, [], w => RE.eqv [ellFrom _ w] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun _ => by pring
  | _, _ :: _, [] => RE.eqv [_] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun _ => by pring
  | i, a :: v, b :: w => by
    show R.Eqv (R.ofQ (qn (a + b)) * logP i + ellFrom (i + 1) (TDLean.Factor.Pure.mul v w))
      ((R.ofQ (qn a) * logP i + ellFrom (i + 1) v) + (R.ofQ (qn b) * logP i + ellFrom (i + 1) w))
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (ellFrom_mul (i + 1) v w)) ?_
    exact RE.eqv [logP i, ellFrom (i + 1) v, ellFrom (i + 1) w]
      (e1 := .add (.mul (.const (qn (a + b))) (.var 0)) (.add (.var 1) (.var 2)))
      (e2 := .add (.add (.mul (.const (qn a)) (.var 0)) (.var 1)) (.add (.mul (.const (qn b)) (.var 0)) (.var 2)))
      fun v => show Q.Eqv (qn (a + b) * v 0 + (v 1 + v 2)) ((qn a * v 0 + v 1) + (qn b * v 0 + v 2)) by pring

theorem ell_mul (v w : Vec) : R.Eqv (ell (TDLean.Factor.Pure.mul v w)) (ell v + ell w) := ellFrom_mul 0 v w

theorem ellFrom_nil_eqv : ∀ i {w : Vec}, TDLean.Factor.Pure.Eqv [] w → R.Eqv (ellFrom i w) (R.ofQ 0)
  | _, [], _ => R.eqv_refl _
  | i, b :: w, h => by
    have ⟨hb, hw⟩ := TDLean.Factor.Pure.eqv_nil_cons h
    show R.Eqv (R.ofQ (qn b) * logP i + ellFrom (i + 1) w) (R.ofQ 0)
    subst hb
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (ellFrom_nil_eqv (i + 1) hw)) ?_
    exact RE.eqv [logP i] (e1 := .add (.mul (.const (qn 0)) (.var 0)) (.const 0)) (e2 := .const 0)
      fun v => show Q.Eqv (qn 0 * v 0 + 0) 0 by pring

/-- **`ℓ` respects graph equality.** -/
theorem ellFrom_respects : ∀ i {v w : Vec}, TDLean.Factor.Pure.Eqv v w → R.Eqv (ellFrom i v) (ellFrom i w)
  | i, [], _, h => R.eqv_symm (ellFrom_nil_eqv i h)
  | i, _ :: _, [], h => ellFrom_nil_eqv i (TDLean.Factor.Pure.eqv_symm h)
  | i, a :: v, b :: w, h => by
    show R.Eqv (R.ofQ (qn a) * logP i + ellFrom (i + 1) v) (R.ofQ (qn b) * logP i + ellFrom (i + 1) w)
    rw [TDLean.Factor.Pure.eqv_head h]
    exact R.add_respects (R.eqv_refl _) (ellFrom_respects (i + 1) (TDLean.Factor.Pure.eqv_tail h))

theorem ell_respects {v w : Vec} (h : TDLean.Factor.Pure.Eqv v w) : R.Eqv (ell v) (ell w) := ellFrom_respects 0 h

/-- `exp (e · L) = pᵉ` when `exp L = p`. -/
theorem exp_nsmul {L : R} {p : Nat} (hL : R.Eqv (R.exp L) (R.ofQ (qn p))) :
    ∀ e, R.Eqv (R.exp (R.ofQ (qn e) * L)) (R.ofQ (qn (p ^ e)))
  | 0 => R.eqv_trans (R.exp_respects (RE.eqv [L] (e1 := .mul (.const (qn 0)) (.var 0)) (e2 := .const 0)
      fun v => show Q.Eqv (qn 0 * v 0) 0 by pring)) R.exp_zero
  | e + 1 => by
    have s : R.Eqv (R.ofQ (qn (e + 1)) * L) (R.ofQ (qn e) * L + L) :=
      RE.eqv [L] (e1 := .mul (.const (qn (e + 1))) (.var 0)) (e2 := .add (.mul (.const (qn e)) (.var 0)) (.var 0))
        fun v => show Q.Eqv (qn (e + 1) * v 0) (qn e * v 0 + v 0) by pring
    refine R.eqv_trans (R.exp_respects s) (R.eqv_trans (R.exp_add _ _)
      (R.eqv_trans (R.mul_respects (exp_nsmul hL e) hL) (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv ?_))))
    show Q.Eqv (qn (p ^ e) * qn p) (qn (p ^ e * p))
    pring

/-- **`exp (ℓ v) = eval v`.** -/
theorem exp_ellFrom : ∀ i (v : Vec), R.Eqv (R.exp (ellFrom i v)) (R.ofQ (qn (evalFrom i v)))
  | _, [] => R.exp_zero
  | i, e :: v => by
    show R.Eqv (R.exp (R.ofQ (qn e) * logP i + ellFrom (i + 1) v)) (R.ofQ (qn (nthPrime i ^ e * evalFrom (i + 1) v)))
    refine R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (exp_nsmul (exp_logP i) e) (exp_ellFrom (i + 1) v))
      (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv ?_)))
    show Q.Eqv (qn (nthPrime i ^ e) * qn (evalFrom (i + 1) v)) (qn (nthPrime i ^ e * evalFrom (i + 1) v))
    pring

theorem exp_ell (v : Vec) : R.Eqv (R.exp (ell v)) (R.ofQ (qn (eval v))) := exp_ellFrom 0 v

end Chi

open Chi

namespace C

/-- **The character** `χ_s(v) = exp(−σ ℓ v) · rot(−t ℓ v)`, `s = σ + it`. -/
def npow (s : C) (v : Vec) : C := ofR (R.exp (-(s.re * ell v))) * rot (-(s.im * ell v))

theorem npow_respects (s : C) {v w : Vec} (h : TDLean.Factor.Pure.Eqv v w) : Eqv (npow s v) (npow s w) :=
  mul_respects (ofR_respects (R.exp_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) (ell_respects h)))))
    (rot_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) (ell_respects h))))

/-- `ofR a · r₁ · (ofR b · r₂) = ofR a · ofR b · (r₁ r₂)`. -/
theorem four_eqv (a b r1 r2 : C) : Eqv (a * b * (r1 * r2)) (a * r1 * (b * r2)) :=
  CE.eqv [a, b, r1, r2] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (fun _ => by cpart) (fun _ => by cpart)

/-- **`χ_s` is a character**: `χ_s(v · w) = χ_s(v) χ_s(w)`. -/
theorem npow_mul (s : C) (v w : Vec) : Eqv (npow s (TDLean.Factor.Pure.mul v w)) (npow s v * npow s w) := by
  have hs : ∀ x : R, R.Eqv (-(x * ell (TDLean.Factor.Pure.mul v w))) (-(x * ell v) + -(x * ell w)) := fun x =>
    R.eqv_trans (R.neg_respects (R.mul_respects (R.eqv_refl x) (ell_mul v w)))
      (RE.eqv [x, ell v, ell w] (e1 := .neg (.mul (.var 0) (.add (.var 1) (.var 2))))
        (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.var 0) (.var 2)))) fun _ => by pring)
  have e1 : Eqv (ofR (R.exp (-(s.re * ell (TDLean.Factor.Pure.mul v w)))))
      (ofR (R.exp (-(s.re * ell v))) * ofR (R.exp (-(s.re * ell w)))) :=
    eqv_trans (ofR_respects (R.eqv_trans (R.exp_respects (hs s.re)) (R.exp_add _ _))) (eqv_symm (ofR_mul _ _))
  have e2 : Eqv (rot (-(s.im * ell (TDLean.Factor.Pure.mul v w)))) (rot (-(s.im * ell v)) * rot (-(s.im * ell w))) :=
    eqv_trans (rot_respects (hs s.im)) (rot_add _ _)
  exact eqv_trans (mul_respects e1 e2) (four_eqv _ _ _ _)

/-- `χ_s(1) = 1`. -/
theorem npow_one (s : C) : Eqv (npow s TDLean.Factor.Pure.one) one := by
  have z : ∀ x : R, R.Eqv (-(x * ell TDLean.Factor.Pure.one)) (R.ofQ 0) := fun x =>
    RE.eqv [x] (e1 := .neg (.mul (.var 0) (.const 0))) (e2 := .const 0) fun _ => by pring
  refine eqv_trans (mul_respects (ofR_respects (R.eqv_trans (R.exp_respects (z s.re)) R.exp_zero))
    (eqv_trans (rot_respects (z s.im)) rot_zero)) ?_
  exact CE.eqv [] (e1 := .mul (.ofQ 1) (.ofQ 1)) (e2 := .ofQ 1) (fun _ => by cpart) (fun _ => by cpart)

/-- `|χ_s(v)|² = exp(−σℓ)²`: the rotation does not change the length. -/
theorem normSq_npow (s : C) (v : Vec) :
    R.Eqv (normSq (npow s v)) (R.exp (-(s.re * ell v)) * R.exp (-(s.re * ell v))) :=
  R.eqv_trans (normSq_mul _ _) (R.eqv_trans (R.mul_respects
      (RE.eqv [R.exp (-(s.re * ell v))] (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.const 0) (.const 0)))
        (e2 := .mul (.var 0) (.var 0)) fun _ => by pring) (normSq_rot _))
    (RE.eqv [R.exp (-(s.re * ell v))] (e1 := .mul (.mul (.var 0) (.var 0)) (.const 1))
      (e2 := .mul (.var 0) (.var 0)) fun _ => by pring))

/-- **`n^{−s}`** for an integer `n ≥ 1`: the character at the graph of `n`. -/
def cpow (s : C) (n : Nat) : C := npow s (TDLean.Factor.Pure.ofNat n)

/-- The graph of `n` has log-height `log n`: `exp (ℓ (graph of n)) = n`. -/
theorem exp_ell_ofNat {n : Nat} (hn : 0 < n) : R.Eqv (R.exp (ell (TDLean.Factor.Pure.ofNat n))) (R.ofQ (qn n)) := by
  have h := exp_ell (TDLean.Factor.Pure.ofNat n)
  rw [TDLean.Factor.Pure.eval_ofNat hn] at h
  exact h

/-- **`n^{−s}` is completely multiplicative**: `(mn)^{−s} = m^{−s} n^{−s}`, by unique factorisation. -/
theorem cpow_mul (s : C) {m n : Nat} (hm : 0 < m) (hn : 0 < n) : Eqv (cpow s (m * n)) (cpow s m * cpow s n) := by
  have hg : TDLean.Factor.Pure.Eqv (TDLean.Factor.Pure.ofNat (m * n))
      (TDLean.Factor.Pure.mul (TDLean.Factor.Pure.ofNat m) (TDLean.Factor.Pure.ofNat n)) := by
    apply TDLean.Factor.Pure.eval_injective
    rw [TDLean.Factor.Pure.eval_mul, TDLean.Factor.Pure.eval_ofNat hm, TDLean.Factor.Pure.eval_ofNat hn,
      TDLean.Factor.Pure.eval_ofNat (TDLean.Factor.Pure.mul_pos' hm hn)]
  exact eqv_trans (npow_respects s hg) (npow_mul s _ _)

end C

end TDLean.PureReal
