/-
  TDLean.PureReal.LogNatural -- **L3: the natural normalisation of the logarithm on the factor lattice,
  with no axioms at all.**

  By L1 (`LogOrder`) an additive monotone functional `L` on factor graphs is a constant multiple of the
  log-height `ℓ` (`Chi.ell`, C8). This module fixes the constant by the size of one step between
  consecutive integers `m = n + 1` and `m + 1`:

      upper step:  L(m+1) ≤ L(m) + 1/m          lower step:  L(m) + 1/(m+1) ≤ L(m+1).

  * **`ℓ` takes both steps** (`Chi.ell_step_upper`, `Chi.ell_step_lower`): the upper one is
    `exp(1/m) ≥ 1 + 1/m`, the lower one is the gap `exp(1/(m+1)) ≤ (m+1)/m` of L1;
  * **comparison of scales** (`LogLike.two_le_of_steps`): if `L` takes the upper steps and `L'` the lower
    steps, then `L(2) ≤ L'(2)`. By Hölder's theorem `L(m) L'(2) = L(2) L'(m)` for every `m`, so the two steps
    give `L(2) · (n+1) ≤ L'(2) · (n+2)` for every `n`, and the Archimedean property removes the excess;
  * **the normalisation theorem** (`LogLike.eq_ell_of_steps`): an additive monotone `L` that takes both
    steps *is* the log-height: `L v = ℓ v` for every graph `v`. The upper steps alone give `L(2) ≤ log 2`
    and the lower steps alone give `log 2 ≤ L(2)` (`two_le_ell_two`, `ell_two_le_two`).

  So `ℓ` is characterised among all real-valued functionals on the factor lattice by three properties:
  additivity, monotonicity, and the two step bounds.

  (Below `vmul`, `vone`, `vofNat`, `VEqv` are `TDLean.Factor.Pure.mul`, `.one`, `.ofNat`, `.Eqv`.)

  Scope: these are statements about functionals on the factor lattice (the positive integers under
  multiplication and their order). Nothing here concerns `ζ`.
-/
import TDLean.PureReal.LogOrder

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)
open TDLean.Factor.Pure (Vec eval evalFrom)
open TDLean.Factor.Pure renaming mul → vmul, one → vone, ofNat → vofNat, Eqv → VEqv

/-! ### The two steps of the log-height -/

namespace Chi

/-- The upper step for any graphs: `eval v = n + 1` and `eval w ≤ n + 2` give `ℓ w ≤ ℓ v + 1/(n+1)`. -/
theorem ell_step_le {v w : Vec} {n : Nat} (hv : eval v = n + 1) (hw : eval w ≤ n + 2) :
    R.Le (ell w) (ell v + R.ofQ (invSucc n)) := by
  have hexp := exp_ell v
  rw [hv] at hexp
  apply R.le_of_exp_le
  refine R.le_of_eqv_of_le (exp_ell w) ?_
  refine R.le_trans (R.ofQ_le (Q.ofZ_le (Z.ofNat_le hw))) ?_
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.eqv_trans (R.exp_add _ _) (R.mul_respects hexp (R.eqv_refl _))))
  refine R.le_of_eqv_of_le ?_ (R.mul_le_mul_ofQ (Q.ofNat_nonneg (n + 1)) (R.exp_ge_one_add (Q.invSucc_nonneg n)))
  exact R.eqv_symm (R.eqv_trans (R.ofQ_mulE _ _)
    (R.ofQ_eqv (show Q.Eqv (qn (n + 1) * (1 + invSucc n)) (qn (n + 2)) by pring)))

/-- The lower step for any graphs: `eval v = N < eval w` gives `ℓ v + 1/(N+1) ≤ ℓ w`. -/
theorem ell_gap_of {v w : Vec} {N : Nat} (hv : eval v = N) (h : N < eval w) :
    R.Le (ell v + R.ofQ (invSucc N)) (ell w) := by
  subst hv
  exact ell_gap h

/-- **The upper step of the logarithm**: `log(n+2) ≤ log(n+1) + 1/(n+1)`. -/
theorem ell_step_upper (n : Nat) : R.Le (ell (vofNat (n + 2))) (ell (vofNat (n + 1)) + R.ofQ (invSucc n)) :=
  ell_step_le (TDLean.Factor.Pure.eval_ofNat (Nat.succ_pos n))
    (Nat.le_of_eq (TDLean.Factor.Pure.eval_ofNat (Nat.succ_pos (n + 1))))

/-- **The lower step of the logarithm**: `log(n+1) + 1/(n+2) ≤ log(n+2)`. -/
theorem ell_step_lower (n : Nat) :
    R.Le (ell (vofNat (n + 1)) + R.ofQ (invSucc (n + 1))) (ell (vofNat (n + 2))) :=
  ell_gap_of (TDLean.Factor.Pure.eval_ofNat (Nat.succ_pos n))
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self (n + 1))
      (Nat.le_of_eq (TDLean.Factor.Pure.eval_ofNat (Nat.succ_pos (n + 1))).symm))

end Chi

open Chi

/-! ### The steps fix the scale -/

namespace LogLike

/-- `L` takes the upper steps: `L(n+2) ≤ L(n+1) + 1/(n+1)` for every `n`. -/
def StepUpper (L : Vec → R) : Prop :=
  ∀ n, R.Le (L (vofNat (n + 2))) (L (vofNat (n + 1)) + R.ofQ (invSucc n))

/-- `L` takes the lower steps: `L(n+1) + 1/(n+2) ≤ L(n+2)` for every `n`. -/
def StepLower (L : Vec → R) : Prop :=
  ∀ n, R.Le (L (vofNat (n + 1)) + R.ofQ (invSucc (n + 1))) (L (vofNat (n + 2)))

/-- `X + Y ≤ X + Z` gives `Y ≤ Z`. -/
theorem cancel_add_left {X Y Z : R} (h : R.Le (X + Y) (X + Z)) : R.Le Y Z :=
  R.le_of_eqv_of_le
    (RE.eqv [X, Y] (e1 := .var 1) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) fun _ => by pring)
    (R.le_of_le_of_eqv (R.add_le_add h (R.le_refl (-X)))
      (RE.eqv [X, Z] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun _ => by pring))

/-- The algebra of one step. With `a = L(2)`, `b = L'(2)`, the values `Lm`, `Lp` of `L` and `em`, `ep` of `L'`
at `n+1`, `n+2`, proportional by Hölder: an upper step of `L` and a lower step of `L'` give
`(n+1) a ≤ (n+1) b + b`. -/
theorem step_scale {a b Lp Lm ep em : R} {n : Nat} (ha : R.Le (R.ofQ 0) a) (hb : R.Le (R.ofQ 0) b)
    (h1 : R.Eqv (Lp * b) (a * ep)) (h2 : R.Eqv (Lm * b) (a * em))
    (hU : R.Le Lp (Lm + R.ofQ (invSucc n))) (hD : R.Le (em + R.ofQ (invSucc (n + 1))) ep) :
    R.Le (R.ofQ (qn (n + 1)) * a) (R.ofQ (qn (n + 1)) * b + b) := by
  have s1 : R.Le (a * (em + R.ofQ (invSucc (n + 1)))) (a * ep) := R.mul_le_mul_left ha hD
  have s2 : R.Le (b * Lp) (b * (Lm + R.ofQ (invSucc n))) := R.mul_le_mul_left hb hU
  have g1 : R.Eqv (a * em + a * R.ofQ (invSucc (n + 1))) (a * (em + R.ofQ (invSucc (n + 1)))) :=
    RE.eqv [a, em] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.const (invSucc (n + 1)))))
      (e2 := .mul (.var 0) (.add (.var 1) (.const (invSucc (n + 1))))) fun _ => by pring
  have g2 : R.Eqv (a * ep) (b * Lp) :=
    R.eqv_trans (R.eqv_symm h1) (RE.eqv [Lp, b] (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0))
      fun _ => by pring)
  have g3 : R.Eqv (b * (Lm + R.ofQ (invSucc n))) (Lm * b + R.ofQ (invSucc n) * b) :=
    RE.eqv [b, Lm] (e1 := .mul (.var 0) (.add (.var 1) (.const (invSucc n))))
      (e2 := .add (.mul (.var 1) (.var 0)) (.mul (.const (invSucc n)) (.var 0))) fun _ => by pring
  have g4 : R.Eqv (Lm * b + R.ofQ (invSucc n) * b) (a * em + R.ofQ (invSucc n) * b) :=
    R.add_respects h2 (R.eqv_refl _)
  have c : R.Le (a * R.ofQ (invSucc (n + 1))) (R.ofQ (invSucc n) * b) :=
    cancel_add_left (X := a * em) (R.le_of_eqv_of_le g1 (R.le_trans s1 (R.le_of_eqv_of_le g2
      (R.le_trans s2 (R.le_of_eqv (R.eqv_trans g3 g4))))))
  have m : R.Le (R.ofQ (qn (n + 1) * qn (n + 2)) * (a * R.ofQ (invSucc (n + 1))))
      (R.ofQ (qn (n + 1) * qn (n + 2)) * (R.ofQ (invSucc n) * b)) :=
    R.mul_le_mul_ofQ (Q.mul_nonneg (Q.ofNat_nonneg (n + 1)) (Q.ofNat_nonneg (n + 2))) c
  have f1 : R.Eqv (R.ofQ (qn (n + 1)) * a) (R.ofQ (qn (n + 1) * qn (n + 2)) * (a * R.ofQ (invSucc (n + 1)))) :=
    RE.eqv [a] (e1 := .mul (.const (qn (n + 1))) (.var 0))
      (e2 := .mul (.const (qn (n + 1) * qn (n + 2))) (.mul (.var 0) (.const (invSucc (n + 1)))))
      fun v => show Q.Eqv (qn (n + 1) * v 0) (qn (n + 1) * qn (n + 2) * (v 0 * invSucc (n + 1))) by pring
  have f2 : R.Eqv (R.ofQ (qn (n + 1) * qn (n + 2)) * (R.ofQ (invSucc n) * b)) (R.ofQ (qn (n + 1)) * b + b) :=
    RE.eqv [b] (e1 := .mul (.const (qn (n + 1) * qn (n + 2))) (.mul (.const (invSucc n)) (.var 0)))
      (e2 := .add (.mul (.const (qn (n + 1))) (.var 0)) (.var 0))
      fun v => show Q.Eqv (qn (n + 1) * qn (n + 2) * (invSucc n * v 0)) (qn (n + 1) * v 0 + v 0) by pring
  exact R.le_of_eqv_of_le f1 (R.le_of_le_of_eqv m f2)

/-- **Comparison of scales.** If `L` takes the upper steps and `L'` takes the lower steps, then
`L(2) ≤ L'(2)`. -/
theorem two_le_of_steps {L L' : Vec → R} (hL : LogLike L) (hL' : LogLike L') (hU : StepUpper L)
    (hD : StepLower L') : R.Le (L (vofNat 2)) (L' (vofNat 2)) :=
  le_of_scaled (Z := L' (vofNat 2)) fun n =>
    step_scale (hL.nonneg _) (hL'.nonneg _) (holder hL hL' (vofNat (n + 2)) (vofNat 2))
      (holder hL hL' (vofNat (n + 1)) (vofNat 2)) (hU n) (hD n)

/-- The upper steps alone bound the scale above: `L(2) ≤ log 2`. -/
theorem two_le_ell_two {L : Vec → R} (hL : LogLike L) (hU : StepUpper L) :
    R.Le (L (vofNat 2)) (ell (vofNat 2)) :=
  two_le_of_steps hL ell_logLike hU ell_step_lower

/-- The lower steps alone bound the scale below: `log 2 ≤ L(2)`. -/
theorem ell_two_le_two {L : Vec → R} (hL : LogLike L) (hD : StepLower L) :
    R.Le (ell (vofNat 2)) (L (vofNat 2)) :=
  two_le_of_steps ell_logLike hL ell_step_upper hD

/-- From `x b = a e`, `a = b` and `b` bounded below: `x = e`. -/
theorem eqv_of_holder {x e a b : R} (hb : R.PosBound b) (hab : R.Eqv a b) (hh : R.Eqv (x * b) (a * e)) :
    R.Eqv x e :=
  mul_right_cancel hb (R.eqv_trans hh (R.eqv_trans (R.mul_respects hab (R.eqv_refl e))
    (RE.eqv [b, e] (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0)) fun _ => by pring)))

/-- **The normalisation theorem.** An additive monotone functional on the factor lattice that takes the two
steps between consecutive integers, `L(m+1) ≤ L(m) + 1/m` and `L(m) + 1/(m+1) ≤ L(m+1)`, is the log-height:
`L v = ℓ v` for every graph `v`. -/
theorem eq_ell_of_steps {L : Vec → R} (hL : LogLike L) (hU : StepUpper L) (hD : StepLower L) (v : Vec) :
    R.Eqv (L v) (ell v) :=
  eqv_of_holder ell_two_posBound (R.le_antisymm (two_le_ell_two hL hU) (ell_two_le_two hL hD))
    (holder_ell hL v (vofNat 2))

end LogLike

end TDLean.PureReal
