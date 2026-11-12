/-
  TDLean.PureReal.LogOrder -- **L1: the logarithm is forced by order and multiplication on the factor
  lattice, with no axioms at all.**

  The factor graph of `n ≥ 1` is its exponent vector `v` (`TDLean.Factor.Pure.Vec`, `n = eval v`), vectors
  multiply by adding exponents, and the log-height `ℓ v = Σ vᵢ log pᵢ` (`Chi.ell`, C8) is additive with
  `exp (ℓ v) = eval v`. This module proves that `ℓ` is *the* additive monotone functional, up to scale.
  (Below `vmul`, `vone`, `vofNat`, `VEqv` are `TDLean.Factor.Pure.mul`, `.one`, `.ofNat`, `.Eqv`.)

  * **`ℓ` is an order embedding**: `eval v ≤ eval w` gives `ℓ v ≤ ℓ w` (`Chi.ell_mono`) and conversely
    (`Chi.le_of_ell_le`); `eval v < eval w` gives `ℓ v < ℓ w` **with its witness** (`Chi.ell_lt`, from the
    explicit gap `ℓ v + 1/(eval v + 1) ≤ ℓ w`, `Chi.ell_gap`); `ℓ v = ℓ w` forces equal graphs
    (`Chi.ell_inj`); `log 2 > 0` (`Chi.ell_two_pos`);
  * the gap rests on a sharp rational bound for the exponential series, `exp(1/(n+2)) ≤ (n+2)/(n+1)`
    (`LogLike.exp_invSucc_le`: every Taylor partial sum is below the geometric series);
  * **`LogLike L`**: `L : Vec → R` is additive (`L(v·w) = L v + L w`) and order-preserving
    (`eval v ≤ eval w → L v ≤ L w`); `ℓ` is one (`Chi.ell_logLike`). Every such `L` respects graph equality,
    `L 1 = 0`, `L ≥ 0`, `L(vᵏ) = k · L v` (`map_pow`), and it sees every comparison of powers:
    `(eval w)ᵐ ≤ (eval v)ᵏ` gives `m · L w ≤ k · L v` (`cut`);
  * the floor logarithm on `Nat` by bounded search (`NLog.flog`, `M^(flog M X) ≤ X < M^(flog M X + 1)`),
    which places `(eval v)ᵏ` between consecutive powers of `eval w`;
  * **Hölder's uniqueness theorem** (`LogLike.holder`): for two such functionals `L`, `L'` and all `v`, `w`,
    `L v · L' w = L w · L' v`. The cuts pin `k · L v` between `m · L w` and `(m+1) · L w` with the *same*
    integers `m = m(k)` for `L` and `L'`, and the Archimedean property closes the gap;
  * hence **every `LogLike` functional is a constant multiple of `ℓ`**: `L v · ℓ w = L w · ℓ v`
    (`holder_ell`), and explicitly `L v = c · ℓ v` with `c = L(2)/log 2` (`eq_scale_mul`).

  Scope: these are statements about functionals on the factor lattice (the positive integers under
  multiplication and their order). Nothing here concerns `ζ`.
-/
import TDLean.PureReal.Modulus

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)
open TDLean.Factor.Pure (Vec eval evalFrom)
open TDLean.Factor.Pure renaming mul → vmul, one → vone, ofNat → vofNat, Eqv → VEqv

/-! ### The floor logarithm on `Nat`, by bounded search -/

namespace NLog

/-- `X < M^(X+1)` for a base `M ≥ 2`. -/
theorem lt_pow_succ {M : Nat} (hM : 2 ≤ M) : ∀ X, X < M ^ (X + 1)
  | 0 => TDLean.Factor.Pure.pow_pos' (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hM) 1
  | X + 1 => by
    have ih : X + 1 ≤ M ^ (X + 1) := lt_pow_succ hM X
    have hp : 1 ≤ M ^ (X + 1) := TDLean.Factor.Pure.pow_pos' (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hM) (X + 1)
    show X + 1 + 1 ≤ M ^ (X + 1) * M
    exact Nat.le_trans (Nat.add_le_add ih hp)
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_two _).symm) (Nat.mul_le_mul_left _ hM))

/-- The largest `m ≤ f` with `M^m ≤ X` (or `0`). -/
def flogF (M X : Nat) : Nat → Nat
  | 0 => 0
  | f + 1 =>
    match Nat.decLe (M ^ (f + 1)) X with
    | isTrue _ => f + 1
    | isFalse _ => flogF M X f

theorem flogF_succ (M X f : Nat) : flogF M X (f + 1) =
    (match Nat.decLe (M ^ (f + 1)) X with | isTrue _ => f + 1 | isFalse _ => flogF M X f) := rfl

theorem flogF_spec {M X : Nat} (hX : 0 < X) :
    ∀ f, X < M ^ (f + 1) → M ^ flogF M X f ≤ X ∧ X < M ^ (flogF M X f + 1)
  | 0, h => ⟨hX, h⟩
  | f + 1, h => by
    rw [flogF_succ]
    cases Nat.decLe (M ^ (f + 1)) X with
    | isTrue hle => exact ⟨hle, h⟩
    | isFalse hn => exact flogF_spec hX f (Nat.lt_of_not_le hn)

/-- **The floor logarithm** `⌊log_M X⌋`, found by search below `X`. -/
def flog (M X : Nat) : Nat := flogF M X X

/-- **`M^(flog M X) ≤ X < M^(flog M X + 1)`** for `M ≥ 2`, `X ≥ 1`. -/
theorem flog_spec {M X : Nat} (hM : 2 ≤ M) (hX : 0 < X) : M ^ flog M X ≤ X ∧ X < M ^ (flog M X + 1) :=
  flogF_spec hX X (lt_pow_succ hM X)

end NLog

/-! ### Additive monotone functionals -/

/-- An additive, order-preserving functional on factor vectors. -/
structure LogLike (L : Vec → R) : Prop where
  add : ∀ v w, R.Eqv (L (vmul v w)) (L v + L w)
  mono : ∀ v w, eval v ≤ eval w → R.Le (L v) (L w)

namespace LogLike

/-- **Powers of a graph**: `vᵏ`, by iterated multiplication. -/
def vpow (v : Vec) : Nat → Vec
  | 0 => vone
  | k + 1 => vmul (vpow v k) v

theorem eval_vpow (v : Vec) : ∀ k, eval (vpow v k) = eval v ^ k
  | 0 => rfl
  | k + 1 => by
    show eval (vmul (vpow v k) v) = eval v ^ k * eval v
    rw [TDLean.Factor.Pure.eval_mul, eval_vpow v k]

/-! #### Real-number tools -/

/-- A real is below its integer bound. -/
theorem le_bound (Z : R) : R.Le Z (R.ofQ (qn (R.bound Z))) := fun n =>
  Q.le_trans (Q.le_trans (Q.le_abs_self _) (R.bound_spec Z n))
    (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)))

/-- **Archimedes**: `(k+1)·X ≤ (k+1)·Y + Z` for every `k` gives `X ≤ Y`. -/
theorem le_of_scaled {X Y Z : R} (h : ∀ k, R.Le (R.ofQ (qn (k + 1)) * X) (R.ofQ (qn (k + 1)) * Y + Z)) : R.Le X Y :=
  R.le_of_le_add_small (c := R.bound Z) fun k => by
    have m1 := R.mul_le_mul_ofQ (Q.invSucc_nonneg k) (h k)
    have e1 : R.Eqv X (R.ofQ (invSucc k) * (R.ofQ (qn (k + 1)) * X)) :=
      RE.eqv [X] (e1 := .var 0) (e2 := .mul (.const (invSucc k)) (.mul (.const (qn (k + 1))) (.var 0)))
        fun v => show Q.Eqv (v 0) (invSucc k * (qn (k + 1) * v 0)) by pring
    have e2 : R.Eqv (R.ofQ (invSucc k) * (R.ofQ (qn (k + 1)) * Y + Z)) (Y + R.ofQ (invSucc k) * Z) :=
      RE.eqv [Y, Z] (e1 := .mul (.const (invSucc k)) (.add (.mul (.const (qn (k + 1))) (.var 0)) (.var 1)))
        (e2 := .add (.var 0) (.mul (.const (invSucc k)) (.var 1)))
        fun v => show Q.Eqv (invSucc k * (qn (k + 1) * v 0 + v 1)) (v 0 + invSucc k * v 1) by pring
    have m2 : R.Le (R.ofQ (invSucc k) * Z) (R.ofQ (qn (R.bound Z) * invSucc k)) :=
      R.le_of_le_of_eqv (R.mul_le_mul_ofQ (Q.invSucc_nonneg k) (le_bound Z))
        (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv (Q.mul_comm _ _)))
    exact R.le_of_eqv_of_le e1 (R.le_trans m1 (R.le_of_eqv_of_le e2 (R.add_le_add (R.le_refl Y) m2)))

/-- `a = a + a` forces `a = 0`. -/
theorem eqv_zero_of_double {a : R} (h : R.Eqv a (a + a)) : R.Eqv a (R.ofQ 0) :=
  R.eqv_trans (RE.eqv [a] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 0)) (.neg (.var 0))) fun _ => by pring)
    (R.eqv_trans (R.add_respects (R.eqv_symm h) (R.eqv_refl (-a))) (R.add_neg a))

/-- **Cancellation of a positive factor**: `a b = c b` with `b` bounded below gives `a = c`. -/
theorem mul_right_cancel {a c b : R} (hb : R.PosBound b) (h : R.Eqv (a * b) (c * b)) : R.Eqv a c := by
  have hi := R.mul_inv b hb
  generalize R.inv b hb = i at hi
  have e : ∀ x : R, R.Eqv x (x * b * i) := fun x =>
    R.eqv_trans (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun _ => by pring)
      (R.eqv_trans (R.mul_respects (R.eqv_refl x) (R.eqv_symm hi))
        (RE.eqv [x, b, i] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
          (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun _ => by pring))
  exact R.eqv_trans (e a) (R.eqv_trans (R.mul_respects h (R.eqv_refl i)) (R.eqv_symm (e c)))

/-- The algebra of one step of Hölder's argument: from `K x ≤ (m+1) y` and `m y' ≤ K x'` with `y, y' ≥ 0`,
`K (x y') ≤ K (y x') + y y'`. -/
theorem holder_step {x y x' y' : R} {K m : Nat} (hy : R.Le (R.ofQ 0) y) (hy' : R.Le (R.ofQ 0) y')
    (a1 : R.Le (R.ofQ (qn K) * x) (R.ofQ (qn (m + 1)) * y)) (a2 : R.Le (R.ofQ (qn m) * y') (R.ofQ (qn K) * x')) :
    R.Le (R.ofQ (qn K) * (x * y')) (R.ofQ (qn K) * (y * x') + y * y') := by
  have b1 := R.mul_le_mul_left hy' a1
  have b2 := R.add_le_add (R.mul_le_mul_left hy a2) (R.le_refl (y * y'))
  have e1 : R.Eqv (R.ofQ (qn K) * (x * y')) (y' * (R.ofQ (qn K) * x)) :=
    RE.eqv [x, y'] (e1 := .mul (.const (qn K)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.var 1) (.mul (.const (qn K)) (.var 0)))
      fun v => show Q.Eqv (qn K * (v 0 * v 1)) (v 1 * (qn K * v 0)) by pring
  have e2 : R.Eqv (y' * (R.ofQ (qn (m + 1)) * y)) (y * (R.ofQ (qn m) * y') + y * y') :=
    RE.eqv [y, y'] (e1 := .mul (.var 1) (.mul (.const (qn (m + 1))) (.var 0)))
      (e2 := .add (.mul (.var 0) (.mul (.const (qn m)) (.var 1))) (.mul (.var 0) (.var 1)))
      fun v => show Q.Eqv (v 1 * (qn (m + 1) * v 0)) (v 0 * (qn m * v 1) + v 0 * v 1) by pring
  have e3 : R.Eqv (y * (R.ofQ (qn K) * x') + y * y') (R.ofQ (qn K) * (y * x') + y * y') :=
    RE.eqv [y, x', y'] (e1 := .add (.mul (.var 0) (.mul (.const (qn K)) (.var 1))) (.mul (.var 0) (.var 2)))
      (e2 := .add (.mul (.const (qn K)) (.mul (.var 0) (.var 1))) (.mul (.var 0) (.var 2)))
      fun v => show Q.Eqv (v 0 * (qn K * v 1) + v 0 * v 2) (qn K * (v 0 * v 1) + v 0 * v 2) by pring
  exact R.le_of_eqv_of_le e1 (R.le_trans b1 (R.le_of_eqv_of_le e2 (R.le_of_le_of_eqv b2 e3)))

/-! #### A sharp bound for the exponential series at `1/(n+2)` -/

/-- Every partial sum of `exp(1/(n+2))` is below the geometric series: with `q = 1/(n+2)`,
`T_K(q) + t_K(q)/(n+1) ≤ (n+2)/(n+1)`. -/
theorem tay_geom (n : Nat) :
    ∀ K, Q.Le (tay (invSucc (n + 1)) K + tm (invSucc (n + 1)) K * invSucc n) (qn (n + 2) * invSucc n)
  | 0 => Q.le_of_eqv (show Q.Eqv (1 + 1 * invSucc n) (qn (n + 2) * invSucc n) by pring)
  | K + 1 => by
    have ih := tay_geom n K
    have t0 : Q.Le 0 (tm (invSucc (n + 1)) K) := tm_nonneg_of (Q.invSucc_nonneg _) K
    show Q.Le (tay (invSucc (n + 1)) K + tm (invSucc (n + 1)) K * invSucc (n + 1) * invSucc K +
      tm (invSucc (n + 1)) K * invSucc (n + 1) * invSucc K * invSucc n) (qn (n + 2) * invSucc n)
    generalize tay (invSucc (n + 1)) K = T at ih ⊢
    generalize tm (invSucc (n + 1)) K = t at ih t0 ⊢
    have s : Q.Le ((t * invSucc n) * invSucc K) ((t * invSucc n) * 1) :=
      Q.mul_le_mul (Q.mul_nonneg t0 (Q.invSucc_nonneg n)) (Q.le_refl _) (Q.invSucc_nonneg K) (Q.invSucc_le_one K)
    refine Q.le_trans (Q.le_of_eqv_of_le ?_ (Q.add_le_add (Q.le_refl T) s)) (Q.le_of_eqv_of_le ?_ ih)
    · pring
    · pring

/-- **`exp(1/(n+2)) ≤ (n+2)/(n+1)`.** -/
theorem exp_invSucc_le (n : Nat) : R.Le (R.exp (R.ofQ (invSucc (n + 1)))) (R.ofQ (qn (n + 2) * invSucc n)) := fun j => by
  show Q.Le (tay (invSucc (n + 1)) (deg (R.bound (R.ofQ (invSucc (n + 1)))) j)) (qn (n + 2) * invSucc n + (invSucc j + invSucc j))
  refine Q.le_trans (Q.le_trans (Q.le_add_of_nonneg_right ?_) (tay_geom n _))
    (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg j) (Q.invSucc_nonneg j)))
  exact Q.mul_nonneg (tm_nonneg_of (Q.invSucc_nonneg _) _) (Q.invSucc_nonneg n)

end LogLike

/-! ### The log-height is an order embedding -/

namespace Chi

/-- **`ℓ` is monotone**: `eval v ≤ eval w` gives `ℓ v ≤ ℓ w`. -/
theorem ell_mono {v w : Vec} (h : eval v ≤ eval w) : R.Le (ell v) (ell w) :=
  R.le_of_exp_le (R.le_of_eqv_of_le (exp_ell v) (R.le_of_le_of_eqv (R.ofQ_le (Q.ofZ_le (Z.ofNat_le h)))
    (R.eqv_symm (exp_ell w))))

/-- **The gap of `ℓ`**: `eval v < eval w` gives `ℓ v + 1/(eval v + 1) ≤ ℓ w`. -/
theorem ell_gap {v w : Vec} (h : eval v < eval w) : R.Le (ell v + R.ofQ (invSucc (eval v))) (ell w) := by
  have hp : 0 < eval v := TDLean.Factor.Pure.evalFrom_pos 0 v
  have hexp := exp_ell v
  generalize eval v = N at h hp hexp ⊢
  cases N with
  | zero => exact absurd hp (Nat.lt_irrefl 0)
  | succ n =>
    have h2 : n + 2 ≤ eval w := h
    apply R.le_of_exp_le
    refine R.le_of_eqv_of_le (R.eqv_trans (R.exp_add _ _) (R.mul_respects hexp (R.eqv_refl _))) ?_
    refine R.le_trans (R.mul_le_mul_ofQ (Q.ofNat_nonneg (n + 1)) (LogLike.exp_invSucc_le n)) ?_
    refine R.le_of_eqv_of_le (R.eqv_trans (R.ofQ_mulE _ _) (R.ofQ_eqv
      (show Q.Eqv (qn (n + 1) * (qn (n + 2) * invSucc n)) (qn (n + 2)) by pring))) ?_
    exact R.le_of_le_of_eqv (R.ofQ_le (Q.ofZ_le (Z.ofNat_le h2))) (R.eqv_symm (exp_ell w))

/-- **`ℓ` is strictly monotone, with its witness**: `eval v < eval w` gives `ℓ v < ℓ w`. -/
def ell_lt {v w : Vec} (h : eval v < eval w) : R.Lt (ell v) (ell w) := R.lt_of_add_le (d := eval v) (ell_gap h)

/-- **`ℓ` reflects the order**: `ℓ v ≤ ℓ w` gives `eval v ≤ eval w`. -/
theorem le_of_ell_le {v w : Vec} (h : R.Le (ell v) (ell w)) : eval v ≤ eval w := by
  cases Nat.lt_or_ge (eval w) (eval v) with
  | inl hlt => exact (R.not_le_of_lt (ell_lt hlt) h).elim
  | inr hge => exact hge

/-- **`ℓ` is injective on graphs**: equal log-heights, equal graphs. -/
theorem ell_inj {v w : Vec} (h : R.Eqv (ell v) (ell w)) : VEqv v w :=
  TDLean.Factor.Pure.eval_injective
    (Nat.le_antisymm (le_of_ell_le (R.le_of_eqv h)) (le_of_ell_le (R.le_of_eqv (R.eqv_symm h))))

/-- `ℓ v > 0` as soon as `eval v ≥ 2`. -/
def ell_pos {v : Vec} (h : 1 < eval v) : R.Lt (R.ofQ 0) (ell v) := ell_lt (v := vone) h

theorem one_lt_eval_two : 1 < eval (vofNat 2) :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_of_eq (TDLean.Factor.Pure.eval_ofNat (Nat.zero_lt_succ 1)).symm)

/-- **`log 2 > 0`**, with its witness. -/
def ell_two_pos : R.Lt (R.ofQ 0) (ell (vofNat 2)) := ell_pos one_lt_eval_two

/-- The positivity of `log 2` as a lower bound, so that `1/log 2` exists. -/
def ell_two_posBound : R.PosBound (ell (vofNat 2)) := ell_two_pos.toPos.toPosBound

/-- **The log-height is additive and monotone.** -/
theorem ell_logLike : LogLike ell := ⟨ell_mul, fun _ _ h => ell_mono h⟩

end Chi

open Chi

/-! ### Consequences of additivity and monotonicity -/

namespace LogLike

/-- `L` respects graph equality. -/
theorem respects {L : Vec → R} (hL : LogLike L) {v w : Vec} (h : VEqv v w) : R.Eqv (L v) (L w) :=
  R.le_antisymm (hL.mono v w (Nat.le_of_eq (TDLean.Factor.Pure.eval_respects h)))
    (hL.mono w v (Nat.le_of_eq (TDLean.Factor.Pure.eval_respects h).symm))

/-- `L 1 = 0`. -/
theorem map_one {L : Vec → R} (hL : LogLike L) : R.Eqv (L vone) (R.ofQ 0) := eqv_zero_of_double (hL.add vone vone)

/-- `L ≥ 0`. -/
theorem nonneg {L : Vec → R} (hL : LogLike L) (v : Vec) : R.Le (R.ofQ 0) (L v) :=
  R.le_of_eqv_of_le (R.eqv_symm hL.map_one) (hL.mono vone v (TDLean.Factor.Pure.evalFrom_pos 0 v))

/-- **The power law**: `L(vᵏ) = k · L v`. -/
theorem map_pow {L : Vec → R} (hL : LogLike L) (v : Vec) : ∀ k, R.Eqv (L (vpow v k)) (R.ofQ (qn k) * L v)
  | 0 => R.eqv_trans hL.map_one (RE.eqv [L v] (e1 := .const 0) (e2 := .mul (.const (qn 0)) (.var 0))
      fun u => show Q.Eqv 0 (qn 0 * u 0) by pring)
  | k + 1 => R.eqv_trans (hL.add (vpow v k) v) (R.eqv_trans (R.add_respects (map_pow hL v k) (R.eqv_refl _))
      (RE.eqv [L v] (e1 := .add (.mul (.const (qn k)) (.var 0)) (.var 0)) (e2 := .mul (.const (qn (k + 1))) (.var 0))
        fun u => show Q.Eqv (qn k * u 0 + u 0) (qn (k + 1) * u 0) by pring))

/-- **Cuts**: a comparison of powers `(eval w)ᵐ ≤ (eval v)ᵏ` is seen by `L` as `m · L w ≤ k · L v`. (The reverse
inequality from the reverse comparison is the same statement with the roles exchanged.) -/
theorem cut {L : Vec → R} (hL : LogLike L) {v w : Vec} {k m : Nat} (h : eval w ^ m ≤ eval v ^ k) :
    R.Le (R.ofQ (qn m) * L w) (R.ofQ (qn k) * L v) :=
  R.le_of_eqv_of_le (R.eqv_symm (hL.map_pow w m)) (R.le_of_le_of_eqv
    (hL.mono _ _ (by rw [eval_vpow, eval_vpow]; exact h)) (hL.map_pow v k))

/-- One half of Hölder's theorem: `L v · L' w ≤ L w · L' v`. -/
theorem holder_le {L L' : Vec → R} (hL : LogLike L) (hL' : LogLike L') (v w : Vec) : R.Le (L v * L' w) (L w * L' v) := by
  cases Nat.eq_or_lt_of_le (TDLean.Factor.Pure.evalFrom_pos 0 w) with
  | inl e =>
    -- `eval w = 1`: `w` is the unit, both sides vanish
    have hw : VEqv vone w := TDLean.Factor.Pure.evalFrom_eq_one 0 e.symm
    have z : R.Eqv (L w) (R.ofQ 0) := R.eqv_trans (R.eqv_symm (hL.respects hw)) hL.map_one
    have z' : R.Eqv (L' w) (R.ofQ 0) := R.eqv_trans (R.eqv_symm (hL'.respects hw)) hL'.map_one
    have l : R.Eqv (L v * L' w) (R.ofQ 0) := R.eqv_trans (R.mul_respects (R.eqv_refl _) z')
      (RE.eqv [L v] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun _ => by pring)
    have r : R.Eqv (L w * L' v) (R.ofQ 0) := R.eqv_trans (R.mul_respects z (R.eqv_refl _))
      (RE.eqv [L' v] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) fun _ => by pring)
    exact R.le_of_eqv (R.eqv_trans l (R.eqv_symm r))
  | inr h2 =>
    -- `eval w ≥ 2`: place `(eval v)^(k+1)` between consecutive powers of `eval w`
    refine le_of_scaled (Z := L w * L' w) fun k => ?_
    have sp := NLog.flog_spec (X := eval v ^ (k + 1)) h2
      (TDLean.Factor.Pure.pow_pos' (TDLean.Factor.Pure.evalFrom_pos 0 v) (k + 1))
    exact holder_step (hL.nonneg w) (hL'.nonneg w) (hL.cut (v := w) (w := v) (Nat.le_of_lt sp.2))
      (hL'.cut (v := v) (w := w) sp.1)

/-- **Hölder's uniqueness theorem.** Two additive monotone functionals on the factor lattice are proportional:
`L v · L' w = L w · L' v` for all graphs `v`, `w`. -/
theorem holder {L L' : Vec → R} (hL : LogLike L) (hL' : LogLike L') (v w : Vec) : R.Eqv (L v * L' w) (L w * L' v) :=
  R.le_antisymm (holder_le hL hL' v w) (holder_le hL hL' w v)

/-- **Every additive monotone functional is proportional to the log-height**: `L v · ℓ w = L w · ℓ v`. -/
theorem holder_ell {L : Vec → R} (hL : LogLike L) (v w : Vec) : R.Eqv (L v * ell w) (L w * ell v) :=
  holder hL ell_logLike v w

/-- The scale of `L` against the logarithm: `L(2)/log 2`. -/
def scale (L : Vec → R) : R := L (vofNat 2) * R.inv (ell (vofNat 2)) ell_two_posBound

/-- From `b i = 1` and `x b = a e`: `x = (a i) e`. -/
theorem eq_scale_aux {x a b i e : R} (hi : R.Eqv (b * i) (R.ofQ 1)) (hh : R.Eqv (x * b) (a * e)) : R.Eqv x (a * i * e) := by
  refine R.eqv_trans (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun _ => by pring) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl x) (R.eqv_symm hi)) ?_
  refine R.eqv_trans (RE.eqv [x, b, i] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun _ => by pring) ?_
  refine R.eqv_trans (R.mul_respects hh (R.eqv_refl i)) ?_
  exact RE.eqv [a, e, i] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) fun _ => by pring

/-- **`L = c · ℓ`** with the constant `c = L(2)/log 2`: the logarithm is the only additive monotone functional
on the factor lattice, up to scale. -/
theorem eq_scale_mul {L : Vec → R} (hL : LogLike L) (v : Vec) : R.Eqv (L v) (scale L * ell v) :=
  eq_scale_aux (x := L v) (a := L (vofNat 2)) (b := ell (vofNat 2)) (i := R.inv (ell (vofNat 2)) ell_two_posBound)
    (e := ell v) (R.mul_inv (ell (vofNat 2)) ell_two_posBound) (hL.holder_ell v (vofNat 2))

end LogLike

end TDLean.PureReal
