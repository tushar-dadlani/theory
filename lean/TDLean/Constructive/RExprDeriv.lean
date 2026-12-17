/-
  TDLean.Constructive.RExprDeriv -- polynomial expressions are differentiable, symbolically.

  * `RE.dv`: the formal derivative of an `RE` expression in variable `0` (the others are
    constants); `RE.envU u xs`: the environment with `u` in slot `0`.
  * `RE.pbd K C e`: a structural bound on `|e|` for `|u| ≤ K` and all other `|xᵢ| ≤ C`
    (`RE.pbd_spec`); `RE.om M C e`: the structural modulus.
  * **`RE.hasDeriv`**: every abs-free expression `e` has derivative `dv e` on `[−M, M]`,
    as a function of `u`, with the explicit modulus `om M C e`. This turns "this polynomial is
    differentiable" into a one-line application, with the derivative computed by `dv` and
    simplified by `RE.eqv`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEuler
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace RE

/-- The formal derivative in variable `0`. -/
def dv : RE → RE
  | var 0 => const 1
  | var (_ + 1) => const 0
  | const _ => const 0
  | add a b => add (dv a) (dv b)
  | neg a => neg (dv a)
  | mul a b => add (mul (dv a) b) (mul a (dv b))
  | abs _ => const 0

/-- No `abs` inside. -/
def AbsFree : RE → Prop
  | var _ => True
  | const _ => True
  | add a b => AbsFree a ∧ AbsFree b
  | neg a => AbsFree a
  | mul a b => AbsFree a ∧ AbsFree b
  | abs _ => False

/-- `u` in slot `0`, `xs` after. -/
def envU (u : R) (xs : Nat → R) : Nat → R
  | 0 => u
  | i + 1 => xs i

/-- A bound on `|e|` for `|u| ≤ K`, `|xᵢ| ≤ C`. -/
def pbd (K C : Nat) : RE → Nat
  | var 0 => K
  | var (_ + 1) => C
  | const q => q.num.natAbs / q.den + 1
  | add a b => pbd K C a + pbd K C b
  | neg a => pbd K C a
  | mul a b => pbd K C a * pbd K C b
  | abs a => pbd K C a

theorem le_mq_sum {x y : R} {A B : Nat} (hx : R.Le x (R.ofQ (mq A))) (hy : R.Le y (R.ofQ (mq B))) :
    R.Le (x + y) (R.ofQ (mq (A + B))) :=
  R.le_of_le_of_eqv (R.add_le_add hx hy) (R.eqv_trans R.ofQ_add (R.ofQ_eqv (mq_add _ _)))

theorem pbd_spec {K C : Nat} {u : R} {xs : Nat → R} (hu : R.Le (R.abs u) (R.ofQ (mq K)))
    (hx : ∀ i, R.Le (R.abs (xs i)) (R.ofQ (mq C))) :
    ∀ e, R.Le (R.abs (e.toR (envU u xs))) (R.ofQ (mq (pbd K C e)))
  | var 0 => hu
  | var (i + 1) => hx i
  | const q => R.abs_ofQ_le (Q.abs_le_floor_succ q)
  | add a b => R.le_trans (R.abs_add_le _ _) (le_mq_sum (pbd_spec hu hx a) (pbd_spec hu hx b))
  | neg a => R.le_of_eqv_of_le (R.abs_neg_eqv _) (pbd_spec hu hx a)
  | mul a b => R.le_of_eqv_of_le (R.eqv_refl _) (R.abs_mul_mq (pbd_spec hu hx a) (pbd_spec hu hx b))
  | abs a => R.le_of_eqv_of_le (R.abs_of_nonneg (R.abs_nonneg _)) (pbd_spec hu hx a)

/-- The product rule's bound: `|F₁(x+h)|, |F₂|, |G₁|, |G₂| ≤ mB`. -/
def mB (M C : Nat) (a b : RE) : Nat :=
  pbd (2 * M) C a + pbd M C b + pbd M C (dv a) + pbd M C (dv b)

/-- The structural modulus. -/
def om (M C : Nat) : RE → Nat → Nat
  | var _ => fun _ => 0
  | const _ => fun _ => 0
  | add a b => fun k => om M C a (2 * k + 1) + om M C b (2 * k + 1)
  | neg a => om M C a
  | mul a b => fun k => om M C a (mB M C a b * (2 * (2 * k + 1) + 1 + 1)) +
      om M C b (mB M C a b * (2 * (2 * k + 1) + 1 + 1)) +
      mB M C a b * (mB M C a b + 1) * (2 * k + 1 + 1)
  | abs _ => fun _ => 0

theorem abs_add_two {x h : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (mq M)))
    (hh : R.Le (R.abs h) (R.ofQ (mq M))) : R.Le (R.abs (x + h)) (R.ofQ (mq (2 * M))) :=
  R.le_trans (R.abs_add_le _ _) (R.le_of_le_of_eqv (le_mq_sum hx hh) (R.ofQ_eqv (by
    unfold Q.Eqv; simp only [mq, ofInt]; first | iring | (push_cast; iring))))

/-- **Abs-free expressions are differentiable**: `e(u)` has derivative `(dv e)(u)` on `[−M, M]`,
  with the modulus `om M C e`, when all other variables are bounded by `C`. -/
theorem hasDeriv (M C : Nat) (xs : Nat → R) (hx : ∀ i, R.Le (R.abs (xs i)) (R.ofQ (mq C))) :
    ∀ e, AbsFree e →
      R.HasDerivOnR (fun u => e.toR (envU u xs)) (fun u => (dv e).toR (envU u xs)) M (om M C e)
  | var 0, _ => R.HasDerivOnR.id M _
  | var (i + 1), _ => R.HasDerivOnR.const (xs i) M _
  | const q, _ => R.HasDerivOnR.const (R.ofQ q) M _
  | add a b, ⟨ha, hb⟩ => R.HasDerivOnR.add (hasDeriv M C xs hx a ha) (hasDeriv M C xs hx b hb)
  | neg a, ha => R.HasDerivOnR.neg (hasDeriv M C xs hx a ha)
  | mul a b, ⟨ha, hb⟩ => R.HasDerivOnR.mul (B := mB M C a b) (hasDeriv M C xs hx a ha)
      (hasDeriv M C xs hx b hb)
      (fun x h hxM hhM => R.le_mq_up (pbd_spec (abs_add_two hxM hhM) hx a)
        (by unfold mB; omega))
      (fun x hxM => R.le_mq_up (pbd_spec hxM hx b) (by unfold mB; omega))
      (fun x hxM => R.le_mq_up (pbd_spec hxM hx (dv a)) (by unfold mB; omega))
      (fun x hxM => R.le_mq_up (pbd_spec hxM hx (dv b)) (by unfold mB; omega))
  | abs _, h => h.elim

/-- `envU u (env l)` is `env (u :: l)`. -/
theorem toR_envU (u : R) (l : List R) : ∀ e : RE, e.toR (envU u (env l)) = e.toR (env (u :: l))
  | var 0 => rfl
  | var (_ + 1) => rfl
  | const _ => rfl
  | add a b => by show _ + _ = _ + _; rw [toR_envU u l a, toR_envU u l b]
  | neg a => congrArg (fun x => -x) (toR_envU u l a)
  | mul a b => by show _ * _ = _ * _; rw [toR_envU u l a, toR_envU u l b]
  | abs a => congrArg R.abs (toR_envU u l a)

end RE

end TDLean.Constructive
