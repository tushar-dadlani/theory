/-
  TDLean.PureReal.CRExprDeriv308 -- **H380: `RE.hasDeriv`, with no axioms at all** (the parts of `TDLean.Constructive.RExprDeriv` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWaveW480.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CArctan
import TDLean.PureReal.CDeriv
import TDLean.PureReal.CGamFac308
import TDLean.PureReal.Rotation

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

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
  | const q => Z.natAbs q.num
  | add a b => pbd K C a + pbd K C b
  | neg a => pbd K C a
  | mul a b => pbd K C a * pbd K C b
  | abs a => pbd K C a

theorem le_up {z : R} {a b : Nat} (h : R.Le z (R.ofQ (qn a))) (hab : a ≤ b) : R.Le z (R.ofQ (qn b)) :=
  R.le_trans h (R.ofQ_le (Q.ofZ_le (Z.ofNat_le hab)))

theorem le_mq_sum {x y : R} {A B : Nat} (hx : R.Le x (R.ofQ (qn A))) (hy : R.Le y (R.ofQ (qn B))) :
    R.Le (x + y) (R.ofQ (qn (A + B))) :=
  R.le_of_le_of_eqv (R.add_le_add hx hy) (R.eqv_trans R.ofQ_add (R.ofQ_eqv (show Q.Eqv (qn A + qn B) (qn (A + B)) by pring)))

theorem pbd_spec {K C : Nat} {u : R} {xs : Nat → R} (hu : R.Le (R.abs u) (R.ofQ (qn K)))
    (hx : ∀ i, R.Le (R.abs (xs i)) (R.ofQ (qn C))) :
    ∀ e, R.Le (R.abs (e.toR (envU u xs))) (R.ofQ (qn (pbd K C e)))
  | var 0 => hu
  | var (i + 1) => hx i
  | const q => R.abs_ofQ_le (Q.abs_le_absnum q)
  | add a b => R.le_trans (R.abs_add_le _ _) (le_mq_sum (pbd_spec hu hx a) (pbd_spec hu hx b))
  | neg a => R.le_of_eqv_of_le (R.abs_neg_eqv _) (pbd_spec hu hx a)
  | mul a b => R.le_of_eqv_of_le (R.eqv_refl _) (R.abs_mul_mq (pbd_spec hu hx a) (pbd_spec hu hx b))
  | abs a => R.le_of_eqv_of_le (R.abs_of_nonneg' (R.abs_nonneg _)) (pbd_spec hu hx a)

/-- The product rule's bound: `|F₁(x+h)|, |F₂|, |G₁|, |G₂| ≤ mB`. -/
def mB (M C : Nat) (a b : RE) : Nat :=
  pbd (2 * M) C a + pbd M C b + pbd M C (dv a) + pbd M C (dv b)

theorem nle4 (a b c d : Nat) : a ≤ a + b + c + d :=
  Nat.le_trans (Nat.le_add_right a b) (Nat.le_trans (Nat.le_add_right _ c) (Nat.le_add_right _ d))
theorem mB_1 (M C : Nat) (a b : RE) : pbd (2 * M) C a ≤ mB M C a b := nle4 _ _ _ _
theorem mB_2 (M C : Nat) (a b : RE) : pbd M C b ≤ mB M C a b :=
  Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
theorem mB_3 (M C : Nat) (a b : RE) : pbd M C (dv a) ≤ mB M C a b :=
  Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
theorem mB_4 (M C : Nat) (a b : RE) : pbd M C (dv b) ≤ mB M C a b := Nat.le_add_left _ _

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

theorem abs_add_two {x h : R} {M : Nat} (hx : R.Le (R.abs x) (R.ofQ (qn M)))
    (hh : R.Le (R.abs h) (R.ofQ (qn M))) : R.Le (R.abs (x + h)) (R.ofQ (qn (2 * M))) :=
  R.le_trans (R.abs_add_le _ _) (le_up (le_mq_sum hx hh) (Nat.le_of_eq (Nat.two_mul M).symm))

/-- **Abs-free expressions are differentiable**: `e(u)` has derivative `(dv e)(u)` on `[−M, M]`,
  with the modulus `om M C e`, when all other variables are bounded by `C`. -/
theorem hasDeriv (M C : Nat) (xs : Nat → R) (hx : ∀ i, R.Le (R.abs (xs i)) (R.ofQ (qn C))) :
    ∀ e, AbsFree e →
      R.HasDerivOnR (fun u => e.toR (envU u xs)) (fun u => (dv e).toR (envU u xs)) M (om M C e)
  | var 0, _ => R.HasDerivOnR.id M _
  | var (i + 1), _ => R.HasDerivOnR.const (xs i) M _
  | const q, _ => R.HasDerivOnR.const (R.ofQ q) M _
  | add a b, ⟨ha, hb⟩ => R.HasDerivOnR.add (hasDeriv M C xs hx a ha) (hasDeriv M C xs hx b hb)
  | neg a, ha => R.HasDerivOnR.neg (hasDeriv M C xs hx a ha)
  | mul a b, ⟨ha, hb⟩ => R.HasDerivOnR.mul (B := mB M C a b) (hasDeriv M C xs hx a ha)
      (hasDeriv M C xs hx b hb)
      (fun x h hxM hhM => le_up (pbd_spec (abs_add_two hxM hhM) hx a) (mB_1 M C a b))
      (fun x hxM => le_up (pbd_spec hxM hx b) (mB_2 M C a b))
      (fun x hxM => le_up (pbd_spec hxM hx (dv a)) (mB_3 M C a b))
      (fun x hxM => le_up (pbd_spec hxM hx (dv b)) (mB_4 M C a b))
  | abs _, h => h.elim

/-- `envU u (env l)` is `env (u :: l)`. -/
theorem toR_envU (u : R) (l : List R) : ∀ e : RE, e.toR (envU u (env l)) = e.toR (env (u :: l))
  | var 0 => rfl
  | var (_ + 1) => rfl
  | const _ => rfl
  | add a b => by show toR _ a + toR _ b = toR _ a + toR _ b; rw [toR_envU u l a, toR_envU u l b]
  | neg a => congrArg (fun x => -x) (toR_envU u l a)
  | mul a b => by show toR _ a * toR _ b = toR _ a * toR _ b; rw [toR_envU u l a, toR_envU u l b]
  | abs a => congrArg R.abs (toR_envU u l a)

end RE

end TDLean.PureReal
