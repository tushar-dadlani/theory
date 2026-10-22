/-
  TDLean.PureReal.RAlg -- **R4: algebra of the reals by reflection, with no axioms at all** (the port
  of `TDLean.Constructive.RAlg`).

  Every real operation reads its inputs at its own indices, so an identity such as
  `(a + b)c = ac + bc` is not pointwise. Instead: expressions `RE` (variables, rational constants,
  `+`, `−`, `×`, `|·|`) with a real denotation `toR` and a rational one `ev`, and the
  **approximation lemma** `|(e.toR xs)ₘ − e.ev (readings at m)| ≤ err(e)/(m+1)`. Hence any rational
  identity or inequality transfers to the reals (`RE.eqv`, `RE.le`), by Bishop's criterion; the
  rational side is then a single `pring`.

  Changed from the original: a constant `q` is bounded by `|num q|` (`bd`), not `⌈|q|⌉`.

  Guards: `TDLean/Audit/PureRealWave4.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.Order

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- **Expressions over real variables.** -/
inductive RE : Type
  | var : Nat → RE
  | const : Q → RE
  | add : RE → RE → RE
  | neg : RE → RE
  | mul : RE → RE → RE
  | abs : RE → RE

namespace RE

/-- The real denotation. -/
def toR (xs : Nat → R) : RE → R
  | var i => xs i
  | const q => R.ofQ q
  | add a b => a.toR xs + b.toR xs
  | neg a => -(a.toR xs)
  | mul a b => a.toR xs * b.toR xs
  | abs a => R.abs (a.toR xs)

/-- The rational denotation. -/
def ev (v : Nat → Q) : RE → Q
  | var i => v i
  | const q => q
  | add a b => a.ev v + b.ev v
  | neg a => -(a.ev v)
  | mul a b => a.ev v * b.ev v
  | abs a => Q.abs (a.ev v)

/-- A bound on `|e.ev v|` when every `|v i| ≤ B`. -/
def bd (B : Nat) : RE → Nat
  | var _ => B
  | const q => Z.natAbs q.num
  | add a b => bd B a + bd B b
  | neg a => bd B a
  | mul a b => bd B a * bd B b
  | abs a => bd B a

/-- A Lipschitz constant of `e.ev` on `|v i| ≤ B`. -/
def lip (B : Nat) : RE → Nat
  | var _ => 1
  | const _ => 0
  | add a b => lip B a + lip B b
  | neg a => lip B a
  | mul a b => bd B a * lip B b + bd B b * lip B a
  | abs a => lip B a

/-- The approximation constant. -/
def err (B : Nat) : RE → Nat
  | var _ => 0
  | const _ => 0
  | add a b => err B a + err B b + 2 * (lip B a + lip B b)
  | neg a => err B a
  | mul a b => (bd B a + err B a + 2 * lip B a) * (err B b + 2 * lip B b) + bd B b * (err B a + 2 * lip B a)
  | abs a => err B a

theorem ev_bd {B : Nat} {v : Nat → Q} (hv : ∀ i, Q.Le (Q.abs (v i)) (qn B)) :
    ∀ e : RE, Q.Le (Q.abs (e.ev v)) (qn (e.bd B))
  | var i => hv i
  | const q => Q.abs_le_absnum q
  | add a b => Q.le_trans (Q.abs_add_le _ _)
      (Q.le_of_le_of_eqv (Q.add_le_add (ev_bd hv a) (ev_bd hv b))
        (show Q.Eqv (qn (a.bd B) + qn (b.bd B)) (qn (a.bd B + b.bd B)) by pring))
  | neg a => Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_neg _)) (ev_bd hv a)
  | mul a b => Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
      (Q.le_of_le_of_eqv (Q.mul_le_mul (Q.abs_nonneg _) (ev_bd hv a) (Q.abs_nonneg _) (ev_bd hv b))
        (show Q.Eqv (qn (a.bd B) * qn (b.bd B)) (qn (a.bd B * b.bd B)) by pring))
  | abs a => Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_abs _)) (ev_bd hv a)

theorem ev_lip {B : Nat} {v w : Nat → Q} {δ : Q} (hv : ∀ i, Q.Le (Q.abs (v i)) (qn B))
    (hw : ∀ i, Q.Le (Q.abs (w i)) (qn B)) (hd : ∀ i, Q.Le (Q.abs (v i - w i)) δ) (hδ : Q.Le 0 δ) :
    ∀ e : RE, Q.Le (Q.abs (e.ev v - e.ev w)) (qn (e.lip B) * δ)
  | var i => Q.le_of_le_of_eqv (hd i) (show Q.Eqv δ (qn 1 * δ) by pring)
  | const _ => Q.abs_sub_self_le (Q.mul_nonneg (Q.ofNat_nonneg _) hδ)
  | add a b => Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (Q.sub_add_sub _ _ _ _)))
      (Q.le_trans (Q.abs_add_le _ _) (Q.le_of_le_of_eqv
        (Q.add_le_add (ev_lip hv hw hd hδ a) (ev_lip hv hw hd hδ b))
        (show Q.Eqv (qn (a.lip B) * δ + qn (b.lip B) * δ) (qn (a.lip B + b.lip B) * δ) by pring)))
  | neg a => Q.le_of_eqv_of_le (Q.eqv_symm' (Q.eqv_trans' (Q.abs_respects (Q.neg_sub_neg _ _))
      (Q.abs_neg _))) (ev_lip hv hw hd hδ a)
  | mul a b => by
    refine Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (Q.mul_sub_mul _ _ _ _)))
      (Q.le_trans (Q.abs_add_le _ _) ?_)
    have p1 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
      (Q.mul_le_mul (Q.abs_nonneg _) (ev_bd hv a) (Q.abs_nonneg _) (ev_lip hv hw hd hδ b))
    have p2 := Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
      (Q.mul_le_mul (Q.abs_nonneg _) (ev_bd hw b) (Q.abs_nonneg _) (ev_lip hv hw hd hδ a))
    refine Q.le_of_le_of_eqv (Q.add_le_add p1 p2) ?_
    show Q.Eqv (qn (a.bd B) * (qn (b.lip B) * δ) + qn (b.bd B) * (qn (a.lip B) * δ))
      (qn (a.bd B * b.lip B + b.bd B * a.lip B) * δ)
    pring
  | abs a => Q.le_trans (Q.abs_abs_sub_le _ _) (ev_lip hv hw hd hδ a)

/-! ### The approximation lemma -/

/-- The readings of the variables at index `m`. -/
def rd (xs : Nat → R) (m : Nat) : Nat → Q := fun i => (xs i).seq m

/-- Reading a subexpression at a later index `p ≥ m` costs its Lipschitz constant. -/
theorem shift {xs : Nat → R} {B : Nat} (hB : ∀ i k, Q.Le (Q.abs ((xs i).seq k)) (qn B)) (a : RE)
    (ih : ∀ m, Q.Le (Q.abs ((a.toR xs).seq m - a.ev (rd xs m))) (qn (a.err B) * invSucc m))
    {p m : Nat} (hpm : m ≤ p) :
    Q.Le (Q.abs ((a.toR xs).seq p - a.ev (rd xs m))) (qn (a.err B + 2 * a.lip B) * invSucc m) := by
  have l := ev_lip (fun i => hB i p) (fun i => hB i m) (fun i => (xs i).reg p m)
    (Q.add_nonneg (Q.invSucc_nonneg p) (Q.invSucc_nonneg m)) a
  have t := Q.le_trans (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (Q.sub_split _ (a.ev (rd xs p)) _)))
    (Q.abs_add_le _ _)) (Q.add_le_add (ih p) l)
  refine Q.le_trans t (Q.le_of_le_of_eqv (Q.add_le_add (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _)
    (Q.invSucc_nonneg _) (Q.invSucc_anti hpm)) (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _)
      (Q.add_nonneg (Q.invSucc_nonneg _) (Q.invSucc_nonneg _))
      (Q.add_le_add (Q.invSucc_anti hpm) (Q.le_refl _)))) ?_)
  show Q.Eqv (qn (a.err B) * invSucc m + qn (a.lip B) * (invSucc m + invSucc m))
    (qn (a.err B + 2 * a.lip B) * invSucc m)
  pring

theorem abs_le_add_sub (A α : Q) : Q.Le (Q.abs A) (Q.abs α + Q.abs (A - α)) :=
  Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (Q.eq_add_sub A α))) (Q.abs_add_le _ _)

theorem le_two_succ (m : Nat) : m ≤ 2 * m + 1 :=
  Nat.le_trans (Nat.le_mul_of_pos_left m (by decide : 0 < 2)) (Nat.le_succ _)

/-- **The approximation lemma**: `|(e.toR xs)ₘ − e.ev (readings at m)| ≤ err / (m+1)`. -/
theorem approx {xs : Nat → R} {B : Nat} (hB : ∀ i k, Q.Le (Q.abs ((xs i).seq k)) (qn B)) :
    ∀ (e : RE) (m : Nat), Q.Le (Q.abs ((e.toR xs).seq m - e.ev (rd xs m))) (qn (e.err B) * invSucc m)
  | var _, m => Q.abs_sub_self_le (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg m))
  | const _, m => Q.abs_sub_self_le (Q.mul_nonneg (Q.ofNat_nonneg _) (Q.invSucc_nonneg m))
  | add a b, m => by
    show Q.Le (Q.abs (((a.toR xs).seq (2 * m + 1) + (b.toR xs).seq (2 * m + 1)) -
      (a.ev (rd xs m) + b.ev (rd xs m)))) _
    refine Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (Q.sub_add_sub _ _ _ _)))
      (Q.le_trans (Q.abs_add_le _ _) (Q.le_of_le_of_eqv (Q.add_le_add
        (shift hB a (approx hB a) (le_two_succ m)) (shift hB b (approx hB b) (le_two_succ m))) ?_))
    show Q.Eqv (qn (a.err B + 2 * a.lip B) * invSucc m + qn (b.err B + 2 * b.lip B) * invSucc m)
      (qn (a.err B + b.err B + 2 * (a.lip B + b.lip B)) * invSucc m)
    pring
  | neg a, m => by
    show Q.Le (Q.abs (-(a.toR xs).seq m - -(a.ev (rd xs m)))) _
    exact Q.le_of_eqv_of_le (Q.eqv_symm' (Q.eqv_trans' (Q.abs_respects (Q.neg_sub_neg _ _))
      (Q.abs_neg _))) (approx hB a m)
  | abs a, m => by
    show Q.Le (Q.abs (Q.abs ((a.toR xs).seq m) - Q.abs (a.ev (rd xs m)))) _
    exact Q.le_trans (Q.abs_abs_sub_le _ _) (approx hB a m)
  | mul a b, m => by
    show Q.Le (Q.abs ((a.toR xs).seq (R.midx (R.bound (a.toR xs) + R.bound (b.toR xs)) m) *
      (b.toR xs).seq (R.midx (R.bound (a.toR xs) + R.bound (b.toR xs)) m) -
      a.ev (rd xs m) * b.ev (rd xs m))) _
    have hr := R.le_midx m (Nat.le_trans (R.one_le_bound (a.toR xs)) (Nat.le_add_right _ (R.bound (b.toR xs))))
    generalize R.midx (R.bound (a.toR xs) + R.bound (b.toR xs)) m = r at hr
    have sA := shift hB a (approx hB a) hr
    have sB := shift hB b (approx hB b) hr
    have bA : Q.Le (Q.abs ((a.toR xs).seq r)) (qn (a.bd B + (a.err B + 2 * a.lip B))) :=
      Q.le_trans (abs_le_add_sub _ (a.ev (rd xs m))) (Q.le_of_le_of_eqv (Q.add_le_add
        (ev_bd (fun i => hB i m) a) (Q.le_trans sA (Q.le_of_le_of_eqv (Q.mul_le_mul
          (Q.ofNat_nonneg _) (Q.le_refl _) (Q.invSucc_nonneg _) (Q.invSucc_le_one m))
          (show Q.Eqv (qn (a.err B + 2 * a.lip B) * 1) (qn (a.err B + 2 * a.lip B)) by pring))))
        (show Q.Eqv (qn (a.bd B) + qn (a.err B + 2 * a.lip B)) (qn (a.bd B + (a.err B + 2 * a.lip B))) by pring))
    refine Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (Q.mul_sub_mul _ _ _ _)))
      (Q.le_trans (Q.abs_add_le _ _) (Q.le_of_le_of_eqv (Q.add_le_add
        (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
          (Q.mul_le_mul (Q.abs_nonneg _) bA (Q.abs_nonneg _) sB))
        (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_mul _ _))
          (Q.mul_le_mul (Q.abs_nonneg _) (ev_bd (fun i => hB i m) b) (Q.abs_nonneg _) sA))) ?_))
    show Q.Eqv (qn (a.bd B + (a.err B + 2 * a.lip B)) * (qn (b.err B + 2 * b.lip B) * invSucc m) +
        qn (b.bd B) * (qn (a.err B + 2 * a.lip B) * invSucc m))
      (qn ((a.bd B + a.err B + 2 * a.lip B) * (b.err B + 2 * b.lip B) + b.bd B * (a.err B + 2 * a.lip B))
        * invSucc m)
    pring

/-! ### Transfer -/

/-- **Identities transfer**: a rational identity (on bounded inputs) holds for the reals. -/
theorem eqv' {xs : Nat → R} {B : Nat} (hB : ∀ i k, Q.Le (Q.abs ((xs i).seq k)) (qn B))
    {e1 e2 : RE} (h : ∀ v : Nat → Q, (∀ i, Q.Le (Q.abs (v i)) (qn B)) → Q.Eqv (e1.ev v) (e2.ev v)) :
    R.Eqv (e1.toR xs) (e2.toR xs) :=
  R.eqv_of_eventually _ _ (fun j => (e1.err B + e2.err B) * (j + 1)) fun j m hm => by
    have a1 := approx hB e1 m
    have a2 := Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) (approx hB e2 m)
    have hv := h (rd xs m) (fun i => hB i m)
    have a2' := Q.le_of_eqv_of_le (Q.abs_respects (Q.add_respects (Q.eqv_symm' hv) (Q.eqv_refl' _))) a2
    have t := Q.le_trans (Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_respects (Q.sub_split _ (e1.ev (rd xs m)) _)))
      (Q.abs_add_le _ _)) (Q.add_le_add a1 a2')
    exact Q.le_trans (Q.le_of_le_of_eqv t (show Q.Eqv (qn (e1.err B) * invSucc m + qn (e2.err B) * invSucc m)
        (qn (e1.err B + e2.err B) * invSucc m) by pring))
      (Q.ofNat_mul_invSucc_le (Nat.le_trans hm (Nat.le_succ m)))

/-- **Inequalities transfer**: a rational inequality (on bounded inputs) holds for the reals. -/
theorem le' {xs : Nat → R} {B : Nat} (hB : ∀ i k, Q.Le (Q.abs ((xs i).seq k)) (qn B))
    {e1 e2 : RE} (h : ∀ v : Nat → Q, (∀ i, Q.Le (Q.abs (v i)) (qn B)) → Q.Le (e1.ev v) (e2.ev v)) :
    R.Le (e1.toR xs) (e2.toR xs) :=
  R.le_of_eventually _ _ (fun j => (e1.err B + e2.err B) * (j + 1)) fun j m hm => by
    have a1 := Q.le_add_of_abs_sub_le (approx hB e1 m)
    have a2 := Q.le_add_of_abs_sub_le (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) (approx hB e2 m))
    have t := Q.le_trans a1 (Q.add_le_add (Q.le_trans (h (rd xs m) (fun i => hB i m)) a2) (Q.le_refl _))
    refine Q.le_trans (Q.le_of_le_of_eqv t (show Q.Eqv
        ((e2.toR xs).seq m + qn (e2.err B) * invSucc m + qn (e1.err B) * invSucc m)
        ((e2.toR xs).seq m + qn (e1.err B + e2.err B) * invSucc m) by pring)) ?_
    exact Q.add_le_add (Q.le_refl _) (Q.ofNat_mul_invSucc_le (Nat.le_trans hm (Nat.le_succ m)))

/-! ### Environments from lists -/

/-- The variables `l₀, l₁, …` (and `0` beyond). -/
def env : List R → Nat → R
  | [], _ => R.ofQ 0
  | x :: _, 0 => x
  | _ :: l, i + 1 => env l i

/-- A bound for every reading of every variable. -/
def envB : List R → Nat
  | [] => 0
  | x :: l => R.bound x + envB l

theorem env_bound : ∀ (l : List R) (i k : Nat), Q.Le (Q.abs ((env l i).seq k)) (qn (envB l))
  | [], i, _ => by
    cases i <;> exact Q.le_trans (Q.le_of_eqv (Q.eqv_refl' _)) (Q.le_of_eqv (by pring))
  | x :: _, 0, k => Q.le_trans (R.bound_spec x k) (Q.ofZ_le (Z.ofNat_le (Nat.le_add_right _ _)))
  | _ :: l, i + 1, k => Q.le_trans (env_bound l i k) (Q.ofZ_le (Z.ofNat_le (Nat.le_add_left _ _)))

theorem eqv (l : List R) {e1 e2 : RE} (h : ∀ v : Nat → Q, Q.Eqv (e1.ev v) (e2.ev v)) :
    R.Eqv (e1.toR (env l)) (e2.toR (env l)) := eqv' (env_bound l) fun v _ => h v

theorem le (l : List R) {e1 e2 : RE} (h : ∀ v : Nat → Q, Q.Le (e1.ev v) (e2.ev v)) :
    R.Le (e1.toR (env l)) (e2.toR (env l)) := le' (env_bound l) fun v _ => h v

end RE

/-! ### First consequences: laws of the reals, each a transferred `pring` -/

theorem R.add_mul (a b c : R) : R.Eqv ((a + b) * c) (a * c + b * c) :=
  RE.eqv [a, b, c] (e1 := .mul (.add (.var 0) (.var 1)) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) fun v => by pring

theorem R.mul_assoc (a b c : R) : R.Eqv ((a * b) * c) (a * (b * c)) :=
  RE.eqv [a, b, c] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by pring

theorem R.mul_comm (a b : R) : R.Eqv (a * b) (b * a) :=
  RE.eqv [a, b] (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0)) fun v => by pring

theorem R.add_comm (a b : R) : R.Eqv (a + b) (b + a) :=
  RE.eqv [a, b] (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) fun v => by pring

theorem R.add_assoc (a b c : R) : R.Eqv ((a + b) + c) (a + (b + c)) :=
  RE.eqv [a, b, c] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
    (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by pring

theorem R.add_neg (a : R) : R.Eqv (a + -a) (R.ofQ 0) :=
  RE.eqv [a] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by pring

theorem R.abs_add_le (a b : R) : R.Le (R.abs (a + b)) (R.abs a + R.abs b) :=
  RE.le [a, b] (e1 := .abs (.add (.var 0) (.var 1))) (e2 := .add (.abs (.var 0)) (.abs (.var 1)))
    fun _ => Q.abs_add_le _ _

end TDLean.PureReal
