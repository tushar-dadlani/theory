/-
  TDLean.Constructive.RAlg -- algebra of the constructive reals by reflection.

  Every real operation reads its inputs at its own indices, so an identity such as
  `(a + b) c = a c + b c` is not pointwise. Instead: a small expression language `RE`
  (variables, rational constants, `+`, `−`, `×`, `|·|`) with a real denotation `toR` and a
  rational one `ev`, and the **approximation lemma**

      |(e.toR xs)ₘ − e.ev (readings of xs at m)| ≤ err(e) / (m+1),

  where `err` is computed from a bound on the inputs. Hence any identity or inequality that holds
  for rationals transfers to the reals (`RE.eqv`, `RE.le`), by Bishop's criterion. Nothing here
  uses `Classical.choice`.
-/
import TDLean.Constructive.Deriv
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-- Expressions over real variables. -/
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
  | const q => ceilQ q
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

/-- The approximation constant: `|(e.toR xs)ₘ − e.ev vₘ| ≤ err / (m+1)`. -/
def err (B : Nat) : RE → Nat
  | var _ => 0
  | const _ => 0
  | add a b => err B a + err B b + 2 * (lip B a + lip B b)
  | neg a => err B a
  | mul a b => (bd B a + err B a + 2 * lip B a) * (err B b + 2 * lip B b) +
      bd B b * (err B a + 2 * lip B a)
  | abs a => err B a

end RE

/-! ## Rational bookkeeping -/

theorem mq_add (a b : Nat) : Eqv (mq a + mq b) (mq (a + b)) := by
  unfold Eqv; simp only [add_num, add_den, mq, ofInt]; first | iring | (push_cast; iring)

theorem mq_mul (a b : Nat) : Eqv (mq a * mq b) (mq (a * b)) := by
  unfold Eqv; simp only [mul_num, mul_den, mq, ofInt]; first | iring | (push_cast; iring)

theorem abs_abs (a : Q) : Eqv (abs (abs a)) (abs a) := by
  unfold Eqv
  change (((a.num.natAbs : Int)).natAbs : Int) * (a.den : Int) = (a.num.natAbs : Int) * a.den
  rw [Int.natAbs_natCast]

theorem ofInt_add_mul (p q : Nat) (d : Q) :
    Eqv (ofInt (p : Int) * d + ofInt (q : Int) * d) (ofInt ((p + q : Nat) : Int) * d) := by
  unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, Int.natCast_mul]
  first | iring | (push_cast; iring)

namespace RE

theorem ev_bd {B : Nat} {v : Nat → Q} (hv : ∀ i, Le (Q.abs (v i)) (mq B)) :
    ∀ e : RE, Le (Q.abs (e.ev v)) (mq (e.bd B))
  | var i => hv i
  | const q => abs_le_floor_succ q
  | add a b => Q.le_trans (Q.abs_add_le _ _)
      (le_of_le_of_eqv (Q.add_le_add (ev_bd hv a) (ev_bd hv b)) (mq_add _ _))
  | neg a => le_of_eqv_of_le (Q.eqv_symm (abs_neg _)) (ev_bd hv a)
  | mul a b => le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
      (le_of_le_of_eqv (Q.mul_le_mul (abs_nonneg _) (ev_bd hv a) (abs_nonneg _) (ev_bd hv b))
        (mq_mul _ _))
  | abs a => le_of_eqv_of_le (Q.eqv_symm (abs_abs _)) (ev_bd hv a)

theorem ev_lip {B : Nat} {v w : Nat → Q} {δ : Q} (hv : ∀ i, Le (Q.abs (v i)) (mq B))
    (hw : ∀ i, Le (Q.abs (w i)) (mq B)) (hd : ∀ i, Le (Q.abs (v i - w i)) δ) (hδ : Le 0 δ) :
    ∀ e : RE, Le (Q.abs (e.ev v - e.ev w)) (ofInt ((e.lip B : Nat) : Int) * δ)
  | var i => le_of_le_of_eqv (hd i) (Q.eqv_symm (one_mul' δ))
  | const _ => abs_sub_self_le (Q.mul_nonneg (ofInt_nonneg _) hδ)
  | add a b => le_of_eqv_of_le (Q.eqv_symm (abs_respects (sub_add_sub _ _ _ _)))
      (Q.le_trans (Q.abs_add_le _ _) (le_of_le_of_eqv
        (Q.add_le_add (ev_lip hv hw hd hδ a) (ev_lip hv hw hd hδ b)) (ofInt_add_mul _ _ _)))
  | neg a => le_of_eqv_of_le (Q.eqv_symm (Q.eqv_trans (abs_respects (neg_sub_neg _ _))
      (abs_neg _))) (ev_lip hv hw hd hδ a)
  | mul a b => by
    refine le_of_eqv_of_le (Q.eqv_symm (abs_respects (mul_sub_mul _ _ _ _)))
      (Q.le_trans (Q.abs_add_le _ _) ?_)
    have p1 := le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
      (Q.mul_le_mul (abs_nonneg _) (ev_bd hv a) (abs_nonneg _) (ev_lip hv hw hd hδ b))
    have p2 := le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
      (Q.mul_le_mul (abs_nonneg _) (ev_bd hw b) (abs_nonneg _) (ev_lip hv hw hd hδ a))
    refine le_of_le_of_eqv (Q.add_le_add p1 p2) ?_
    unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, Int.natCast_mul, lip]
    first | iring | (push_cast; iring)
  | abs a => Q.le_trans (abs_abs_sub_le _ _) (ev_lip hv hw hd hδ a)

end RE

/-! ## The approximation lemma -/

namespace RE

/-- The readings of the variables at index `m`. -/
def rd (xs : Nat → R) (m : Nat) : Nat → Q := fun i => (xs i).seq m

theorem shift_eqv (e l : Nat) (m : Nat) :
    Eqv (ofInt (e : Int) * invSucc m + ofInt (l : Int) * (invSucc m + invSucc m))
      (ofInt ((e + 2 * l : Nat) : Int) * invSucc m) := by
  unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc, Int.natCast_mul]
  first | iring | (push_cast; iring)

/-- Reading a subexpression at a later index `p ≥ m` costs its Lipschitz constant. -/
theorem shift {xs : Nat → R} {B : Nat} (hB : ∀ i k, Le (Q.abs ((xs i).seq k)) (mq B)) (a : RE)
    (ih : ∀ m, Le (Q.abs ((a.toR xs).seq m - a.ev (rd xs m))) (ofInt ((a.err B : Nat) : Int) *
      invSucc m)) {p m : Nat} (hpm : m ≤ p) :
    Le (Q.abs ((a.toR xs).seq p - a.ev (rd xs m)))
      (ofInt ((a.err B + 2 * a.lip B : Nat) : Int) * invSucc m) := by
  have l := ev_lip (fun i => hB i p) (fun i => hB i m) (fun i => (xs i).reg p m)
    (add_nonneg (invSucc_nonneg p) (invSucc_nonneg m)) a
  have t := Q.le_trans (le_of_eqv_of_le (Q.eqv_symm (abs_respects (sub_split _ (a.ev (rd xs p))
    _))) (Q.abs_add_le _ _)) (Q.add_le_add (ih p) l)
  refine Q.le_trans t (le_of_le_of_eqv (Q.add_le_add (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _)
    (invSucc_nonneg _) (invSucc_anti hpm)) (Q.mul_le_mul (ofInt_nonneg _) (Q.le_refl _)
      (add_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
      (Q.add_le_add (invSucc_anti hpm) (Q.le_refl _)))) (shift_eqv _ _ m))

theorem abs_le_add_sub (A α : Q) : Le (Q.abs A) (Q.abs α + Q.abs (A - α)) :=
  le_of_eqv_of_le (Q.eqv_symm (abs_respects (eq_add_sub A α))) (Q.abs_add_le _ _)

/-- **The approximation lemma**: `|(e.toR xs)ₘ − e.ev (readings at m)| ≤ err / (m+1)`. -/
theorem approx {xs : Nat → R} {B : Nat} (hB : ∀ i k, Le (Q.abs ((xs i).seq k)) (mq B)) :
    ∀ (e : RE) (m : Nat), Le (Q.abs ((e.toR xs).seq m - e.ev (rd xs m)))
      (ofInt ((e.err B : Nat) : Int) * invSucc m)
  | var _, m => abs_sub_self_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg m))
  | const _, m => abs_sub_self_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg m))
  | add a b, m => by
    change Le (Q.abs (((a.toR xs).seq (2 * m + 1) + (b.toR xs).seq (2 * m + 1)) -
      (a.ev (rd xs m) + b.ev (rd xs m)))) _
    refine le_of_eqv_of_le (Q.eqv_symm (abs_respects (sub_add_sub _ _ _ _)))
      (Q.le_trans (Q.abs_add_le _ _) (le_of_le_of_eqv (Q.add_le_add
        (shift hB a (approx hB a) (by omega)) (shift hB b (approx hB b) (by omega))) ?_))
    unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc, Int.natCast_mul,
      err]
    first | iring | (push_cast; iring)
  | neg a, m => by
    change Le (Q.abs (-(a.toR xs).seq m - -(a.ev (rd xs m)))) _
    exact le_of_eqv_of_le (Q.eqv_symm (Q.eqv_trans (abs_respects (neg_sub_neg _ _))
      (abs_neg _))) (approx hB a m)
  | abs a, m => by
    change Le (Q.abs (Q.abs ((a.toR xs).seq m) - Q.abs (a.ev (rd xs m)))) _
    exact Q.le_trans (abs_abs_sub_le _ _) (approx hB a m)
  | mul a b, m => by
    change Le (Q.abs ((a.toR xs).seq (2 * (R.bound (a.toR xs) + R.bound (b.toR xs)) * m +
        2 * (R.bound (a.toR xs) + R.bound (b.toR xs)) - 1) *
      (b.toR xs).seq (2 * (R.bound (a.toR xs) + R.bound (b.toR xs)) * m +
        2 * (R.bound (a.toR xs) + R.bound (b.toR xs)) - 1) -
      a.ev (rd xs m) * b.ev (rd xs m))) _
    have hB1 : 1 ≤ R.bound (a.toR xs) + R.bound (b.toR xs) := by
      have : 2 ≤ R.bound (a.toR xs) := Nat.le_add_left 2 _
      omega
    have hr := R.le_mul_idx m hB1
    generalize 2 * (R.bound (a.toR xs) + R.bound (b.toR xs)) * m +
      2 * (R.bound (a.toR xs) + R.bound (b.toR xs)) - 1 = r at hr ⊢
    have sA := shift hB a (approx hB a) hr
    have sB := shift hB b (approx hB b) hr
    have bA : Le (Q.abs ((a.toR xs).seq r)) (ofInt ((a.bd B + (a.err B + 2 * a.lip B) : Nat) :
        Int)) :=
      Q.le_trans (abs_le_add_sub _ (a.ev (rd xs m))) (le_of_le_of_eqv (Q.add_le_add
        (ev_bd (fun i => hB i m) a) (Q.le_trans sA (le_of_le_of_eqv (Q.mul_le_mul
          (ofInt_nonneg _) (Q.le_refl _) (invSucc_nonneg _) (invSucc_le_one m))
          (by unfold Eqv; simp only [mul_num, mul_den, ofInt, show (1 : Q).num = 1 from rfl,
              show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))))) (mq_add _ _))
    refine le_of_eqv_of_le (Q.eqv_symm (abs_respects (mul_sub_mul _ _ _ _)))
      (Q.le_trans (Q.abs_add_le _ _) (le_of_le_of_eqv (Q.add_le_add
        (le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
          (Q.mul_le_mul (abs_nonneg _) bA (abs_nonneg _) sB))
        (le_of_eqv_of_le (Q.eqv_symm (abs_mul _ _))
          (Q.mul_le_mul (abs_nonneg _) (ev_bd (fun i => hB i m) b) (abs_nonneg _) sA))) ?_))
    unfold Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, mq, invSucc,
      Int.natCast_mul, err]
    first | iring | (push_cast; iring)

/-! ## Transfer: identities and inequalities -/

/-- **Identities transfer**: a rational identity (on bounded inputs) holds for the reals. -/
theorem eqv' {xs : Nat → R} {B : Nat} (hB : ∀ i k, Le (Q.abs ((xs i).seq k)) (mq B))
    {e1 e2 : RE} (h : ∀ v : Nat → Q, (∀ i, Le (Q.abs (v i)) (mq B)) → Eqv (e1.ev v) (e2.ev v)) :
    R.Eqv (e1.toR xs) (e2.toR xs) :=
  R.eqv_of_eventually _ _ (fun j => (e1.err B + e2.err B) * (j + 1)) fun j m hm => by
    have a1 := approx hB e1 m
    have a2 := le_of_eqv_of_le (Q.abs_sub_comm' _ _) (approx hB e2 m)
    have hv := h (rd xs m) (fun i => hB i m)
    have a2' := le_of_eqv_of_le (abs_respects (Q.add_respects (Q.eqv_symm hv) (Q.eqv_refl _))) a2
    have t := Q.le_trans (le_of_eqv_of_le (Q.eqv_symm (abs_respects (sub_split _ (e1.ev (rd xs m))
      _))) (Q.abs_add_le _ _)) (Q.add_le_add a1 a2')
    exact Q.le_trans (le_of_le_of_eqv t (ofInt_add_mul _ _ _))
      (ofInt_mul_invSucc_le (Nat.le_trans hm (Nat.le_succ m)))

/-- **Inequalities transfer**: a rational inequality (on bounded inputs) holds for the reals. -/
theorem le' {xs : Nat → R} {B : Nat} (hB : ∀ i k, Le (Q.abs ((xs i).seq k)) (mq B))
    {e1 e2 : RE} (h : ∀ v : Nat → Q, (∀ i, Le (Q.abs (v i)) (mq B)) → Le (e1.ev v) (e2.ev v)) :
    R.Le (e1.toR xs) (e2.toR xs) :=
  R.le_of_eventually _ _ (fun j => (e1.err B + e2.err B) * (j + 1)) fun j m hm => by
    have a1 := le_add_of_abs_sub_le (approx hB e1 m)
    have a2 := le_add_of_abs_sub_le (le_of_eqv_of_le (Q.abs_sub_comm' _ _) (approx hB e2 m))
    have t := Q.le_trans a1 (Q.add_le_add (Q.le_trans (h (rd xs m) (fun i => hB i m)) a2)
      (Q.le_refl _))
    refine Q.le_trans (le_of_le_of_eqv t (Q.eqv_trans (Q.add_assoc _ _ _) (Q.add_respects
      (Q.eqv_refl _) (Q.eqv_trans (Q.add_comm _ _) (ofInt_add_mul _ _ _))))) ?_
    exact Q.add_le_add (Q.le_refl _) (ofInt_mul_invSucc_le (Nat.le_trans hm (Nat.le_succ m)))

/-! ## Environments from lists -/

/-- The variables `l₀, l₁, …` (and `0` beyond). -/
def env (l : List R) : Nat → R := fun i => l.getD i (R.ofQ 0)

/-- A bound for every reading of every variable. -/
def envB : List R → Nat
  | [] => 0
  | x :: l => R.bound x + envB l

theorem env_bound : ∀ (l : List R) (i k : Nat), Le (Q.abs ((env l i).seq k)) (mq (envB l))
  | [], _, _ => Q.le_trans (Q.le_of_eqv (Q.eqv_refl _)) (ofInt_nonneg 0)
  | x :: _, 0, k => Q.le_trans (R.bound_spec x k) (ofInt_le (Int.ofNat_le.2 (Nat.le_add_right _ _)))
  | _ :: l, i + 1, k => Q.le_trans (env_bound l i k)
      (ofInt_le (Int.ofNat_le.2 (Nat.le_add_left _ _)))

theorem eqv (l : List R) {e1 e2 : RE} (h : ∀ v : Nat → Q, Eqv (e1.ev v) (e2.ev v)) :
    R.Eqv (e1.toR (env l)) (e2.toR (env l)) := eqv' (env_bound l) fun v _ => h v

theorem le (l : List R) {e1 e2 : RE} (h : ∀ v : Nat → Q, Le (e1.ev v) (e2.ev v)) :
    R.Le (e1.toR (env l)) (e2.toR (env l)) := le' (env_bound l) fun v _ => h v

end RE

/-! ## First consequences: ring laws of the reals -/

/-- `(a + b) c = a c + b c`. -/
theorem R.add_mul (a b c : R) : R.Eqv ((a + b) * c) (a * c + b * c) :=
  RE.eqv [a, b, c] (e1 := .mul (.add (.var 0) (.var 1)) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) fun v => by
    simp only [RE.ev]
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring

/-- `(a b) c = a (b c)`. -/
theorem R.mul_assoc (a b c : R) : R.Eqv ((a * b) * c) (a * (b * c)) :=
  RE.eqv [a, b, c] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by
    simp only [RE.ev]
    unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring

/-- `|a + b| ≤ |a| + |b|`. -/
theorem R.abs_add_le (a b : R) : R.Le (R.abs (a + b)) (R.abs a + R.abs b) :=
  RE.le [a, b] (e1 := .abs (.add (.var 0) (.var 1))) (e2 := .add (.abs (.var 0)) (.abs (.var 1)))
    fun _ => Q.abs_add_le _ _

end TDLean.Constructive
