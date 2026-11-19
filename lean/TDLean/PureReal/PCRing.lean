/-
  TDLean.PureReal.PCRing -- **H483: commutative rings with a setoid equality, and `cring`, a normaliser for their
  identities, with no axioms at all** (move 12, the algebra layer for polynomials and rational functions over `F_p`).

  * **`CR α`**: a commutative ring on a type `α` with an equivalence `eqv` (no quotients), operations respecting
    it, and the ring axioms up to `eqv` (`add_assoc`, `add_comm`, `zero_add`, `add_neg`, `mul_assoc`, `mul_comm`,
    `one_mul`, `mul_add`);
  * derived laws (`add_zero`, `mul_zero`, `neg_add`, `neg_mul`, `neg_neg`, `add4`, `mul4`, …);
  * `CR.nc` (`k ↦ 1 + ⋯ + 1`) and `CR.zc` (`Z → α`), both ring maps up to `eqv` (`nc_add`, `nc_mul`, `zc_resp`,
    `zc_add`, `zc_neg`, `zc_mul`);
  * evaluation of `pring`'s normal forms (`PR.ZPoly`) in any `CR` (`CR.evalP`) and its soundness for insertion,
    sum, negation and product, hence **`CR.cring_sound`**: if two integer polynomial expressions (`ZE`) have equal
    normal forms (a Boolean the kernel computes), they agree in every `CR` at every assignment;
  * the **`cring`** tactic: closes a goal `S.eqv lhs rhs` whose two sides are built from `S.add`, `S.mul`,
    `S.neg`, `S.sub`, `S.zero`, `S.one`, `S.nc k` (literal `k`) and atoms.

  Guards: `TDLean/Audit/PureRealWave583.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRing

set_option autoImplicit false

namespace TDLean.PureReal

open TDLean.Factor.Pure (Vec single)

abbrev vmul := TDLean.Factor.Pure.mul

/-- **A commutative ring with a setoid equality.** -/
structure CR (α : Type) where
  eqv : α → α → Prop
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  neg : α → α
  refl : ∀ a, eqv a a
  symm : ∀ {a b}, eqv a b → eqv b a
  trans : ∀ {a b c}, eqv a b → eqv b c → eqv a c
  add_resp : ∀ {a a' b b'}, eqv a a' → eqv b b' → eqv (add a b) (add a' b')
  mul_resp : ∀ {a a' b b'}, eqv a a' → eqv b b' → eqv (mul a b) (mul a' b')
  neg_resp : ∀ {a a'}, eqv a a' → eqv (neg a) (neg a')
  add_assoc : ∀ a b c, eqv (add (add a b) c) (add a (add b c))
  add_comm : ∀ a b, eqv (add a b) (add b a)
  zero_add : ∀ a, eqv (add zero a) a
  add_neg : ∀ a, eqv (add a (neg a)) zero
  mul_assoc : ∀ a b c, eqv (mul (mul a b) c) (mul a (mul b c))
  mul_comm : ∀ a b, eqv (mul a b) (mul b a)
  one_mul : ∀ a, eqv (mul one a) a
  mul_add : ∀ a b c, eqv (mul a (add b c)) (add (mul a b) (mul a c))

namespace CR

variable {α : Type} (S : CR α)

def sub (a b : α) : α := S.add a (S.neg b)

/-- `k ↦ 1 + ⋯ + 1`. -/
def nc : Nat → α
  | 0 => S.zero
  | 1 => S.one
  | k + 2 => S.add (nc (k + 1)) S.one

/-- `Z → α`. -/
def zc (c : Z) : α := S.add (S.nc c.p) (S.neg (S.nc c.n))

/-! ## Derived laws -/

theorem resp_l {a a' : α} (b : α) (h : S.eqv a a') : S.eqv (S.add a b) (S.add a' b) := S.add_resp h (S.refl b)
theorem resp_r (a : α) {b b' : α} (h : S.eqv b b') : S.eqv (S.add a b) (S.add a b') := S.add_resp (S.refl a) h
theorem mresp_l {a a' : α} (b : α) (h : S.eqv a a') : S.eqv (S.mul a b) (S.mul a' b) := S.mul_resp h (S.refl b)
theorem mresp_r (a : α) {b b' : α} (h : S.eqv b b') : S.eqv (S.mul a b) (S.mul a b') := S.mul_resp (S.refl a) h

theorem add_zero (a : α) : S.eqv (S.add a S.zero) a := S.trans (S.add_comm _ _) (S.zero_add a)
theorem mul_one (a : α) : S.eqv (S.mul a S.one) a := S.trans (S.mul_comm _ _) (S.one_mul a)

theorem add_mul (a b c : α) : S.eqv (S.mul (S.add a b) c) (S.add (S.mul a c) (S.mul b c)) :=
  S.trans (S.mul_comm _ _) (S.trans (S.mul_add _ _ _) (S.add_resp (S.mul_comm _ _) (S.mul_comm _ _)))

theorem add_left_comm (a b c : α) : S.eqv (S.add a (S.add b c)) (S.add b (S.add a c)) :=
  S.trans (S.symm (S.add_assoc _ _ _)) (S.trans (S.resp_l c (S.add_comm a b)) (S.add_assoc _ _ _))

theorem add4 (a b c d : α) : S.eqv (S.add (S.add a b) (S.add c d)) (S.add (S.add a c) (S.add b d)) :=
  S.trans (S.add_assoc _ _ _) (S.trans (S.resp_r a (S.add_left_comm b c d)) (S.symm (S.add_assoc _ _ _)))

theorem mul_left_comm (a b c : α) : S.eqv (S.mul a (S.mul b c)) (S.mul b (S.mul a c)) :=
  S.trans (S.symm (S.mul_assoc _ _ _)) (S.trans (S.mresp_l c (S.mul_comm a b)) (S.mul_assoc _ _ _))

theorem mul4 (a b c d : α) : S.eqv (S.mul (S.mul a b) (S.mul c d)) (S.mul (S.mul a c) (S.mul b d)) :=
  S.trans (S.mul_assoc _ _ _) (S.trans (S.mresp_r a (S.mul_left_comm b c d)) (S.symm (S.mul_assoc _ _ _)))

theorem neg_add_self (a : α) : S.eqv (S.add (S.neg a) a) S.zero := S.trans (S.add_comm _ _) (S.add_neg a)

/-- A right inverse is the negation. -/
theorem neg_unique {a b : α} (h : S.eqv (S.add a b) S.zero) : S.eqv b (S.neg a) :=
  S.trans (S.symm (S.zero_add b)) (S.trans (S.resp_l b (S.symm (S.neg_add_self a)))
    (S.trans (S.add_assoc _ _ _) (S.trans (S.resp_r _ h) (S.add_zero _))))

theorem neg_neg (a : α) : S.eqv (S.neg (S.neg a)) a := S.symm (S.neg_unique (S.neg_add_self a))

theorem neg_zero : S.eqv (S.neg S.zero) S.zero := S.symm (S.neg_unique (S.zero_add S.zero))

theorem neg_add (a b : α) : S.eqv (S.neg (S.add a b)) (S.add (S.neg a) (S.neg b)) :=
  S.symm (S.neg_unique (S.trans (S.add4 _ _ _ _)
    (S.trans (S.add_resp (S.add_neg a) (S.add_neg b)) (S.zero_add _))))

/-- `x ≈ x + x ⇒ x ≈ 0`. -/
theorem eq_zero_of_dbl {x : α} (h : S.eqv x (S.add x x)) : S.eqv x S.zero :=
  S.symm (S.trans (S.symm (S.add_neg x)) (S.trans (S.resp_l _ h) (S.trans (S.add_assoc _ _ _)
    (S.trans (S.resp_r x (S.add_neg x)) (S.add_zero x)))))

theorem mul_zero (a : α) : S.eqv (S.mul a S.zero) S.zero :=
  S.eq_zero_of_dbl (S.trans (S.mresp_r a (S.symm (S.zero_add S.zero))) (S.mul_add _ _ _))

theorem zero_mul (a : α) : S.eqv (S.mul S.zero a) S.zero := S.trans (S.mul_comm _ _) (S.mul_zero a)

theorem neg_mul (a b : α) : S.eqv (S.mul (S.neg a) b) (S.neg (S.mul a b)) :=
  S.neg_unique (S.trans (S.symm (S.add_mul _ _ _)) (S.trans (S.mresp_l b (S.add_neg a)) (S.zero_mul b)))

theorem mul_neg (a b : α) : S.eqv (S.mul a (S.neg b)) (S.neg (S.mul a b)) :=
  S.trans (S.mul_comm _ _) (S.trans (S.neg_mul _ _) (S.neg_resp (S.mul_comm _ _)))

/-! ## The maps `ℕ → α`, `ℤ → α` -/

theorem nc_succ : ∀ k : Nat, S.eqv (S.nc (k + 1)) (S.add (S.nc k) S.one)
  | 0 => S.symm (S.zero_add _)
  | _ + 1 => S.refl _

theorem nc_add (a : Nat) : ∀ b : Nat, S.eqv (S.nc (a + b)) (S.add (S.nc a) (S.nc b))
  | 0 => S.symm (S.add_zero _)
  | b + 1 => S.trans (S.nc_succ (a + b)) (S.trans (S.resp_l S.one (nc_add a b))
      (S.trans (S.add_assoc _ _ _) (S.resp_r _ (S.symm (S.nc_succ b)))))

theorem nc_mul (a : Nat) : ∀ b : Nat, S.eqv (S.nc (a * b)) (S.mul (S.nc a) (S.nc b))
  | 0 => S.symm (S.mul_zero _)
  | b + 1 => by
    show S.eqv (S.nc (a * b + a)) (S.mul (S.nc a) (S.nc (b + 1)))
    exact S.trans (S.nc_add _ _) (S.trans (S.resp_l _ (nc_mul a b))
      (S.symm (S.trans (S.mresp_r _ (S.nc_succ b)) (S.trans (S.mul_add _ _ _) (S.resp_r _ (S.mul_one _))))))

theorem nc_resp {a b : Nat} (h : a = b) : S.eqv (S.nc a) (S.nc b) := by rw [h]; exact S.refl _

theorem zc_resp {a b : Z} (h : Z.Eqv a b) : S.eqv (S.zc a) (S.zc b) := by
  have h1 : S.eqv (S.add (S.nc a.p) (S.nc b.n)) (S.add (S.nc b.p) (S.nc a.n)) :=
    S.trans (S.symm (S.nc_add _ _)) (S.trans (S.nc_resp h) (S.nc_add _ _))
  show S.eqv (S.add (S.nc a.p) (S.neg (S.nc a.n))) (S.add (S.nc b.p) (S.neg (S.nc b.n)))
  refine S.trans (S.symm (S.add_zero _)) (S.trans (S.resp_r _ (S.symm (S.add_neg (S.nc b.n))))
    (S.trans (S.add4 _ _ _ _) (S.trans (S.resp_l _ h1) ?_)))
  refine S.trans (S.resp_r _ (S.add_comm _ _)) (S.trans (S.add4 _ _ _ _)
    (S.trans (S.resp_r _ (S.add_neg _)) (S.add_zero _)))

theorem zc_add (a b : Z) : S.eqv (S.zc (a + b)) (S.add (S.zc a) (S.zc b)) := by
  show S.eqv (S.add (S.nc (a.p + b.p)) (S.neg (S.nc (a.n + b.n))))
    (S.add (S.add (S.nc a.p) (S.neg (S.nc a.n))) (S.add (S.nc b.p) (S.neg (S.nc b.n))))
  exact S.trans (S.add_resp (S.nc_add _ _) (S.trans (S.neg_resp (S.nc_add _ _)) (S.neg_add _ _)))
    (S.add4 _ _ _ _)

theorem zc_neg (a : Z) : S.eqv (S.zc (-a)) (S.neg (S.zc a)) := by
  show S.eqv (S.add (S.nc a.n) (S.neg (S.nc a.p))) (S.neg (S.add (S.nc a.p) (S.neg (S.nc a.n))))
  exact S.symm (S.trans (S.neg_add _ _) (S.trans (S.resp_r _ (S.neg_neg _)) (S.add_comm _ _)))

theorem zc_mul (a b : Z) : S.eqv (S.zc (a * b)) (S.mul (S.zc a) (S.zc b)) := by
  show S.eqv (S.add (S.nc (a.p * b.p + a.n * b.n)) (S.neg (S.nc (a.p * b.n + b.p * a.n))))
    (S.mul (S.add (S.nc a.p) (S.neg (S.nc a.n))) (S.add (S.nc b.p) (S.neg (S.nc b.n))))
  generalize ha : a.p = A
  generalize hb : b.p = B
  generalize han : a.n = An
  generalize hbn : b.n = Bn
  have l1 : S.eqv (S.nc (A * B + An * Bn)) (S.add (S.mul (S.nc A) (S.nc B)) (S.mul (S.nc An) (S.nc Bn))) :=
    S.trans (S.nc_add _ _) (S.add_resp (S.nc_mul _ _) (S.nc_mul _ _))
  have l2 : S.eqv (S.neg (S.nc (A * Bn + B * An)))
      (S.add (S.neg (S.mul (S.nc A) (S.nc Bn))) (S.neg (S.mul (S.nc An) (S.nc B)))) :=
    S.trans (S.neg_resp (S.trans (S.nc_add _ _) (S.add_resp (S.nc_mul _ _)
      (S.trans (S.nc_mul _ _) (S.mul_comm _ _))))) (S.neg_add _ _)
  refine S.trans (S.add_resp l1 l2) (S.symm ?_)
  -- (A − An)(B − Bn) = (AB + −ABn) + (−AnB + AnBn)
  refine S.trans (S.add_mul _ _ _) (S.trans (S.add_resp (S.mul_add _ _ _) (S.mul_add _ _ _)) ?_)
  refine S.trans (S.add_resp (S.resp_r _ (S.mul_neg _ _))
    (S.add_resp (S.neg_mul _ _) (S.trans (S.neg_mul _ _) (S.trans (S.neg_resp (S.mul_neg _ _)) (S.neg_neg _))))) ?_
  exact S.trans (S.resp_r _ (S.add_comm _ _)) (S.add4 _ _ _ _)

theorem zc_zero : S.eqv (S.zc 0) S.zero := S.add_neg _
theorem zc_one : S.eqv (S.zc 1) S.one :=
  S.trans (S.resp_r _ S.neg_zero) (S.add_zero _)
theorem zc_ofNat (k : Nat) : S.eqv (S.zc (Z.ofNat k)) (S.nc k) :=
  S.trans (S.resp_r _ S.neg_zero) (S.add_zero _)

/-! ## Monomials -/

def pw (x : α) : Nat → α
  | 0 => S.one
  | k + 1 => S.mul (pw x k) x

theorem pw_add (x : α) (j : Nat) : ∀ k, S.eqv (S.pw x (j + k)) (S.mul (S.pw x j) (S.pw x k))
  | 0 => S.symm (S.mul_one _)
  | k + 1 => S.trans (S.mresp_l x (pw_add x j k)) (S.mul_assoc _ _ _)

def mono (σ : Nat → α) : Nat → Vec → α
  | _, [] => S.one
  | i, a :: m => S.mul (S.pw (σ i) a) (mono σ (i + 1) m)

theorem mono_mul (σ : Nat → α) : ∀ i (v w : Vec), S.eqv (S.mono σ i (vmul v w)) (S.mul (S.mono σ i v) (S.mono σ i w))
  | _, [], _ => S.symm (S.one_mul _)
  | _, _ :: _, [] => S.symm (S.mul_one _)
  | i, a :: v, b :: w => by
    show S.eqv (S.mul (S.pw (σ i) (a + b)) (S.mono σ (i + 1) (vmul v w)))
      (S.mul (S.mul (S.pw (σ i) a) (S.mono σ (i + 1) v)) (S.mul (S.pw (σ i) b) (S.mono σ (i + 1) w)))
    exact S.trans (S.mul_resp (S.pw_add _ a b) (mono_mul σ (i + 1) v w)) (S.mul4 _ _ _ _)

theorem mono_single (σ : Nat → α) : ∀ i j, S.eqv (S.mono σ j (single i 1)) (σ (j + i))
  | 0, j => by
    show S.eqv (S.mul (S.mul S.one (σ j)) S.one) (σ (j + 0))
    exact S.trans (S.mul_one _) (S.one_mul _)
  | i + 1, j => by
    show S.eqv (S.mul S.one (S.mono σ (j + 1) (single i 1))) (σ (j + (i + 1)))
    have h := mono_single σ i (j + 1)
    rw [Nat.succ_add, ← Nat.add_succ] at h
    exact S.trans (S.one_mul _) h

/-! ## Evaluation of normal forms -/

/-- One term `c · m`. -/
def tm (σ : Nat → α) (t : Vec × Z) : α := S.mul (S.zc t.2) (S.mono σ 0 t.1)

def evalP (σ : Nat → α) : PR.ZPoly → α
  | [] => S.zero
  | t :: P => S.add (S.tm σ t) (evalP σ P)

/-- `c₁m + (c₂m + P) = (c₁ + c₂)m + P`. -/
theorem merge (σ : Nat → α) (c1 c2 : Z) (m : Vec) (P : α) :
    S.eqv (S.add (S.mul (S.zc c1) (S.mono σ 0 m)) (S.add (S.mul (S.zc c2) (S.mono σ 0 m)) P))
      (S.add (S.mul (S.zc (c1 + c2)) (S.mono σ 0 m)) P) :=
  S.trans (S.symm (S.add_assoc _ _ _)) (S.resp_l P (S.trans (S.symm (S.add_mul _ _ _))
    (S.mresp_l _ (S.symm (S.zc_add _ _)))))

theorem zterm {c : Z} (h : Z.Eqv c 0) (σ : Nat → α) (m : Vec) (P : α) :
    S.eqv (S.add (S.mul (S.zc c) (S.mono σ 0 m)) P) P :=
  S.trans (S.resp_l P (S.trans (S.mresp_l _ (S.trans (S.zc_resp h) S.zc_zero)) (S.zero_mul _))) (S.zero_add P)

theorem evalP_ins (σ : Nat → α) (t : Vec × Z) :
    ∀ P : PR.ZPoly, S.eqv (S.evalP σ (PR.ins t P)) (S.add (S.tm σ t) (S.evalP σ P))
  | [] => S.refl _
  | s :: P => by
    show S.eqv (S.evalP σ (match vbeq t.1 s.1 with
      | true =>
        match PR.isZero (PR.cn (t.2 + s.2)) with
        | true => P
        | false => (s.1, PR.cn (t.2 + s.2)) :: P
      | false =>
        match vlt t.1 s.1 with
        | true => t :: s :: P
        | false => s :: PR.ins t P)) _
    cases h : vbeq t.1 s.1 with
    | true =>
      have e := vbeq_eq h
      show S.eqv (S.evalP σ (match PR.isZero (PR.cn (t.2 + s.2)) with
        | true => P
        | false => (s.1, PR.cn (t.2 + s.2)) :: P))
        (S.add (S.mul (S.zc t.2) (S.mono σ 0 t.1)) (S.add (S.mul (S.zc s.2) (S.mono σ 0 s.1)) (S.evalP σ P)))
      rw [e]
      cases hz : PR.isZero (PR.cn (t.2 + s.2)) with
      | true =>
        have z := Z.eqv_trans (Z.eqv_symm (PR.cn_eqv _)) (PR.eqv_zero_of_isZero hz)
        exact S.symm (S.trans (S.merge σ _ _ _ _) (S.zterm z σ _ _))
      | false =>
        show S.eqv (S.add (S.mul (S.zc (PR.cn (t.2 + s.2))) (S.mono σ 0 s.1)) (S.evalP σ P)) _
        exact S.trans (S.resp_l _ (S.mresp_l _ (S.zc_resp (PR.cn_eqv _)))) (S.symm (S.merge σ _ _ _ _))
    | false =>
      show S.eqv (S.evalP σ (match vlt t.1 s.1 with
        | true => t :: s :: P
        | false => s :: PR.ins t P)) _
      cases vlt t.1 s.1 with
      | true => exact S.refl _
      | false =>
        show S.eqv (S.add (S.tm σ s) (S.evalP σ (PR.ins t P))) (S.add (S.tm σ t) (S.add (S.tm σ s) (S.evalP σ P)))
        exact S.trans (S.resp_r _ (evalP_ins σ t P)) (S.add_left_comm _ _ _)

theorem evalP_insZ (σ : Nat → α) (t : Vec × Z) (P : PR.ZPoly) :
    S.eqv (S.evalP σ (PR.insZ t P)) (S.add (S.tm σ t) (S.evalP σ P)) := by
  unfold PR.insZ
  cases hz : PR.isZero (PR.cn t.2) with
  | true =>
    have z := Z.eqv_trans (Z.eqv_symm (PR.cn_eqv _)) (PR.eqv_zero_of_isZero hz)
    exact S.symm (S.zterm z σ _ _)
  | false =>
    exact S.trans (S.evalP_ins σ _ P) (S.resp_l _ (S.mresp_l _ (S.zc_resp (PR.cn_eqv _))))

theorem evalP_padd (σ : Nat → α) : ∀ P Q : PR.ZPoly,
    S.eqv (S.evalP σ (PR.padd P Q)) (S.add (S.evalP σ P) (S.evalP σ Q))
  | [], Q => S.symm (S.zero_add _)
  | t :: P, Q => S.trans (S.evalP_insZ σ t _) (S.trans (S.resp_r _ (evalP_padd σ P Q))
      (S.symm (S.add_assoc _ _ _)))

theorem evalP_pneg (σ : Nat → α) : ∀ P : PR.ZPoly, S.eqv (S.evalP σ (PR.pneg P)) (S.neg (S.evalP σ P))
  | [] => S.symm S.neg_zero
  | t :: P => by
    show S.eqv (S.add (S.mul (S.zc (-t.2)) (S.mono σ 0 t.1)) (S.evalP σ (PR.pneg P)))
      (S.neg (S.add (S.mul (S.zc t.2) (S.mono σ 0 t.1)) (S.evalP σ P)))
    exact S.trans (S.add_resp (S.trans (S.mresp_l _ (S.zc_neg _)) (S.neg_mul _ _)) (evalP_pneg σ P))
      (S.symm (S.neg_add _ _))

theorem evalP_pmulT (σ : Nat → α) (t : Vec × Z) :
    ∀ P : PR.ZPoly, S.eqv (S.evalP σ (PR.pmulT t P)) (S.mul (S.tm σ t) (S.evalP σ P))
  | [] => S.symm (S.mul_zero _)
  | s :: P => by
    show S.eqv (S.evalP σ (PR.insZ (vmul t.1 s.1, t.2 * s.2) (PR.pmulT t P)))
      (S.mul (S.tm σ t) (S.add (S.tm σ s) (S.evalP σ P)))
    refine S.trans (S.evalP_insZ σ _ _) (S.trans ?_ (S.symm (S.mul_add _ _ _)))
    show S.eqv (S.add (S.mul (S.zc (t.2 * s.2)) (S.mono σ 0 (vmul t.1 s.1))) (S.evalP σ (PR.pmulT t P)))
      (S.add (S.mul (S.mul (S.zc t.2) (S.mono σ 0 t.1)) (S.mul (S.zc s.2) (S.mono σ 0 s.1)))
        (S.mul (S.tm σ t) (S.evalP σ P)))
    exact S.add_resp (S.trans (S.mul_resp (S.zc_mul _ _) (S.mono_mul σ 0 _ _)) (S.mul4 _ _ _ _))
      (evalP_pmulT σ t P)

theorem evalP_pmul (σ : Nat → α) : ∀ P Q : PR.ZPoly,
    S.eqv (S.evalP σ (PR.pmul P Q)) (S.mul (S.evalP σ P) (S.evalP σ Q))
  | [], Q => S.symm (S.zero_mul _)
  | t :: P, Q => S.trans (S.evalP_padd σ _ _) (S.trans (S.add_resp (S.evalP_pmulT σ t Q) (evalP_pmul σ P Q))
      (S.symm (S.add_mul _ _ _)))

/-- Evaluation of an integer polynomial expression in `S`. -/
def evalE (σ : Nat → α) : ZE → α
  | .var i => σ i
  | .const k => S.nc k
  | .add a b => S.add (evalE σ a) (evalE σ b)
  | .mul a b => S.mul (evalE σ a) (evalE σ b)
  | .neg a => S.neg (evalE σ a)
  | .sub a b => S.sub (evalE σ a) (evalE σ b)

theorem evalP_znf (σ : Nat → α) : ∀ e : ZE, S.eqv (S.evalP σ (PR.znf e)) (S.evalE σ e)
  | .var i => by
    show S.eqv (S.add (S.mul (S.zc 1) (S.mono σ 0 (single i 1))) S.zero) (σ i)
    have h := S.mono_single σ i 0
    rw [Nat.zero_add] at h
    exact S.trans (S.add_zero _) (S.trans (S.mresp_l _ S.zc_one) (S.trans (S.one_mul _) h))
  | .const k => by
    refine S.trans (S.evalP_insZ σ _ _) ?_
    show S.eqv (S.add (S.mul (S.zc (Z.ofNat k)) S.one) S.zero) (S.nc k)
    exact S.trans (S.add_zero _) (S.trans (S.mul_one _) (S.zc_ofNat k))
  | .add a b => S.trans (S.evalP_padd σ _ _) (S.add_resp (evalP_znf σ a) (evalP_znf σ b))
  | .mul a b => S.trans (S.evalP_pmul σ _ _) (S.mul_resp (evalP_znf σ a) (evalP_znf σ b))
  | .neg a => S.trans (S.evalP_pneg σ _) (S.neg_resp (evalP_znf σ a))
  | .sub a b => S.trans (S.evalP_padd σ _ _) (S.add_resp (evalP_znf σ a)
      (S.trans (S.evalP_pneg σ _) (S.neg_resp (evalP_znf σ b))))

/-- **`cring`'s certificate**: equal normal forms give equal values in every commutative ring. -/
theorem cring_sound (e1 e2 : ZE) (h : PR.zpbeq (PR.znf e1) (PR.znf e2) = true) (σ : Nat → α) :
    S.eqv (S.evalE σ e1) (S.evalE σ e2) :=
  S.trans (S.symm (S.evalP_znf σ e1)) (PR.zpbeq_eq h ▸ S.evalP_znf σ e2)

/-- Variables from a list (`0` past the end). -/
def env : List α → Nat → α
  | [], _ => S.zero
  | a :: _, 0 => a
  | _ :: l, i + 1 => env l i

end CR

/-! ## The tactic -/

section Meta
open Lean Meta Elab Tactic

/-- Reify a term of a `CR`: `S.add`, `S.mul`, `S.neg`, `S.sub`, `S.zero`, `S.one`, `S.nc k` (literal `k`), atoms. -/
partial def reifyCR (S : Expr) (e : Expr) : StateT (Array Expr) MetaM (Expr × ZE) := do
  let e ← instantiateMVars e
  match e.getAppFnArgs with
  | (``CR.add, #[_, s, a, b]) => if s == S then bin ``ZE.add .add a b else atom e
  | (``CR.mul, #[_, s, a, b]) => if s == S then bin ``ZE.mul .mul a b else atom e
  | (``CR.sub, #[_, s, a, b]) => if s == S then bin ``ZE.sub .sub a b else atom e
  | (``CR.neg, #[_, s, a]) =>
    if s == S then
      let (x, v) ← reifyCR S a
      return (mkApp (mkConst ``ZE.neg) x, .neg v)
    else atom e
  | (``CR.zero, #[_, s]) => if s == S then return (mkApp (mkConst ``ZE.const) (mkRawNatLit 0), .const 0) else atom e
  | (``CR.one, #[_, s]) => if s == S then return (mkApp (mkConst ``ZE.const) (mkRawNatLit 1), .const 1) else atom e
  | (``CR.nc, #[_, s, k]) =>
    match PR.natLit? k with
    | some n => if s == S then return (mkApp (mkConst ``ZE.const) (mkRawNatLit n), .const n) else atom e
    | none => atom e
  | _ => atom e
where
  bin (c : Name) (f : ZE → ZE → ZE) (a b : Expr) : StateT (Array Expr) MetaM (Expr × ZE) := do
    let (x, v) ← reifyCR S a
    let (y, w) ← reifyCR S b
    return (mkApp2 (mkConst c) x y, f v w)
  atom (e : Expr) : StateT (Array Expr) MetaM (Expr × ZE) := do
    let atoms ← get
    for h : i in [0:atoms.size] do
      if atoms[i] == e || (← withReducible (withNewMCtxDepth (isDefEq atoms[i] e))) then
        return (mkApp (mkConst ``ZE.var) (mkRawNatLit i), .var i)
    set (atoms.push e)
    return (mkApp (mkConst ``ZE.var) (mkRawNatLit atoms.size), .var atoms.size)

/-- **`cring`**: close `S.eqv lhs rhs` for a commutative ring `S : CR α` by integer normal forms, with no axioms. -/
elab "cring" : tactic => withMainContext do
  let goal ← getMainGoal
  let t ← instantiateMVars (← goal.getType)
  let (α, S, lhs, rhs) ← match t.getAppFnArgs with
    | (``CR.eqv, #[α, S, l, r]) => pure (α, S, l, r)
    | _ => throwError "cring: goal is not `S.eqv _ _`"
  let (((e1, v1), (e2, v2)), atoms) ← (do
      let a ← reifyCR S lhs
      let b ← reifyCR S rhs
      return (a, b) : StateT (Array Expr) MetaM ((Expr × ZE) × (Expr × ZE))).run #[]
  unless PR.zpbeq (PR.znf v1) (PR.znf v2) do
    throwError "cring: not a ring identity (the normal forms differ)"
  let σ := mkApp3 (mkConst ``CR.env) α S (← mkListLit α atoms.toList)
  let pf := mkAppN (mkConst ``CR.cring_sound) #[α, S, e1, e2, ← mkEqRefl (mkConst ``Bool.true), σ]
  unless ← isDefEq (← inferType pf) t do
    throwError "cring: the reified identity does not match the goal"
  goal.assign pf

end Meta

/-! ## A test -/

theorem CR.cring_test {α : Type} (S : CR α) (a b c : α) :
    S.eqv (S.mul (S.sub a b) (S.add a b)) (S.add (S.mul a a) (S.neg (S.mul b (S.mul b (S.one))))) := by cring

theorem CR.cring_test2 {α : Type} (S : CR α) (a b : α) :
    S.eqv (S.mul (S.nc 2) (S.mul a (S.add b S.zero))) (S.add (S.mul b a) (S.sub (S.mul a b) S.zero)) := by cring

end TDLean.PureReal
