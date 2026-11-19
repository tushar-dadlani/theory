/-
  TDLean.PureReal.PPoly -- **H484: polynomials over a setoid commutative ring form a setoid commutative ring, and
  evaluation is a ring map, with no axioms at all** (move 12).

  For `S : CR α` a polynomial is a list of coefficients, lowest degree first; `CR.coeff` reads the `n`-th one
  (`0` past the end) and `CR.PE` is coefficientwise equality (trailing zeros do not matter).
  * `padd`, `pneg`, `smul` (scalar), `pmul` (`(a :: p)·q = a·q + X·(p·q)`), with coefficient formulas for the
    linear operations and the ring laws for `pmul` proved by induction;
  * **`CR.polyCR S : CR (List α)`**, so `cring` works for polynomials too;
  * `CR.pX`, `CR.pC`; **`CR.peval`** (Horner) respects `PE` and is a ring map (`peval_padd`, `peval_pmul`, …).

  Guards: `TDLean/Audit/PureRealWave584.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PCRing

set_option autoImplicit false

namespace TDLean.PureReal

namespace CR

variable {α : Type} (S : CR α)

/-- The `n`-th coefficient (`0` past the end). -/
def coeff : List α → Nat → α
  | [], _ => S.zero
  | a :: _, 0 => a
  | _ :: p, n + 1 => coeff p n

/-- **Equality of polynomials**: coefficientwise. -/
def PE (p q : List α) : Prop := ∀ n, S.eqv (S.coeff p n) (S.coeff q n)

theorem pe_refl (p : List α) : S.PE p p := fun _ => S.refl _
theorem pe_symm {p q : List α} (h : S.PE p q) : S.PE q p := fun n => S.symm (h n)
theorem pe_trans {p q r : List α} (h1 : S.PE p q) (h2 : S.PE q r) : S.PE p r := fun n => S.trans (h1 n) (h2 n)

theorem pe_cons {a b : α} {p q : List α} (h1 : S.eqv a b) (h2 : S.PE p q) : S.PE (a :: p) (b :: q)
  | 0 => h1
  | n + 1 => h2 n

theorem pe_head {a b : α} {p q : List α} (h : S.PE (a :: p) (b :: q)) : S.eqv a b := h 0
theorem pe_tail {a b : α} {p q : List α} (h : S.PE (a :: p) (b :: q)) : S.PE p q := fun n => h (n + 1)
theorem pe_nil_head {b : α} {q : List α} (h : S.PE [] (b :: q)) : S.eqv S.zero b := h 0
theorem pe_nil_tail {b : α} {q : List α} (h : S.PE [] (b :: q)) : S.PE [] q := fun n => h (n + 1)
theorem pe_nil_cons {b : α} {q : List α} (h1 : S.eqv b S.zero) (h2 : S.PE q []) : S.PE (b :: q) []
  | 0 => h1
  | n + 1 => h2 n

/-! ## Linear operations -/

def padd : List α → List α → List α
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => S.add a b :: padd p q

def pneg (p : List α) : List α := p.map S.neg

def smul (c : α) (p : List α) : List α := p.map (S.mul c)

/-- `X · s`. -/
def xsh (s : List α) : List α := S.zero :: s

theorem coeff_padd : ∀ (p q : List α) (n : Nat), S.eqv (S.coeff (S.padd p q) n) (S.add (S.coeff p n) (S.coeff q n))
  | [], _, _ => S.symm (S.zero_add _)
  | _ :: _, [], _ => S.symm (S.add_zero _)
  | _ :: _, _ :: _, 0 => S.refl _
  | _ :: p, _ :: q, n + 1 => coeff_padd p q n

theorem coeff_pneg : ∀ (p : List α) (n : Nat), S.eqv (S.coeff (S.pneg p) n) (S.neg (S.coeff p n))
  | [], _ => S.symm S.neg_zero
  | _ :: _, 0 => S.refl _
  | _ :: p, n + 1 => coeff_pneg p n

theorem coeff_smul (c : α) : ∀ (p : List α) (n : Nat), S.eqv (S.coeff (S.smul c p) n) (S.mul c (S.coeff p n))
  | [], _ => S.symm (S.mul_zero _)
  | _ :: _, 0 => S.refl _
  | _ :: p, n + 1 => coeff_smul c p n

theorem coeff_xsh_zero (s : List α) : S.coeff (S.xsh s) 0 = S.zero := rfl
theorem coeff_xsh_succ (s : List α) (n : Nat) : S.coeff (S.xsh s) (n + 1) = S.coeff s n := rfl

theorem padd_resp {p p' q q' : List α} (h1 : S.PE p p') (h2 : S.PE q q') : S.PE (S.padd p q) (S.padd p' q') :=
  fun n => S.trans (S.coeff_padd _ _ n) (S.trans (S.add_resp (h1 n) (h2 n)) (S.symm (S.coeff_padd _ _ n)))

theorem pneg_resp {p p' : List α} (h : S.PE p p') : S.PE (S.pneg p) (S.pneg p') :=
  fun n => S.trans (S.coeff_pneg _ n) (S.trans (S.neg_resp (h n)) (S.symm (S.coeff_pneg _ n)))

theorem smul_resp {c c' : α} {p p' : List α} (hc : S.eqv c c') (h : S.PE p p') : S.PE (S.smul c p) (S.smul c' p') :=
  fun n => S.trans (S.coeff_smul _ _ n) (S.trans (S.mul_resp hc (h n)) (S.symm (S.coeff_smul _ _ n)))

theorem xsh_resp {s s' : List α} (h : S.PE s s') : S.PE (S.xsh s) (S.xsh s') := S.pe_cons (S.refl _) h

theorem padd_assoc (p q r : List α) : S.PE (S.padd (S.padd p q) r) (S.padd p (S.padd q r)) := fun n =>
  S.trans (S.coeff_padd _ _ n) (S.trans (S.resp_l _ (S.coeff_padd _ _ n)) (S.trans (S.add_assoc _ _ _)
    (S.symm (S.trans (S.coeff_padd _ _ n) (S.resp_r _ (S.coeff_padd _ _ n))))))

theorem padd_comm (p q : List α) : S.PE (S.padd p q) (S.padd q p) := fun n =>
  S.trans (S.coeff_padd _ _ n) (S.trans (S.add_comm _ _) (S.symm (S.coeff_padd _ _ n)))

theorem padd_neg (p : List α) : S.PE (S.padd p (S.pneg p)) [] := fun n =>
  S.trans (S.coeff_padd _ _ n) (S.trans (S.resp_r _ (S.coeff_pneg _ n)) (S.add_neg _))

theorem padd_nil_r (p : List α) : S.PE (S.padd p []) p := fun n =>
  S.trans (S.coeff_padd _ _ n) (S.add_zero _)

theorem padd_left_comm (p q r : List α) : S.PE (S.padd p (S.padd q r)) (S.padd q (S.padd p r)) := fun n =>
  S.trans (S.coeff_padd _ _ n) (S.trans (S.resp_r _ (S.coeff_padd _ _ n)) (S.trans (S.add_left_comm _ _ _)
    (S.symm (S.trans (S.coeff_padd _ _ n) (S.resp_r _ (S.coeff_padd _ _ n))))))

theorem padd4 (p q r s : List α) :
    S.PE (S.padd (S.padd p q) (S.padd r s)) (S.padd (S.padd p r) (S.padd q s)) := fun n =>
  S.trans (S.coeff_padd _ _ n) (S.trans (S.add_resp (S.coeff_padd _ _ n) (S.coeff_padd _ _ n))
    (S.trans (S.add4 _ _ _ _) (S.symm (S.trans (S.coeff_padd _ _ n)
      (S.add_resp (S.coeff_padd _ _ n) (S.coeff_padd _ _ n))))))

theorem smul_padd (c : α) (p q : List α) : S.PE (S.smul c (S.padd p q)) (S.padd (S.smul c p) (S.smul c q)) :=
  fun n => S.trans (S.coeff_smul _ _ n) (S.trans (S.mresp_r _ (S.coeff_padd _ _ n)) (S.trans (S.mul_add _ _ _)
    (S.symm (S.trans (S.coeff_padd _ _ n) (S.add_resp (S.coeff_smul _ _ n) (S.coeff_smul _ _ n))))))

theorem add_smul (a b : α) (q : List α) : S.PE (S.smul (S.add a b) q) (S.padd (S.smul a q) (S.smul b q)) :=
  fun n => S.trans (S.coeff_smul _ _ n) (S.trans (S.add_mul _ _ _)
    (S.symm (S.trans (S.coeff_padd _ _ n) (S.add_resp (S.coeff_smul _ _ n) (S.coeff_smul _ _ n)))))

theorem smul_smul (a b : α) (q : List α) : S.PE (S.smul a (S.smul b q)) (S.smul (S.mul a b) q) :=
  fun n => S.trans (S.coeff_smul _ _ n) (S.trans (S.mresp_r _ (S.coeff_smul _ _ n))
    (S.trans (S.symm (S.mul_assoc _ _ _)) (S.symm (S.coeff_smul _ _ n))))

theorem smul_zero_c (q : List α) : S.PE (S.smul S.zero q) [] := fun n =>
  S.trans (S.coeff_smul _ _ n) (S.zero_mul _)

theorem smul_one (q : List α) : S.PE (S.smul S.one q) q := fun n =>
  S.trans (S.coeff_smul _ _ n) (S.one_mul _)

theorem smul_of_nil {q : List α} (c : α) (h : S.PE q []) : S.PE (S.smul c q) [] := fun n =>
  S.trans (S.coeff_smul _ _ n) (S.trans (S.mresp_r _ (h n)) (S.mul_zero _))

theorem xsh_padd (p q : List α) : S.PE (S.xsh (S.padd p q)) (S.padd (S.xsh p) (S.xsh q))
  | 0 => S.symm (S.zero_add _)
  | _ + 1 => S.refl _

theorem smul_xsh (c : α) (s : List α) : S.PE (S.smul c (S.xsh s)) (S.xsh (S.smul c s))
  | 0 => S.mul_zero _
  | _ + 1 => S.refl _

theorem xsh_nil : S.PE (S.xsh []) [] := S.pe_nil_cons (S.refl _) (S.pe_refl _)

theorem xsh_of_nil {s : List α} (h : S.PE s []) : S.PE (S.xsh s) [] := S.pe_nil_cons (S.refl _) h

/-- `(x :: A) + X·B = x :: (A + B)`. -/
theorem cons_padd_xsh (x : α) (A B : List α) : S.PE (S.padd (x :: A) (S.xsh B)) (x :: S.padd A B)
  | 0 => S.add_zero _
  | _ + 1 => S.refl _

/-! ## Multiplication -/

def pmul : List α → List α → List α
  | [], _ => []
  | a :: p, q => S.padd (S.smul a q) (S.xsh (pmul p q))

theorem pmul_nil_r : ∀ p : List α, S.PE (S.pmul p []) []
  | [] => S.pe_refl _
  | _ :: p => S.xsh_of_nil (pmul_nil_r p)

theorem pmul_zero_l (q : List α) : ∀ {p : List α}, S.PE p [] → S.PE (S.pmul p q) []
  | [], _ => S.pe_refl _
  | _ :: p, h => S.pe_trans (S.padd_resp (S.pe_trans (S.smul_resp (h 0) (S.pe_refl q)) (S.smul_zero_c q))
      (S.xsh_of_nil (pmul_zero_l q (p := p) (fun n => h (n + 1))))) (S.pe_refl _)

theorem pmul_resp_l (q : List α) : ∀ {p p' : List α}, S.PE p p' → S.PE (S.pmul p q) (S.pmul p' q)
  | [], _, h => S.pe_symm (S.pmul_zero_l q (S.pe_symm h))
  | _ :: _, [], h => S.pmul_zero_l q h
  | _ :: p, _ :: p', h => S.padd_resp (S.smul_resp (S.pe_head h) (S.pe_refl q))
      (S.xsh_resp (pmul_resp_l q (S.pe_tail h)))

theorem pmul_resp_r {q q' : List α} (h : S.PE q q') : ∀ p : List α, S.PE (S.pmul p q) (S.pmul p q')
  | [] => S.pe_refl _
  | _ :: p => S.padd_resp (S.smul_resp (S.refl _) h) (S.xsh_resp (pmul_resp_r h p))

theorem pmul_resp {p p' q q' : List α} (h1 : S.PE p p') (h2 : S.PE q q') : S.PE (S.pmul p q) (S.pmul p' q') :=
  S.pe_trans (S.pmul_resp_l q h1) (S.pmul_resp_r h2 p')

theorem pmul_padd_r (q r : List α) : ∀ p : List α, S.PE (S.pmul p (S.padd q r)) (S.padd (S.pmul p q) (S.pmul p r))
  | [] => S.pe_refl _
  | a :: p => S.pe_trans (S.padd_resp (S.smul_padd a q r) (S.pe_trans (S.xsh_resp (pmul_padd_r q r p))
      (S.xsh_padd _ _))) (S.padd4 _ _ _ _)

theorem pmul_padd_l (r : List α) : ∀ p q : List α, S.PE (S.pmul (S.padd p q) r) (S.padd (S.pmul p r) (S.pmul q r))
  | [], _ => S.pe_refl _
  | _ :: _, [] => S.pe_symm (S.padd_nil_r _)
  | a :: p, b :: q => S.pe_trans (S.padd_resp (S.add_smul a b r) (S.pe_trans (S.xsh_resp (pmul_padd_l r p q))
      (S.xsh_padd _ _))) (S.padd4 _ _ _ _)

theorem pmul_smul_l (c : α) (q : List α) : ∀ p : List α, S.PE (S.pmul (S.smul c p) q) (S.smul c (S.pmul p q))
  | [] => S.pe_refl _
  | a :: p => S.pe_trans (S.padd_resp (S.pe_symm (S.smul_smul c a q))
      (S.pe_trans (S.xsh_resp (pmul_smul_l c q p)) (S.pe_symm (S.smul_xsh c _)))) (S.pe_symm (S.smul_padd _ _ _))

theorem pmul_xsh_l (s q : List α) : S.PE (S.pmul (S.xsh s) q) (S.xsh (S.pmul s q)) :=
  S.pe_trans (S.padd_resp (S.smul_zero_c q) (S.pe_refl _)) (S.pe_refl _)

theorem pmul_assoc (q r : List α) : ∀ p : List α, S.PE (S.pmul (S.pmul p q) r) (S.pmul p (S.pmul q r))
  | [] => S.pe_refl _
  | a :: p => S.pe_trans (S.pmul_padd_l r _ _) (S.padd_resp (S.pmul_smul_l a r q)
      (S.pe_trans (S.pmul_xsh_l _ r) (S.xsh_resp (pmul_assoc q r p))))

theorem pmul_cons_r (b : α) (q : List α) : ∀ p : List α,
    S.PE (S.pmul p (b :: q)) (S.padd (S.smul b p) (S.xsh (S.pmul p q)))
  | [] => S.pe_symm (S.xsh_nil)
  | a :: p => by
    show S.PE (S.padd (S.mul a b :: S.smul a q) (S.xsh (S.pmul p (b :: q))))
      (S.padd (S.mul b a :: S.smul b p) (S.xsh (S.padd (S.smul a q) (S.xsh (S.pmul p q)))))
    refine S.pe_trans (S.padd_resp (S.pe_refl _) (S.xsh_resp (pmul_cons_r b q p))) ?_
    refine S.pe_trans (S.cons_padd_xsh _ _ _) (S.pe_symm (S.pe_trans (S.cons_padd_xsh _ _ _) ?_))
    exact S.pe_cons (S.mul_comm _ _) (S.padd_left_comm _ _ _)

theorem pmul_comm (q : List α) : ∀ p : List α, S.PE (S.pmul p q) (S.pmul q p)
  | [] => S.pe_symm (S.pmul_nil_r q)
  | a :: p => S.pe_trans (S.padd_resp (S.pe_refl _) (S.xsh_resp (pmul_comm q p))) (S.pe_symm (S.pmul_cons_r a p q))

theorem pmul_one (q : List α) : S.PE (S.pmul [S.one] q) q :=
  S.pe_trans (S.padd_resp (S.smul_one q) S.xsh_nil) (S.padd_nil_r q)

/-- **Polynomials over `S` form a commutative ring.** -/
def polyCR : CR (List α) where
  eqv := S.PE
  zero := []
  one := [S.one]
  add := S.padd
  mul := S.pmul
  neg := S.pneg
  refl := S.pe_refl
  symm := S.pe_symm
  trans := S.pe_trans
  add_resp := S.padd_resp
  mul_resp := S.pmul_resp
  neg_resp := S.pneg_resp
  add_assoc := S.padd_assoc
  add_comm := S.padd_comm
  zero_add := S.pe_refl
  add_neg := S.padd_neg
  mul_assoc := fun p q r => S.pmul_assoc q r p
  mul_comm := fun p q => S.pmul_comm q p
  one_mul := S.pmul_one
  mul_add := fun p q r => S.pmul_padd_r q r p

/-- The variable `X`. -/
def pX : List α := [S.zero, S.one]
/-- A constant. -/
def pC (c : α) : List α := [c]

/-! ## Evaluation -/

/-- **Evaluation at `x`** (Horner). -/
def peval (x : α) : List α → α
  | [] => S.zero
  | a :: p => S.add a (S.mul x (peval x p))

theorem peval_of_nil (x : α) : ∀ {p : List α}, S.PE p [] → S.eqv (S.peval x p) S.zero
  | [], _ => S.refl _
  | _ :: p, h => S.trans (S.add_resp (h 0) (S.trans (S.mresp_r x (peval_of_nil x (p := p) (fun n => h (n + 1))))
      (S.mul_zero x))) (S.zero_add _)

theorem peval_resp (x : α) : ∀ {p q : List α}, S.PE p q → S.eqv (S.peval x p) (S.peval x q)
  | [], _, h => S.symm (S.peval_of_nil x (S.pe_symm h))
  | _ :: _, [], h => S.peval_of_nil x h
  | _ :: _, _ :: _, h => S.add_resp (S.pe_head h) (S.mresp_r x (peval_resp x (S.pe_tail h)))

theorem peval_padd (x : α) : ∀ p q : List α, S.eqv (S.peval x (S.padd p q)) (S.add (S.peval x p) (S.peval x q))
  | [], _ => S.symm (S.zero_add _)
  | _ :: _, [] => S.symm (S.add_zero _)
  | a :: p, b :: q => by
    show S.eqv (S.add (S.add a b) (S.mul x (S.peval x (S.padd p q))))
      (S.add (S.add a (S.mul x (S.peval x p))) (S.add b (S.mul x (S.peval x q))))
    refine S.trans (S.resp_r _ (S.mresp_r x (peval_padd x p q))) ?_
    generalize S.peval x p = u
    generalize S.peval x q = w
    cring

theorem peval_smul (x c : α) : ∀ p : List α, S.eqv (S.peval x (S.smul c p)) (S.mul c (S.peval x p))
  | [] => S.symm (S.mul_zero _)
  | a :: p => by
    show S.eqv (S.add (S.mul c a) (S.mul x (S.peval x (S.smul c p)))) (S.mul c (S.add a (S.mul x (S.peval x p))))
    refine S.trans (S.resp_r _ (S.mresp_r x (peval_smul x c p))) ?_
    generalize S.peval x p = u
    cring

theorem peval_xsh (x : α) (s : List α) : S.eqv (S.peval x (S.xsh s)) (S.mul x (S.peval x s)) := S.zero_add _

theorem peval_pneg (x : α) : ∀ p : List α, S.eqv (S.peval x (S.pneg p)) (S.neg (S.peval x p))
  | [] => S.symm S.neg_zero
  | a :: p => by
    show S.eqv (S.add (S.neg a) (S.mul x (S.peval x (S.pneg p)))) (S.neg (S.add a (S.mul x (S.peval x p))))
    refine S.trans (S.resp_r _ (S.mresp_r x (peval_pneg x p))) ?_
    generalize S.peval x p = u
    cring

theorem peval_pmul (x : α) (q : List α) : ∀ p : List α,
    S.eqv (S.peval x (S.pmul p q)) (S.mul (S.peval x p) (S.peval x q))
  | [] => S.symm (S.zero_mul _)
  | a :: p => by
    refine S.trans (S.peval_padd x _ _) (S.trans (S.add_resp (S.peval_smul x a q)
      (S.trans (S.peval_xsh x _) (S.mresp_r x (peval_pmul x q p)))) ?_)
    show S.eqv _ (S.mul (S.add a (S.mul x (S.peval x p))) (S.peval x q))
    generalize S.peval x p = u
    generalize S.peval x q = w
    cring

theorem peval_pX (x : α) : S.eqv (S.peval x S.pX) x := by
  show S.eqv (S.add S.zero (S.mul x (S.add S.one (S.mul x S.zero)))) x
  cring

theorem peval_pC (x c : α) : S.eqv (S.peval x (CR.pC c)) c := by
  show S.eqv (S.add c (S.mul x S.zero)) c
  cring

end CR

end TDLean.PureReal
