/-
  TDLean.PureReal.CFactor308 -- **H170: the factor theorem and the factorisation of polynomials, with no axioms at
  all** (the parts of `TDLean.Constructive.CxFactor` the height-308 chain uses): synthetic division `pquo p z` with
  `p(x) = p(z) + (x − z) q(x)` (`C.pquo_eval`), one shorter than `p` and with the same leading coefficient
  (`C.pquo_length`, `C.pquo_lead`); **the factor theorem** `p(z) = 0 ⇒ p(x) = (x − z) q(x)` (`C.factor_thm`);
  **factorisation** of a monic polynomial of degree `n` as `Π_{j<n} (x − zⱼ)`, the `n` roots computed by the
  fundamental theorem of algebra (`C.pfactor`), each a root (`C.pfactor_root`). Length facts by `Nat.noConfusion`
  and `Nat.succ.inj` instead of `omega`.

  Guards: `TDLean/Audit/PureRealWave210.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CFTA2308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def fc0L : CE := .ofQ 0
def fc0R : CE := .add (.ofQ 0) (.mul (.add (.var 0) (.neg (.var 1))) (.ofQ 0))
theorem fc0 (x z : C) : Eqv (ofR (R.ofQ 0)) (ofR (R.ofQ 0) + (x + -z) * ofR (R.ofQ 0)) := by
  have e : Eqv (fc0L.toC [x, z]) (fc0R.toC [x, z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fc1L : CE := .add (.var 0) (.mul (.var 1) (.ofQ 0))
def fc1R : CE := .add (.add (.var 0) (.mul (.var 2) (.ofQ 0))) (.mul (.add (.var 1) (.neg (.var 2))) (.ofQ 0))
theorem fc1 (a x z : C) : Eqv (a + x * ofR (R.ofQ 0)) ((a + z * ofR (R.ofQ 0)) + (x + -z) * ofR (R.ofQ 0)) := by
  have e : Eqv (fc1L.toC [a, x, z]) (fc1R.toC [a, x, z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fc2L : CE := .add (.var 0) (.mul (.var 1) (.add (.var 3) (.mul (.add (.var 1) (.neg (.var 2))) (.var 4))))
def fc2R : CE := .add (.add (.var 0) (.mul (.var 2) (.var 3))) (.mul (.add (.var 1) (.neg (.var 2))) (.add (.var 3) (.mul (.var 1) (.var 4))))
theorem fc2 (a x z V Q : C) : Eqv (a + x * (V + (x + -z) * Q)) ((a + z * V) + (x + -z) * (V + x * Q)) := by
  have e : Eqv (fc2L.toC [a, x, z, V, Q]) (fc2R.toC [a, x, z, V, Q]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fc3L : CE := .add (.var 0) (.mul (.var 1) (.ofQ 0))
theorem fc3 (b z : C) : Eqv (b + z * ofR (R.ofQ 0)) b := by
  have e : Eqv (fc3L.toC [b, z]) ((CE.var 0).toC [b, z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fc5L : CE := .mul (.ofQ 0) (.var 0)
theorem fc5 (P : C) : Eqv (ofR (R.ofQ 0) * P) (ofR (R.ofQ 0)) := by
  have e : Eqv (fc5L.toC [P]) ((CE.ofQ 0).toC [P]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fc6L : CE := .mul (.var 0) (.ofQ 0)
theorem fc6 (x : C) : Eqv (x * ofR (R.ofQ 0)) (ofR (R.ofQ 0)) := by
  have e : Eqv (fc6L.toC [x]) ((CE.ofQ 0).toC [x]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-! ## Synthetic division -/

/-- **Synthetic division** by `x − z`: the quotient's coefficients are the Horner values of the tails. -/
def pquo : List C → C → List C
  | [], _ => []
  | [_], _ => []
  | _ :: b :: P, z => peval (b :: P) z :: pquo (b :: P) z

/-- `p(x) = p(z) + (x − z) · q(x)`. -/
theorem pquo_eval (z x : C) : ∀ p : List C, Eqv (peval p x) (peval p z + (x + -z) * peval (pquo p z) x)
  | [] => fc0 x z
  | [a] => fc1 a x z
  | a :: b :: P => by
    have ih := pquo_eval z x (b :: P)
    show Eqv (a + x * peval (b :: P) x)
      ((a + z * peval (b :: P) z) + (x + -z) * (peval (b :: P) z + x * peval (pquo (b :: P) z) x))
    exact eqv_trans (add_respects (eqv_refl a) (mul_respects (eqv_refl x) ih)) (fc2 _ _ _ _ _)

theorem pquo_length (z : C) : ∀ p : List C, (pquo p z).length = p.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: P => congrArg Nat.succ (pquo_length z (b :: P))

/-- The quotient keeps the leading coefficient. -/
theorem pquo_lead (z : C) : ∀ (p : List C) (m : Nat), p.length = m + 2 → Eqv (pcoef (pquo p z) m) (pcoef p (m + 1))
  | [], _, h => Nat.noConfusion h
  | [_], _, h => Nat.noConfusion (Nat.succ.inj h)
  | [_, b], 0, _ => fc3 b z
  | _ :: _ :: _ :: _, 0, h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))
  | _ :: b :: P, m + 1, h => pquo_lead z (b :: P) m (Nat.succ.inj h)

/-- **The factor theorem.** -/
theorem factor_thm {p : List C} {z : C} (hz : Eqv (peval p z) (ofR (R.ofQ 0))) (x : C) :
    Eqv (peval p x) ((x + -z) * peval (pquo p z) x) :=
  eqv_trans (pquo_eval z x p) (eqv_trans (add_respects hz (eqv_refl _)) (pi1 _))

/-! ## Factorisation -/

/-- `Π (x − zⱼ)`. -/
def prodLin : List C → C → C
  | [], _ => ofR (R.ofQ 1)
  | z :: zs, x => (x + -z) * prodLin zs x

/-- **Factorisation into linear factors**: a monic polynomial of degree `n` is `Π_{j<n} (x − zⱼ)`. -/
def pfactor : (n : Nat) → (p : List C) → p.length = n + 1 → Eqv (pcoef p n) (ofR (R.ofQ 1)) →
    {zs : List C // zs.length = n ∧ ∀ x, Eqv (peval p x) (prodLin zs x)}
  | 0, [a], _, hl => ⟨[], rfl, fun x => eqv_trans (fc3 a x) hl⟩
  | 0, [], h, _ => Nat.noConfusion h
  | 0, _ :: _ :: _, h, _ => Nat.noConfusion (Nat.succ.inj h)
  | m + 1, p, hlen, hlead =>
    let r := fta (p := p) (n := m + 1) (Nat.succ_pos m) hlen hlead
    have hq : (pquo p r.1).length = m + 1 := by rw [pquo_length, hlen]; rfl
    have hql : Eqv (pcoef (pquo p r.1) m) (ofR (R.ofQ 1)) :=
      eqv_trans (pquo_lead r.1 p m hlen) hlead
    let f := pfactor m (pquo p r.1) hq hql
    ⟨r.1 :: f.1, congrArg Nat.succ f.2.1, fun x =>
      eqv_trans (factor_thm r.2 x) (mul_respects (eqv_refl _) (f.2.2 x))⟩

/-- Each `zⱼ` is a zero of the product. -/
theorem prodLin_mem : ∀ (zs : List C) (z : C), z ∈ zs → Eqv (prodLin zs z) (ofR (R.ofQ 0))
  | [], _, h => nomatch h
  | _ :: zs, z, .head _ => eqv_trans (mul_respects (sub_self_zero z) (eqv_refl _)) (fc5 _)
  | w :: zs, z, .tail _ h => eqv_trans (mul_respects (eqv_refl (z + -w)) (prodLin_mem zs z h)) (fc6 _)

/-- **The computed factors are roots.** -/
theorem pfactor_root {n : Nat} {p : List C} (hlen : p.length = n + 1) (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    {z : C} (hz : z ∈ (pfactor n p hlen hlead).1) : Eqv (peval p z) (ofR (R.ofQ 0)) :=
  eqv_trans ((pfactor n p hlen hlead).2.2 z) (prodLin_mem _ z hz)

end C

end TDLean.PureReal
