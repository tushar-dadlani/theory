/-
  TDLean.Constructive.CxFactor -- **the factor theorem and the factorisation of polynomials**.

  * synthetic division `pquo p z` with `p(x) = p(z) + (x − z) q(x)` (`Cx.pquo_eval`), one shorter
    than `p` and with the same leading coefficient (`Cx.pquo_length`, `Cx.pquo_lead`);
  * **the factor theorem**: `p(z) = 0 ⇒ p(x) = (x − z) q(x)` (`Cx.factor_thm`);
  * **factorisation**: a monic polynomial of degree `n` is `Π_{j<n} (x − zⱼ)`, the `n` roots computed by
    the fundamental theorem of algebra (`Cx.pfactor`), each a root (`Cx.pfactor_root`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFTA2

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem fc0 (x z : Cx) : Eqv (ofR (R.ofQ 0)) (ofR (R.ofQ 0) + (x + -z) * ofR (R.ofQ 0)) :=
  ⟨RE.eqv [x.re, x.im, z.re, z.im]
    (e1 := (.const 0))
    (e2 := (.add (.const 0) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.const 0)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.const 0)))))) fun v => by qringc,
  RE.eqv [x.re, x.im, z.re, z.im]
    (e1 := (.const 0))
    (e2 := (.add (.const 0) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.const 0)) (.mul (.add (.var 1) (.neg (.var 3))) (.const 0))))) fun v => by qringc⟩

theorem fc1 (a x z : Cx) : Eqv (a + x * ofR (R.ofQ 0)) ((a + z * ofR (R.ofQ 0)) + (x + -z) * ofR (R.ofQ 0)) :=
  ⟨RE.eqv [a.re, a.im, x.re, x.im, z.re, z.im]
    (e1 := (.add (.var 0) (.add (.mul (.var 2) (.const 0)) (.neg (.mul (.var 3) (.const 0))))))
    (e2 := (.add (.add (.var 0) (.add (.mul (.var 4) (.const 0)) (.neg (.mul (.var 5) (.const 0))))) (.add (.mul (.add (.var 2) (.neg (.var 4))) (.const 0)) (.neg (.mul (.add (.var 3) (.neg (.var 5))) (.const 0)))))) fun v => by qringc,
  RE.eqv [a.re, a.im, x.re, x.im, z.re, z.im]
    (e1 := (.add (.var 1) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 0)))))
    (e2 := (.add (.add (.var 1) (.add (.mul (.var 4) (.const 0)) (.mul (.var 5) (.const 0)))) (.add (.mul (.add (.var 2) (.neg (.var 4))) (.const 0)) (.mul (.add (.var 3) (.neg (.var 5))) (.const 0))))) fun v => by qringc⟩

theorem fc2 (a x z V Q : Cx) : Eqv (a + x * (V + (x + -z) * Q)) ((a + z * V) + (x + -z) * (V + x * Q)) :=
  ⟨RE.eqv [a.re, a.im, x.re, x.im, V.re, V.im, z.re, z.im, Q.re, Q.im]
    (e1 := (.add (.var 0) (.add (.mul (.var 2) (.add (.var 4) (.add (.mul (.add (.var 2) (.neg (.var 6))) (.var 8)) (.neg (.mul (.add (.var 3) (.neg (.var 7))) (.var 9)))))) (.neg (.mul (.var 3) (.add (.var 5) (.add (.mul (.add (.var 2) (.neg (.var 6))) (.var 9)) (.mul (.add (.var 3) (.neg (.var 7))) (.var 8)))))))))
    (e2 := (.add (.add (.var 0) (.add (.mul (.var 6) (.var 4)) (.neg (.mul (.var 7) (.var 5))))) (.add (.mul (.add (.var 2) (.neg (.var 6))) (.add (.var 4) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9)))))) (.neg (.mul (.add (.var 3) (.neg (.var 7))) (.add (.var 5) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8))))))))) fun v => by qringc,
  RE.eqv [a.re, a.im, x.re, x.im, V.re, V.im, z.re, z.im, Q.re, Q.im]
    (e1 := (.add (.var 1) (.add (.mul (.var 2) (.add (.var 5) (.add (.mul (.add (.var 2) (.neg (.var 6))) (.var 9)) (.mul (.add (.var 3) (.neg (.var 7))) (.var 8))))) (.mul (.var 3) (.add (.var 4) (.add (.mul (.add (.var 2) (.neg (.var 6))) (.var 8)) (.neg (.mul (.add (.var 3) (.neg (.var 7))) (.var 9)))))))))
    (e2 := (.add (.add (.var 1) (.add (.mul (.var 6) (.var 5)) (.mul (.var 7) (.var 4)))) (.add (.mul (.add (.var 2) (.neg (.var 6))) (.add (.var 5) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8))))) (.mul (.add (.var 3) (.neg (.var 7))) (.add (.var 4) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))))))) fun v => by qringc⟩

theorem fc3 (b z : Cx) : Eqv (b + z * ofR (R.ofQ 0)) b :=
  ⟨RE.eqv [b.re, b.im, z.re, z.im]
    (e1 := (.add (.var 0) (.add (.mul (.var 2) (.const 0)) (.neg (.mul (.var 3) (.const 0))))))
    (e2 := (.var 0)) fun v => by qringc,
  RE.eqv [b.re, b.im, z.re, z.im]
    (e1 := (.add (.var 1) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 0)))))
    (e2 := (.var 1)) fun v => by qringc⟩

theorem fc5 (P : Cx) : Eqv (ofR (R.ofQ 0) * P) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [P.re, P.im]
    (e1 := (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
    (e2 := (.const 0)) fun v => by qringc,
  RE.eqv [P.re, P.im]
    (e1 := (.add (.mul (.const 0) (.var 1)) (.mul (.const 0) (.var 0))))
    (e2 := (.const 0)) fun v => by qringc⟩

theorem fc6 (x : Cx) : Eqv (x * ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [x.re, x.im]
    (e1 := (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0)))))
    (e2 := (.const 0)) fun v => by qringc,
  RE.eqv [x.re, x.im]
    (e1 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))))
    (e2 := (.const 0)) fun v => by qringc⟩

/-! ## Synthetic division -/

/-- **Synthetic division** by `x − z`: the quotient's coefficients are the Horner values of the tails. -/
def pquo : List Cx → Cx → List Cx
  | [], _ => []
  | [_], _ => []
  | _ :: b :: P, z => peval (b :: P) z :: pquo (b :: P) z

/-- `p(x) = p(z) + (x − z) · q(x)`. -/
theorem pquo_eval (z x : Cx) : ∀ p : List Cx, Eqv (peval p x) (peval p z + (x + -z) * peval (pquo p z) x)
  | [] => fc0 x z
  | [a] => fc1 a x z
  | a :: b :: P => by
    have ih := pquo_eval z x (b :: P)
    show Eqv (a + x * peval (b :: P) x)
      ((a + z * peval (b :: P) z) + (x + -z) * (peval (b :: P) z + x * peval (pquo (b :: P) z) x))
    exact eqv_trans (add_respects (eqv_refl a) (mul_respects (eqv_refl x) ih)) (fc2 _ _ _ _ _)

theorem pquo_length (z : Cx) : ∀ p : List Cx, (pquo p z).length = p.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: b :: P => by
    show (pquo (b :: P) z).length + 1 = P.length + 1 + 1 - 1
    rw [pquo_length z (b :: P)]; simp only [List.length_cons]; omega

/-- The quotient keeps the leading coefficient. -/
theorem pquo_lead (z : Cx) : ∀ (p : List Cx) (m : Nat), p.length = m + 2 → Eqv (pcoef (pquo p z) m) (pcoef p (m + 1))
  | [], _, h => absurd h (by simp only [List.length_nil]; omega)
  | [_], _, h => absurd h (by simp only [List.length_cons, List.length_nil]; omega)
  | [_, b], 0, _ => fc3 b z
  | _ :: _ :: _ :: _, 0, h => absurd h (by simp only [List.length_cons]; omega)
  | _ :: b :: P, m + 1, h => pquo_lead z (b :: P) m (by simp only [List.length_cons] at h ⊢; omega)

/-- **The factor theorem.** -/
theorem factor_thm {p : List Cx} {z : Cx} (hz : Eqv (peval p z) (ofR (R.ofQ 0))) (x : Cx) :
    Eqv (peval p x) ((x + -z) * peval (pquo p z) x) :=
  eqv_trans (pquo_eval z x p) (eqv_trans (add_respects hz (eqv_refl _)) (pi1 _))

/-! ## Factorisation -/

/-- `Π (x − zⱼ)`. -/
def prodLin : List Cx → Cx → Cx
  | [], _ => ofR (R.ofQ 1)
  | z :: zs, _x => (_x + -z) * prodLin zs _x

/-- **Factorisation into linear factors**: a monic polynomial of degree `n` is `Π_{j<n} (x − zⱼ)`. -/
def pfactor : (n : Nat) → (p : List Cx) → p.length = n + 1 → Eqv (pcoef p n) (ofR (R.ofQ 1)) →
    {zs : List Cx // zs.length = n ∧ ∀ x, Eqv (peval p x) (prodLin zs x)}
  | 0, [a], _, hl => ⟨[], rfl, fun x => eqv_trans (fc3 a x) hl⟩
  | 0, [], h, _ => absurd h (by simp only [List.length_nil]; omega)
  | 0, _ :: _ :: _, h, _ => absurd h (by simp only [List.length_cons]; omega)
  | m + 1, p, hlen, hlead =>
    let r := fta (p := p) (n := m + 1) (Nat.succ_pos m) hlen hlead
    have hq : (pquo p r.1).length = m + 1 := by rw [pquo_length, hlen]; omega
    have hql : Eqv (pcoef (pquo p r.1) m) (ofR (R.ofQ 1)) :=
      eqv_trans (pquo_lead r.1 p m (by rw [hlen])) hlead
    let f := pfactor m (pquo p r.1) hq hql
    ⟨r.1 :: f.1, congrArg Nat.succ f.2.1, fun x =>
      eqv_trans (factor_thm r.2 x) (mul_respects (eqv_refl _) (f.2.2 x))⟩

/-- Each `zⱼ` is a zero of the product. -/
theorem prodLin_mem : ∀ (zs : List Cx) (z : Cx), z ∈ zs → Eqv (prodLin zs z) (ofR (R.ofQ 0))
  | [], _, h => nomatch h
  | _ :: zs, z, .head _ => eqv_trans (mul_respects (sub_self_zero z) (eqv_refl _)) (fc5 _)
  | w :: zs, z, .tail _ h => eqv_trans (mul_respects (eqv_refl (z + -w)) (prodLin_mem zs z h)) (fc6 _)

/-- **The computed factors are roots.** -/
theorem pfactor_root {n : Nat} {p : List Cx} (hlen : p.length = n + 1) (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    {z : Cx} (hz : z ∈ (pfactor n p hlen hlead).1) : Eqv (peval p z) (ofR (R.ofQ 0)) :=
  eqv_trans ((pfactor n p hlen hlead).2.2 z) (prodLin_mem _ z hz)

end Cx

end TDLean.Constructive
