/-
  TDLean.Constructive.CxBSD41Ft -- **BSD rank 2, `y² = x³ − 1681x`: the Poisson transformation of the lattice sum**
  (theta function of conductor 53792), choice-free.

  UNCONDITIONAL. With `ℓ = log 164` and the lattice sums `Lat41 U t = Σ_{(a,b)∈ℤ²} U(a,b) a e^{−π(a²+b²)eᵗ}`
  (`CxBSD41Defs`), the residue-class transformations (`Cx.Ecl41_transform`, `Cx.Ocl41_transform`, `CxBSD41Cls6`) and
  the finite Fourier identity of the weight table (`Cx.fourier41`, `CxBSD41Four5`: the transform of
  `χ₄₁(v² + w²)` mod 41 is `41·χ₄₁(k² + l²)`, the mod-4 part gives `2i`; `13448 = 82·164`) give

    **`Cx.Lat41_transform`**: `Lat41 T41 (−u − ℓ) = 13448 e^{2(u − ℓ)} Lat41 Tq41 (u − ℓ)` for every real `u`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD41Cls6
import TDLean.Constructive.CxBSD41Four5
import TDLean.Constructive.CxBSD41Q3

namespace TDLean.Constructive

open Q

namespace Cx

theorem Pso41_idx {P c c' : Nat} (h : c = c') (t : R) :
    Eqv (Pso41 (wcl41 P c) (wcl41_bd P c) t) (Pso41 (wcl41 P c') (wcl41_bd P c') t) := by
  subst h; exact eqv_refl _

theorem Psw41_idx {P c c' : Nat} (h : c = c') (t : R) :
    Eqv (Psw41 (wcl41 P c) (wcl41_bd P c) t) (Psw41 (wcl41 P c') (wcl41_bd P c') t) := by
  subst h; exact eqv_refl _

theorem Ocl41_zero0 (t : R) : Eqv (Ocl41 163 0 t) (ofR (R.ofQ 0)) := by
  unfold Ocl41
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects (Pso41_idx (show cng41 163 0 = 0 by decide) t))) ?_
  exact sub_self_zero _

theorem Ocl41_refl (k : Nat) (h0 : 0 < k) (hk : k < 164) (t : R) : Eqv (Ocl41 163 (164 - k) t) (-Ocl41 163 k t) := by
  unfold Ocl41
  have e1 : cng41 163 (164 - k) = k := by unfold cng41; omega
  have e2 : cng41 163 k = 164 - k := by unfold cng41; omega
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects (Pso41_idx e1 t))) ?_
  refine eqv_trans ?_ (neg_respects (add_respects (eqv_refl _) (neg_respects (Pso41_idx e2.symm t))))
  generalize Pso41 (wcl41 163 (164 - k)) (wcl41_bd 163 _) t = X
  generalize Pso41 (wcl41 163 k) (wcl41_bd 163 _) t = Y
  exact CE.eqv [X, Y] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0))))
    (fun v => by cering) (fun v => by cering)

theorem Ecl41_refl (l : Nat) (h0 : 0 < l) (hl : l < 164) (t : R) : Eqv (Ecl41 163 (164 - l) t) (Ecl41 163 l t) := by
  unfold Ecl41
  have e1 : cng41 163 (164 - l) = l := by unfold cng41; omega
  have e2 : cng41 163 l = 164 - l := by unfold cng41; omega
  rw [if_neg (show ¬ (164 - l = 0) by omega), if_neg (show ¬ (l = 0) by omega)]
  refine eqv_trans (add_respects (eqv_refl _) (add_respects (eqv_refl _) (Psw41_idx e1 t))) ?_
  refine eqv_trans ?_ (add_respects (eqv_refl _) (add_respects (eqv_refl _) (Psw41_idx e2.symm t)))
  exact add_respects (eqv_refl _) (add_comm' _ _)

theorem ft_alg41 (z A B Nn SO SE : Cx) :
    Eqv (z * ((A * (Nn * -(I * SO))) * (B * SE))) (((A * B) * (Nn * -I)) * (z * (SO * SE))) :=
  CE.eqv [z, A, B, Nn, SO, SE, I]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.mul (.var 3) (.neg (.mul (.var 6) (.var 4))))) (.mul (.var 2) (.var 5))))
    (e2 := .mul (.mul (.mul (.var 1) (.var 2)) (.mul (.var 3) (.neg (.var 6)))) (.mul (.var 0) (.mul (.var 4) (.var 5))))
    (fun v => by cering) (fun v => by cering)

theorem ft_term41 (z ek O el E : Cx) : Eqv (z * ((ek * O) * (el * E))) ((z * (ek * el)) * (O * E)) :=
  CE.eqv [z, ek, O, el, E]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 3) (.var 4))))
    (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 3))) (.mul (.var 2) (.var 4)))
    (fun v => by cering) (fun v => by cering)

theorem ft_const41 (A B : Cx) (X : Cx) :
    Eqv (((A * B) * (ofR (R.ofQ (mq 164)) * -I)) * ((ofR (R.ofQ (mq 82)) * I) * X))
      ((A * B) * ofR (R.ofQ (mq 13448)) * X) := by
  have hI : Eqv (-(I * I)) (ofR (R.ofQ 1)) :=
    eqv_trans (neg_respects I_mul_I) (CE.eqv [ofR (R.ofQ 1)] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
      (fun v => by cering) (fun v => by cering))
  refine eqv_trans (CE.eqv [A, B, X, I]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.mul (.const (mq 164)) (.neg (.var 3))))
      (.mul (.mul (.const (mq 82)) (.var 3)) (.var 2)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.const (mq 13448))) (.mul (.neg (.mul (.var 3) (.var 3))) (.var 2)))
    (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects hI (eqv_refl _))) ?_
  exact CE.eqv [A, B, X]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.const (mq 13448))) (.mul (.const 1) (.var 2)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.const (mq 13448))) (.var 2))
    (fun v => by cering) (fun v => by cering)

/-- The exchange of the finite sums, generic in the weights. -/
theorem ftX41 (z : Nat → Nat → Cx) (O E : Nat → Cx) :
    Eqv (esum (fun r => esum (fun s => z r s * (esum (fun k => eQ 163 (k * r) * O k) 164 *
        esum (fun l => eQ 163 (l * s) * E l) 164)) 164) 164)
      (esum (fun k => esum (fun l => esum (fun r => esum (fun s => z r s * (eQ 163 (k * r) * eQ 163 (l * s))) 164) 164 *
        (O k * E l)) 164) 164) := by
  have ex : ∀ r s, Eqv (z r s * (esum (fun k => eQ 163 (k * r) * O k) 164 * esum (fun l => eQ 163 (l * s) * E l) 164))
      (esum (fun k => esum (fun l => (z r s * (eQ 163 (k * r) * eQ 163 (l * s))) * (O k * E l)) 164) 164) := by
    intro r s
    refine eqv_trans (mul_respects (eqv_refl _) (esum_mul_esum _ _ 164 164)) ?_
    refine eqv_trans (mul_esum' _ _ 164) (esum_respects' fun k _ => ?_)
    refine eqv_trans (mul_esum' _ _ 164) (esum_respects' fun l _ => ?_)
    exact ft_term41 _ _ _ _ _
  refine eqv_trans (esum_respects' fun r _ => esum_respects' fun s _ => ex r s) ?_
  refine eqv_trans (esum_respects' fun r _ => eqv_trans (esum_swap _ 164 164)
    (esum_respects' fun k _ => esum_swap _ 164 164)) ?_
  refine eqv_trans (esum_swap _ 164 164) (esum_respects' fun k _ => ?_)
  refine eqv_trans (esum_swap _ 164 164) (esum_respects' fun l _ => ?_)
  exact eqv_trans (esum_respects' fun r _ => esum_mul_right _ _ 164) (esum_mul_right _ _ 164)

/-- The transformed double sum, generic in the weights and the class sums. -/
theorem ftA41 (z : Nat → Nat → Cx) (Oc Ec O E : Nat → Cx) (A B : Cx)
    (tO : ∀ r, r < 164 → Eqv (Oc r) (A * (ofR (R.ofQ (mq 164)) * -(I * esum (fun k => eQ 163 (k * r) * O k) 164))))
    (tE : ∀ s, s < 164 → Eqv (Ec s) (B * esum (fun l => eQ 163 (l * s) * E l) 164)) :
    Eqv (esum (fun r => esum (fun s => z r s * (Oc r * Ec s)) 164) 164)
      (((A * B) * (ofR (R.ofQ (mq 164)) * -I)) *
        esum (fun k => esum (fun l => esum (fun r => esum (fun s => z r s * (eQ 163 (k * r) * eQ 163 (l * s))) 164) 164 *
          (O k * E l)) 164) 164) := by
  refine eqv_trans (esum_respects' fun r hr => esum_respects' fun s hs => eqv_trans (mul_respects (eqv_refl _)
    (mul_respects (tO r hr) (tE s hs))) (ft_alg41 _ _ _ _ _ _)) ?_
  refine eqv_trans (esum_respects' fun r _ => eqv_symm (mul_esum' _ _ 164)) (eqv_trans (eqv_symm (mul_esum' _ _ 164)) ?_)
  exact mul_respects (eqv_refl _) (ftX41 z O E)

/-- **The Poisson transformation of the lattice sum**:
  `Lat41 T41 (−u − ℓ) = e^{(3/2)(u−ℓ)} e^{(1/2)(u−ℓ)} · 13448 · Lat41 Tq41 (u − ℓ)`, `ℓ = log 164`. -/
theorem Lat41_transform (u : R) :
    Eqv (Lat41 T41 (-u + -R.lnat 163))
      ((ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat 163))) *
        ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat 163)))) * ofR (R.ofQ (mq 13448)) * Lat41 Tq41 (u + -R.lnat 163)) := by
  have tO : ∀ r, r < 164 → Eqv (Ocl41 163 r (-u + -R.lnat 163))
      (ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat 163))) * (ofR (R.ofQ (mq 164)) *
        -(I * esum (fun k => eQ 163 (k * r) * Ocl41 163 k (u + -R.lnat 163)) 164))) :=
    fun r hr => Ocl41_transform 163 r hr u
  have tE : ∀ s, s < 164 → Eqv (Ecl41 163 s (-u + -R.lnat 163))
      (ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat 163))) *
        esum (fun l => eQ 163 (l * s) * Ecl41 163 l (u + -R.lnat 163)) 164) :=
    fun s hs => Ecl41_transform 163 s hs u
  have hA := ftA41 (fun r s => ofZ (T41 r s)) (fun r => Ocl41 163 r (-u + -R.lnat 163))
    (fun s => Ecl41 163 s (-u + -R.lnat 163)) (fun k => Ocl41 163 k (u + -R.lnat 163))
    (fun l => Ecl41 163 l (u + -R.lnat 163)) _ _ tO tE
  have F := fourier41 (fun k => Ocl41 163 k (u + -R.lnat 163)) (fun l => Ecl41 163 l (u + -R.lnat 163))
    (Ocl41_zero0 _) (fun k h0 hk => Ocl41_refl k h0 hk _) (fun l h0 hl => Ecl41_refl l h0 hl _)
  exact eqv_trans hA (eqv_trans (mul_respects (eqv_refl _) F) (ft_const41 _ _ _))

end Cx

end TDLean.Constructive
