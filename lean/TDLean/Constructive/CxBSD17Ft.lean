/-
  TDLean.Constructive.CxBSD17Ft -- **BSD rank 2, `y² = x³ − 17x`: the Poisson transformation of the lattice sum**
  (theta function of conductor 9248), choice-free.

  UNCONDITIONAL. With `ℓ = log 68` and the lattice sums `Lat17 U t = Σ_{(a,b)∈ℤ²} U(a,b) a e^{−π(a²+b²)eᵗ}`
  (`CxBSD17Defs`), the residue-class transformations (`Cx.Ecl17_transform`, `Cx.Ocl17_transform`, `CxBSD17Cls6`) and
  the finite Fourier identity of the weight table (`Cx.fourier17`, `CxBSD17Four5`: the Gauss sums of the quartic
  characters `(·/1+4i)₄`, `(·/1−4i)₄` multiply to `17`, the mod-4 part gives `2i`) give

    **`Cx.Lat17_transform`**: `Lat17 T17 (−u − ℓ) = 2312 e^{2(u − ℓ)} Lat17 Tq17 (u − ℓ)` for every real `u`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD17Cls6
import TDLean.Constructive.CxBSD17Four5
import TDLean.Constructive.CxBSD17Q3

namespace TDLean.Constructive

open Q

namespace Cx

theorem Pso17_idx {P c c' : Nat} (h : c = c') (t : R) :
    Eqv (Pso17 (wcl17 P c) (wcl17_bd P c) t) (Pso17 (wcl17 P c') (wcl17_bd P c') t) := by
  subst h; exact eqv_refl _

theorem Psw17_idx {P c c' : Nat} (h : c = c') (t : R) :
    Eqv (Psw17 (wcl17 P c) (wcl17_bd P c) t) (Psw17 (wcl17 P c') (wcl17_bd P c') t) := by
  subst h; exact eqv_refl _

theorem Ocl17_zero0 (t : R) : Eqv (Ocl17 67 0 t) (ofR (R.ofQ 0)) := by
  unfold Ocl17
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects (Pso17_idx (show cng17 67 0 = 0 by decide) t))) ?_
  exact sub_self_zero _

theorem Ocl17_refl (k : Nat) (h0 : 0 < k) (hk : k < 68) (t : R) : Eqv (Ocl17 67 (68 - k) t) (-Ocl17 67 k t) := by
  unfold Ocl17
  have e1 : cng17 67 (68 - k) = k := by unfold cng17; omega
  have e2 : cng17 67 k = 68 - k := by unfold cng17; omega
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects (Pso17_idx e1 t))) ?_
  refine eqv_trans ?_ (neg_respects (add_respects (eqv_refl _) (neg_respects (Pso17_idx e2.symm t))))
  generalize Pso17 (wcl17 67 (68 - k)) (wcl17_bd 67 _) t = X
  generalize Pso17 (wcl17 67 k) (wcl17_bd 67 _) t = Y
  exact CE.eqv [X, Y] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0))))
    (fun v => by cering) (fun v => by cering)

theorem Ecl17_refl (l : Nat) (h0 : 0 < l) (hl : l < 68) (t : R) : Eqv (Ecl17 67 (68 - l) t) (Ecl17 67 l t) := by
  unfold Ecl17
  have e1 : cng17 67 (68 - l) = l := by unfold cng17; omega
  have e2 : cng17 67 l = 68 - l := by unfold cng17; omega
  rw [if_neg (show ¬ (68 - l = 0) by omega), if_neg (show ¬ (l = 0) by omega)]
  refine eqv_trans (add_respects (eqv_refl _) (add_respects (eqv_refl _) (Psw17_idx e1 t))) ?_
  refine eqv_trans ?_ (add_respects (eqv_refl _) (add_respects (eqv_refl _) (Psw17_idx e2.symm t)))
  exact add_respects (eqv_refl _) (add_comm' _ _)

theorem ft_alg17 (z A B Nn SO SE : Cx) :
    Eqv (z * ((A * (Nn * -(I * SO))) * (B * SE))) (((A * B) * (Nn * -I)) * (z * (SO * SE))) :=
  CE.eqv [z, A, B, Nn, SO, SE, I]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.mul (.var 3) (.neg (.mul (.var 6) (.var 4))))) (.mul (.var 2) (.var 5))))
    (e2 := .mul (.mul (.mul (.var 1) (.var 2)) (.mul (.var 3) (.neg (.var 6)))) (.mul (.var 0) (.mul (.var 4) (.var 5))))
    (fun v => by cering) (fun v => by cering)

theorem ft_term17 (z ek O el E : Cx) : Eqv (z * ((ek * O) * (el * E))) ((z * (ek * el)) * (O * E)) :=
  CE.eqv [z, ek, O, el, E]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 3) (.var 4))))
    (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 3))) (.mul (.var 2) (.var 4)))
    (fun v => by cering) (fun v => by cering)

theorem ft_const17 (A B : Cx) (X : Cx) :
    Eqv (((A * B) * (ofR (R.ofQ (mq 68)) * -I)) * ((ofR (R.ofQ (mq 34)) * I) * X))
      ((A * B) * ofR (R.ofQ (mq 2312)) * X) := by
  have hI : Eqv (-(I * I)) (ofR (R.ofQ 1)) :=
    eqv_trans (neg_respects I_mul_I) (CE.eqv [ofR (R.ofQ 1)] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
      (fun v => by cering) (fun v => by cering))
  refine eqv_trans (CE.eqv [A, B, X, I]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.mul (.const (mq 68)) (.neg (.var 3))))
      (.mul (.mul (.const (mq 34)) (.var 3)) (.var 2)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.const (mq 2312))) (.mul (.neg (.mul (.var 3) (.var 3))) (.var 2)))
    (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects hI (eqv_refl _))) ?_
  exact CE.eqv [A, B, X]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.const (mq 2312))) (.mul (.const 1) (.var 2)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.const (mq 2312))) (.var 2))
    (fun v => by cering) (fun v => by cering)

/-- The exchange of the finite sums, generic in the weights. -/
theorem ftX17 (z : Nat → Nat → Cx) (O E : Nat → Cx) :
    Eqv (esum (fun r => esum (fun s => z r s * (esum (fun k => eQ 67 (k * r) * O k) 68 *
        esum (fun l => eQ 67 (l * s) * E l) 68)) 68) 68)
      (esum (fun k => esum (fun l => esum (fun r => esum (fun s => z r s * (eQ 67 (k * r) * eQ 67 (l * s))) 68) 68 *
        (O k * E l)) 68) 68) := by
  have ex : ∀ r s, Eqv (z r s * (esum (fun k => eQ 67 (k * r) * O k) 68 * esum (fun l => eQ 67 (l * s) * E l) 68))
      (esum (fun k => esum (fun l => (z r s * (eQ 67 (k * r) * eQ 67 (l * s))) * (O k * E l)) 68) 68) := by
    intro r s
    refine eqv_trans (mul_respects (eqv_refl _) (esum_mul_esum _ _ 68 68)) ?_
    refine eqv_trans (mul_esum' _ _ 68) (esum_respects' fun k _ => ?_)
    refine eqv_trans (mul_esum' _ _ 68) (esum_respects' fun l _ => ?_)
    exact ft_term17 _ _ _ _ _
  refine eqv_trans (esum_respects' fun r _ => esum_respects' fun s _ => ex r s) ?_
  refine eqv_trans (esum_respects' fun r _ => eqv_trans (esum_swap _ 68 68)
    (esum_respects' fun k _ => esum_swap _ 68 68)) ?_
  refine eqv_trans (esum_swap _ 68 68) (esum_respects' fun k _ => ?_)
  refine eqv_trans (esum_swap _ 68 68) (esum_respects' fun l _ => ?_)
  exact eqv_trans (esum_respects' fun r _ => esum_mul_right _ _ 68) (esum_mul_right _ _ 68)

/-- The transformed double sum, generic in the weights and the class sums. -/
theorem ftA17 (z : Nat → Nat → Cx) (Oc Ec O E : Nat → Cx) (A B : Cx)
    (tO : ∀ r, r < 68 → Eqv (Oc r) (A * (ofR (R.ofQ (mq 68)) * -(I * esum (fun k => eQ 67 (k * r) * O k) 68))))
    (tE : ∀ s, s < 68 → Eqv (Ec s) (B * esum (fun l => eQ 67 (l * s) * E l) 68)) :
    Eqv (esum (fun r => esum (fun s => z r s * (Oc r * Ec s)) 68) 68)
      (((A * B) * (ofR (R.ofQ (mq 68)) * -I)) *
        esum (fun k => esum (fun l => esum (fun r => esum (fun s => z r s * (eQ 67 (k * r) * eQ 67 (l * s))) 68) 68 *
          (O k * E l)) 68) 68) := by
  refine eqv_trans (esum_respects' fun r hr => esum_respects' fun s hs => eqv_trans (mul_respects (eqv_refl _)
    (mul_respects (tO r hr) (tE s hs))) (ft_alg17 _ _ _ _ _ _)) ?_
  refine eqv_trans (esum_respects' fun r _ => eqv_symm (mul_esum' _ _ 68)) (eqv_trans (eqv_symm (mul_esum' _ _ 68)) ?_)
  exact mul_respects (eqv_refl _) (ftX17 z O E)

/-- **The Poisson transformation of the lattice sum**:
  `Lat17 T17 (−u − ℓ) = e^{(3/2)(u−ℓ)} e^{(1/2)(u−ℓ)} · 2312 · Lat17 Tq17 (u − ℓ)`, `ℓ = log 68`. -/
theorem Lat17_transform (u : R) :
    Eqv (Lat17 T17 (-u + -R.lnat 67))
      ((ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat 67))) *
        ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat 67)))) * ofR (R.ofQ (mq 2312)) * Lat17 Tq17 (u + -R.lnat 67)) := by
  have tO : ∀ r, r < 68 → Eqv (Ocl17 67 r (-u + -R.lnat 67))
      (ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat 67))) * (ofR (R.ofQ (mq 68)) *
        -(I * esum (fun k => eQ 67 (k * r) * Ocl17 67 k (u + -R.lnat 67)) 68))) :=
    fun r hr => Ocl17_transform 67 r hr u
  have tE : ∀ s, s < 68 → Eqv (Ecl17 67 s (-u + -R.lnat 67))
      (ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat 67))) *
        esum (fun l => eQ 67 (l * s) * Ecl17 67 l (u + -R.lnat 67)) 68) :=
    fun s hs => Ecl17_transform 67 s hs u
  have hA := ftA17 (fun r s => ofZ (T17 r s)) (fun r => Ocl17 67 r (-u + -R.lnat 67))
    (fun s => Ecl17 67 s (-u + -R.lnat 67)) (fun k => Ocl17 67 k (u + -R.lnat 67))
    (fun l => Ecl17 67 l (u + -R.lnat 67)) _ _ tO tE
  have F := fourier17 (fun k => Ocl17 67 k (u + -R.lnat 67)) (fun l => Ecl17 67 l (u + -R.lnat 67))
    (Ocl17_zero0 _) (fun k h0 hk => Ocl17_refl k h0 hk _) (fun l h0 hl => Ecl17_refl l h0 hl _)
  exact eqv_trans hA (eqv_trans (mul_respects (eqv_refl _) F) (ft_const17 _ _ _))

end Cx

end TDLean.Constructive
