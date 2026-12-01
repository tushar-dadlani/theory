/-
  TDLean.Constructive.CxBSDpFt -- **BSD for `E_p : y² = x³ − p²x`: the Poisson transformation of the theta lattice
  sum, uniform in the odd prime `p`**, choice-free.

  UNCONDITIONAL. With `ℓ = log 4p` (`R.lnat (4p − 1)`), the lattice sums `LatP p U t = Σ_{(a,b)∈ℤ²} U(a,b) a e^{−π(a²+b²)eᵗ}`
  (`CxBSDpDefs`), the residue-class transformations (`Cx.Ecl41_transform`, `Cx.Ocl41_transform`, `CxBSD41Cls6`, generic in
  the modulus) and the finite Fourier identity of the weight table (`Cx.fourierP`, `CxBSDpFour5`: the transform of
  `χ_p(v² + w²)` mod `p` is `p·χ_p(k² + l²)`, the mod-4 part gives `2i·s(p)`), for every odd prime `p`:

    **`Cx.LatP_transform`**: `LatP p (TP p) (−u − ℓ) = e^{(3/2)(u−ℓ)} e^{(1/2)(u−ℓ)} · s(p)·8p² · LatP p (TqP p) (u − ℓ)`

  for every real `u`, with the sign **`s(p) = Cx.sgnP p`** (`1` for `p ≡ 1`, `−1` for `p ≡ 3 (mod 4)`,
  `Cx.sgnP_sq : s(p)² = 1`). At `p = 41` the constant is `13448 = 8·41²` (`Cx.Lat41_transform`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD41Cls6
import TDLean.Constructive.CxBSDpFour5

namespace TDLean.Constructive

open Q

namespace Cx

open TDLean.Factor.EuclidLoop (IsPrime)

theorem Pso_idxP {P c c' : Nat} (h : c = c') (t : R) :
    Eqv (Pso41 (wcl41 P c) (wcl41_bd P c) t) (Pso41 (wcl41 P c') (wcl41_bd P c') t) := by
  subst h; exact eqv_refl _

theorem Psw_idxP {P c c' : Nat} (h : c = c') (t : R) :
    Eqv (Psw41 (wcl41 P c) (wcl41_bd P c) t) (Psw41 (wcl41 P c') (wcl41_bd P c') t) := by
  subst h; exact eqv_refl _

theorem Ocl_zeroP (P : Nat) (t : R) : Eqv (Ocl41 P 0 t) (ofR (R.ofQ 0)) := by
  unfold Ocl41
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects (Pso_idxP (show cng41 P 0 = 0 by
    unfold cng41; rw [Nat.sub_zero, Nat.mod_self]) t))) ?_
  exact sub_self_zero _

theorem cng_reflP {P k : Nat} (h0 : 0 < k) (hk : k < P + 1) : cng41 P (P + 1 - k) = k ∧ cng41 P k = P + 1 - k := by
  unfold cng41
  constructor
  · rw [show P + 1 - (P + 1 - k) = k by omega]; exact Nat.mod_eq_of_lt hk
  · exact Nat.mod_eq_of_lt (by omega)

theorem Ocl_reflP (P k : Nat) (h0 : 0 < k) (hk : k < P + 1) (t : R) :
    Eqv (Ocl41 P (P + 1 - k) t) (-Ocl41 P k t) := by
  unfold Ocl41
  obtain ⟨e1, e2⟩ := cng_reflP h0 hk
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects (Pso_idxP e1 t))) ?_
  refine eqv_trans ?_ (neg_respects (add_respects (eqv_refl _) (neg_respects (Pso_idxP e2.symm t))))
  generalize Pso41 (wcl41 P (P + 1 - k)) (wcl41_bd P _) t = X
  generalize Pso41 (wcl41 P k) (wcl41_bd P _) t = Y
  exact CE.eqv [X, Y] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0))))
    (fun v => by cering) (fun v => by cering)

theorem Ecl_reflP (P l : Nat) (h0 : 0 < l) (hl : l < P + 1) (t : R) :
    Eqv (Ecl41 P (P + 1 - l) t) (Ecl41 P l t) := by
  unfold Ecl41
  obtain ⟨e1, e2⟩ := cng_reflP h0 hl
  rw [if_neg (show ¬ (P + 1 - l = 0) by omega), if_neg (show ¬ (l = 0) by omega)]
  refine eqv_trans (add_respects (eqv_refl _) (add_respects (eqv_refl _) (Psw_idxP e1 t))) ?_
  refine eqv_trans ?_ (add_respects (eqv_refl _) (add_respects (eqv_refl _) (Psw_idxP e2.symm t)))
  exact add_respects (eqv_refl _) (add_comm' _ _)

theorem ft_algP (z A B Nn SO SE : Cx) :
    Eqv (z * ((A * (Nn * -(I * SO))) * (B * SE))) (((A * B) * (Nn * -I)) * (z * (SO * SE))) :=
  CE.eqv [z, A, B, Nn, SO, SE, I]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.mul (.var 3) (.neg (.mul (.var 6) (.var 4))))) (.mul (.var 2) (.var 5))))
    (e2 := .mul (.mul (.mul (.var 1) (.var 2)) (.mul (.var 3) (.neg (.var 6)))) (.mul (.var 0) (.mul (.var 4) (.var 5))))
    (fun v => by cering) (fun v => by cering)

theorem ft_termP (z ek O el E : Cx) : Eqv (z * ((ek * O) * (el * E))) ((z * (ek * el)) * (O * E)) :=
  CE.eqv [z, ek, O, el, E]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 3) (.var 4))))
    (e2 := .mul (.mul (.var 0) (.mul (.var 1) (.var 3))) (.mul (.var 2) (.var 4)))
    (fun v => by cering) (fun v => by cering)

/-- The exchange of the finite sums, generic in the weights and the modulus `N = P + 1`. -/
theorem ftXP (P : Nat) (z : Nat → Nat → Cx) (O E : Nat → Cx) :
    Eqv (esum (fun r => esum (fun s => z r s * (esum (fun k => eQ P (k * r) * O k) (P + 1) *
        esum (fun l => eQ P (l * s) * E l) (P + 1))) (P + 1)) (P + 1))
      (esum (fun k => esum (fun l => esum (fun r => esum (fun s => z r s * (eQ P (k * r) * eQ P (l * s))) (P + 1))
        (P + 1) * (O k * E l)) (P + 1)) (P + 1)) := by
  have ex : ∀ r s, Eqv (z r s * (esum (fun k => eQ P (k * r) * O k) (P + 1) * esum (fun l => eQ P (l * s) * E l) (P + 1)))
      (esum (fun k => esum (fun l => (z r s * (eQ P (k * r) * eQ P (l * s))) * (O k * E l)) (P + 1)) (P + 1)) := by
    intro r s
    refine eqv_trans (mul_respects (eqv_refl _) (esum_mul_esum _ _ (P + 1) (P + 1))) ?_
    refine eqv_trans (mul_esum' _ _ (P + 1)) (esum_respects' fun k _ => ?_)
    refine eqv_trans (mul_esum' _ _ (P + 1)) (esum_respects' fun l _ => ?_)
    exact ft_termP _ _ _ _ _
  refine eqv_trans (esum_respects' fun r _ => esum_respects' fun s _ => ex r s) ?_
  refine eqv_trans (esum_respects' fun r _ => eqv_trans (esum_swap _ (P + 1) (P + 1))
    (esum_respects' fun k _ => esum_swap _ (P + 1) (P + 1))) ?_
  refine eqv_trans (esum_swap _ (P + 1) (P + 1)) (esum_respects' fun k _ => ?_)
  refine eqv_trans (esum_swap _ (P + 1) (P + 1)) (esum_respects' fun l _ => ?_)
  exact eqv_trans (esum_respects' fun r _ => esum_mul_right _ _ (P + 1)) (esum_mul_right _ _ (P + 1))

/-- The transformed double sum, generic in the weights, the class sums and the modulus. -/
theorem ftAP (P : Nat) (z : Nat → Nat → Cx) (Oc Ec O E : Nat → Cx) (A B : Cx)
    (tO : ∀ r, r < P + 1 → Eqv (Oc r) (A * (ofR (R.ofQ (mq (P + 1))) * -(I * esum (fun k => eQ P (k * r) * O k) (P + 1)))))
    (tE : ∀ s, s < P + 1 → Eqv (Ec s) (B * esum (fun l => eQ P (l * s) * E l) (P + 1))) :
    Eqv (esum (fun r => esum (fun s => z r s * (Oc r * Ec s)) (P + 1)) (P + 1))
      (((A * B) * (ofR (R.ofQ (mq (P + 1))) * -I)) *
        esum (fun k => esum (fun l => esum (fun r => esum (fun s => z r s * (eQ P (k * r) * eQ P (l * s))) (P + 1))
          (P + 1) * (O k * E l)) (P + 1)) (P + 1)) := by
  refine eqv_trans (esum_respects' fun r hr => esum_respects' fun s hs => eqv_trans (mul_respects (eqv_refl _)
    (mul_respects (tO r hr) (tE s hs))) (ft_algP _ _ _ _ _ _)) ?_
  refine eqv_trans (esum_respects' fun r _ => eqv_symm (mul_esum' _ _ (P + 1)))
    (eqv_trans (eqv_symm (mul_esum' _ _ (P + 1))) ?_)
  exact mul_respects (eqv_refl _) (ftXP P z O E)

/-- The constant: `4p · (−i) · 2p s(p) i = s(p)·8p²`. -/
theorem ft_constP (q : Nat) (s : Int) (A B X : Cx) :
    Eqv (((A * B) * (ofR (R.ofQ (mq (4 * q + 3 + 1))) * -I)) * ((ofZ (2 * ((q + 1 : Nat) : Int) * s) * I) * X))
      ((A * B) * ofZ (s * (8 * ((q + 1 : Nat) : Int) * ((q + 1 : Nat) : Int))) * X) := by
  have hI : Eqv (-(I * I)) (ofR (R.ofQ 1)) :=
    eqv_trans (neg_respects I_mul_I) (CE.eqv [ofR (R.ofQ 1)] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
      (fun v => by cering) (fun v => by cering))
  refine eqv_trans (CE.eqv [A, B, X, I]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.mul (.const (mq (4 * q + 3 + 1))) (.neg (.var 3))))
      (.mul (.mul (.const (ofInt (2 * ((q + 1 : Nat) : Int) * s))) (.var 3)) (.var 2)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.const (ofInt (s * (8 * ((q + 1 : Nat) : Int) * ((q + 1 : Nat) : Int))))))
      (.mul (.neg (.mul (.var 3) (.var 3))) (.var 2)))
    (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects hI (eqv_refl _))) ?_
  exact CE.eqv [A, B, X]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.const (ofInt (s * (8 * ((q + 1 : Nat) : Int) * ((q + 1 : Nat) : Int))))))
      (.mul (.const 1) (.var 2)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.const (ofInt (s * (8 * ((q + 1 : Nat) : Int) * ((q + 1 : Nat) : Int))))))
      (.var 2))
    (fun v => by cering) (fun v => by cering)

/-- **The Poisson transformation of the lattice sum of `E_p`**, for every odd prime `p`:
  `LatP p (TP p) (−u − ℓ) = e^{(3/2)(u−ℓ)} e^{(1/2)(u−ℓ)} · s(p)·8p² · LatP p (TqP p) (u − ℓ)`, `ℓ = log 4p`. -/
theorem LatP_transform (p : Nat) (hp : IsPrime p) (h3 : 3 ≤ p) (u : R) :
    Eqv (LatP p (TP p) (-u + -R.lnat (4 * p - 1)))
      ((ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat (4 * p - 1)))) *
        ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat (4 * p - 1))))) * ofZ (sgnP p * (8 * p * p)) *
          LatP p (TqP p) (u + -R.lnat (4 * p - 1))) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  unfold LatP
  rw [show 4 * (q + 1) - 1 = 4 * q + 3 by omega, show 4 * (q + 1) = 4 * q + 3 + 1 by omega]
  have tO : ∀ r, r < 4 * q + 3 + 1 → Eqv (Ocl41 (4 * q + 3) r (-u + -R.lnat (4 * q + 3)))
      (ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat (4 * q + 3)))) * (ofR (R.ofQ (mq (4 * q + 3 + 1))) *
        -(I * esum (fun k => eQ (4 * q + 3) (k * r) * Ocl41 (4 * q + 3) k (u + -R.lnat (4 * q + 3))) (4 * q + 3 + 1)))) :=
    fun r hr => Ocl41_transform (4 * q + 3) r hr u
  have tE : ∀ s, s < 4 * q + 3 + 1 → Eqv (Ecl41 (4 * q + 3) s (-u + -R.lnat (4 * q + 3)))
      (ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat (4 * q + 3)))) *
        esum (fun l => eQ (4 * q + 3) (l * s) * Ecl41 (4 * q + 3) l (u + -R.lnat (4 * q + 3))) (4 * q + 3 + 1)) :=
    fun s hs => Ecl41_transform (4 * q + 3) s hs u
  have hA := ftAP (4 * q + 3) (fun r s => ofZ (TP (q + 1) r s)) (fun r => Ocl41 (4 * q + 3) r (-u + -R.lnat (4 * q + 3)))
    (fun s => Ecl41 (4 * q + 3) s (-u + -R.lnat (4 * q + 3))) (fun k => Ocl41 (4 * q + 3) k (u + -R.lnat (4 * q + 3)))
    (fun l => Ecl41 (4 * q + 3) l (u + -R.lnat (4 * q + 3))) _ _ tO tE
  have F := fourierP q hp h3 (fun k => Ocl41 (4 * q + 3) k (u + -R.lnat (4 * q + 3)))
    (fun l => Ecl41 (4 * q + 3) l (u + -R.lnat (4 * q + 3)))
    (Ocl_zeroP _ _) (fun k h0 hk => Ocl_reflP _ k h0 hk _) (fun l h0 hl => Ecl_reflP _ l h0 hl _)
  have C := ft_constP q (sgnP (q + 1))
    (ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat (4 * q + 3)))))
    (ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat (4 * q + 3)))))
    (esum (fun k => esum (fun l => ofZ (TqP (q + 1) k l) * (Ocl41 (4 * q + 3) k (u + -R.lnat (4 * q + 3)) *
      Ecl41 (4 * q + 3) l (u + -R.lnat (4 * q + 3)))) (4 * q + 3 + 1)) (4 * q + 3 + 1))
  exact eqv_trans hA (eqv_trans (mul_respects (eqv_refl _) F) C)

end Cx

end TDLean.Constructive
