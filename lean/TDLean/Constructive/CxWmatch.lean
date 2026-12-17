/-
  TDLean.Constructive.CxWmatch -- **D15 (Selberg): the weights of the diagonal are the terms of `S(ε)`**.

  With the mollifier coefficients `c_{ab} = β_aβ_b/√((a+1)(b+1))` (`Cx.cMol`) and `A = (a+1)(b′+1)`, `B = (a′+1)(b+1)`,
  `g = gcd(A,B)`, `L = lcm(A,B)`, `D = (b+1)(b′+1)`:
  * `w_{pp′}e^{−ℓ/2} = e^{−ℓ_c/2}·g·Π β/(AB)` — the `S(0)` term of `(k,ν,λ,μ) = (a,b′,a′,b)` (`Cx.w_match0`);
  * `w_{pp′}e^{(ε−1)ℓ/2} = e^{(ε−1)ℓ_c/2}·g^{1−ε}·Π β/((a+1)(a′+1))^{1−ε}(b+1)(b′+1)` — the `S(ε)` term (`Cx.w_matchε`).
  Everything is an identity of exponents of `lnat`'s, from `Lg = AB` (`Cx.lnat_LG`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPairPP
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The mollifier kernel coefficients `c_{ab} = β_aβ_b/√((a+1)(b+1))`. -/
abbrev cMol (β : Nat → R) (a b : Nat) : R := β a * β b * R.exp (-(R.ofQ (invSucc 1) * (R.lnat a + R.lnat b)))

/-- **`log L + log g = log A + log B`** (`L = B′A`, `g·B′ = B`). -/
theorem lnat_LG (a b a' b' : Nat) :
    R.Eqv (R.lnat (LPP a b a' b' - 1) + R.lnat (Nat.gcd (ApP a b') (BpP a' b) - 1))
      (R.lnat a + R.lnat b' + (R.lnat a' + R.lnat b)) := by
  obtain ⟨hA1, hB1, _⟩ := gcd_facts a b a' b'
  have hg : 0 < Nat.gcd (ApP a b') (BpP a' b) := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have eB : BpP a' b / Nat.gcd (ApP a b') (BpP a' b) * Nat.gcd (ApP a b') (BpP a' b) = BpP a' b :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hL : 1 ≤ LPP a b a' b' := Nat.mul_pos hB1 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  refine R.eqv_trans (lnat_add _ _) (R.eqv_trans (lnat_congr ?_) (R.eqv_symm (R.eqv_trans (R.add_respects (lnat_add _ _)
    (lnat_add _ _)) (lnat_add _ _))))
  rw [Nat.sub_add_cancel hL, Nat.sub_add_cancel hg]
  show B1P a b a' b' * ApP a b' * Nat.gcd (ApP a b') (BpP a' b) - 1 =
    ((a + 1) * (b' + 1) - 1 + 1) * ((a' + 1) * (b + 1) - 1 + 1) - 1
  rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)), Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]
  have : B1P a b a' b' * ApP a b' * Nat.gcd (ApP a b') (BpP a' b) = ApP a b' * BpP a' b := by
    rw [show B1P a b a' b' * ApP a b' * Nat.gcd (ApP a b') (BpP a' b) =
      ApP a b' * (BpP a' b / Nat.gcd (ApP a b') (BpP a' b) * Nat.gcd (ApP a b') (BpP a' b)) by unfold B1P; iring, eB]
  rw [this]

theorem lnat_D (b b' : Nat) : R.Eqv (R.lnat ((b + 1) * (b' + 1) - 1)) (R.lnat b + R.lnat b') := R.eqv_symm (lnat_add b b')

/-- The mollifier `β_k = α(k+1)P(k+1)`. -/
abbrev betaM (η : Q) (N k : Nat) : R := alR (k + 1) * Pmol η N (k + 1)

theorem exp4 (a b c d : R) : R.Eqv (R.exp a * R.exp b * R.exp c * R.exp d) (R.exp (a + b + c + d)) :=
  R.eqv_symm (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _)
    (R.eqv_refl _))) (R.eqv_refl _)))

theorem exp6 (a b c d f g : R) :
    R.Eqv (R.exp a * R.exp b * R.exp c * R.exp d * R.exp f * R.exp g) (R.exp (a + b + c + d + f + g)) := by
  refine R.eqv_symm (R.eqv_trans (R.exp_add _ _) (R.mul_respects ?_ (R.eqv_refl _)))
  refine R.eqv_trans (R.exp_add _ _) (R.mul_respects ?_ (R.eqv_refl _))
  exact R.eqv_symm (exp4 a b c d)

/-- The generic weight identity behind `w_match`: both sides are `Πβ·e^{exponent}` with exponents that differ by
  `c₁(log L + log g − log A − log B) + c₂(log D − log b − log b′)`. -/
theorem w_match_gen (ba bb ba' bb' αa Pa αb Pb αa' Pa' αb' Pb' : R) (hba : R.Eqv ba (αa * Pa)) (hbb : R.Eqv bb (αb * Pb))
    (hba' : R.Eqv ba' (αa' * Pa')) (hbb' : R.Eqv bb' (αb' * Pb')) (E1 E2 E3 E4 F0 F1 F2 F3 F4 F5 : R)
    (hE : R.Eqv (E1 + E2 + E3 + E4) (F0 + F1 + F2 + F3 + F4 + F5)) :
    R.Eqv (ba * bb * R.exp E1 * (ba' * bb' * R.exp E2) * R.exp E3 * R.exp E4)
      (R.exp F0 * (R.exp F1 * ((αa * R.exp F2 * Pa) * (αb' * R.exp F3 * Pb') * ((αa' * R.exp F4 * Pa') * (αb * R.exp F5 * Pb))))) := by
  have L : R.Eqv (ba * bb * R.exp E1 * (ba' * bb' * R.exp E2) * R.exp E3 * R.exp E4)
      ((αa * Pa * (αb * Pb) * (αa' * Pa') * (αb' * Pb')) * R.exp (E1 + E2 + E3 + E4)) := by
    refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (exp4 _ _ _ _))
    refine R.eqv_trans (R.mul_respects (R.mul_respects (R.mul_respects (R.mul_respects (R.mul_respects hba hbb) (R.eqv_refl _))
      (R.mul_respects (R.mul_respects hba' hbb') (R.eqv_refl _))) (R.eqv_refl _)) (R.eqv_refl _)) ?_
    generalize R.exp E1 = x1; generalize R.exp E2 = x2; generalize R.exp E3 = x3; generalize R.exp E4 = x4
    exact RE.eqv [αa, Pa, αb, Pb, αa', Pa', αb', Pb', x1, x2, x3, x4]
      (e1 := .mul (.mul (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (.var 8))
        (.mul (.mul (.mul (.var 4) (.var 5)) (.mul (.var 6) (.var 7))) (.var 9))) (.var 10)) (.var 11))
      (e2 := .mul (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (.mul (.var 4) (.var 5))) (.mul (.var 6) (.var 7)))
        (.mul (.mul (.mul (.var 8) (.var 9)) (.var 10)) (.var 11))) fun _ => by simp only [RE.ev]; qeqA
  have Rr : R.Eqv (R.exp F0 * (R.exp F1 * ((αa * R.exp F2 * Pa) * (αb' * R.exp F3 * Pb') * ((αa' * R.exp F4 * Pa') * (αb * R.exp F5 * Pb)))))
      ((αa * Pa * (αb * Pb) * (αa' * Pa') * (αb' * Pb')) * R.exp (F0 + F1 + F2 + F3 + F4 + F5)) := by
    refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (exp6 _ _ _ _ _ _))
    generalize R.exp F0 = y0; generalize R.exp F1 = y1; generalize R.exp F2 = y2; generalize R.exp F3 = y3
    generalize R.exp F4 = y4; generalize R.exp F5 = y5
    exact RE.eqv [αa, Pa, αb, Pb, αa', Pa', αb', Pb', y0, y1, y2, y3, y4, y5]
      (e1 := .mul (.var 8) (.mul (.var 9) (.mul (.mul (.mul (.mul (.var 0) (.var 10)) (.var 1)) (.mul (.mul (.var 6) (.var 11)) (.var 7)))
        (.mul (.mul (.mul (.var 4) (.var 12)) (.var 5)) (.mul (.mul (.var 2) (.var 13)) (.var 3))))))
      (e2 := .mul (.mul (.mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (.mul (.var 4) (.var 5))) (.mul (.var 6) (.var 7)))
        (.mul (.mul (.mul (.mul (.mul (.var 8) (.var 9)) (.var 10)) (.var 11)) (.var 12)) (.var 13))) fun _ => by simp only [RE.ev]; qeqA
  exact R.eqv_trans L (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.exp_respects hE)) (R.eqv_symm Rr))

theorem rpowNeg_exp (σ : R) (n : Nat) : R.rpowNeg σ n = R.exp (-(σ * R.lnat n)) := rfl

/-- **`w e^{−ℓ/2}` is `e^{−ℓ_c/2}` times the `S(0)` term of `(a, b′, a′, b)`.** -/
theorem w_match0 (η : Q) (N : Nat) (ℓc : R) (a b a' b' : Nat) :
    R.Eqv (wPP (cMol (betaM η N) a b) (cMol (betaM η N) a' b') (θab a b) (θab a' b') * R.exp (-(R.ofQ (invSucc 1) * ellPP ℓc a b a' b')))
      (R.exp (-(R.ofQ (invSucc 1) * ℓc)) * (fpow (w0e 0) (Nat.gcd (ApP a b') (BpP a' b)) *
        (Upair (w0e 0) η N a b' * Upair (w0e 0) η N a' b))) := by
  have hLG := lnat_LG a b a' b'
  have hD := lnat_D b b'
  have hE : R.Eqv (-(R.ofQ (invSucc 1) * (R.lnat a + R.lnat b)) + -(R.ofQ (invSucc 1) * (R.lnat a' + R.lnat b')) +
      -(R.ofQ (invSucc 3) * (θab a b + θab a' b')) + -(R.ofQ (invSucc 1) * ellPP ℓc a b a' b'))
      (-(R.ofQ (invSucc 1) * ℓc) + -(R.ofQ (-(w0e 0)) * R.lnat (Nat.gcd (ApP a b') (BpP a' b) - 1)) +
        -(R.ofQ (w0e 0) * R.lnat a) + -(R.ofQ 1 * R.lnat b') + -(R.ofQ (w0e 0) * R.lnat a') + -(R.ofQ 1 * R.lnat b)) := by
    show R.Eqv (-(R.ofQ (invSucc 1) * (R.lnat a + R.lnat b)) + -(R.ofQ (invSucc 1) * (R.lnat a' + R.lnat b')) +
      -(R.ofQ (invSucc 3) * ((R.lnat b + R.lnat b + -(R.lnat a + R.lnat a)) + (R.lnat b' + R.lnat b' + -(R.lnat a' + R.lnat a')))) +
      -(R.ofQ (invSucc 1) * (ℓc + (R.lnat (LPP a b a' b' - 1) + R.lnat (LPP a b a' b' - 1)) +
        -(R.lnat ((b + 1) * (b' + 1) - 1) + R.lnat ((b + 1) * (b' + 1) - 1))))) _
    generalize R.lnat (LPP a b a' b' - 1) = lL at hLG ⊢
    generalize R.lnat (Nat.gcd (ApP a b') (BpP a' b) - 1) = lg at hLG ⊢
    generalize R.lnat ((b + 1) * (b' + 1) - 1) = lD at hD ⊢
    generalize R.lnat a = la at hLG ⊢; generalize R.lnat b = lb at hLG hD ⊢
    generalize R.lnat a' = la' at hLG ⊢; generalize R.lnat b' = lb' at hLG hD ⊢
    -- `ΣE = ΣF − (lL + lg − A − B) + (lD − b − b′)`
    have key : R.Eqv (-(R.ofQ (invSucc 1) * (la + lb)) + -(R.ofQ (invSucc 1) * (la' + lb')) +
        -(R.ofQ (invSucc 3) * ((lb + lb + -(la + la)) + (lb' + lb' + -(la' + la')))) +
        -(R.ofQ (invSucc 1) * (ℓc + (lL + lL) + -(lD + lD))))
        (-(R.ofQ (invSucc 1) * ℓc) + -(R.ofQ (-(w0e 0)) * lg) + -(R.ofQ (w0e 0) * la) + -(R.ofQ 1 * lb') + -(R.ofQ (w0e 0) * la') +
          -(R.ofQ 1 * lb) + -(lL + lg + -(la + lb' + (la' + lb))) + (lD + -(lb + lb'))) :=
      RE.eqv [la, lb, la', lb', ℓc, lL, lg, lD]
        (e1 := .add (.add (.add (.neg (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1))))
          (.neg (.mul (.const (invSucc 1)) (.add (.var 2) (.var 3)))))
          (.neg (.mul (.const (invSucc 3)) (.add (.add (.add (.var 1) (.var 1)) (.neg (.add (.var 0) (.var 0))))
            (.add (.add (.var 3) (.var 3)) (.neg (.add (.var 2) (.var 2))))))))
          (.neg (.mul (.const (invSucc 1)) (.add (.add (.var 4) (.add (.var 5) (.var 5))) (.neg (.add (.var 7) (.var 7)))))))
        (e2 := .add (.add (.add (.add (.add (.add (.add (.neg (.mul (.const (invSucc 1)) (.var 4))) (.neg (.mul (.const (-(w0e 0))) (.var 6))))
          (.neg (.mul (.const (w0e 0)) (.var 0)))) (.neg (.mul (.const 1) (.var 3)))) (.neg (.mul (.const (w0e 0)) (.var 2))))
          (.neg (.mul (.const 1) (.var 1)))) (.neg (.add (.add (.var 5) (.var 6)) (.neg (.add (.add (.var 0) (.var 3)) (.add (.var 2) (.var 1)))))))
          (.add (.var 7) (.neg (.add (.var 1) (.var 3))))) fun _ => by simp only [RE.ev]; qeqA
    refine R.eqv_trans key ?_
    have X1 : R.Eqv (lL + lg + -(la + lb' + (la' + lb))) (R.ofQ 0) := R.eqv_trans (R.add_respects hLG (R.eqv_refl _)) (R.sub_self_eqv _)
    have X2 : R.Eqv (lD + -(lb + lb')) (R.ofQ 0) := R.eqv_trans (R.add_respects hD (R.eqv_refl _)) (R.sub_self_eqv _)
    refine R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects X1)) X2) ?_
    generalize -(R.ofQ (invSucc 1) * ℓc) + -(R.ofQ (-(w0e 0)) * lg) + -(R.ofQ (w0e 0) * la) + -(R.ofQ 1 * lb') +
      -(R.ofQ (w0e 0) * la') + -(R.ofQ 1 * lb) = F
    exact RE.eqv [F] (e1 := .add (.add (.var 0) (.neg (.const 0))) (.const 0)) (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA
  have h := w_match_gen (betaM η N a) (betaM η N b) (betaM η N a') (betaM η N b') (alR (a + 1)) (Pmol η N (a + 1))
    (alR (b + 1)) (Pmol η N (b + 1)) (alR (a' + 1)) (Pmol η N (a' + 1)) (alR (b' + 1)) (Pmol η N (b' + 1))
    (R.eqv_refl _) (R.eqv_refl _) (R.eqv_refl _) (R.eqv_refl _) _ _ _ _ _ _ _ _ _ _ hE
  simp only [fpow, Upair, Aν, rpowNeg_exp, Nat.add_sub_cancel]
  exact h

/-- **`w e^{(ε−1)ℓ/2}` is `e^{(ε−1)ℓ_c/2}` times the `S(ε)` term of `(a, b′, a′, b)`** (`ε = 1/(e+1)`). -/
theorem w_matchε (η : Q) (N : Nat) (ℓc : R) (e : Nat) (a b a' b' : Nat) :
    R.Eqv (wPP (cMol (betaM η N) a b) (cMol (betaM η N) a' b') (θab a b) (θab a' b') * cl e (ellPP ℓc a b a' b'))
      (R.exp (R.ofQ (hqe e + -invSucc 1) * ℓc) * (fpow (w0e (invSucc e)) (Nat.gcd (ApP a b') (BpP a' b)) *
        (Upair (w0e (invSucc e)) η N a b' * Upair (w0e (invSucc e)) η N a' b))) := by
  have hLG := lnat_LG a b a' b'
  have hD := lnat_D b b'
  have hE : R.Eqv (-(R.ofQ (invSucc 1) * (R.lnat a + R.lnat b)) + -(R.ofQ (invSucc 1) * (R.lnat a' + R.lnat b')) +
      -(R.ofQ (invSucc 3) * (θab a b + θab a' b')) + R.ofQ (hqe e + -invSucc 1) * ellPP ℓc a b a' b')
      (R.ofQ (hqe e + -invSucc 1) * ℓc + -(R.ofQ (-(w0e (invSucc e))) * R.lnat (Nat.gcd (ApP a b') (BpP a' b) - 1)) +
        -(R.ofQ (w0e (invSucc e)) * R.lnat a) + -(R.ofQ 1 * R.lnat b') + -(R.ofQ (w0e (invSucc e)) * R.lnat a') +
          -(R.ofQ 1 * R.lnat b)) := by
    show R.Eqv (-(R.ofQ (invSucc 1) * (R.lnat a + R.lnat b)) + -(R.ofQ (invSucc 1) * (R.lnat a' + R.lnat b')) +
      -(R.ofQ (invSucc 3) * ((R.lnat b + R.lnat b + -(R.lnat a + R.lnat a)) + (R.lnat b' + R.lnat b' + -(R.lnat a' + R.lnat a')))) +
      R.ofQ (hqe e + -invSucc 1) * (ℓc + (R.lnat (LPP a b a' b' - 1) + R.lnat (LPP a b a' b' - 1)) +
        -(R.lnat ((b + 1) * (b' + 1) - 1) + R.lnat ((b + 1) * (b' + 1) - 1)))) _
    generalize R.lnat (LPP a b a' b' - 1) = lL at hLG ⊢
    generalize R.lnat (Nat.gcd (ApP a b') (BpP a' b) - 1) = lg at hLG ⊢
    generalize R.lnat ((b + 1) * (b' + 1) - 1) = lD at hD ⊢
    generalize R.lnat a = la at hLG ⊢; generalize R.lnat b = lb at hLG hD ⊢
    generalize R.lnat a' = la' at hLG ⊢; generalize R.lnat b' = lb' at hLG hD ⊢
    have key : R.Eqv (-(R.ofQ (invSucc 1) * (la + lb)) + -(R.ofQ (invSucc 1) * (la' + lb')) +
        -(R.ofQ (invSucc 3) * ((lb + lb + -(la + la)) + (lb' + lb' + -(la' + la')))) +
        R.ofQ (hqe e + -invSucc 1) * (ℓc + (lL + lL) + -(lD + lD)))
        (R.ofQ (hqe e + -invSucc 1) * ℓc + -(R.ofQ (-(w0e (invSucc e))) * lg) + -(R.ofQ (w0e (invSucc e)) * la) + -(R.ofQ 1 * lb') +
          -(R.ofQ (w0e (invSucc e)) * la') + -(R.ofQ 1 * lb) + R.ofQ (invSucc e + -1) * (lL + lg + -(la + lb' + (la' + lb))) +
            R.ofQ (1 + -invSucc e) * (lD + -(lb + lb'))) :=
      RE.eqv [la, lb, la', lb', ℓc, lL, lg, lD]
        (e1 := .add (.add (.add (.neg (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1))))
          (.neg (.mul (.const (invSucc 1)) (.add (.var 2) (.var 3)))))
          (.neg (.mul (.const (invSucc 3)) (.add (.add (.add (.var 1) (.var 1)) (.neg (.add (.var 0) (.var 0))))
            (.add (.add (.var 3) (.var 3)) (.neg (.add (.var 2) (.var 2))))))))
          (.mul (.const (hqe e + -invSucc 1)) (.add (.add (.var 4) (.add (.var 5) (.var 5))) (.neg (.add (.var 7) (.var 7))))))
        (e2 := .add (.add (.add (.add (.add (.add (.add (.mul (.const (hqe e + -invSucc 1)) (.var 4))
          (.neg (.mul (.const (-(w0e (invSucc e)))) (.var 6))))
          (.neg (.mul (.const (w0e (invSucc e))) (.var 0)))) (.neg (.mul (.const 1) (.var 3)))) (.neg (.mul (.const (w0e (invSucc e))) (.var 2))))
          (.neg (.mul (.const 1) (.var 1)))) (.mul (.const (invSucc e + -1)) (.add (.add (.var 5) (.var 6))
            (.neg (.add (.add (.var 0) (.var 3)) (.add (.var 2) (.var 1)))))))
          (.mul (.const (1 + -invSucc e)) (.add (.var 7) (.neg (.add (.var 1) (.var 3)))))) fun _ => by simp only [RE.ev]; qeqA
    refine R.eqv_trans key ?_
    have X1 : R.Eqv (lL + lg + -(la + lb' + (la' + lb))) (R.ofQ 0) := R.eqv_trans (R.add_respects hLG (R.eqv_refl _)) (R.sub_self_eqv _)
    have X2 : R.Eqv (lD + -(lb + lb')) (R.ofQ 0) := R.eqv_trans (R.add_respects hD (R.eqv_refl _)) (R.sub_self_eqv _)
    refine R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) X1))
      (R.mul_respects (R.eqv_refl _) X2)) ?_
    generalize R.ofQ (hqe e + -invSucc 1) * ℓc + -(R.ofQ (-(w0e (invSucc e))) * lg) + -(R.ofQ (w0e (invSucc e)) * la) +
      -(R.ofQ 1 * lb') + -(R.ofQ (w0e (invSucc e)) * la') + -(R.ofQ 1 * lb) = F
    exact RE.eqv [F] (e1 := .add (.add (.var 0) (.mul (.const (invSucc e + -1)) (.const 0))) (.mul (.const (1 + -invSucc e)) (.const 0)))
      (e2 := .var 0) fun _ => by simp only [RE.ev]; qeqA
  have h := w_match_gen (betaM η N a) (betaM η N b) (betaM η N a') (betaM η N b') (alR (a + 1)) (Pmol η N (a + 1))
    (alR (b + 1)) (Pmol η N (b + 1)) (alR (a' + 1)) (Pmol η N (a' + 1)) (alR (b' + 1)) (Pmol η N (b' + 1))
    (R.eqv_refl _) (R.eqv_refl _) (R.eqv_refl _) (R.eqv_refl _) _ _ _ _ _ _ _ _ _ _ hE
  simp only [fpow, Upair, Aν, rpowNeg_exp, Nat.add_sub_cancel]
  exact h

end Cx

end TDLean.Constructive
