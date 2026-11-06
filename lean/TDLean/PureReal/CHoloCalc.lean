/-
  TDLean.PureReal.CHoloCalc -- **H27: a calculus of holomorphic functions on a set, with no axioms at all** (the parts of
  `TDLean.Constructive.CxDerivRulesD`, `CxLogDerivHolo`, `CxPsiHolo`, `CxRDeriv`, `CxHoloCalc`, `CxRectCIF` and
  `CxWinding` the RH chain uses).

  * Sum, negative, **product** (`C.mulD`) and **inverse** (`C.invD`: `(1/F)' = −F'/F²` for `F` apart from `0` with a
    uniform rate, from `1/a − 1/c + F'h/c² = −(a − c − F'h)/(ac) + F'h(a − c)/(ac²)`) rules for `C.HasDerivOnD`,
    restriction (`C.hasDerivOnD_mono`) and congruence (`C.hasDerivOnD_congr`).
  * **`C.HoloOn D F`**: bounded, with a bounded derivative and an explicit modulus; closed under constants, the
    identity, sums, negatives, products and inverses (`C.holo_inv`), restriction and pointwise equality.

  Guards: `TDLean/Audit/PureRealWave65.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CBox

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def inv_rem_algL : CE := (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.neg (.mul (.var 4) (.mul (.var 1) (.var 1)))) (.var 5))))
def inv_rem_algR : CE := (.add (.add (.add (.neg (.mul (.mul (.var 0) (.var 1)) (.add (.add (.var 2) (.neg (.var 3))) (.neg (.mul (.var 4) (.var 5)))))) (.mul (.mul (.var 4) (.mul (.var 1) (.mul (.var 1) (.var 0)))) (.mul (.var 5) (.add (.var 2) (.neg (.var 3)))))) (.mul (.add (.var 1) (.neg (.mul (.mul (.var 4) (.mul (.var 1) (.var 1))) (.var 5)))) (.add (.mul (.var 2) (.var 0)) (.neg (.ofQ 1))))) (.mul (.add (.mul (.mul (.var 4) (.mul (.var 1) (.var 0))) (.var 5)) (.neg (.var 0))) (.add (.mul (.var 3) (.var 1)) (.neg (.ofQ 1)))))

theorem inv_rem_alg (ia ic a c g h : C) : Eqv ((ia + -ic) + -((-((g * (ic * ic))) * h))) (((-(((ia * ic) * ((a + -c) + -((g * h))))) + ((g * (ic * (ic * ia))) * (h * (a + -c)))) + ((ic + -(((g * (ic * ic)) * h))) * ((a * ia) + -(ofR (R.ofQ 1))))) + ((((g * (ic * ia)) * h) + -ia) * ((c * ic) + -(ofR (R.ofQ 1))))) := by
  have e : Eqv (inv_rem_algL.toC [ia, ic, a, c, g, h]) (inv_rem_algR.toC [ia, ic, a, c, g, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def addr_algL : CE := (.add (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 3)))) (.neg (.mul (.add (.var 4) (.var 5)) (.var 6))))
def addr_algR : CE := (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 4) (.var 6)))) (.add (.add (.var 2) (.neg (.var 3))) (.neg (.mul (.var 5) (.var 6)))))

theorem addr_alg (A1 A0 B1 B0 G1 G2 h : C) : Eqv (((A1 + B1) + -((A0 + B0))) + -(((G1 + G2) * h))) (((A1 + -A0) + -((G1 * h))) + ((B1 + -B0) + -((G2 * h)))) := by
  have e : Eqv (addr_algL.toC [A1, A0, B1, B0, G1, G2, h]) (addr_algR.toC [A1, A0, B1, B0, G1, G2, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def negr_algL : CE := (.add (.add (.neg (.var 0)) (.neg (.neg (.var 1)))) (.neg (.mul (.neg (.var 2)) (.var 3))))
def negr_algR : CE := (.neg (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 3)))))

theorem negr_alg (A1 A0 G h : C) : Eqv (-A1 + -(-A0) + -((-G) * h)) (-(A1 + -A0 + -(G * h))) := by
  have e : Eqv (negr_algL.toC [A1, A0, G, h]) (negr_algR.toC [A1, A0, G, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def const_algL : CE := (.add (.add (.var 0) (.neg (.var 0))) (.neg (.mul (.ofQ 0) (.var 1))))
def const_algR : CE := (.ofQ 0)

theorem const_alg (c h : C) : Eqv ((c + -c) + -(((ofR (R.ofQ 0)) * h))) (ofR (R.ofQ 0)) := by
  have e : Eqv (const_algL.toC [c, h]) (const_algR.toC [c, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


theorem Q.qn_mul (a b : Nat) : Q.Eqv (qn a * qn b) (qn (a * b)) := by pring

theorem abs_ofQ_mq (m : Nat) : R.Le (R.abs (R.ofQ (qn m))) (R.ofQ (qn m)) := R.abs_ofQ_le (Q.le_of_eqv (Q.abs_of_nonneg (Q.ofNat_nonneg m)))

theorem uci_congr {f g : R → C} {M : Nat} {ω : Nat → Nat} (h : UCI f M ω) (e : ∀ t, Eqv (f t) (g t)) : UCI g M ω :=
  fun k t t' a b hh => R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm (e t)) (neg_respects (eqv_symm (e t'))))) (h k t t' a b hh)

theorem rmul_le2 {a b c d : R} (hab : R.Le a b) (hcd : R.Le c d) (hb : R.Le (R.ofQ 0) b) (hc : R.Le (R.ofQ 0) c) :
    R.Le (a * c) (b * d) :=
  R.le_trans (R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.mul_le_mul_left hc hab) (R.mul_comm _ _)))
    (R.mul_le_mul_left hb hcd)

section
variable {D : C → Prop}

theorem hasDerivOnD_mono {D' : C → Prop} (hsub : ∀ z, D' z → D z) {F F' : (z : C) → D z → C} {ω : Nat → Nat}
    (hF : HasDerivOnD D F F' ω) : HasDerivOnD D' (fun z hz => F z (hsub z hz)) (fun z hz => F' z (hsub z hz)) ω :=
  fun k z h hz hzh hh => hF k z h (hsub z hz) (hsub _ hzh) hh

theorem hasDerivOnD_congr {F F' G : (z : C) → D z → C} {ω : Nat → Nat} (hF : HasDerivOnD D F G ω)
    (e : ∀ z hz, Eqv (F z hz) (F' z hz)) : HasDerivOnD D F' G ω :=
  fun k z h hz hzh hh => R.le_of_eqv_of_le (n1_respects (add_respects (add_respects (eqv_symm (e _ _)) (neg_respects (eqv_symm (e _ _))))
    (eqv_refl _))) (hF k z h hz hzh hh)

theorem const_hasDerivOnD (D : C → Prop) (c : C) : HasDerivOnD D (fun _ _ => c) (fun _ _ => ofR (R.ofQ 0)) (fun _ => 0) :=
  fun k _ h _ _ _ => R.le_trans (R.le_of_eqv (n1_zero_eqv (const_alg c h))) (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg k)) (n1_nonneg _))

theorem one_le_mq1 : R.Le (n1 (ofR (R.ofQ 1))) (R.ofQ (qn 1)) := n1_one_le

theorem zero_le_mq0 : R.Le (n1 (ofR (R.ofQ 0))) (R.ofQ (qn 0)) :=
  R.le_trans (R.le_of_eqv (n1_zero_eqv (eqv_refl _))) (R.ofQ_le (by decide))

theorem bd_add {a b : C} {A B : Nat} (ha : R.Le (n1 a) (R.ofQ (qn A))) (hb : R.Le (n1 b) (R.ofQ (qn B))) :
    R.Le (n1 (a + b)) (R.ofQ (qn (A + B))) :=
  R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add ha hb) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by pring)))))

theorem bd_mul {a b : C} {A B : Nat} (ha : R.Le (n1 a) (R.ofQ (qn A))) (hb : R.Le (n1 b) (R.ofQ (qn B))) :
    R.Le (n1 (a * b)) (R.ofQ (qn (A * B))) :=
  R.le_trans (n1_mul_le_of ha hb) (R.ofQ_le (Q.le_of_eqv (Q.qn_mul _ _)))

theorem bd_neg {a : C} {A : Nat} (ha : R.Le (n1 a) (R.ofQ (qn A))) : R.Le (n1 (-a)) (R.ofQ (qn A)) := R.le_of_eqv_of_le (n1_neg _) ha

/-! ### Sum, product and inverse rules -/

/-- **`(F + G)' = F' + G'`.** -/
theorem addD {F F' G G' : (z : C) → D z → C} {ωF ωG : Nat → Nat} (hF : HasDerivOnD D F F' ωF) (hG : HasDerivOnD D G G' ωG) :
    HasDerivOnD D (fun z hz => F z hz + G z hz) (fun z hz => F' z hz + G' z hz) (fun k => ωF (2 * k + 1) + ωG (2 * k + 1)) := by
  intro k z h hz hzh hh
  have e1 := hF (2 * k + 1) z h hz hzh (R.le_trans hh (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _))))
  have e2 := hG (2 * k + 1) z h hz hzh (R.le_trans hh (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _))))
  refine R.le_of_eqv_of_le (n1_respects (addr_alg _ _ _ _ _ _ _)) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add e1 e2) (R.le_of_eqv ?_)))
  exact RE.eqv [n1 h] (e1 := .add (.mul (.const (invSucc (2 * k + 1))) (.var 0)) (.mul (.const (invSucc (2 * k + 1))) (.var 0)))
    (e2 := .mul (.const (invSucc k)) (.var 0)) fun v => by
      show Q.Eqv (invSucc (2 * k + 1) * v 0 + invSucc (2 * k + 1) * v 0) (invSucc k * v 0)
      generalize v 0 = x; pring

/-- **`(−F)' = −F'`.** -/
theorem negD {F F' : (z : C) → D z → C} {ω : Nat → Nat} (hF : HasDerivOnD D F F' ω) :
    HasDerivOnD D (fun z hz => -F z hz) (fun z hz => -F' z hz) ω := fun k z h hz hzh hh =>
  R.le_of_eqv_of_le (R.eqv_trans (n1_respects (negr_alg _ _ _ _)) (n1_neg _)) (hF k z h hz hzh hh)

end

/-- `n1 (F(z+h) − F z) ≤ (B'+1) n1 h` from the remainder at any precision. -/
theorem diff_le_of_rem {a c g h : C} {B' K : Nat} (hg : R.Le (n1 g) (R.ofQ (qn B')))
    (hr : R.Le (n1 (a + -c + -(g * h))) (R.ofQ (invSucc K) * n1 h)) : R.Le (n1 (a + -c)) (R.ofQ (qn (B' + 1)) * n1 h) :=
  R.le_of_eqv_of_le (n1_respects (diff_eqv a c g h)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans hr (R.mul_le_mul_right_ofQ (Q.invSucc_le_one _) (n1_nonneg _))) (n1_mul_le_ofQ hg))
      (R.le_of_eqv (RE.eqv [n1 h] (e1 := .add (.mul (.const 1) (.var 0)) (.mul (.const (qn B')) (.var 0)))
        (e2 := .mul (.const (qn (B' + 1))) (.var 0)) fun v => by
          show Q.Eqv (1 * v 0 + qn B' * v 0) (qn (B' + 1) * v 0)
          generalize v 0 = x; pring))))

theorem three_err (k : Nat) (n : R) :
    R.Eqv (R.ofQ (invSucc (3 * k + 2)) * n + R.ofQ (invSucc (3 * k + 2)) * n + R.ofQ (invSucc (3 * k + 2)) * n) (R.ofQ (invSucc k) * n) :=
  RE.eqv [n] (e1 := .add (.add (.mul (.const (invSucc (3 * k + 2))) (.var 0)) (.mul (.const (invSucc (3 * k + 2))) (.var 0)))
      (.mul (.const (invSucc (3 * k + 2))) (.var 0))) (e2 := .mul (.const (invSucc k)) (.var 0)) fun v => by
    show Q.Eqv (invSucc (3 * k + 2) * v 0 + invSucc (3 * k + 2) * v 0 + invSucc (3 * k + 2) * v 0) (invSucc k * v 0)
    generalize v 0 = x; pring

theorem two_err (k : Nat) (n : R) :
    R.Eqv (R.ofQ (invSucc (2 * k + 1)) * n + R.ofQ (invSucc (2 * k + 1)) * n) (R.ofQ (invSucc k) * n) :=
  RE.eqv [n] (e1 := .add (.mul (.const (invSucc (2 * k + 1))) (.var 0)) (.mul (.const (invSucc (2 * k + 1))) (.var 0)))
    (e2 := .mul (.const (invSucc k)) (.var 0)) fun v => by
    show Q.Eqv (invSucc (2 * k + 1) * v 0 + invSucc (2 * k + 1) * v 0) (invSucc k * v 0)
    generalize v 0 = x; pring

/-- `B (X n) n ≤ e n` from `(B X) n ≤ e`. -/
theorem quad_small {B X : Nat} {n : R} {e : Q} (hn : R.Le (R.ofQ 0) n) (hs : R.Le (R.ofQ (qn (B * X)) * n) (R.ofQ e)) :
    R.Le (R.ofQ (qn B) * ((R.ofQ (qn X) * n) * n)) (R.ofQ e * n) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [n] (e1 := .mul (.const (qn B)) (.mul (.mul (.const (qn X)) (.var 0)) (.var 0)))
    (e2 := .mul (.mul (.const (qn (B * X))) (.var 0)) (.var 0)) fun v => by
      show Q.Eqv (qn B * ((qn X * v 0) * v 0)) ((qn (B * X) * v 0) * v 0)
      generalize v 0 = x; pring)) ?_
  exact R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.mul_le_mul_left hn hs) (R.mul_comm _ _))

section
variable {D : C → Prop}

/-- **The product rule on a set**: `(F G)' = F' G + F G'` for `F, G, F', G'` bounded on `D`. -/
theorem mulD {F F' G G' : (z : C) → D z → C} {ωF ωG : Nat → Nat} {BF BF' BG BG' : Nat}
    (hF : HasDerivOnD D F F' ωF) (hG : HasDerivOnD D G G' ωG)
    (hBF : ∀ z hz, R.Le (n1 (F z hz)) (R.ofQ (qn BF))) (hBF' : ∀ z hz, R.Le (n1 (F' z hz)) (R.ofQ (qn BF')))
    (hBG : ∀ z hz, R.Le (n1 (G z hz)) (R.ofQ (qn BG))) (hBG' : ∀ z hz, R.Le (n1 (G' z hz)) (R.ofQ (qn BG'))) :
    HasDerivOnD D (fun z hz => F z hz * G z hz) (fun z hz => F' z hz * G z hz + F z hz * G' z hz)
      (fun k => ωF (BG * (3 * k + 2 + 1)) + ωG (BF * (3 * k + 2 + 1)) + BG' * (BF' + 1) * (3 * k + 2 + 1)) := by
  intro k z h hz hzh hh
  have hn := n1_nonneg h
  have h1 := R.le_trans hh (R.ofQ_le (Q.invSucc_anti (Nat.le_trans (Nat.le_add_right (ωF (BG * (3 * k + 2 + 1))) (ωG (BF * (3 * k + 2 + 1))))
    (Nat.le_add_right _ _))))
  have h2 := R.le_trans hh (R.ofQ_le (Q.invSucc_anti (Nat.le_trans (Nat.le_add_left (ωG (BF * (3 * k + 2 + 1))) (ωF (BG * (3 * k + 2 + 1))))
    (Nat.le_add_right _ _))))
  have h3 := R.le_trans hh (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left (BG' * (BF' + 1) * (3 * k + 2 + 1))
    (ωF (BG * (3 * k + 2 + 1)) + ωG (BF * (3 * k + 2 + 1))))))
  have DF := hF _ z h hz hzh h1
  have DG := hG _ z h hz hzh h2
  have T1 := R.le_trans (n1_mul_le_ofQ (hBF _ hzh)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) DG) (scale_err hn))
  have T2 := R.le_trans (n1_mul_le_ofQ (hBG _ hz)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) DF) (scale_err hn))
  have hac := diff_le_of_rem (hBF' z hz) DF
  have T3 : R.Le (n1 (G' z hz * ((F (z + h) hzh + -F z hz) * h))) (R.ofQ (invSucc (3 * k + 2)) * n1 h) :=
    R.le_trans (n1_mul_le_ofQ (hBG' z hz)) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
      (R.le_trans (n1_mul_le _ _) (rmul_le2 hac (R.le_refl _) (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hn) (n1_nonneg _))))
      (quad_small hn (small_mul h3)))
  exact R.le_of_eqv_of_le (n1_respects (prod_rem_eqv _ _ _ _ _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add T1 T2)) T3) (R.le_of_eqv (three_err k _))))

theorem inv_core {ia ic a c g h : C} {K BF' k : Nat} (ia1 : Eqv (a * ia) (ofR (R.ofQ 1))) (ic1 : Eqv (c * ic) (ofR (R.ofQ 1)))
    (nia : R.Le (n1 ia) (R.ofQ (qn (2 * (K + 1))))) (nic : R.Le (n1 ic) (R.ofQ (qn (2 * (K + 1)))))
    (hg : R.Le (n1 g) (R.ofQ (qn BF')))
    (DF : R.Le (n1 (a + -c + -(g * h))) (R.ofQ (invSucc ((2 * (K + 1)) * (2 * (K + 1)) * (2 * k + 1 + 1))) * n1 h))
    (h2 : R.Le (n1 h) (R.ofQ (invSucc (BF' * ((2 * (K + 1)) * ((2 * (K + 1)) * (2 * (K + 1)))) * (BF' + 1) * (2 * k + 1 + 1))))) :
    R.Le (n1 (ia + -ic + -((-(g * (ic * ic))) * h))) (R.ofQ (invSucc k) * n1 h) := by
  have hn := n1_nonneg h
  have hac := diff_le_of_rem hg DF
  have e1 : R.Le (n1 ((ic + -((g * (ic * ic)) * h)) * (a * ia + -ofR (R.ofQ 1)))) (R.ofQ 0) :=
    R.le_of_eqv (n1_zero_eqv (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (add_respects ia1 (eqv_refl _)) (sub_self_zero _))) (mul_zero_c _)))
  have e2 : R.Le (n1 (((g * (ic * ia)) * h + -ia) * (c * ic + -ofR (R.ofQ 1)))) (R.ofQ 0) :=
    R.le_of_eqv (n1_zero_eqv (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (add_respects ic1 (eqv_refl _)) (sub_self_zero _))) (mul_zero_c _)))
  have hP : R.Le (n1 (ia * ic)) (R.ofQ (qn ((2 * (K + 1)) * (2 * (K + 1))))) := bd_mul nia nic
  have hQ : R.Le (n1 (g * (ic * (ic * ia)))) (R.ofQ (qn (BF' * ((2 * (K + 1)) * ((2 * (K + 1)) * (2 * (K + 1))))))) :=
    bd_mul hg (bd_mul nic (bd_mul nic nia))
  have T1 := R.le_of_eqv_of_le (n1_neg _) (R.le_trans (n1_mul_le_ofQ hP) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) DF)
    (scale_err hn)))
  have T2 := R.le_trans (n1_mul_le_ofQ hQ) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _))
    (R.le_trans (n1_mul_le _ _) (R.le_of_eqv_of_le (R.mul_comm _ _) (rmul_le2 hac (R.le_refl _)
      (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _)) hn) hn)))) (quad_small hn (small_mul h2)))
  refine R.le_of_eqv_of_le (n1_respects (inv_rem_alg _ _ _ _ _ _)) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans
    (n1_add_le _ _) (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add T1 T2)) e1)) e2) (R.le_of_eqv ?_)))
  exact R.eqv_trans (add_zero_r _) (R.eqv_trans (add_zero_r _) (two_err k _))

/-- **The inverse rule on a set**: `(1/F)' = −F'/F²` for `F` apart from `0` on `D` with the uniform rate `1/(K+1)` and
`F'` bounded. -/
theorem invD {F F' : (z : C) → D z → C} {ωF : Nat → Nat} {K BF' : Nat}
    (hF : HasDerivOnD D F F' ωF) (hBF' : ∀ z hz, R.Le (n1 (F' z hz)) (R.ofQ (qn BF')))
    (ha : ∀ z hz, R.Le (R.ofQ (invSucc K)) (n1 (F z hz))) :
    HasDerivOnD D (fun z hz => invA (F z hz) ⟨K, ha z hz⟩)
      (fun z hz => -(F' z hz * (invA (F z hz) ⟨K, ha z hz⟩ * invA (F z hz) ⟨K, ha z hz⟩)))
      (fun k => ωF ((2 * (K + 1)) * (2 * (K + 1)) * (2 * k + 1 + 1)) +
        BF' * ((2 * (K + 1)) * ((2 * (K + 1)) * (2 * (K + 1)))) * (BF' + 1) * (2 * k + 1 + 1)) :=
  fun _ z h hz hzh hh =>
    inv_core (mul_invA _ _) (mul_invA _ _) (n1_invA_le _ _) (n1_invA_le _ _) (hBF' z hz)
      (hF _ z h hz hzh (R.le_trans hh (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _)))))
      (R.le_trans hh (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _))))

end

/-! ### Holomorphic functions on a set -/

/-- **Holomorphic on `D`**: bounded, with a bounded derivative and an explicit modulus. -/
def HoloOn (D : C → Prop) (F : (z : C) → D z → C) : Prop :=
  ∃ (G : (z : C) → D z → C) (ω : Nat → Nat) (B B' : Nat), HasDerivOnD D F G ω ∧
    (∀ z hz, R.Le (n1 (F z hz)) (R.ofQ (qn B))) ∧ (∀ z hz, R.Le (n1 (G z hz)) (R.ofQ (qn B')))

section
variable {D : C → Prop}

theorem HoloOn.of {F G : (z : C) → D z → C} {ω : Nat → Nat} {B B' : Nat} (h : HasDerivOnD D F G ω)
    (hB : ∀ z hz, R.Le (n1 (F z hz)) (R.ofQ (qn B))) (hB' : ∀ z hz, R.Le (n1 (G z hz)) (R.ofQ (qn B'))) : HoloOn D F :=
  ⟨G, ω, B, B', h, hB, hB'⟩

theorem holo_mono {D' : C → Prop} (hsub : ∀ z, D' z → D z) {F : (z : C) → D z → C} (h : HoloOn D F) :
    HoloOn D' (fun z hz => F z (hsub z hz)) := by
  obtain ⟨_, _, _, _, hd, hb, hb'⟩ := h
  exact ⟨_, _, _, _, hasDerivOnD_mono hsub hd, fun z hz => hb _ _, fun z hz => hb' _ _⟩

/-- Pointwise equal functions are holomorphic together. -/
theorem holo_congr {F F' : (z : C) → D z → C} (h : HoloOn D F) (e : ∀ z hz, Eqv (F z hz) (F' z hz)) : HoloOn D F' := by
  obtain ⟨G, ω, B, B', hd, hb, hb'⟩ := h
  exact ⟨G, ω, B, B', hasDerivOnD_congr hd e, fun z hz => R.le_of_eqv_of_le (n1_respects (eqv_symm (e z hz))) (hb z hz), hb'⟩

theorem holo_const (c : C) {B : Nat} (hc : R.Le (n1 c) (R.ofQ (qn B))) : HoloOn D (fun _ _ => c) :=
  ⟨_, _, B, 0, const_hasDerivOnD D c, fun _ _ => hc, fun _ _ => zero_le_mq0⟩

theorem holo_id {B : Nat} (hD : ∀ z, D z → R.Le (n1 z) (R.ofQ (qn B))) : HoloOn D (fun z _ => z) :=
  ⟨_, _, B, 1, id_hasDerivOnD D, fun z hz => hD z hz, fun _ _ => one_le_mq1⟩

theorem holo_add {F G : (z : C) → D z → C} (hF : HoloOn D F) (hG : HoloOn D G) : HoloOn D (fun z hz => F z hz + G z hz) := by
  obtain ⟨_, _, _, _, d1, b1, b1'⟩ := hF
  obtain ⟨_, _, _, _, d2, b2, b2'⟩ := hG
  exact ⟨_, _, _, _, addD d1 d2, fun z hz => bd_add (b1 z hz) (b2 z hz), fun z hz => bd_add (b1' z hz) (b2' z hz)⟩

theorem holo_neg {F : (z : C) → D z → C} (hF : HoloOn D F) : HoloOn D (fun z hz => -F z hz) := by
  obtain ⟨_, _, _, _, d1, b1, b1'⟩ := hF
  exact ⟨_, _, _, _, negD d1, fun z hz => bd_neg (b1 z hz), fun z hz => bd_neg (b1' z hz)⟩

theorem holo_mul {F G : (z : C) → D z → C} (hF : HoloOn D F) (hG : HoloOn D G) : HoloOn D (fun z hz => F z hz * G z hz) := by
  obtain ⟨_, _, _, _, d1, b1, b1'⟩ := hF
  obtain ⟨_, _, _, _, d2, b2, b2'⟩ := hG
  exact ⟨_, _, _, _, mulD d1 d2 b1 b1' b2 b2', fun z hz => bd_mul (b1 z hz) (b2 z hz),
    fun z hz => bd_add (bd_mul (b1' z hz) (b2 z hz)) (bd_mul (b1 z hz) (b2' z hz))⟩

theorem inv_bdK {z : C} {K : Nat} (a : Apart0 z) (ha : a.k = K) : R.Le (n1 (invA z a)) (R.ofQ (qn (2 * (K + 1)))) :=
  ha ▸ n1_invA_le z a

/-- **`1/F` is holomorphic** where `F` is, if `F` is apart from `0` with a uniform rate. -/
theorem holo_inv {F : (z : C) → D z → C} (hF : HoloOn D F) {K : Nat} (ha : ∀ z hz, R.Le (R.ofQ (invSucc K)) (n1 (F z hz))) :
    HoloOn D (fun z hz => invA (F z hz) ⟨K, ha z hz⟩) := by
  obtain ⟨_, _, _, _, d1, _, b1'⟩ := hF
  exact ⟨_, _, _, _, invD d1 b1' ha, fun z hz => inv_bdK ⟨K, ha z hz⟩ rfl,
    fun z hz => bd_neg (bd_mul (b1' z hz) (bd_mul (inv_bdK ⟨K, ha z hz⟩ rfl) (inv_bdK ⟨K, ha z hz⟩ rfl)))⟩

end

end C

end TDLean.PureReal
