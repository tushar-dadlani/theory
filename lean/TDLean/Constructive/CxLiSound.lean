/-
  TDLean.Constructive.CxLiSound -- **W1040: soundness of the Li certificate** (move 14, L2).

  `Cx.li_cert_sound`: if `Cx.liCertOK N … = true` and the moments `m_k(1/2)`, `m_k(0)` (`k < N`) lie in the
  given rational balls, then `λ_{m+1} ≥ ĝ_m − D_m` for every `m < N` (and `ĝ_m − D_m > 0` is checked).
  Steps: the Taylor coefficients `a_j` (`Cx.li_xiA_bd`), the coefficients `c_k` of `φ` (`Cx.li_cPhi_bd`), the
  recursion as a Cauchy product `(λ ∗ c)_n = (n+1)c_{n+1}` (`Cx.li_conv_rec`), the residual bound
  (`Cx.li_sigma_bd`), the product with `ψ̂` (`Cx.li_delta_eq`, from `Cx.conv_assoc`), and the induction
  (`Cx.li_delta_bd`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiCert

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem qSum_congrQ {f g : Nat → Q} : ∀ n, (∀ i, i < n → Q.Eqv (f i) (g i)) → Q.Eqv (qSum f n) (qSum g n)
  | 0, _ => Q.eqv_refl _
  | n + 1, h => Q.add_respects (qSum_congrQ n fun i hi => h i (by omega)) (h n (by omega))

/-! ## `|·|` -/

theorem li_abs_sub0 (q : Q) : R.Le (R.abs (R.ofQ q + -R.ofQ q)) (R.ofQ 0) :=
  R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const q) (.neg (.const q))) (e2 := .const 0)
    fun v => by qr2)) (R.abs_of_nonneg (R.le_refl _)))

theorem li_abs_mulQ (x : R) {w : Q} (hw : Q.Le 0 w) : R.Eqv (R.abs (x * R.ofQ w)) (R.abs x * R.ofQ w) :=
  R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg (R.ofQ_le hw)))

theorem li_abs_ofQ (q : Q) : R.Le (R.abs (R.ofQ q)) (R.ofQ (Q.abs q)) := R.abs_ofQ_le (Q.le_refl _)

theorem li_abs_mul_le {x y : R} {a b : Q} (hx : R.Le (R.abs x) (R.ofQ a)) (hy : R.Le (R.abs y) (R.ofQ b)) :
    R.Le (R.abs (x * y)) (R.ofQ (a * b)) :=
  R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (prod_hi hx hy (R.abs_nonneg _) (R.abs_nonneg _))

theorem li_abs_add_le {x y : R} {a b : Q} (hx : R.Le (R.abs x) (R.ofQ a)) (hy : R.Le (R.abs y) (R.ofQ b)) :
    R.Le (R.abs (x + y)) (R.ofQ (a + b)) :=
  R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx hy) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const a) (.const b)) (e2 := .const (a + b)) fun _ => Q.eqv_refl _)))

/-! ## The coefficients `a_j` -/

section
variable {N : Nat} {mH m0 rH r0 : List Q}
  (hmom : ∀ k, k < N → R.Le (R.abs (liMomH k + -R.ofQ (liG mH k))) (R.ofQ (liG rH k)) ∧
    R.Le (R.abs (liMom0 k + -R.ofQ (liG m0 k))) (R.ofQ (liG r0 k)))

include hmom in
theorem li_xiL_bd {k : Nat} (hk : k < N) :
    R.Le (R.abs (xiL k + -R.ofQ (liLt mH m0 k))) (R.ofQ (liLr rH r0 k)) := by
  obtain ⟨hA, hB⟩ := hmom k hk
  have hw : Q.Le 0 (⟨1, liD k, liD_pos k⟩ : Q) := by
    show ((0 : Q).num) * ((liD k : Nat) : Int) ≤ (1 : Int) * (((0 : Q).den : Nat) : Int)
    simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega
  have hs : R.Le (R.abs (liSg k (liMom0 k) + -R.ofQ (liSgQ k (liG m0 k)))) (R.ofQ (liG r0 k)) := by
    unfold liSg liSgQ
    by_cases h : k % 2 = 0
    · rw [if_pos h, if_pos h]; exact hB
    · rw [if_neg h, if_neg h]
      refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [liMom0 k] (e1 := .add (.neg (.var 0))
        (.neg (.const (-liG m0 k)))) (e2 := .neg (.add (.var 0) (.neg (.const (liG m0 k))))) fun v => by qr2))
        (R.abs_neg_eqv _)) hB
  show R.Le (R.abs ((liMomH k + liSg k (liMom0 k)) * R.ofQ ⟨1, liD k, liD_pos k⟩ +
    -R.ofQ ((liG mH k + liSgQ k (liG m0 k)) * ⟨1, liD k, liD_pos k⟩))) (R.ofQ ((liG rH k + liG r0 k) * ⟨1, liD k, liD_pos k⟩))
  generalize (⟨1, liD k, liD_pos k⟩ : Q) = w at hw ⊢
  generalize liSgQ k (liG m0 k) = sq at hs ⊢
  generalize liSg k (liMom0 k) = sB at hs ⊢
  generalize liG mH k = a at hA ⊢
  generalize liG rH k = ra at hA ⊢
  generalize liG r0 k = rb at hs ⊢
  have e : R.Eqv ((liMomH k + sB) * R.ofQ w + -R.ofQ ((a + sq) * w)) (((liMomH k + -R.ofQ a) + (sB + -R.ofQ sq)) * R.ofQ w) :=
    RE.eqv [liMomH k, sB] (e1 := .add (.mul (.add (.var 0) (.var 1)) (.const w)) (.neg (.const ((a + sq) * w))))
      (e2 := .mul (.add (.add (.var 0) (.neg (.const a))) (.add (.var 1) (.neg (.const sq)))) (.const w)) fun v => by qr2
  refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects e) (li_abs_mulQ _ hw)) ?_
  refine R.le_trans (R.mul_le_mul_nonneg (li_abs_add_le hA hs) (R.ofQ_le hw)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (ra + rb)) (.const w)) (e2 := .const ((ra + rb) * w)) fun _ => Q.eqv_refl _

include hmom in
theorem li_xiA_bd : ∀ j, j ≤ N → R.Le (R.abs (xiA j + -R.ofQ (liAt mH m0 j))) (R.ofQ (liAr rH r0 j))
  | 0, _ => li_abs_sub0 _
  | 1, hj => by
    have h0 := li_xiL_bd hmom (k := 0) (by omega)
    show R.Le (R.abs (xiL 0 * R.ofQ (invSucc 1) + -R.ofQ (liLt mH m0 0 * invSucc 1))) (R.ofQ (liLr rH r0 0 * invSucc 1))
    have e : R.Eqv (xiL 0 * R.ofQ (invSucc 1) + -R.ofQ (liLt mH m0 0 * invSucc 1))
        ((xiL 0 + -R.ofQ (liLt mH m0 0)) * R.ofQ (invSucc 1)) :=
      RE.eqv [xiL 0] (e1 := .add (.mul (.var 0) (.const (invSucc 1))) (.neg (.const (liLt mH m0 0 * invSucc 1))))
        (e2 := .mul (.add (.var 0) (.neg (.const (liLt mH m0 0)))) (.const (invSucc 1))) fun v => by qr2
    refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects e) (li_abs_mulQ _ (invSucc_nonneg 1))) ?_
    exact R.le_trans (R.mul_le_mul_nonneg h0 (R.ofQ_le (invSucc_nonneg 1))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (liLr rH r0 0)) (.const (invSucc 1))) (e2 := .const (liLr rH r0 0 * invSucc 1)) fun _ => Q.eqv_refl _))
  | j + 2, hj => by
    have h1 := li_xiL_bd hmom (k := j + 1) (by omega)
    have h0 := li_xiL_bd hmom (k := j) (by omega)
    show R.Le (R.abs ((xiL (j + 1) + xiL j) * R.ofQ (invSucc 1) + -R.ofQ ((liLt mH m0 (j + 1) + liLt mH m0 j) * invSucc 1)))
      (R.ofQ ((liLr rH r0 (j + 1) + liLr rH r0 j) * invSucc 1))
    have e : R.Eqv ((xiL (j + 1) + xiL j) * R.ofQ (invSucc 1) + -R.ofQ ((liLt mH m0 (j + 1) + liLt mH m0 j) * invSucc 1))
        (((xiL (j + 1) + -R.ofQ (liLt mH m0 (j + 1))) + (xiL j + -R.ofQ (liLt mH m0 j))) * R.ofQ (invSucc 1)) :=
      RE.eqv [xiL (j + 1), xiL j] (e1 := .add (.mul (.add (.var 0) (.var 1)) (.const (invSucc 1)))
          (.neg (.const ((liLt mH m0 (j + 1) + liLt mH m0 j) * invSucc 1))))
        (e2 := .mul (.add (.add (.var 0) (.neg (.const (liLt mH m0 (j + 1))))) (.add (.var 1) (.neg (.const (liLt mH m0 j)))))
          (.const (invSucc 1))) fun v => by qr2
    refine R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects e) (li_abs_mulQ _ (invSucc_nonneg 1))) ?_
    exact R.le_trans (R.mul_le_mul_nonneg (li_abs_add_le h1 h0) (R.ofQ_le (invSucc_nonneg 1))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (liLr rH r0 (j + 1) + liLr rH r0 j)) (.const (invSucc 1)))
      (e2 := .const ((liLr rH r0 (j + 1) + liLr rH r0 j) * invSucc 1)) fun _ => Q.eqv_refl _))

/-! ## The coefficients `c_k` -/

include hmom in
theorem li_cPhi_bd {ct cr : List Q}
    (h1 : ∀ k, k < N → Q.Eqv (qSumN (fun j => mq (liBinF k j) * liAt mH m0 (j + 1)) (k + 1)) (liG ct (k + 1)))
    (h2 : ∀ k, k < N → Q.Le (qSumN (fun j => mq (liBinF k j) * liAr rH r0 (j + 1)) (k + 1)) (liG cr (k + 1))) :
    ∀ k, k ≤ N → R.Le (R.abs (cPhi k + -R.ofQ (liCT ct k))) (R.ofQ (liCR cr k))
  | 0, _ => li_abs_sub0 _
  | k + 1, hk => by
    have hA := li_xiA_bd hmom
    show R.Le (R.abs (liSum (fun j => R.ofQ (mq (bin k j)) * xiA (j + 1)) (k + 1) + -R.ofQ (liG ct (k + 1))))
      (R.ofQ (liG cr (k + 1)))
    have eT : R.Eqv (R.ofQ (liG ct (k + 1))) (liSum (fun j => R.ofQ (mq (bin k j)) * R.ofQ (liAt mH m0 (j + 1))) (k + 1)) :=
      R.eqv_trans (R.ofQ_eqv (Q.eqv_symm (h1 k (by omega)))) (R.eqv_trans (qSumN_ofQ _ _) (liSum_congrE _ fun j hj => by
        rw [liBinF_eq (by omega)]
        exact RE.eqv [] (e1 := .const (mq (bin k j) * liAt mH m0 (j + 1)))
          (e2 := .mul (.const (mq (bin k j))) (.const (liAt mH m0 (j + 1)))) fun _ => Q.eqv_refl _))
    have eD : R.Eqv (liSum (fun j => R.ofQ (mq (bin k j)) * xiA (j + 1)) (k + 1) + -R.ofQ (liG ct (k + 1)))
        (liSum (fun j => R.ofQ (mq (bin k j)) * (xiA (j + 1) + -R.ofQ (liAt mH m0 (j + 1)))) (k + 1)) := by
      refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects eT)) (R.eqv_trans (R.add_respects (R.eqv_refl _)
        (R.eqv_symm (liSum_negE _ _))) (R.eqv_trans (R.eqv_symm (liSum_addE _ _ _)) (liSum_congrE _ fun j _ => ?_)))
      exact RE.eqv [R.ofQ (mq (bin k j)), xiA (j + 1), R.ofQ (liAt mH m0 (j + 1))]
        (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
        (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))) fun v => by qr2
    refine R.le_of_eqv_of_le (R.abs_respects eD) (R.le_trans (liSum_abs_le (b := fun j => mq (bin k j) * liAr rH r0 (j + 1))
      (k + 1) fun j hj => ?_) (R.le_trans (R.le_of_eqv (R.ofQ_eqv (Q.eqv_symm (Q.eqv_trans (qSumN_le_qSum _ _) ?_))))
        (R.ofQ_le (h2 k (by omega)))))
    · exact R.le_of_eqv_of_le (R.abs_mul_eqv _ _) (prod_hi (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))))
        (hA (j + 1) (by omega)) (R.abs_nonneg _) (R.abs_nonneg _))
    · exact qSum_congrQ (k + 1) fun j hj => by rw [liBinF_eq (by omega)]; exact Q.eqv_refl _

end

/-! ## The recursion as a Cauchy product -/

/-- `g_m = λ_{m+1}`. -/
abbrev liGs (m : Nat) : R := liL (m + 1)

/-- **`(λ ∗ c)_n = (n+1) c_{n+1}`**: Li's recursion. -/
theorem li_conv_rec (n : Nat) : R.Eqv (conv liGs cPhi n) (R.ofQ (mq (n + 1)) * cPhi (n + 1)) := by
  rw [conv_last, Nat.sub_self]
  show R.Eqv (liSum (fun i => liL (i + 1) * cPhi (n - i)) n + liL (n + 1) * R.ofQ (invSucc 1)) _
  rw [liL_succ n]
  exact RE.eqv [liSum (fun i => liL (i + 1) * cPhi (n - i)) n, cPhi (n + 1)]
    (e1 := .add (.var 0) (.mul (.mul (.const (mq 2)) (.add (.mul (.const (mq (n + 1))) (.var 1)) (.neg (.var 0))))
      (.const (invSucc 1))))
    (e2 := .mul (.const (mq (n + 1))) (.var 1)) fun v => by qrc

/-- `Δ_m = λ_{m+1} − ĝ_m`. -/
abbrev liDel (gh : List Q) (m : Nat) : R := liL (m + 1) + -R.ofQ (liG gh m)

theorem li_conv_split (gh : List Q) (n : Nat) :
    R.Eqv (conv (liDel gh) cPhi n)
      (R.ofQ (mq (n + 1)) * cPhi (n + 1) + -liSum (fun i => R.ofQ (liG gh i) * cPhi (n - i)) (n + 1)) := by
  unfold conv
  refine R.eqv_trans (liSum_congrE _ fun i _ => (RE.eqv [liL (i + 1), R.ofQ (liG gh i), cPhi (n - i)]
    (e1 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2)) (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2))))
    fun v => by qr2 : R.Eqv ((liL (i + 1) + -R.ofQ (liG gh i)) * cPhi (n - i))
      (liL (i + 1) * cPhi (n - i) + -(R.ofQ (liG gh i) * cPhi (n - i))))) ?_
  refine R.eqv_trans (liSum_addE _ _ _) (R.add_respects (li_conv_rec n) (liSum_negE _ _))

/-! ## The residual -/

section
variable {N : Nat} {ct cr gh ps E sb D : List Q}
  (hc : ∀ k, k ≤ N → R.Le (R.abs (cPhi k + -R.ofQ (liCT ct k))) (R.ofQ (liCR cr k)))

theorem li_ofQ_mul (a b : Q) : R.Eqv (R.ofQ (a * b)) (R.ofQ a * R.ofQ b) :=
  RE.eqv [] (e1 := .const (a * b)) (e2 := .mul (.const a) (.const b)) fun _ => Q.eqv_refl _

include hc in
/-- **`|(Δ ∗ c)_n| ≤ σ̄_n`.** -/
theorem li_sigma_bd {n : Nat} (hn : n < N)
    (hsb : Q.Le (Q.abs (qSumN (fun j => liG gh j * liCT ct (n - j)) (n + 1) + -(mq (n + 1) * liCT ct (n + 1))) +
      mq (n + 1) * liCR cr (n + 1) + qSumN (fun j => Q.abs (liG gh j) * liCR cr (n - j)) (n + 1)) (liG sb n)) :
    R.Le (R.abs (conv (liDel gh) cPhi n)) (R.ofQ (liG sb n)) := by
  have eL1 : R.Eqv (R.ofQ (qSumN (fun j => liG gh j * liCT ct (n - j)) (n + 1)))
      (liSum (fun i => R.ofQ (liG gh i) * R.ofQ (liCT ct (n - i))) (n + 1)) :=
    R.eqv_trans (qSumN_ofQ _ _) (liSum_congrE _ fun i _ => li_ofQ_mul _ _)
  have eD : R.Eqv (liSum (fun i => R.ofQ (liG gh i) * cPhi (n - i)) (n + 1))
      (liSum (fun i => R.ofQ (liG gh i) * (cPhi (n - i) + -R.ofQ (liCT ct (n - i)))) (n + 1) +
        liSum (fun i => R.ofQ (liG gh i) * R.ofQ (liCT ct (n - i))) (n + 1)) := by
    refine R.eqv_trans (liSum_congrE _ fun i _ => (RE.eqv [R.ofQ (liG gh i), cPhi (n - i), R.ofQ (liCT ct (n - i))]
      (e1 := .mul (.var 0) (.var 1)) (e2 := .add (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (.mul (.var 0) (.var 2)))
      fun v => by qr2 : R.Eqv (R.ofQ (liG gh i) * cPhi (n - i))
        (R.ofQ (liG gh i) * (cPhi (n - i) + -R.ofQ (liCT ct (n - i))) + R.ofQ (liG gh i) * R.ofQ (liCT ct (n - i))))) ?_
    exact liSum_addE _ _ _
  have b3 : R.Le (R.abs (liSum (fun i => R.ofQ (liG gh i) * (cPhi (n - i) + -R.ofQ (liCT ct (n - i)))) (n + 1)))
      (R.ofQ (qSumN (fun j => Q.abs (liG gh j) * liCR cr (n - j)) (n + 1))) :=
    R.le_trans (liSum_abs_le _ fun i hi => li_abs_mul_le (li_abs_ofQ _) (hc (n - i) (by omega)))
      (R.le_of_eqv (R.ofQ_eqv (Q.eqv_symm (qSumN_le_qSum _ _))))
  have b2 : R.Le (R.abs (R.ofQ (mq (n + 1)) * (cPhi (n + 1) + -R.ofQ (liCT ct (n + 1)))))
      (R.ofQ (mq (n + 1) * liCR cr (n + 1))) :=
    li_abs_mul_le (R.le_of_eqv (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _)))) (hc (n + 1) (by omega))
  have b1 := li_abs_ofQ (qSumN (fun j => liG gh j * liCT ct (n - j)) (n + 1) + -(mq (n + 1) * liCT ct (n + 1)))
  generalize liSum (fun i => R.ofQ (liG gh i) * R.ofQ (liCT ct (n - i))) (n + 1) = L1 at eL1 eD
  generalize liSum (fun i => R.ofQ (liG gh i) * (cPhi (n - i) + -R.ofQ (liCT ct (n - i)))) (n + 1) = L3 at eD b3
  have e : R.Eqv (conv (liDel gh) cPhi n)
      (-R.ofQ (qSumN (fun j => liG gh j * liCT ct (n - j)) (n + 1) + -(mq (n + 1) * liCT ct (n + 1))) +
        R.ofQ (mq (n + 1)) * (cPhi (n + 1) + -R.ofQ (liCT ct (n + 1))) + -L3) := by
    refine R.eqv_trans (li_conv_split gh n) (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects eD)) ?_)
    have eP : R.Eqv (R.ofQ (qSumN (fun j => liG gh j * liCT ct (n - j)) (n + 1) + -(mq (n + 1) * liCT ct (n + 1))))
        (L1 + -(R.ofQ (mq (n + 1)) * R.ofQ (liCT ct (n + 1)))) :=
      R.eqv_trans (RE.eqv [] (e1 := .const (qSumN (fun j => liG gh j * liCT ct (n - j)) (n + 1) + -(mq (n + 1) * liCT ct (n + 1))))
        (e2 := .add (.const (qSumN (fun j => liG gh j * liCT ct (n - j)) (n + 1))) (.neg (.mul (.const (mq (n + 1)))
          (.const (liCT ct (n + 1)))))) fun _ => Q.eqv_refl _) (R.add_respects eL1 (R.eqv_refl _))
    refine R.eqv_trans ?_ (R.add_respects (R.add_respects (R.neg_respects (R.eqv_symm eP)) (R.eqv_refl _)) (R.eqv_refl _))
    exact RE.eqv [cPhi (n + 1), L1, L3, R.ofQ (liCT ct (n + 1))]
      (e1 := .add (.mul (.const (mq (n + 1))) (.var 0)) (.neg (.add (.var 2) (.var 1))))
      (e2 := .add (.add (.neg (.add (.var 1) (.neg (.mul (.const (mq (n + 1))) (.var 3)))))
        (.mul (.const (mq (n + 1))) (.add (.var 0) (.neg (.var 3))))) (.neg (.var 2))) fun v => by qr2
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add
    (li_abs_add_le (R.le_of_eqv_of_le (R.abs_neg_eqv _) b1) b2) (R.le_of_eqv_of_le (R.abs_neg_eqv _) b3)) ?_))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (Q.abs (qSumN (fun j => liG gh j * liCT ct (n - j)) (n + 1) +
      -(mq (n + 1) * liCT ct (n + 1))) + mq (n + 1) * liCR cr (n + 1))) (.const (qSumN (fun j => Q.abs (liG gh j) * liCR cr (n - j)) (n + 1))))
    (e2 := .const (Q.abs (qSumN (fun j => liG gh j * liCT ct (n - j)) (n + 1) + -(mq (n + 1) * liCT ct (n + 1))) +
      mq (n + 1) * liCR cr (n + 1) + qSumN (fun j => Q.abs (liG gh j) * liCR cr (n - j)) (n + 1))) fun _ => Q.eqv_refl _))
    (R.ofQ_le hsb)

end

/-! ## The product with `ψ̂` and the induction -/

/-- `ψ̂` as reals. -/
abbrev liPs (ps : List Q) (i : Nat) : R := R.ofQ (liG ps i)

theorem li_cpsi0 {ps : List Q} (hps : Q.Eqv (liG ps 0) (mq 2)) : R.Eqv (conv cPhi (liPs ps) 0) (R.ofQ 1) := by
  show R.Eqv (R.ofQ 0 + R.ofQ (invSucc 1) * R.ofQ (liG ps 0)) (R.ofQ 1)
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv hps))) ?_
  exact RE.eqv [] (e1 := .add (.const 0) (.mul (.const (invSucc 1)) (.const (mq 2)))) (e2 := .const 1) fun v => by
    simp only [RE.ev]; unfold Q.Eqv invSucc mq ofInt; decide

/-- **`Δ_m = (σ ∗ ψ̂)_m − Σ_{j<m} Δ_j (c ∗ ψ̂)_{m−j}`.** -/
theorem li_delta_eq {gh ps : List Q} (hps : Q.Eqv (liG ps 0) (mq 2)) (m : Nat) :
    R.Eqv (liDel gh m) (conv (conv (liDel gh) cPhi) (liPs ps) m +
      -liSum (fun j => liDel gh j * conv cPhi (liPs ps) (m - j)) m) := by
  have a := conv_assoc (liDel gh) cPhi (liPs ps) m
  rw [conv_last (liDel gh), Nat.sub_self] at a
  have a' := R.eqv_trans a (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (li_cpsi0 hps)))
  refine R.eqv_trans ?_ (R.add_respects (R.eqv_symm a') (R.eqv_refl _))
  exact RE.eqv [liDel gh m, liSum (fun j => liDel gh j * conv cPhi (liPs ps) (m - j)) m]
    (e1 := .var 0) (e2 := .add (.add (.var 1) (.mul (.var 0) (.const 1))) (.neg (.var 1))) fun v => by qr2

/-- **`|(c ∗ ψ̂)_l| ≤ Ē_l`** for `1 ≤ l ≤ N`. -/
theorem li_cpsi_bd {N : Nat} {ct cr ps E : List Q}
    (hc : ∀ k, k ≤ N → R.Le (R.abs (cPhi k + -R.ofQ (liCT ct k))) (R.ofQ (liCR cr k))) {l : Nat} (hl : l ≤ N)
    (hE : Q.Le (Q.abs (qSumN (fun t => liCT ct t * liG ps (l - t)) (l + 1)) +
      qSumN (fun t => liCR cr t * Q.abs (liG ps (l - t))) (l + 1)) (liG E l)) :
    R.Le (R.abs (conv cPhi (liPs ps) l)) (R.ofQ (liG E l)) := by
  have e : R.Eqv (conv cPhi (liPs ps) l)
      (R.ofQ (qSumN (fun t => liCT ct t * liG ps (l - t)) (l + 1)) +
        liSum (fun t => (cPhi t + -R.ofQ (liCT ct t)) * R.ofQ (liG ps (l - t))) (l + 1)) := by
    refine R.eqv_trans (liSum_congrE _ fun t _ => (RE.eqv [cPhi t, R.ofQ (liCT ct t), R.ofQ (liG ps (l - t))]
      (e1 := .mul (.var 0) (.var 2)) (e2 := .add (.mul (.var 1) (.var 2)) (.mul (.add (.var 0) (.neg (.var 1))) (.var 2)))
      fun v => by qr2 : R.Eqv (cPhi t * R.ofQ (liG ps (l - t)))
        (R.ofQ (liCT ct t) * R.ofQ (liG ps (l - t)) + (cPhi t + -R.ofQ (liCT ct t)) * R.ofQ (liG ps (l - t))))) ?_
    refine R.eqv_trans (liSum_addE _ _ _) (R.add_respects ?_ (R.eqv_refl _))
    exact R.eqv_symm (R.eqv_trans (qSumN_ofQ _ _) (liSum_congrE _ fun t _ => li_ofQ_mul _ _))
  refine R.le_of_eqv_of_le (R.abs_respects e) (R.le_trans (li_abs_add_le (li_abs_ofQ _) (R.le_trans (liSum_abs_le
    (b := fun t => liCR cr t * Q.abs (liG ps (l - t))) _ fun t ht => li_abs_mul_le (hc t (by omega)) (li_abs_ofQ _))
    (R.le_of_eqv (R.ofQ_eqv (Q.eqv_symm (qSumN_le_qSum _ _)))))) (R.ofQ_le hE))

/-! ## Soundness -/

theorem li_neg_abs {x : R} {d : Q} (h : R.Le (R.abs x) (R.ofQ d)) : R.Le (-R.ofQ d) x := by
  have h' : R.Le (-x) (R.ofQ d) := R.le_trans (R.le_abs_self' (-x)) (R.le_of_eqv_of_le (R.abs_neg_eqv x) h)
  exact R.le_trans (R.neg_le_neg h') (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qr2))

/-- **Soundness of the certificate**: `λ_{m+1} ≥ ĝ_m − D_m` for `m < N`. -/
theorem li_cert_sound {N : Nat} {mH m0 rH r0 ct cr gh ps E sb D : List Q}
    (hok : liCertOK N mH m0 rH r0 ct cr gh ps E sb D = true)
    (hmom : ∀ k, k < N → R.Le (R.abs (liMomH k + -R.ofQ (liG mH k))) (R.ofQ (liG rH k)) ∧
      R.Le (R.abs (liMom0 k + -R.ofQ (liG m0 k))) (R.ofQ (liG r0 k))) :
    ∀ m, m < N → R.Le (R.ofQ (liG gh m + -liG D m)) (liL (m + 1)) ∧ Q.Lt (liG D m) (liG gh m) := by
  unfold liCertOK at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hps, h1⟩, h2⟩, hEc⟩, hsc⟩, hDc⟩, hpos⟩ := hok
  have c1 := fun k hk => of_decide_eq_true (liAllB_spec N h1 k hk)
  have c2 := fun k hk => of_decide_eq_true (liAllB_spec N h2 k hk)
  have hc := li_cPhi_bd hmom (ct := ct) (cr := cr) c1 c2
  have cE : ∀ l, 1 ≤ l → l < N → Q.Le (Q.abs (qSumN (fun t => liCT ct t * liG ps (l - t)) (l + 1)) +
      qSumN (fun t => liCR cr t * Q.abs (liG ps (l - t))) (l + 1)) (liG E l) := fun l h1l hl => by
    have := liAllB_spec N hEc l hl
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h | h
    · omega
    · exact h
  have cS := fun n hn => of_decide_eq_true (liAllB_spec N hsc n hn)
  have cD := fun m hm => of_decide_eq_true (liAllB_spec N hDc m hm)
  have cP := fun m hm => of_decide_eq_true (liAllB_spec N hpos m hm)
  -- the induction
  have ind : ∀ M, ∀ m, m < M → m < N → R.Le (R.abs (liDel gh m)) (R.ofQ (liG D m)) := by
    intro M
    induction M with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero _)
    | succ M ih =>
      intro m hm hmN
      have hs1 : R.Le (R.abs (conv (conv (liDel gh) cPhi) (liPs ps) m))
          (R.ofQ (qSumN (fun k => liG sb k * Q.abs (liG ps (m - k))) (m + 1))) :=
        R.le_trans (liSum_abs_le (b := fun k => liG sb k * Q.abs (liG ps (m - k))) _ fun k hk =>
          li_abs_mul_le (li_sigma_bd hc (by omega) (cS k (by omega))) (li_abs_ofQ _))
          (R.le_of_eqv (R.ofQ_eqv (Q.eqv_symm (qSumN_le_qSum _ _))))
      have hs2 : R.Le (R.abs (liSum (fun j => liDel gh j * conv cPhi (liPs ps) (m - j)) m))
          (R.ofQ (qSumN (fun j => liG D j * liG E (m - j)) m)) :=
        R.le_trans (liSum_abs_le (b := fun j => liG D j * liG E (m - j)) _ fun j hj =>
          li_abs_mul_le (ih j (by omega) (by omega)) (li_cpsi_bd hc (by omega) (cE (m - j) (by omega) (by omega))))
          (R.le_of_eqv (R.ofQ_eqv (Q.eqv_symm (qSumN_le_qSum _ _))))
      refine R.le_of_eqv_of_le (R.abs_respects (li_delta_eq hps m)) (R.le_trans (R.abs_add_le _ _) (R.le_trans
        (R.add_le_add hs1 (R.le_of_eqv_of_le (R.abs_neg_eqv _) hs2)) (R.le_trans (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (qSumN (fun k => liG sb k * Q.abs (liG ps (m - k))) (m + 1))) (.const (qSumN (fun j => liG D j * liG E (m - j)) m)))
          (e2 := .const (qSumN (fun k => liG sb k * Q.abs (liG ps (m - k))) (m + 1) + qSumN (fun j => liG D j * liG E (m - j)) m))
          fun _ => Q.eqv_refl _)) (R.ofQ_le (cD m hmN)))))
  intro m hm
  refine ⟨?_, cP m hm⟩
  have d := li_neg_abs (ind (m + 1) m (Nat.lt_succ_self m) hm)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (liG gh m + -liG D m))
    (e2 := .add (.neg (.const (liG D m))) (.const (liG gh m))) fun v => by qr2)) (R.le_trans (R.add_le_add d (R.le_refl _))
      (R.le_of_eqv (RE.eqv [liL (m + 1), R.ofQ (liG gh m)] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
        (e2 := .var 0) fun v => by qr2)))

end Cx

end TDLean.Constructive
