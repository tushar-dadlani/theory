/-
  TDLean.Constructive.CxRShift -- **P3a (Selberg): shifting an interval integral by a real amount**.

  For a rational `q` with `|q| ≤ R_b < S`: `∫_{−S}^{S} f(x + q) dx − ∫_{−S}^{S} f` is the difference of two edge pieces, so it is
  `≤ 4B_e|q|` when `‖f‖ ≤ B_e` on `|u| ≥ S − R_b` (`intI_shiftQ_close`). For a real `r` the rational `r_m` is uniformly close,
  so **`‖∫_{−S}^{S} f(x + r) dx − ∫_{−S}^{S} f‖ ≤ 4B_e(R_b + 1)`** (`intI_shiftR_close`): this moves `e^{itℓ}` inside with
  `ℓ = log(ν/μ)` irrational.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPlanch9
import TDLean.Constructive.CxNewmanG
import TDLean.Core.Ring
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem rabs_ofQ (q : Q) : R.Eqv (R.abs (R.ofQ q)) (R.ofQ (Q.abs q)) := R.eqv_refl _

theorem qlt_add_pos (a q : Q) (h : Q.Lt 0 q) : Q.Lt a (a + q) := by
  unfold Q.Lt at *; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *
  push_cast at *
  have hd : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hq : 0 < q.num := by omega
  have e : (a.num * (q.den : Int) + q.num * a.den) * a.den - a.num * ((a.den : Int) * q.den) = q.num * ((a.den : Int) * a.den) := by iring
  have := Int.mul_pos hq (Int.mul_pos hd hd)
  omega

theorem qadd_lt_of_neg (a q : Q) (h : Q.Lt q 0) : Q.Lt (a + q) a := by
  unfold Q.Lt at *; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *
  push_cast at *
  have hd : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hq : q.num < 0 := by omega
  have e : a.num * ((a.den : Int) * q.den) - (a.num * (q.den : Int) + q.num * a.den) * a.den = -q.num * ((a.den : Int) * a.den) := by iring
  have := Int.mul_pos (show 0 < -q.num by omega) (Int.mul_pos hd hd)
  omega

section RShift
variable {f : R → Cx} {M : Nat} {ω : Nat → Nat} (hf : UCI f M ω) (hfe : ∀ x y, R.Eqv x y → Eqv (f x) (f y))

theorem qabs_shift_le {S Rb M : Nat} {q : Q} (hq : Q.Le (Q.abs q) (mq Rb)) (hM : S + Rb ≤ M) (a : Q) (ha : Q.Le (Q.abs a) (mq S)) :
    Q.Le (Q.abs (a + q)) (mq M) :=
  Q.le_trans (Q.abs_add_le _ _) (Q.le_trans (Q.add_le_add ha hq) (by unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega))

include hf in
theorem uci_qshift {S Rb : Nat} (q : Q) (hq : Q.Le (Q.abs q) (mq Rb)) (hM : S + Rb ≤ M) :
    UCI (fun x => f (x + R.ofQ q)) S ω :=
  uci_shiftR hf (R.ofQ q) (fun x hx => R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx
    (R.le_of_eqv_of_le (rabs_ofQ q) (R.ofQ_le hq))) (R.le_of_eqv_of_le R.ofQ_add
      (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega)))))

theorem qlt_of {a b : Q} (h : Q.Lt a b) : R.Le (R.ofQ a) (R.ofQ b) := R.ofQ_le (Q.le_of_lt h)

include hf hfe in
/-- **A rational shift**: `‖∫_{−S}^{S} f(x + q) − ∫_{−S}^{S} f‖ ≤ 4B_e|q|`. -/
theorem intI_shiftQ_close {S Rb : Nat} (q : Q) (hq : Q.Le (Q.abs q) (mq Rb)) (hSR : Rb < S) (hM : S + Rb ≤ M)
    {Be : R} (hBe0 : R.Le (R.ofQ 0) Be)
    (hB : ∀ u, R.Le (R.ofQ (mq (S - Rb))) (R.abs u) → R.Le (R.abs u) (R.ofQ (mq M)) → R.Le (norm (f u)) Be) :
    R.Le (norm (intI (fun x => f (x + R.ofQ q)) (uci_qshift hf q hq hM) (negmq_abs_le S) (mq_abs_le S) +
        -intI f hf (negmq_abs_le' (show S ≤ M by omega)) (mq_abs_le' (show S ≤ M by omega))))
      (R.ofQ (mq 4) * (Be * R.ofQ (Q.abs q))) := by
  have hSM : S ≤ M := by omega
  have qa : Q.Le (Q.abs (-mq S)) (mq S) := negmq_abs_le S
  have qb : Q.Le (Q.abs (mq S)) (mq S) := mq_abs_le S
  have ha' := qabs_shift_le hq hM (-mq S) qa
  have hb' := qabs_shift_le hq hM (mq S) qb
  have e1 := intI_shift q hf (uci_qshift hf q hq hM) hfe (negmq_abs_le S) (mq_abs_le S) ha' hb'
  have hqq : Q.Le q (mq Rb) := Q.le_trans (Q.le_abs_self q) hq
  have hqn : Q.Le (-q) (mq Rb) := Q.le_trans (Q.le_trans (Q.le_abs_self (-q)) (Q.le_of_eqv (Q.abs_neg q))) hq
  have hSR' : Q.Lt (mq Rb) (mq S) := by unfold Q.Lt mq ofInt; push_cast; omega
  -- a pointwise edge bound
  have edge : ∀ y, R.Le (R.ofQ (mq S + -mq Rb)) (R.abs y) → R.Le (R.abs y) (R.ofQ (mq M)) → R.Le (norm (f y)) Be := fun y h1 h2 =>
    hB y (R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega)) h1) h2
  have edgeI : ∀ {c d : Q} (hcd : Q.Le c d) (hc : Q.Le (Q.abs c) (mq M)) (hd : Q.Le (Q.abs d) (mq M)),
      (∀ y, R.Le (R.ofQ c) y → R.Le y (R.ofQ d) → R.Le (R.ofQ (mq S + -mq Rb)) (R.abs y) ∧ R.Le (R.abs y) (R.ofQ (mq M))) →
      R.Le (norm (intI f hf hc hd)) (Be * R.ofQ (Q.abs (d - c)) + Be * R.ofQ (Q.abs (d - c))) := fun hcd hc hd hy =>
    intI_bound_on hf hc hd hcd hBe0 fun y h1 h2 => edge y (hy y h1 h2).1 (hy y h1 h2).2
  have qa0 : Q.Le (Q.abs (-mq S)) (mq M) := negmq_abs_le' hSM
  have qb0 : Q.Le (Q.abs (mq S)) (mq M) := mq_abs_le' hSM
  have fin : ∀ {B C : Cx}, R.Le (norm B) (Be * R.ofQ (Q.abs q) + Be * R.ofQ (Q.abs q)) →
      R.Le (norm C) (Be * R.ofQ (Q.abs q) + Be * R.ofQ (Q.abs q)) →
      R.Le (norm (B + -C)) (R.ofQ (mq 4) * (Be * R.ofQ (Q.abs q))) := fun hB' hC' =>
    R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hB' (R.le_of_eqv_of_le (norm_neg _) hC')) (R.le_of_eqv
      (RE.eqv [Be * R.ofQ (Q.abs q)] (e1 := .add (.add (.var 0) (.var 0)) (.add (.var 0) (.var 0)))
        (e2 := .mul (.const (mq 4)) (.var 0)) fun _ => by simp only [RE.ev]; qeqA)))
  have absq : ∀ {c d : Q}, Q.Eqv (d - c) q ∨ Q.Eqv (d - c) (-q) → R.Eqv (R.ofQ (Q.abs (d - c))) (R.ofQ (Q.abs q)) := fun h =>
    R.ofQ_eqv (h.elim (fun e => Q.abs_respects e) (fun e => Q.eqv_trans (Q.abs_respects e) (Q.abs_neg q)))
  have absR : ∀ {y : R} {lo hi : Q}, Q.Le (-mq M) lo → Q.Le hi (mq M) → R.Le (R.ofQ lo) y → R.Le y (R.ofQ hi) →
      R.Le (R.abs y) (R.ofQ (mq M)) := fun h1 h2 hy1 hy2 =>
    R.abs_le_of_both (R.le_trans hy2 (R.ofQ_le h2)) (R.le_trans (R.neg_le_neg (R.le_trans (R.ofQ_le h1) hy1))
      (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-mq M))) (e2 := .const (mq M)) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring)))
  have hMq : Q.Le (mq S + mq Rb) (mq M) := by unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega
  have qS0 : Q.Le 0 (mq S) := ofInt_nonneg _
  -- real-valued facts about `q`
  have rq : R.Le (R.ofQ q) (R.ofQ (mq Rb)) := R.ofQ_le hqq
  have rqn : R.Le (-R.ofQ q) (R.ofQ (mq Rb)) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const q)) (e2 := .const (-q))
    fun _ => by simp only [RE.ev]; exact Q.eqv_refl _)) (R.ofQ_le hqn)
  have cSRb : R.Le (R.ofQ (mq S + -mq Rb)) (R.ofQ (mq S)) := R.ofQ_le (by
    unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega)
  have cSM : R.Le (R.ofQ (mq S) + R.ofQ (mq Rb)) (R.ofQ (mq M)) := R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le hMq)
  have cM0 : R.Le (R.ofQ 0) (R.ofQ (mq M)) := R.ofQ_le (ofInt_nonneg _)
  have cS0 : R.Le (R.ofQ 0) (R.ofQ (mq S)) := R.ofQ_le qS0
  have cSM' : R.Le (R.ofQ (mq S)) (R.ofQ (mq M)) := R.ofQ_le (by unfold Q.Le mq ofInt; push_cast; omega)
  have cRbS : R.Le (R.ofQ (mq Rb)) (R.ofQ (mq S)) := R.ofQ_le (Q.le_of_lt hSR')
  have negE : ∀ c : Q, R.Eqv (R.ofQ (-c)) (-R.ofQ c) := fun c => RE.eqv [] (e1 := .const (-c)) (e2 := .neg (.const c))
    fun _ => by simp only [RE.ev]; exact Q.eqv_refl _
  have addE : ∀ c d : Q, R.Eqv (R.ofQ (c + d)) (R.ofQ c + R.ofQ d) := fun c d => R.eqv_symm R.ofQ_add
  -- `|y| ≤ M` from `−M ≤ y ≤ M`
  have absM : ∀ y : R, R.Le (-R.ofQ (mq M)) y → R.Le y (R.ofQ (mq M)) → R.Le (R.abs y) (R.ofQ (mq M)) := fun y h1 h2 =>
    R.abs_le_of_both h2 (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv (RE.eqv [R.ofQ (mq M)] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
      fun _ => by simp only [RE.ev]; qeqA)))
  have nM : R.Le (-R.ofQ (mq M)) (R.ofQ 0) := R.le_trans (R.neg_le_neg cM0) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0))
    (e2 := .const 0) fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide))
  have nS : R.Le (-R.ofQ (mq M)) (-R.ofQ (mq S)) := R.neg_le_neg cSM'
  have absneg : ∀ y : R, R.Le (R.abs y) (R.abs y) := fun y => R.le_refl _
  have lowNeg : ∀ y : R, R.Le (-y) (R.abs y) := fun y => R.le_trans (R.le_abs_self' (-y)) (R.le_of_eqv (R.abs_neg_eqv y))
  have rearr : ∀ A B C : Cx, Eqv (A + B + -(C + A)) (B + -C) := fun A B C =>
    ⟨RE.eqv [A.re, B.re, C.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 0))))
        (e2 := .add (.var 1) (.neg (.var 2))) fun _ => by simp only [RE.ev]; qeqA,
      RE.eqv [A.im, B.im, C.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 0))))
        (e2 := .add (.var 1) (.neg (.var 2))) fun _ => by simp only [RE.ev]; qeqA⟩
  have rearr' : ∀ A B C : Cx, Eqv (C + A + -(A + B)) (C + -B) := fun A B C =>
    ⟨RE.eqv [A.re, B.re, C.re] (e1 := .add (.add (.var 2) (.var 0)) (.neg (.add (.var 0) (.var 1))))
        (e2 := .add (.var 2) (.neg (.var 1))) fun _ => by simp only [RE.ev]; qeqA,
      RE.eqv [A.im, B.im, C.im] (e1 := .add (.add (.var 2) (.var 0)) (.neg (.add (.var 0) (.var 1))))
        (e2 := .add (.var 2) (.neg (.var 1))) fun _ => by simp only [RE.ev]; qeqA⟩
  have bnd : ∀ {c d : Q} {X : R}, R.Le X (Be * R.ofQ (Q.abs (d - c)) + Be * R.ofQ (Q.abs (d - c))) →
      R.Eqv (R.ofQ (Q.abs (d - c))) (R.ofQ (Q.abs q)) → R.Le X (Be * R.ofQ (Q.abs q) + Be * R.ofQ (Q.abs q)) := fun h e =>
    R.le_trans h (R.le_of_eqv (R.add_respects (R.mul_respects (R.eqv_refl _) e) (R.mul_respects (R.eqv_refl _) e)))
  by_cases hpos : Q.Lt 0 q
  · -- `q > 0`
    have l1 : Q.Lt (-mq S) (-mq S + q) := qlt_add_pos _ _ hpos
    have l2 : Q.Lt (-mq S + q) (mq S) := Q.lt_of_le_of_lt (Q.add_le_add (Q.le_refl _) hqq) (by
      unfold Q.Lt mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega)
    have l3 : Q.Lt (mq S) (mq S + q) := qlt_add_pos _ _ hpos
    have s1 := intI_split hf hfe qa0 ha' qb0 l1 l2
    have s2 := intI_split hf hfe ha' qb0 hb' l2 l3
    have bB := edgeI (Q.le_of_lt l3) qb0 hb' fun y h1 h2 =>
      ⟨R.le_trans cSRb (R.le_trans h1 (R.le_abs_self' y)), absM y (R.le_trans nM (R.le_trans cS0 h1))
        (R.le_trans h2 (R.le_trans (R.le_of_eqv (addE _ _)) (R.le_trans (R.add_le_add (R.le_refl _) rq) cSM)))⟩
    have bC := edgeI (Q.le_of_lt l1) qa0 ha' fun y h1 h2 => by
      refine ⟨R.le_trans ?_ (R.le_trans (R.neg_le_neg h2) (lowNeg y)), absM y (R.le_trans nS (R.le_trans (R.le_of_eqv (R.eqv_symm
        (negE _))) h1)) (R.le_trans h2 (R.le_trans (R.ofQ_le (Q.le_of_lt l2)) cSM'))⟩
      refine R.le_trans (R.le_of_eqv (R.eqv_trans (addE _ _) (R.add_respects (R.eqv_refl _) (negE _)))) (R.le_trans
        (R.add_le_add (R.le_refl _) (R.neg_le_neg rq)) (R.le_of_eqv ?_))
      exact R.eqv_symm (R.eqv_trans (R.neg_respects (R.eqv_trans (addE _ _) (R.add_respects (negE _) (R.eqv_refl _))))
        (RE.eqv [R.ofQ (mq S), R.ofQ q] (e1 := .neg (.add (.neg (.var 0)) (.var 1))) (e2 := .add (.var 0) (.neg (.var 1)))
          fun _ => by simp only [RE.ev]; qeqA))
    have eB : R.Eqv (R.ofQ (Q.abs (mq S + q - mq S))) (R.ofQ (Q.abs q)) :=
      absq (Or.inl (by unfold Q.Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den]; push_cast; iring))
    have eC : R.Eqv (R.ofQ (Q.abs (-mq S + q - -mq S))) (R.ofQ (Q.abs q)) :=
      absq (Or.inl (by unfold Q.Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den]; push_cast; iring))
    refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_trans e1 s2) (neg_respects s1)) (rearr _ _ _)))
      (fin (bnd bB eB) (bnd bC eC))
  · by_cases hneg : Q.Lt q 0
    · -- `q < 0`
      have hqR : Q.Le (-mq Rb) q := by
        have h := hqn
        unfold Q.Le mq ofInt at h ⊢; simp only [neg_num, neg_den] at h ⊢; push_cast at h ⊢
        have e1 : -(Rb : Int) * (q.den : Int) = -((Rb : Int) * q.den) := Int.neg_mul _ _
        rw [e1]; omega
      have l1 : Q.Lt (-mq S + q) (-mq S) := qadd_lt_of_neg _ _ hneg
      have l2 : Q.Lt (-mq S) (mq S + q) := Q.lt_of_lt_of_le (show Q.Lt (-mq S) (mq S + -mq Rb) by
        unfold Q.Lt mq ofInt; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega) (Q.add_le_add (Q.le_refl _) hqR)
      have l3 : Q.Lt (mq S + q) (mq S) := qadd_lt_of_neg _ _ hneg
      have s1 := intI_split hf hfe ha' qa0 hb' l1 l2
      have s2 := intI_split hf hfe qa0 hb' qb0 l2 l3
      have rqR : R.Le (-R.ofQ (mq Rb)) (R.ofQ q) := R.le_trans (R.le_of_eqv (R.eqv_symm (negE _))) (R.ofQ_le hqR)
      have bC := edgeI (Q.le_of_lt l1) ha' qa0 fun y h1 h2 => by
        refine ⟨R.le_trans (R.le_trans cSRb (R.le_of_eqv (RE.eqv [R.ofQ (mq S)] (e1 := .var 0) (e2 := .neg (.neg (.var 0)))
          fun _ => by simp only [RE.ev]; qeqA))) (R.le_trans (R.neg_le_neg (R.le_trans h2 (R.le_of_eqv (negE _)))) (lowNeg y)), ?_⟩
        refine absM y ?_ (R.le_trans h2 (R.le_trans (R.le_of_eqv (negE _)) (R.le_trans (R.neg_le_neg cS0) (R.le_trans
          (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide)) cM0))))
        refine R.le_trans ?_ (R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (addE _ _) (R.add_respects (negE _) (R.eqv_refl _))))) h1)
        refine R.le_trans (R.neg_le_neg cSM) (R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl _) rqR))
        exact RE.eqv [R.ofQ (mq S), R.ofQ (mq Rb)] (e1 := .neg (.add (.var 0) (.var 1))) (e2 := .add (.neg (.var 0)) (.neg (.var 1)))
          fun _ => by simp only [RE.ev]; qeqA
      have bB := edgeI (Q.le_of_lt l3) hb' qb0 fun y h1 h2 => by
        have hy1 : R.Le (R.ofQ (mq S + -mq Rb)) y := R.le_trans (R.le_of_eqv (R.eqv_trans (addE _ _) (R.add_respects (R.eqv_refl _)
          (negE _)))) (R.le_trans (R.add_le_add (R.le_refl _) rqR) (R.le_trans (R.le_of_eqv (R.eqv_symm (addE _ _))) h1))
        refine ⟨R.le_trans hy1 (R.le_abs_self' y), absM y (R.le_trans nM (R.le_trans (R.ofQ_le ?_) hy1)) (R.le_trans h2 cSM')⟩
        unfold Q.Le mq ofInt; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; push_cast; omega
      have eC : R.Eqv (R.ofQ (Q.abs (-mq S - (-mq S + q)))) (R.ofQ (Q.abs q)) :=
        absq (Or.inr (by unfold Q.Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den]; push_cast; iring))
      have eB : R.Eqv (R.ofQ (Q.abs (mq S - (mq S + q)))) (R.ofQ (Q.abs q)) :=
        absq (Or.inr (by unfold Q.Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den]; push_cast; iring))
      refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_trans e1 s1) (neg_respects s2)) (rearr' _ _ _)))
        (fin (bnd bC eC) (bnd bB eB))
    · -- `q = 0`
      have h1 : Q.Le q 0 := Int.not_lt.mp hpos
      have h2 : Q.Le 0 q := Int.not_lt.mp hneg
      have hq0 : q.num = 0 := by
        unfold Q.Le at h1 h2; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at h1 h2; omega
      have ea : Q.Eqv (-mq S + q) (-mq S) := by
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; rw [hq0]; push_cast; iring
      have eb : Q.Eqv (mq S + q) (mq S) := by
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; rw [hq0]; push_cast; iring
      have ee := intI_endpoints hf hf hfe ea eb ha' hb' qa0 qb0
      refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects (add_respects (eqv_trans e1 ee) (eqv_refl _)))
        (norm_zero_eqv (Cx.add_neg _)))) ?_
      exact R.mul_nonneg (R.ofQ_le (ofInt_nonneg 4)) (R.mul_nonneg hBe0 (R.ofQ_le (Q.abs_nonneg _)))

include hf in
theorem uci_rshift {S Rb : Nat} (r : R) (hr : R.Le (R.abs r) (R.ofQ (mq Rb))) (hM : S + Rb ≤ M) :
    UCI (fun x => f (x + r)) S ω :=
  uci_shiftR hf r (fun x hx => R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hx hr) (R.le_of_eqv_of_le R.ofQ_add
    (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega)))))

include hf hfe in
/-- **A real shift**: `‖∫_{−S}^{S} f(x + r) − ∫_{−S}^{S} f‖ ≤ 4B_e(R_b + 1)` for `|r| ≤ R_b`. -/
theorem intI_shiftR_close {S Rb : Nat} (r : R) (hr : R.Le (R.abs r) (R.ofQ (mq Rb))) (hSR : Rb + 1 < S) (hM : S + (Rb + 1) ≤ M)
    {Be : R} (hBe0 : R.Le (R.ofQ 0) Be)
    (hB : ∀ u, R.Le (R.ofQ (mq (S - (Rb + 1)))) (R.abs u) → R.Le (R.abs u) (R.ofQ (mq M)) → R.Le (norm (f u)) Be) :
    R.Le (norm (intI (fun x => f (x + r)) (uci_rshift hf r hr (show S + Rb ≤ M by omega)) (negmq_abs_le S) (mq_abs_le S) +
        -intI f hf (negmq_abs_le' (show S ≤ M by omega)) (mq_abs_le' (show S ≤ M by omega))))
      (R.ofQ (mq 4) * (Be * R.ofQ (mq (Rb + 1)))) := by
  refine R.le_of_le_add_small (c := 4 * S) fun n => ?_
  iset q := r.seq (ω n)
  have hrq : R.Le (R.abs (r + -R.ofQ q)) (R.ofQ (invSucc (ω n))) := R.abs_sub_seq r (ω n)
  have hrq1 : R.Le (R.abs (r + -R.ofQ q)) (R.ofQ (mq 1)) :=
    R.le_trans hrq (R.ofQ_le (Q.le_trans (invSucc_le_one _) (by unfold Q.Le mq ofInt; decide)))
  -- `|q| ≤ R_b + 1`
  have hqR : R.Le (R.abs (R.ofQ q)) (R.ofQ (mq (Rb + 1))) := by
    refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [r, R.ofQ q] (e1 := .var 1) (e2 := .add (.var 0)
      (.neg (.add (.var 0) (.neg (.var 1))))) fun _ => by simp only [RE.ev]; qeqA))) (R.le_trans (R.abs_add_le _ _)
      (R.le_trans (R.add_le_add hr (R.le_of_eqv_of_le (R.abs_neg_eqv _) hrq1)) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le ?_))))
    unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega
  have hq : Q.Le (Q.abs q) (mq (Rb + 1)) := R.ofQ_le_reflect (R.le_of_eqv_of_le (rabs_ofQ q) hqR)
  have hSR' : Rb + 1 < S := hSR
  have shQ := intI_shiftQ_close hf hfe q hq hSR' hM hBe0 hB
  -- the rational shift is uniformly close to the real one
  have hAB := intI_close (uci_rshift hf r hr (show S + Rb ≤ M by omega)) (uci_qshift hf q hq hM) (negmq_abs_le S) (mq_abs_le S)
    (invSucc_nonneg n) fun y hy => by
      have hyr : R.Le (R.abs (y + r)) (R.ofQ (mq M)) := R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hy hr)
        (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega))))
      have hyq : R.Le (R.abs (y + R.ofQ q)) (R.ofQ (mq M)) := R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hy hqR)
        (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega))))
      exact hf n _ _ hyr hyq (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [y, r, R.ofQ q] (e1 := .add (.add (.var 0) (.var 1))
        (.neg (.add (.var 0) (.var 2)))) (e2 := .add (.var 1) (.neg (.var 2))) fun _ => by simp only [RE.ev]; qeqA))) hrq)
  iset A := intI (fun x => f (x + r)) (uci_rshift hf r hr (show S + Rb ≤ M by omega)) (negmq_abs_le S) (mq_abs_le S)
  iset B := intI (fun x => f (x + R.ofQ q)) (uci_qshift hf q hq hM) (negmq_abs_le S) (mq_abs_le S)
  iset C := intI f hf (negmq_abs_le' (show S ≤ M by omega)) (mq_abs_le' (show S ≤ M by omega))
  have tri : R.Le (norm (A + -C)) (norm (A + -B) + norm (B + -C)) :=
    R.le_of_eqv_of_le (norm_respects (show Eqv (A + -C) ((A + -B) + (B + -C)) from
      ⟨RE.eqv [A.re, B.re, C.re] (e1 := .add (.var 0) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 1)))
        (.add (.var 1) (.neg (.var 2)))) fun _ => by simp only [RE.ev]; qeqA,
       RE.eqv [A.im, B.im, C.im] (e1 := .add (.var 0) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 1)))
        (.add (.var 1) (.neg (.var 2)))) fun _ => by simp only [RE.ev]; qeqA⟩)) (norm_add_le _ _)
  refine R.le_trans tri (R.le_trans (R.add_le_add hAB (R.le_trans shQ (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 4))
    (R.mul_le_mul_left' hBe0 (R.ofQ_le hq))))) (R.le_of_eqv_of_le (RE.eqv [R.ofQ (mq 4) * (Be * R.ofQ (mq (Rb + 1)))]
      (e1 := .add (.const (invSucc n * Q.abs (mq S - -mq S) + invSucc n * Q.abs (mq S - -mq S))) (.var 0))
      (e2 := .add (.var 0) (.const (invSucc n * Q.abs (mq S - -mq S) + invSucc n * Q.abs (mq S - -mq S)))) fun _ => by
        simp only [RE.ev]; qeqA) (R.add_le_add (R.le_refl _) (R.ofQ_le ?_))))
  have h2 := twoS_abs S
  have := Q.mul_le_mul_left' (invSucc_nonneg n) h2
  refine Q.le_trans (Q.add_le_add this this) (Q.le_of_eqv ?_)
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring

end RShift

end Cx

end TDLean.Constructive
