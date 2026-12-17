/-
  TDLean.Constructive.CxWeilFourier -- **W937: Weil's functional of a piecewise-linear test function on the real line**
  (move 11, Weil positivity for all test functions of small support).

  For `f ∈ PWL a` (`Cx.PWL`) with sorted knots and `e^{2a} ≤ 2` (no prime terms), every term of `gWArith` of the
  weight `H = |f̂|²` is written as an integral of `H` over the real axis (the critical line), where `H ≥ 0`:
  * `Cx.wf_LInt_re_nonneg`: `Re f ≥ 0` pointwise ⇒ `Re ∫_ℝ f ≥ 0`;
  * `Cx.PWL.im_zero`: `Im H(x) = 0` on the real line;
  * `Cx.wf_lam_zero`: the prime side vanishes;
  * the pole term by `Cx.pw_res`, the Weierstrass terms by `Cx.ps_ws` with a tail bound, the extension terms
    `∫ H(x)e^{2iax}/(x − p) dx = 0` by `Cx.pw_zero`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiCrit
import TDLean.Constructive.CxSpecPrime1
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Positivity of a line integral -/

/-- **`Re f ≥ 0` on `ℝ` ⇒ `Re ∫_ℝ f ≥ 0`.** -/
theorem wf_LInt_re_nonneg {f : R → Cx} {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC f ω) (hD : TDecay f K)
    (h : ∀ u, R.Le (R.ofQ 0) (f u).re) : R.Le (R.ofQ 0) (LInt f hU hD).re := by
  refine R.le_of_le_add_small (c := 4) fun k => ?_
  have t := LInt_trunc hU hD k (dμ (2 * K) 0 k) (Nat.le_refl _)
  have p := intI_re_nonneg (hU (dμ (2 * K) 0 k + 1)) (Nat.le_add_left 1 _) (negmq_abs_le _) (mq_abs_le _)
    (Q.le_of_lt (negmq_lt_mq _)) (fun y _ _ => h y)
  generalize LInt f hU hD = L at t ⊢
  generalize intI f (hU (dμ (2 * K) 0 k + 1)) (negmq_abs_le _) (mq_abs_le _) = I at t p
  have r : R.Le (-(L + -I).re) (R.ofQ (ofInt ((4 : Nat) : Int) * invSucc k)) :=
    R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) (R.le_trans (abs_re_le _) t)
  refine R.le_trans p (R.le_trans (R.le_of_eqv (RE.eqv [L.re, I.re] (e1 := .var 1)
    (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qrc)) (R.add_le_add (R.le_refl _) r))

/-! ## `H` is real on the real line -/

theorem PWL.im_x4 {a : Q} (f : PWL a) (t : R) : R.Eqv ((t * t * t * t) * (spH f.spec.L (ofR t)).im) (R.ofQ 0) := by
  have h := eqv_trans (f.z4 (ofR t)) (eqv_trans (mul_respects (eqv_refl _) (pwl_em_conj t f.K)) (mul_conj _))
  refine R.eqv_trans ?_ h.2
  exact RE.eqv [t, (spH f.spec.L (ofR t)).re, (spH f.spec.L (ofR t)).im]
    (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 2)) (e2 := (.add (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.const (0)) (.const (0))))) (.var 0)) (.neg (.mul (.add (.mul (.var 0) (.const (0))) (.mul (.const (0)) (.var 0))) (.const (0))))) (.var 0)) (.neg (.mul (.add (.mul (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.const (0)) (.const (0))))) (.const (0))) (.mul (.add (.mul (.var 0) (.const (0))) (.mul (.const (0)) (.var 0))) (.var 0))) (.const (0))))) (.var 2)) (.mul (.add (.mul (.add (.mul (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.const (0)) (.const (0))))) (.var 0)) (.neg (.mul (.add (.mul (.var 0) (.const (0))) (.mul (.const (0)) (.var 0))) (.const (0))))) (.const (0))) (.mul (.add (.mul (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.const (0)) (.const (0))))) (.const (0))) (.mul (.add (.mul (.var 0) (.const (0))) (.mul (.const (0)) (.var 0))) (.var 0))) (.var 0))) (.var 1)))) fun v => by qrc

theorem wf_x4_pos {t : R} {j : Nat} (h : R.Le (R.ofQ (invSucc j)) (R.abs t)) :
    R.Le (R.ofQ (invSucc (((j + 1) * (j + 1) + 1) * ((j + 1) * (j + 1) + 1)))) (t * t * t * t) := by
  have s2 := pwl_sq_ge h
  have i2 : Q.Le 0 (invSucc j * invSucc j) := Q.mul_nonneg (invSucc_nonneg j) (invSucc_nonneg j)
  have s4 := rmul_le2 s2 s2 (R.mul_self_nonneg t) (R.ofQ_le i2)
  have q1 : Q.Le (invSucc ((j + 1) * (j + 1))) (invSucc j * invSucc j) := invSucc_mul_ge j j
  have q2 : Q.Le (invSucc (((j + 1) * (j + 1) + 1) * ((j + 1) * (j + 1) + 1)))
      (invSucc ((j + 1) * (j + 1)) * invSucc ((j + 1) * (j + 1))) := invSucc_mul_ge _ _
  have q3 : Q.Le (invSucc ((j + 1) * (j + 1)) * invSucc ((j + 1) * (j + 1))) ((invSucc j * invSucc j) * (invSucc j * invSucc j)) :=
    Q.mul_le_mul (invSucc_nonneg _) q1 (invSucc_nonneg _) q1
  refine R.le_trans (R.ofQ_le (Q.le_trans q2 q3)) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const (invSucc j * invSucc j * (invSucc j * invSucc j)))
    (e2 := .mul (.const (invSucc j * invSucc j)) (.const (invSucc j * invSucc j))) fun v => Q.eqv_refl _)) (R.le_trans s4 ?_))
  exact R.le_of_eqv (RE.eqv [t] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) fun v => by qrc)

theorem wf_ncI : R.Le (norm (-cI)) (R.ofQ (mq 1)) := R.le_trans (R.le_of_eqv (norm_neg cI)) norm_cI

/-- **`Im H(x) = 0` for every real `x`.** -/
theorem PWL.im_zero {a : Q} (f : PWL a) (t : R) : R.Eqv (spH f.spec.L (ofR t)).im (R.ofQ 0) := by
  have off : ∀ (u : R) (j : Nat), R.Le (R.ofQ (invSucc j)) (R.abs u) →
      R.Le (R.ofQ 0) (spH f.spec.L (ofR u)).im ∧ R.Le (R.ofQ 0) (-(spH f.spec.L (ofR u)).im) := by
    intro u j hu
    have pb := R.posBound_of_ge _ (wf_x4_pos hu)
    have e := f.im_x4 u
    constructor
    · refine R.nonneg_of_mul_pos pb (R.le_of_eqv (R.eqv_symm (R.eqv_trans (RE.eqv [u * u * u * u, (spH f.spec.L (ofR u)).im]
        (e1 := .mul (.var 1) (.var 0)) (e2 := .mul (.var 0) (.var 1)) fun v => by qrc) e)))
    · refine R.nonneg_of_mul_pos pb (R.le_of_eqv (R.eqv_symm (R.eqv_trans (RE.eqv [u * u * u * u, (spH f.spec.L (ofR u)).im]
        (e1 := .mul (.neg (.var 1)) (.var 0)) (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qrc)
        (R.eqv_trans (R.neg_respects e) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
          simp only [RE.ev]; decide)))))
  have E1 := (Ent.cst (-cI) wf_ncI).mul (spHEnt f.spec.L)
  have E2 := (Ent.cst cI norm_cI).mul (spHEnt f.spec.L)
  have r1 : ∀ u : R, R.Eqv ((-cI) * spH f.spec.L (ofR u)).re (spH f.spec.L (ofR u)).im := fun u =>
    RE.eqv [(spH f.spec.L (ofR u)).re, (spH f.spec.L (ofR u)).im]
      (e1 := .add (.mul (.neg (.const 0)) (.var 0)) (.neg (.mul (.neg (.const 1)) (.var 1)))) (e2 := .var 1) fun v => by qrc
  have r2 : ∀ u : R, R.Eqv (cI * spH f.spec.L (ofR u)).re (-(spH f.spec.L (ofR u)).im) := fun u =>
    RE.eqv [(spH f.spec.L (ofR u)).re, (spH f.spec.L (ofR u)).im]
      (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1)))) (e2 := .neg (.var 1)) fun v => by qrc
  have a1 := pwl_ent_nn E1 (fun u j hu => R.le_trans (off u j hu).1 (R.le_of_eqv (R.eqv_symm (r1 u)))) t
  have a2 := pwl_ent_nn E2 (fun u j hu => R.le_trans (off u j hu).2 (R.le_of_eqv (R.eqv_symm (r2 u)))) t
  have b1 := R.le_trans a1 (R.le_of_eqv (r1 t))
  have b2 := R.le_trans a2 (R.le_of_eqv (r2 t))
  refine R.le_antisymm ?_ b1
  exact R.le_trans (R.le_of_eqv (RE.eqv [(spH f.spec.L (ofR t)).im] (e1 := .var 0) (e2 := .neg (.neg (.var 0))) fun v => by qrc))
    (R.le_trans (R.neg_le_neg b2) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; decide)))

/-- On the real line `Re(H(x)·w) = Re H(x)·Re w`. -/
theorem PWL.re_mul {a : Q} (f : PWL a) (t : R) (w : Cx) :
    R.Eqv (spH f.spec.L (ofR t) * w).re ((spH f.spec.L (ofR t)).re * w.re) := by
  have hi := f.im_zero t
  show R.Eqv ((spH f.spec.L (ofR t)).re * w.re + -((spH f.spec.L (ofR t)).im * w.im)) _
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects hi (R.eqv_refl _)))) ?_
  exact RE.eqv [(spH f.spec.L (ofR t)).re * w.re, w.im] (e1 := .add (.var 0) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .var 0) fun v => by qrc


/-! ## No prime terms for `e^{2a} ≤ 2` -/

theorem wf_knotle (u : R) : ∀ L : List (Q × Q), (∀ q, q ∈ L → Q.Le 0 q.1 ∧ R.Le (R.ofQ q.1) u) → KnotLe u L
  | [], _ => trivial
  | p :: L, h => ⟨(h p (List.Mem.head _)).1, (h p (List.Mem.head _)).2, wf_knotle u L fun q hq => h q (List.Mem.tail _ hq)⟩

theorem wf_sgnl0 : ∀ L : List (Q × Q), (∀ q, q ∈ L → Q.Le 0 q.1) → SgnL (R.lnat 0) L
  | [], _ => trivial
  | p :: L, h => by
    have h0 := h p (List.Mem.head _)
    refine ⟨Or.inl (sp_add_ge (R.lnat_nonneg 0) h0), Or.inr ?_, wf_sgnl0 L fun q hq => h q (List.Mem.tail _ hq)⟩
    refine R.le_trans (R.add_le_add (R.le_of_eqv R.lnat_zero) (R.ofQ_le (Q.neg_le_neg' h0 |> fun x => Q.le_trans x
      (Q.le_of_eqv (show Q.Eqv (-0) 0 by decide))))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide

theorem wf_vm1 : Eqv (ofR (R.vonM 1)) (ofR (R.ofQ 0)) := ofR_respR vm0

theorem wf_pt0 {a : Q} (f : PWL a) (hpos : ∀ q, q ∈ f.spec.L → Q.Le 0 q.1) : Eqv (gwPrimeT f.spec.adm 0) (ofR (R.ofQ 0)) := by
  refine eqv_trans (spPrimeT f.spec 0 (Or.inl (R.lnat_nonneg 0)) (wf_sgnl0 _ hpos)) ?_
  generalize ofR (R.exp (-(R.lnat 0 * R.ofQ (invSucc 1)))) * (ofR (R.ofQ (invSucc 1)) *
      (f.spec.c0 * slJ (R.lnat 0) + slGs f.spec.L (R.lnat 0))) = X
  exact eqv_trans (mul_respects wf_vm1 (eqv_refl X)) (CE.eqv [X] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0)
    (fun v => by pwcer) (fun v => by pwcer))

/-- **The prime side vanishes** for sorted knots and `2a ≤ log 2`. -/
theorem wf_lam_zero {a : Q} (f : PWL a) (hpos : ∀ q, q ∈ f.spec.L → Q.Le 0 q.1) (hb : R.Le (R.ofQ (a + a)) (R.lnat 1)) :
    Eqv (gwLam f.spec.adm) (ofR (R.ofQ 0)) := by
  have hz : ∀ m, 0 < m → Eqv (gwPrimeT f.spec.adm m) (ofR (R.ofQ 0)) := fun m hm =>
    spPrimeT_zero f.spec m (wf_knotle _ _ fun q hq => ⟨hpos q hq, R.le_trans (R.ofQ_le (Q.le_trans (Q.le_abs_self _)
      (f.freq q hq))) (R.le_trans hb (R.lnat_le hm))⟩)
  exact eqv_trans (gwLam_sum f.spec.adm hz) (wf_pt0 f hpos)

/-! ## The pole term -/

theorem wf_w0 : Eqv (wC * ctr 0 0 + wD) (ctr 0 (invSucc 1)) :=
  ⟨RE.eqv [] (e1 := (.add (.add (.mul (.const (0)) (.const (0))) (.neg (.mul (.const (-mq 2)) (.const (0))))) (.const (0))))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide,
   RE.eqv [] (e1 := (.add (.add (.mul (.const (0)) (.const (0))) (.mul (.const (-mq 2)) (.const (0)))) (.const (invSucc 1))))
      (e2 := .const (invSucc 1)) fun v => by simp only [RE.ev]; decide⟩

theorem wf_w1 : Eqv (wC * ctr hfQ 0 + wD) (-ctr 0 (invSucc 1)) :=
  ⟨RE.eqv [] (e1 := (.add (.add (.mul (.const (0)) (.const (hfQ))) (.neg (.mul (.const (-mq 2)) (.const (0))))) (.const (0))))
      (e2 := .neg (.const 0)) fun v => by simp only [RE.ev]; decide,
   RE.eqv [] (e1 := (.add (.add (.mul (.const (0)) (.const (0))) (.mul (.const (-mq 2)) (.const (hfQ)))) (.const (invSucc 1))))
      (e2 := .neg (.const (invSucc 1))) fun v => by simp only [RE.ev]; decide⟩

theorem wf_sb (a : Q) : Eqv (spFr (a + a) * ctr 0 (invSucc 1)) (ofR (R.ofQ (-a))) :=
  ⟨RE.eqv [] (e1 := (.add (.mul (.add (.mul (.const (0)) (.const (a + a))) (.neg (.mul (.const (1)) (.const (0))))) (.const (0))) (.neg (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.const (a + a)))) (.const (invSucc 1))))))
      (e2 := .const (-a)) fun v => by qrc,
   RE.eqv [] (e1 := (.add (.mul (.add (.mul (.const (0)) (.const (a + a))) (.neg (.mul (.const (1)) (.const (0))))) (.const (invSucc 1))) (.mul (.add (.mul (.const (0)) (.const (0))) (.mul (.const (1)) (.const (a + a)))) (.const (0)))))
      (e2 := .const 0) fun v => by qrc⟩

theorem wf_c2pi : Eqv c2pi (cI * (ofR (R.ofQ 2) * ofR R.pi)) :=
  ⟨RE.eqv [R.pi] (e1 := .const 0) (e2 := .add (.mul (.const 0) (.add (.mul (.const 2) (.var 0)) (.neg (.mul (.const 0) (.const 0)))))
      (.neg (.mul (.const 1) (.add (.mul (.const 2) (.const 0)) (.mul (.const 0) (.var 0)))))) fun v => by qrc,
   RE.eqv [R.pi] (e1 := .mul (.const 2) (.var 0)) (e2 := .add (.mul (.const 0) (.add (.mul (.const 2) (.const 0)) (.mul (.const 0) (.var 0))))
      (.mul (.const 1) (.add (.mul (.const 2) (.var 0)) (.neg (.mul (.const 0) (.const 0)))))) fun v => by qrc⟩

theorem wf_ee (a : Q) : Eqv (ofR (R.exp (R.ofQ a)) * ofR (R.exp (R.ofQ (-a)))) (ofR (R.ofQ 1)) := by
  refine eqv_trans (ofR_mulR _ _) (ofR_respR (R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) R.exp_zero)))
  exact RE.eqv [] (e1 := .add (.const a) (.const (-a))) (e2 := .const 0) fun v => by qrc

/-- **The pole term on the real line**: `gwPole = −i·e^{a}·∫_ℝ H(x)e^{2iax}/(x − i/2) dx`. -/
theorem wf_pole {a : Q} (f : PWL a) (ha : Q.Le 0 a) {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC (fun u => puF f.spec (a + a) 0 (invSucc 1) 3 ⟨u, R.ofQ 0⟩) ω)
    (hD : TDecay (fun u => puF f.spec (a + a) 0 (invSucc 1) 3 ⟨u, R.ofQ 0⟩) K) :
    Eqv (gwPole f.spec.adm) (-cI * ofR (R.exp (R.ofQ a)) * LInt (fun u => puF f.spec (a + a) 0 (invSucc 1) 3 ⟨u, R.ofQ 0⟩) hU hD) := by
  have hb : Q.Le 0 (a + a) := Q.le_trans (Q.le_of_eqv (show Q.Eqv 0 (0 + 0) by decide)) (Q.add_le_add ha ha)
  have hres := pw_res f.spec hb f.freq (py := invSucc 1) (E := 3) (by decide) (by decide) (by decide)
    (C := 1) (by decide) hU hD
  have hp : Eqv (paE (spFr (a + a)) (ctr 0 (invSucc 1))) (ofR (R.exp (R.ofQ (-a)))) :=
    eqv_trans (eqv_symm (paE_eqv _ _)) (eqv_trans (exp_respects (wf_sb a)) (exp_ofR _))
  have h0 : Eqv (adW f.spec.adm (ctr 0 0)) (spH f.spec.L (ctr 0 (invSucc 1))) := (spHEnt f.spec.L).eF wf_w0
  have h1 : Eqv (adW f.spec.adm (ctr hfQ 0)) (spH f.spec.L (ctr 0 (invSucc 1))) :=
    eqv_trans ((spHEnt f.spec.L).eF wf_w1) (spH_even _ _)
  refine eqv_trans (gwPole_val _) (eqv_trans (mul_respects (eqv_refl _) (add_respects h0 h1)) ?_)
  refine eqv_symm (eqv_trans (mul_respects (eqv_refl _) hres) ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects wf_c2pi (mul_respects (eqv_refl _) hp))) ?_
  have ee := wf_ee a
  generalize ofR (R.exp (R.ofQ a)) = E at ee ⊢
  generalize ofR (R.exp (R.ofQ (-a))) = E' at ee ⊢
  generalize spH f.spec.L (ctr 0 (invSucc 1)) = Hh
  refine eqv_trans (CE.eqv [E, E', Hh, ofR R.pi] (e1 := .mul (.mul (.neg .ci) (.var 0))
      (.mul (.mul .ci (.mul (.const 2) (.var 3))) (.mul (.var 2) (.var 1))))
    (e2 := .mul (.mul (.var 3) (.add (.var 2) (.var 2))) (.mul (.var 0) (.var 1))) (fun v => by pwcer) (fun v => by pwcer)) ?_
  exact eqv_trans (mul_respects (eqv_refl _) ee) (CE.eqv [ofR R.pi * (Hh + Hh)] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
    (fun v => by pwcer) (fun v => by pwcer))


/-! ## The Weierstrass terms: a lower bound per term -/

theorem wf_invC_nn (y : R) : R.Le (R.ofQ 0) (R.invC 0 y) := R.inv_nonneg _ _

theorem wf_q4 (k : Nat) : Q.Le (invSucc 0) (mq ((1 + 1) * (1 + 1)) * ((-(mq (2 * k) + invSucc 1)) * (-(mq (2 * k) + invSucc 1)))) := by
  unfold Q.Le mq ofInt invSucc
  simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, Int.natCast_mul]
  push_cast
  have e : (4 : Int) * ((-(2 * (k : Int) * 2 + 1)) * (-(2 * (k : Int) * 2 + 1))) * 1 - 1 * (1 * (2 * 2)) =
      4 * (4 * (k : Int)) * (4 * (k : Int)) + 8 * (4 * (k : Int)) := by iring
  have h0 : (0 : Int) ≤ 4 * (4 * (k : Int)) * (4 * (k : Int)) := by
    have := Int.mul_nonneg (show (0 : Int) ≤ 4 * (4 * (k : Int)) by omega) (show (0 : Int) ≤ 4 * (k : Int) by omega); omega
  omega

/-- **`Re(−2i/(x + i(2k+½))) ≥ −4/(4k+1)`** on the real line. -/
theorem wf_kim (k : Nat) (u : R) :
    R.Le (R.ofQ (-(mq 4 * invSucc (4 * k)))) (-(ofR (R.ofQ (mq 2)) * cI) * kern 0 (psy k) (1 + 1) ⟨u, R.ofQ 0⟩).re := by
  have hw0 : R.Le (R.ofQ 0) (wK 0 (psy k) (1 + 1) ⟨u, R.ofQ 0⟩) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (wf_invC_nn _)
  have hdd : R.Le (R.ofQ (-(mq (2 * k) + invSucc 1)) * R.ofQ (-(mq (2 * k) + invSucc 1))) (dsq 0 (psy k) ⟨u, R.ofQ 0⟩) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (-(mq (2 * k) + invSucc 1))) (.const (-(mq (2 * k) + invSucc 1))))
      (e2 := .add (.const 0) (.mul (.add (.const 0) (.neg (.const (-(mq (2 * k) + invSucc 1))))) (.add (.const 0) (.neg (.const (-(mq (2 * k) + invSucc 1)))))))
      fun v => by qrc)) (R.add_le_add (R.mul_self_nonneg _) (R.le_refl _))
  have h4 : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq ((1 + 1) * (1 + 1))) * dsq 0 (psy k) ⟨u, R.ofQ 0⟩) :=
    R.le_trans (R.ofQ_le (wf_q4 k)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (mq ((1 + 1) * (1 + 1)) * ((-(mq (2 * k) + invSucc 1)) * (-(mq (2 * k) + invSucc 1))))) (e2 := .mul (.const (mq ((1 + 1) * (1 + 1))))
        (.mul (.const (-(mq (2 * k) + invSucc 1))) (.const (-(mq (2 * k) + invSucc 1))))) fun v => Q.eqv_refl _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hdd))
  have hinv := R.mul_invC0 h4
  have hWd : R.Eqv (wK 0 (psy k) (1 + 1) ⟨u, R.ofQ 0⟩ * dsq 0 (psy k) ⟨u, R.ofQ 0⟩) (R.ofQ 1) := by
    refine R.eqv_trans ?_ hinv
    exact RE.eqv [R.invC 0 (R.ofQ (mq ((1 + 1) * (1 + 1))) * dsq 0 (psy k) ⟨u, R.ofQ 0⟩), dsq 0 (psy k) ⟨u, R.ofQ 0⟩]
      (e1 := .mul (.mul (.const (mq ((1 + 1) * (1 + 1)))) (.var 0)) (.var 1))
      (e2 := .mul (.mul (.const (mq ((1 + 1) * (1 + 1)))) (.var 1)) (.var 0)) fun v => by qrc
  have hre : R.Eqv (-(ofR (R.ofQ (mq 2)) * cI) * kern 0 (psy k) (1 + 1) ⟨u, R.ofQ 0⟩).re
      (R.ofQ (-(mq (4 * k) + 1)) * wK 0 (psy k) (1 + 1) ⟨u, R.ofQ 0⟩) :=
    RE.eqv [u, wK 0 (psy k) (1 + 1) ⟨u, R.ofQ 0⟩]
      (e1 := (.add (.mul (.neg (.add (.mul (.const (mq 2)) (.const (0))) (.neg (.mul (.const (0)) (.const (1)))))) (.mul (.add (.var 0) (.neg (.const 0))) (.var 1))) (.neg (.mul (.neg (.add (.mul (.const (mq 2)) (.const (1))) (.mul (.const (0)) (.const (0))))) (.neg (.mul (.add (.const 0) (.neg (.const (-(mq (2 * k) + invSucc 1))))) (.var 1)))))))
      (e2 := .mul (.const (-(mq (4 * k) + 1))) (.var 1)) fun v => by qrc
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm hre))
  -- `(4k+1) W = (4/(4k+1))·(p²W) ≤ 4/(4k+1)`
  have hq0 : R.Le (R.ofQ 0) (R.ofQ (mq 4 * invSucc (4 * k))) := R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  have hpw : R.Le ((R.ofQ (-(mq (2 * k) + invSucc 1)) * R.ofQ (-(mq (2 * k) + invSucc 1))) * wK 0 (psy k) (1 + 1) ⟨u, R.ofQ 0⟩) (R.ofQ 1) :=
    R.le_trans (R.mul_le_mul_nonneg hdd hw0) (R.le_of_eqv (R.eqv_trans (RE.eqv [dsq 0 (psy k) ⟨u, R.ofQ 0⟩,
      wK 0 (psy k) (1 + 1) ⟨u, R.ofQ 0⟩] (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0)) fun v => by qrc) hWd))
  have hm := R.mul_le_mul_left' hq0 hpw
  generalize wK 0 (psy k) (1 + 1) ⟨u, R.ofQ 0⟩ = W at hm ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(mq 4 * invSucc (4 * k))))
    (e2 := .neg (.mul (.const (mq 4 * invSucc (4 * k))) (.const 1))) fun v => by qrc)) (R.le_trans (R.neg_le_neg hm) (R.le_of_eqv ?_))
  exact RE.eqv [W] (e1 := .neg (.mul (.const (mq 4 * invSucc (4 * k))) (.mul (.mul (.const (-(mq (2 * k) + invSucc 1))) (.const (-(mq (2 * k) + invSucc 1)))) (.var 0))))
    (e2 := .mul (.const (-(mq (4 * k) + 1))) (.var 0)) fun v => by qrc

section WS
variable {a : Q} (f : PWL a)

/-- The line integral `I₀ = ∫_ℝ H`. -/
abbrev wfI0 : Cx := LInt (psP f.spec.adm 0) (psP_loc f.spec.adm 0 ps_abs0).2 (psP_dec f.spec.adm 0 ps_abs0)

/-- The line integral `J_k = ∫_ℝ H(x)/(x + i(2k+½)) dx`. -/
abbrev wfJ (k : Nat) : Cx := LInt (psK f.spec.adm 0 (psy k) 1 0) (psK0_loc f.spec.adm k).2 (psK0_dec f.spec.adm k)

theorem wf_I0_nn : R.Le (R.ofQ 0) (wfI0 f).re :=
  wf_LInt_re_nonneg _ _ fun u => f.re_nonneg u

theorem wf_g_re (k : Nat) (u : R) : R.Le (R.ofQ 0)
    (-(ofR (R.ofQ (mq 2)) * cI) * psK f.spec.adm 0 (psy k) 1 0 u + ofR (R.ofQ (mq 4 * invSucc (4 * k))) * psP f.spec.adm 0 u).re := by
  have hre : ∀ w, R.Eqv (psP f.spec.adm 0 u * w).re ((psP f.spec.adm 0 u).re * w.re) := fun w => f.re_mul u w
  have h0 : R.Le (R.ofQ 0) (psP f.spec.adm 0 u).re := f.re_nonneg u
  have hk := wf_kim k u
  show R.Le (R.ofQ 0) (-(ofR (R.ofQ (mq 2)) * cI) * (psP f.spec.adm 0 u * kern 0 (psy k) (1 + 1) ⟨u, R.ofQ 0⟩) +
    ofR (R.ofQ (mq 4 * invSucc (4 * k))) * psP f.spec.adm 0 u).re
  have r1 := hre (-(ofR (R.ofQ (mq 2)) * cI) * kern 0 (psy k) (1 + 1) ⟨u, R.ofQ 0⟩)
  have r2 := hre (ofR (R.ofQ (mq 4 * invSucc (4 * k))))
  generalize psP f.spec.adm 0 u = Hu at hre h0 r1 r2 ⊢
  generalize kern 0 (psy k) (1 + 1) ⟨u, R.ofQ 0⟩ = Ku at hk r1 ⊢
  have e1 : Eqv (-(ofR (R.ofQ (mq 2)) * cI) * (Hu * Ku)) (Hu * (-(ofR (R.ofQ (mq 2)) * cI) * Ku)) :=
    CE.eqv [Hu, Ku] (e1 := .mul (.neg (.mul (.const (mq 2)) .ci)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.var 0) (.mul (.neg (.mul (.const (mq 2)) .ci)) (.var 1))) (fun v => by pwcer) (fun v => by pwcer)
  have e2 : Eqv (ofR (R.ofQ (mq 4 * invSucc (4 * k))) * Hu) (Hu * ofR (R.ofQ (mq 4 * invSucc (4 * k)))) :=
    CE.eqv [Hu] (e1 := .mul (.const (mq 4 * invSucc (4 * k))) (.var 0))
      (e2 := .mul (.var 0) (.const (mq 4 * invSucc (4 * k)))) (fun v => by pwcer) (fun v => by pwcer)
  have r := R.add_respects (R.eqv_trans e1.1 r1) (R.eqv_trans e2.1 r2)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm r))
  generalize Hu.re = h at h0 ⊢
  generalize (-(ofR (R.ofQ (mq 2)) * cI) * Ku).re = x at hk ⊢
  have := R.mul_nonneg h0 (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .add (.const (-(mq 4 * invSucc (4 * k)))) (.const (mq 4 * invSucc (4 * k)))) fun v => by qrc))
    (R.add_le_add hk (R.le_refl (R.ofQ (mq 4 * invSucc (4 * k))))))
  refine R.le_trans this (R.le_of_eqv ?_)
  exact RE.eqv [h, x] (e1 := .mul (.var 0) (.add (.var 1) (.const (mq 4 * invSucc (4 * k)))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.const (mq 4 * invSucc (4 * k))))) fun v => by qrc

theorem wf_ws_alg (c i x : R) (h : R.Le (R.ofQ 0) (x + c * i)) (k : Q) :
    R.Le (R.ofQ (k + -0) * i + -(c * i)) (R.ofQ k * i + x) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [c, i] (e1 := .add (.mul (.const (k + -0)) (.var 1)) (.neg (.mul (.var 0) (.var 1))))
    (e2 := .add (.add (.mul (.const k) (.var 1)) (.neg (.mul (.var 0) (.var 1)))) (.const 0)) fun v => by qrc))
    (R.le_trans (R.add_le_add (R.le_refl _) h) (R.le_of_eqv ?_))
  exact RE.eqv [c, i, x] (e1 := .add (.add (.mul (.const k) (.var 1)) (.neg (.mul (.var 0) (.var 1)))) (.add (.var 2) (.mul (.var 0) (.var 1))))
    (e2 := .add (.mul (.const k) (.var 1)) (.var 2)) fun v => by qrc

theorem wf_pos_k (k : Nat) : R.Le (R.ofQ 0)
    ((-(ofR (R.ofQ (mq 2)) * cI) * wfJ f k).re + R.ofQ (mq 4 * invSucc (4 * k)) * (wfI0 f).re) := by
  have U1 := locuc_cmul (-(ofR (R.ofQ (mq 2)) * cI)) (psK0_loc f.spec.adm k).2
  have D1 := tdecay_cmul' (-(ofR (R.ofQ (mq 2)) * cI)) (psK0_dec f.spec.adm k)
  have U2 := locuc_cmul (ofR (R.ofQ (mq 4 * invSucc (4 * k)))) (psP_loc f.spec.adm 0 ps_abs0).2
  have D2 := tdecay_cmul' (ofR (R.ofQ (mq 4 * invSucc (4 * k)))) (psP_dec f.spec.adm 0 ps_abs0)
  have pos := wf_LInt_re_nonneg (locuc_add U1 U2) (tdecay_add' D1 D2) (wf_g_re f k)
  have e : Eqv (LInt (fun u => -(ofR (R.ofQ (mq 2)) * cI) * psK f.spec.adm 0 (psy k) 1 0 u +
      ofR (R.ofQ (mq 4 * invSucc (4 * k))) * psP f.spec.adm 0 u) (locuc_add U1 U2) (tdecay_add' D1 D2))
      (-(ofR (R.ofQ (mq 2)) * cI) * wfJ f k + ofR (R.ofQ (mq 4 * invSucc (4 * k))) * wfI0 f) :=
    eqv_trans (LInt_add' U1 D1 U2 D2 (locuc_add U1 U2) (tdecay_add' D1 D2))
      (add_respects (LInt_cmul _ (psK0_loc f.spec.adm k).2 (psK0_dec f.spec.adm k) U1 D1)
        (LInt_cmul _ (psP_loc f.spec.adm 0 ps_abs0).2 (psP_dec f.spec.adm 0 ps_abs0) U2 D2))
  refine R.le_trans pos (R.le_trans (R.le_of_eqv e.1) (R.le_of_eqv ?_))
  exact RE.eqv [(-(ofR (R.ofQ (mq 2)) * cI) * wfJ f k).re, (wfI0 f).re, (wfI0 f).im]
    (e1 := .add (.var 0) (.add (.mul (.const (mq 4 * invSucc (4 * k))) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
    (e2 := .add (.var 0) (.mul (.const (mq 4 * invSucc (4 * k))) (.var 1))) fun v => by qrc

/-- **Per term**: `Re(2∫ gwsF_k) ≥ (1/(k+1) − 4/(4k+1))·Re I₀`. -/
theorem wf_ws_lb (k : Nat) :
    R.Le (R.ofQ (invSucc k + -(mq 4 * invSucc (4 * k))) * (wfI0 f).re)
      (ofR (R.ofQ (qr 2 0)) * LInt ((gwsF f.spec.adm) k) ((gwsF_loc f.spec.adm) k).2 (tdecay_m (gws_tpb f.spec.adm) k)).re := by
  have h := wf_pos_k f k
  have r2 : R.Eqv (ofR (R.ofQ (invSucc k)) * wfI0 f + -(ofR (R.ofQ (mq 2)) * cI) * wfJ f k).re
      (R.ofQ (invSucc k) * (wfI0 f).re + (-(ofR (R.ofQ (mq 2)) * cI) * wfJ f k).re) :=
    RE.eqv [(-(ofR (R.ofQ (mq 2)) * cI) * wfJ f k).re, (wfI0 f).re, (wfI0 f).im]
      (e1 := .add (.add (.mul (.const (invSucc k)) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (.var 0))
      (e2 := .add (.mul (.const (invSucc k)) (.var 1)) (.var 0)) fun v => by qrc
  have ws := (ps_ws f.spec.adm k).1
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.eqv_trans ws r2)))
  generalize (-(ofR (R.ofQ (mq 2)) * cI) * wfJ f k).re = x at h ⊢
  generalize (wfI0 f).re = i at h ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [i] (e1 := .mul (.const (invSucc k + -(mq 4 * invSucc (4 * k)))) (.var 0))
    (e2 := .add (.mul (.const (invSucc k)) (.var 0)) (.neg (.mul (.const (mq 4 * invSucc (4 * k))) (.var 0)))) fun v => by qrc)) ?_
  exact R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv (RE.eqv [i]
    (e1 := .neg (.mul (.const (mq 4 * invSucc (4 * k))) (.var 0)))
    (e2 := .add (.neg (.mul (.const (mq 4 * invSucc (4 * k))) (.var 0))) (.const 0)) fun v => by qrc))
    (R.le_trans (R.add_le_add (R.le_refl _) h) (R.le_of_eqv (RE.eqv [i, x]
      (e1 := .add (.neg (.mul (.const (mq 4 * invSucc (4 * k))) (.var 0))) (.add (.var 1) (.mul (.const (mq 4 * invSucc (4 * k))) (.var 0))))
      (e2 := .var 1) fun v => by qrc))))) (R.le_refl _)


theorem wf_tq (N : Nat) : Q.Le (-(mq 3 * invSucc 3 * (invSucc N + -invSucc (N + 1)))) (invSucc (N + 1) + -(mq 4 * invSucc (4 * (N + 1)))) := by
  unfold Q.Le mq ofInt invSucc
  simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, Int.natCast_mul]
  push_cast
  iring_nf
  omega

theorem wf_step_alg (sK i : R) (p q r : Q) :
    R.Eqv (R.ofQ (qr 2 0) * sK + -(R.ofQ (mq 3 * invSucc 3 * (p + -r)) * i))
      (R.ofQ (qr 2 0) * sK + -(R.ofQ (mq 3 * invSucc 3 * (p + -q)) * i) + R.ofQ (-(mq 3 * invSucc 3 * (q + -r))) * i) :=
  RE.eqv [sK, i] (e1 := .add (.mul (.const (qr 2 0)) (.var 0)) (.neg (.mul (.const (mq 3 * invSucc 3 * (p + -r))) (.var 1))))
    (e2 := .add (.add (.mul (.const (qr 2 0)) (.var 0)) (.neg (.mul (.const (mq 3 * invSucc 3 * (p + -q))) (.var 1))))
      (.mul (.const (-(mq 3 * invSucc 3 * (q + -r)))) (.var 1))) fun v => by
    simp only [RE.ev]; generalize v 0 = x0; generalize v 1 = x1; unfold Q.Eqv mq ofInt qr invSucc
    simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, Int.natCast_mul]; push_cast; iring

/-- The `k`-th Weierstrass integral `∫ gwsF_k`. -/
abbrev wfA (k : Nat) : Cx := LInt ((gwsF f.spec.adm) k) ((gwsF_loc f.spec.adm) k).2 (tdecay_m (gws_tpb f.spec.adm) k)

theorem wf_two_re (X : Cx) : R.Eqv (ofR (R.ofQ (qr 2 0)) * X).re (R.ofQ (qr 2 0) * X.re) :=
  RE.eqv [X.re, X.im] (e1 := .add (.mul (.const (qr 2 0)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .mul (.const (qr 2 0)) (.var 0)) fun v => by qrc

/-- **The tail of the Weierstrass series**: partial sums beyond `K` lose at most `(3/4)(1/(K+1) − 1/(N+1))·Re I₀`. -/
theorem wf_tail (K : Nat) : ∀ d, R.Le (R.ofQ (qr 2 0) * (dsum (wfA f) K).re +
    -(R.ofQ (mq 3 * invSucc 3 * (invSucc K + -invSucc (K + d))) * (wfI0 f).re)) (R.ofQ (qr 2 0) * (dsum (wfA f) (K + d)).re)
  | 0 => R.le_trans (R.add_le_add (R.le_refl _) (R.le_of_eqv (R.eqv_trans (R.neg_respects (R.mul_respects (R.ofQ_eqv
      (by unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Nat.add_zero]; push_cast; iring :
        Q.Eqv (mq 3 * invSucc 3 * (invSucc K + -invSucc (K + 0))) 0)) (R.eqv_refl _)))
      (RE.eqv [(wfI0 f).re] (e1 := .neg (.mul (.const 0) (.var 0))) (e2 := .const 0) fun v => by qrc))))
      (R.le_of_eqv (RE.eqv [(dsum (wfA f) K).re] (e1 := .add (.mul (.const (qr 2 0)) (.var 0)) (.const 0))
        (e2 := .mul (.const (qr 2 0)) (.var 0)) fun v => by qrc))
  | d + 1 => by
    have ih := wf_tail K d
    have lb := wf_ws_lb f (K + d + 1)
    have i0 := wf_I0_nn f
    have tq := R.mul_le_mul_nonneg (R.ofQ_le (wf_tq (K + d))) i0
    show R.Le _ (R.ofQ (qr 2 0) * ((dsum (wfA f) (K + d)).re + (wfA f (K + d + 1)).re))
    have hl := R.le_trans tq (R.le_trans lb (R.le_of_eqv (wf_two_re _)))
    have st := wf_step_alg (dsum (wfA f) K).re (wfI0 f).re (invSucc K) (invSucc (K + d)) (invSucc (K + d + 1))
    generalize (wfI0 f).re = i at ih hl i0 st ⊢
    generalize (dsum (wfA f) (K + d)).re = sN at ih ⊢
    generalize (dsum (wfA f) K).re = sK at ih st ⊢
    generalize (wfA f (K + d + 1)).re = x at hl ⊢
    refine R.le_trans (R.le_of_eqv st) (R.le_trans (R.add_le_add ih hl) (R.le_of_eqv ?_))
    · exact RE.eqv [sN, x] (e1 := .add (.mul (.const (qr 2 0)) (.var 0)) (.mul (.const (qr 2 0)) (.var 1)))
        (e2 := .mul (.const (qr 2 0)) (.add (.var 0) (.var 1))) fun v => by qrc

theorem wf_dLim_re_ge {g : Nat → Cx} {K j : Nat} (hf : DBound g K j) {c : R} (N0 : Nat)
    (h : ∀ N, N0 ≤ N → R.Le c (dsum g N).re) : R.Le c (dLim g hf).re := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := dLim_spec hf k (dμ K j k + N0) (Nat.le_add_right _ _)
  have h1 := h (dμ K j k + N0) (Nat.le_add_left _ _)
  generalize dLim g hf = L at e ⊢
  generalize dsum g (dμ K j k + N0) = S at e h1
  have hre : R.Le (S.re + -L.re) (R.ofQ (invSucc k + invSucc k)) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le (S + -L)) e)
  refine R.le_trans h1 (R.le_trans (R.le_of_eqv (RE.eqv [S.re, L.re]
    (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qring))
    (R.add_le_add (R.le_refl _) (R.le_trans hre (R.le_of_eqv (two_k_eqv k)))))

/-- **The digamma term from below**: `2 Re gwPsi ≥ 2 Re Σ_{k ≤ K} ∫ gwsF_k − (3/(4(K+1)))·Re I₀ − γ·Re I₀`. -/
theorem wf_psi_lb (K : Nat) :
    R.Le (R.ofQ (qr 2 0) * (dsum (wfA f) K).re + -(R.ofQ (mq 3 * invSucc 3 * invSucc K) * (wfI0 f).re) +
      -(eulerGamma.re * (wfI0 f).re)) (R.ofQ (qr 2 0) * (gwPsi f.spec.adm).re) := by
  have sp := (gwPsi_split f.spec.adm).1
  have i0 := wf_I0_nn f
  have g0 := (ps_int0 f.spec.adm).1
  have hd : R.Le (R.ofQ (invSucc 1) * (R.ofQ (qr 2 0) * (dsum (wfA f) K).re + -(R.ofQ (mq 3 * invSucc 3 * invSucc K) * (wfI0 f).re)))
      (dLim (fun k => wfA f k) (lint_dbound (fun k => ((gwsF_loc f.spec.adm) k).2) (gws_tpb f.spec.adm))).re := by
    refine wf_dLim_re_ge _ K fun N hN => ?_
    obtain ⟨d, rfl⟩ : ∃ d, N = K + d := ⟨N - K, by omega⟩
    have t := wf_tail f K d
    have drop : R.Le (R.ofQ (mq 3 * invSucc 3 * (invSucc K + -invSucc (K + d))) * (wfI0 f).re)
        (R.ofQ (mq 3 * invSucc 3 * invSucc K) * (wfI0 f).re) :=
      R.mul_le_mul_nonneg (R.ofQ_le (Q.mul_le_mul_left' (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
        (Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' (invSucc_nonneg _)))
          (Q.le_of_eqv (by unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring))))) i0
    have t2 := R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg drop)) t
    have := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) t2
    refine R.le_trans this (R.le_of_eqv ?_)
    exact RE.eqv [(dsum (wfA f) (K + d)).re] (e1 := .mul (.const (invSucc 1)) (.mul (.const (qr 2 0)) (.var 0)))
      (e2 := .var 0) fun v => by qrc
  have g1 : R.Eqv (R.ofQ (qr 2 0) * (gwInt0 f.spec.adm).re) (wfI0 f).re := R.eqv_trans (R.eqv_symm (wf_two_re _)) g0
  refine R.le_trans ?_ (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm sp)))
  generalize (dLim (fun k => wfA f k) (lint_dbound (fun k => ((gwsF_loc f.spec.adm) k).2) (gws_tpb f.spec.adm))) = Dl at hd ⊢
  have r : R.Eqv (Dl + -ofR eulerGamma.re * gwInt0 f.spec.adm).re (Dl.re + -(eulerGamma.re * (gwInt0 f.spec.adm).re)) :=
    RE.eqv [Dl.re, eulerGamma.re, (gwInt0 f.spec.adm).re, (gwInt0 f.spec.adm).im]
      (e1 := .add (.var 0) (.add (.mul (.neg (.var 1)) (.var 2)) (.neg (.mul (.neg (.const 0)) (.var 3)))))
      (e2 := .add (.var 0) (.neg (.mul (.var 1) (.var 2)))) fun v => by qrc
  refine R.le_trans ?_ (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm r)))
  generalize (dsum (wfA f) K).re = sK at hd ⊢
  generalize (wfI0 f).re = I at hd g1 ⊢
  generalize (gwInt0 f.spec.adm).re = g at g1 ⊢
  generalize Dl.re = D at hd ⊢
  have h2 := R.mul_le_mul_left' (R.ofQ_le (show Q.Le 0 (qr 2 0) by decide)) hd
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add h2 (R.le_refl (-(eulerGamma.re * I)))) (R.le_of_eqv ?_))
  · exact RE.eqv [sK, I, eulerGamma.re] (e1 := .add (.add (.mul (.const (qr 2 0)) (.var 0)) (.neg (.mul (.const (mq 3 * invSucc 3 * invSucc K)) (.var 1))))
        (.neg (.mul (.var 2) (.var 1))))
      (e2 := .add (.mul (.const (qr 2 0)) (.mul (.const (invSucc 1)) (.add (.mul (.const (qr 2 0)) (.var 0))
        (.neg (.mul (.const (mq 3 * invSucc 3 * invSucc K)) (.var 1)))))) (.neg (.mul (.var 2) (.var 1)))) fun v => by qrc
  · refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm g1)))) ?_
    exact RE.eqv [D, eulerGamma.re, g] (e1 := .add (.mul (.const (qr 2 0)) (.var 0)) (.neg (.mul (.var 1) (.mul (.const (qr 2 0)) (.var 2)))))
      (e2 := .mul (.const (qr 2 0)) (.add (.var 0) (.neg (.mul (.var 1) (.var 2))))) fun v => by qrc



end WS

end Cx

end TDLean.Constructive
