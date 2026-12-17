/-
  TDLean.Constructive.CxSpecClosed1 -- **W914: the pole, `log π` and prime terms of a spectral weight in closed form**
  (move 10, family certificates).

  For a spectral weight `S` (`Cx.Spec`, W908; `z⁴H = c₀ + Σ_j c_j(e^{iλ_j z} + e^{−iλ_j z})`) and its admissible weight
  `S.adm` (W909):
  * `Cx.gwP_line`: `∫ adW A (rE t)·n^{−2 rE t} dt = e^{−log n/2}·½·∫ A.H(x+i)e^{i log n (x+i)} dx` (any `A`);
  * **`Cx.spPrimeT`**: `gwPrimeT S.adm m = Λ(n)·e^{−log n/2}·½·(c₀·slJ(log n) + slGs L (log n))` given the signs of
    `log n` and `log n ± λ_j` (`Cx.SgnL`), via the spline transform `Cx.spline_ft_gen` (W910);
  * **`Cx.spPrimeT_zero`**: `gwPrimeT S.adm m = 0` when `log n ≥ λ_j` for every `j` (`Cx.KnotLe`, all `λ_j ≥ 0`);
  * **`Cx.spInt0`**: `gwInt0 S.adm = ½·(c₀·slJ 0 + slGs L 0)` given the signs of `±λ_j`;
  * **`Cx.spPole`**: `gwPole S.adm = π·(16(spChP L + c₀) + 16(spChM L + c₀))` with
    `spChP L = Σ c_j(e^{−λ_j/2} + e^{λ_j/2})` (`H(±i/2) = 16(c₀ + Σ c_j(e^{λ_j/2} + e^{−λ_j/2}))`), all real.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGWTerms
import TDLean.Constructive.CxSpecFT
import TDLean.Constructive.CxWeilPos
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

local macro "qkw" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

/-! ## The prime terms as line integrals of the weight -/

/-- `∫ adW A (rE t)·n^{−2 rE t} dt = e^{−log n/2}·½·∫ A.H(x+i)e^{i log n (x+i)} dx`. -/
theorem gwP_line (A : AdmW) (m : Nat) {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC (fun t => adW A (rE t) * npow (rE t + rE t) m) ω) (hD : TDecay (fun t => adW A (rE t) * npow (rE t + rE t) m) K)
    {ω' : Nat → Nat → Nat} {K' : Nat} (hU' : LocUC (hLineA A (R.lnat m)) ω') (hD' : TDecay (hLineA A (R.lnat m)) K') :
    Eqv (LInt _ hU hD) (ofR (R.exp (-(R.lnat m * R.ofQ (invSucc 1)))) *
      (ofR (R.ofQ (invSucc 1)) * LInt (hLineA A (R.lnat m)) hU' hD')) := by
  have U2 := locuc_sc2 hU'
  have D2 := decay_sc2 hD'
  have U2n := locuc_neg U2
  have D2n := decay_neg D2
  have Uc := locuc_cmul (ofR (R.exp (-(R.lnat m * R.ofQ (invSucc 1))))) U2n
  have Dc := decay_cmul (ofR (R.exp (-(R.lnat m * R.ofQ (invSucc 1))))) D2n
  have c1 := LInt_congr hU hD Uc Dc (fun t => gwP_point A t m)
  have c2 := LInt_cmul (ofR (R.exp (-(R.lnat m * R.ofQ (invSucc 1))))) U2n D2n Uc Dc
  have c3 := LInt_neg U2 D2 U2n D2n
  have c4 := LInt_scale (p := 2) (q := 0) (by decide) hU' hD' U2 D2
  refine eqv_trans c1 (eqv_trans c2 (mul_respects (eqv_refl _) ?_))
  exact eqv_trans c3 (eqv_trans (eqv_symm (gw_half _)) (mul_respects (eqv_refl _) c4))

/-! ## Line data of a spectral weight -/

def spl_loc (S : Spec) {u : R} {Bu : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq Bu))) :
    (ω : Nat → Nat → Nat) ×' LocUC (spLine S.L u) ω :=
  ⟨_, locuc_congr (fun w => eqv_symm (sl_point S u w)) (slComb_loc S.c0 hu S.L).2⟩

def spl_dec (S : Spec) {u : R} {Bu : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq Bu))) :
    (K : Nat) ×' TDecay (spLine S.L u) K :=
  ⟨_, decay_congr (fun w => eqv_symm (sl_point S u w)) (slComb_dec S.c0 hu S.L).2⟩

/-- **The prime term of a spectral weight**: `gwPrimeT S.adm m = Λ(n)·e^{−log n/2}·½·(c₀ slJ(log n) + slGs L (log n))`. -/
theorem spPrimeT (S : Spec) (m : Nat) (s0 : Sgn (R.lnat m)) (sL : SgnL (R.lnat m) S.L) :
    Eqv (gwPrimeT S.adm m) (ofR (R.vonM (m + 1)) * (ofR (R.exp (-(R.lnat m * R.ofQ (invSucc 1)))) *
      (ofR (R.ofQ (invSucc 1)) * (S.c0 * slJ (R.lnat m) + slGs S.L (R.lnat m))))) := by
  have hu := lnat_absB m
  have U := (spl_loc S hu).2
  have D := (spl_dec S hu).2
  exact eqv_trans (gwPrimeT_line S.adm m U D) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (spline_ft_gen S hu s0 sL U D))))

/-! ## Vanishing beyond the last knot -/

/-- `0 ≤ λ_j ≤ u` for every frequency. -/
def KnotLe (u : R) : List (Q × Q) → Prop
  | [] => True
  | p :: L => Q.Le 0 p.1 ∧ R.Le (R.ofQ p.1) u ∧ KnotLe u L

theorem slJ_pos {m : R} (h : R.Le (R.ofQ 0) m) : Eqv (slJ m) (ofR (R.ofQ 0)) := by
  have e := mneg_pos h
  refine ofR_respR (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.neg_respects (R.mul_respects
    (R.mul_respects e e) e)) (R.eqv_refl _))) ?_)
  exact RE.eqv [R.pi] (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.neg (.mul (.mul (.const 0) (.const 0)) (.const 0)))
    (.const (invSucc 5)))) (e2 := .const 0) fun v => by qrc

theorem sp_add_ge {u : R} {l : Q} (hu : R.Le (R.ofQ 0) u) (hl : Q.Le 0 l) : R.Le (R.ofQ 0) (u + R.ofQ l) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide))
    (R.add_le_add hu (R.ofQ_le hl))

theorem sp_sub_ge {u : R} {l : Q} (h : R.Le (R.ofQ l) u) : R.Le (R.ofQ 0) (u + R.ofQ (-l)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const l) (.const (-l))) fun v => by qrc))
    (R.add_le_add h (R.le_refl _))

theorem sp_z3 (c : Q) : Eqv (ofR (R.ofQ c) * (ofR (R.ofQ 0) + ofR (R.ofQ 0)) + ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  CE.eqv [] (e1 := .add (.mul (.const c) (.add (.const 0) (.const 0))) (.const 0)) (e2 := .const 0)
    (fun v => by cering) (fun v => by cering)

theorem slGs_zero {u : R} (hu : R.Le (R.ofQ 0) u) : ∀ L : List (Q × Q), KnotLe u L → Eqv (slGs L u) (ofR (R.ofQ 0))
  | [], _ => eqv_refl _
  | p :: L, ⟨h0, h1, hL⟩ =>
    eqv_trans (add_respects (mul_respects (eqv_refl _) (add_respects (slJ_pos (sp_add_ge hu h0)) (slJ_pos (sp_sub_ge h1))))
      (slGs_zero hu L hL)) (sp_z3 p.2)

theorem sgnL_knot {u : R} (hu : R.Le (R.ofQ 0) u) : ∀ L : List (Q × Q), KnotLe u L → SgnL u L
  | [], _ => trivial
  | _ :: L, ⟨h0, h1, hL⟩ => ⟨Or.inl (sp_add_ge hu h0), Or.inl (sp_sub_ge h1), sgnL_knot hu L hL⟩

/-- **The prime terms vanish beyond the last knot**: `gwPrimeT S.adm m = 0` if `λ_j ≤ log(m+1)` for all `j`. -/
theorem spPrimeT_zero (S : Spec) (m : Nat) (hk : KnotLe (R.lnat m) S.L) : Eqv (gwPrimeT S.adm m) (ofR (R.ofQ 0)) := by
  have h0 := R.lnat_nonneg m
  refine eqv_trans (spPrimeT S m (Or.inl h0) (sgnL_knot h0 S.L hk)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (add_respects (mul_respects (eqv_refl _) (slJ_pos h0)) (slGs_zero h0 S.L hk))))) ?_
  exact CE.eqv [ofR (R.vonM (m + 1)), ofR (R.exp (-(R.lnat m * R.ofQ (invSucc 1)))), S.c0]
    (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.const (invSucc 1)) (.add (.mul (.var 2) (.const 0)) (.const 0)))))
    (e2 := .const 0) (fun v => by cering) (fun v => by cering)

/-! ## `∫ adW` and the `log π` term -/

theorem mneg_resp' {a b : R} (h : R.Eqv a b) : R.Eqv (mneg a) (mneg b) :=
  R.mul_respects (R.add_respects h (R.neg_respects (R.abs_respects h))) (R.eqv_refl _)

theorem slJ_resp {a b : R} (h : R.Eqv a b) : Eqv (slJ a) (slJ b) := by
  have e := mneg_resp' h
  exact ofR_respR (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.neg_respects (R.mul_respects (R.mul_respects e e) e))
    (R.eqv_refl _)))

theorem slGs_resp {u v : R} (h : R.Eqv u v) : ∀ L : List (Q × Q), Eqv (slGs L u) (slGs L v)
  | [] => eqv_refl _
  | _ :: L => add_respects (mul_respects (eqv_refl _) (add_respects (slJ_resp (R.add_respects h (R.eqv_refl _)))
      (slJ_resp (R.add_respects h (R.eqv_refl _))))) (slGs_resp h L)

theorem sgnL_resp {u v : R} (h : R.Eqv u v) : ∀ L : List (Q × Q), SgnL v L → SgnL u L
  | [], _ => trivial
  | _ :: L, ⟨s1, s2, sL⟩ =>
    have r : ∀ {x y : R}, R.Eqv x y → Sgn y → Sgn x := fun e s => s.elim
      (fun a => Or.inl (R.le_trans a (R.le_of_eqv (R.eqv_symm e)))) (fun a => Or.inr (R.le_trans (R.le_of_eqv e) a))
    ⟨r (R.add_respects h (R.eqv_refl _)) s1, r (R.add_respects h (R.eqv_refl _)) s2, sgnL_resp h L sL⟩

theorem sp_int0_alg (E X : Cx) (hE : Eqv E (ofR (R.ofQ 1))) : Eqv (E * (ofR (R.ofQ (invSucc 1)) * X)) (ofR (R.ofQ (invSucc 1)) * X) :=
  eqv_trans (mul_respects hE (eqv_refl _)) (CE.eqv [X] (e1 := .mul (.const 1) (.mul (.const (invSucc 1)) (.var 0)))
    (e2 := .mul (.const (invSucc 1)) (.var 0)) (fun v => by cering) (fun v => by cering))

theorem spc_e0 : Eqv (ofR (R.exp (-(R.lnat 0 * R.ofQ (invSucc 1))))) (ofR (R.ofQ 1)) := by
  refine ofR_respR (R.eqv_trans (R.exp_respects ?_) R.exp_zero)
  exact R.eqv_trans (R.neg_respects (R.mul_respects R.lnat_zero (R.eqv_refl _)))
    (RE.eqv [] (e1 := .neg (.mul (.const 0) (.const (invSucc 1)))) (e2 := .const 0) fun v => by
      simp only [RE.ev]; decide)

/-- **`∫_ℝ adW S.adm (3/4 + it) dt = ½·(c₀·slJ 0 + slGs L 0)`** given the signs of `±λ_j`. -/
theorem spInt0 (S : Spec) (sL : SgnL (R.ofQ 0) S.L) :
    Eqv (gwInt0 S.adm) (ofR (R.ofQ (invSucc 1)) * (S.c0 * slJ (R.ofQ 0) + slGs S.L (R.ofQ 0))) := by
  have hU := locuc_congr (gw1_pt S.adm) (gw0_loc S.adm).2
  have hD := decay_congr (gw1_pt S.adm) (gw0_dec S.adm)
  have c1 := LInt_congr (gw0_loc S.adm).2 (gw0_dec S.adm) hU hD (gw1_pt S.adm)
  have hu := lnat_absB 0
  have U := (spl_loc S hu).2
  have D := (spl_dec S hu).2
  have s0 : Sgn (R.lnat 0) := Or.inl (R.lnat_nonneg 0)
  have v := spline_ft_gen S hu s0 (sgnL_resp R.lnat_zero S.L sL) U D
  refine eqv_trans c1 (eqv_trans (gwP_line S.adm 0 hU hD U D) (eqv_trans (sp_int0_alg _ _ spc_e0) ?_))
  exact mul_respects (eqv_refl _) (eqv_trans v (add_respects (mul_respects (eqv_refl _) (slJ_resp R.lnat_zero))
    (slGs_resp R.lnat_zero S.L)))

/-! ## The pole term -/

/-- `Σ_j c_j (e^{−λ_j/2} + e^{λ_j/2})`. -/
def spChP : List (Q × Q) → R
  | [] => R.ofQ 0
  | p :: L => R.ofQ p.2 * (R.exp (R.ofQ (-(p.1 * invSucc 1))) + R.exp (R.ofQ (p.1 * invSucc 1))) + spChP L

/-- `Σ_j c_j (e^{λ_j/2} + e^{−λ_j/2})`. -/
def spChM : List (Q × Q) → R
  | [] => R.ofQ 0
  | p :: L => R.ofQ p.2 * (R.exp (R.ofQ (p.1 * invSucc 1)) + R.exp (R.ofQ (-(p.1 * invSucc 1)))) + spChM L

/-- `Σ_j c_j`. -/
def spM0q : List (Q × Q) → Q
  | [] => 0
  | p :: L => p.2 + spM0q L

theorem spM0_q : ∀ L : List (Q × Q), Eqv (spM0 L) (ofR (R.ofQ (spM0q L)))
  | [] => eqv_refl _
  | p :: L => eqv_trans (add_respects (eqv_refl _) (spM0_q L)) (eqv_trans (eqv_symm (ofR_add _ _)) (ofR_respR R.ofQ_add))

theorem sp_c0 (S : Spec) : Eqv S.c0 (ofR (R.ofQ (-(spM0q S.L * mq 2)))) :=
  eqv_trans (neg_respects (mul_respects (spM0_q S.L) (eqv_refl _)))
    (eqv_trans (iq_rneg (iq_rr (rq_refl _) (rq_refl _))) (ofR_respR (RE.eqv [] (e1 := .neg (.mul (.const (spM0q S.L))
      (.const (mq 2)))) (e2 := .const (-(spM0q S.L * mq 2))) fun v => Q.eqv_refl _)))

theorem sp_frz (l y : Q) : Eqv (spFr l * ⟨R.ofQ 0, R.ofQ y⟩) (ofR (R.ofQ (-(l * y)))) :=
  eqv_trans (iq_ii (iq_ir cI_i (rq_refl _)) (iq_refl _)) (ofR_respR (RE.eqv [] (e1 := .neg (.mul (.mul (.const 1) (.const l))
    (.const y))) (e2 := .const (-(l * y))) fun v => by qkw))

theorem sp_frz' (l y : Q) : Eqv (-spFr l * ⟨R.ofQ 0, R.ofQ y⟩) (ofR (R.ofQ (l * y))) :=
  eqv_trans (iq_ii (iq_ineg (iq_ir cI_i (rq_refl _))) (iq_refl _)) (ofR_respR (RE.eqv [] (e1 := .neg (.mul (.neg
    (.mul (.const 1) (.const l))) (.const y))) (e2 := .const (l * y)) fun v => by qkw))

theorem spX_zp (l c : Q) : Eqv (spX l c zp)
    (ofR (R.ofQ c * (R.exp (R.ofQ (-(l * invSucc 1))) + R.exp (R.ofQ (l * invSucc 1))))) :=
  eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_trans (exp_respects (sp_frz l _)) (exp_ofR _))
    (eqv_trans (exp_respects (sp_frz' l _)) (exp_ofR _)))) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (ofR_add _ _)))
      (iq_rr (rq_refl _) (rq_refl _)))

theorem sp_mlneg (l : Q) : Q.Eqv (-(l * -invSucc 1)) (l * invSucc 1) := by
  unfold Q.Eqv; simp only [neg_num, neg_den, mul_num, mul_den]; push_cast; iring

theorem sp_mlneg' (l : Q) : Q.Eqv (l * -invSucc 1) (-(l * invSucc 1)) := by
  unfold Q.Eqv; simp only [neg_num, neg_den, mul_num, mul_den]; push_cast; iring

theorem spX_zm (l c : Q) : Eqv (spX l c zm)
    (ofR (R.ofQ c * (R.exp (R.ofQ (l * invSucc 1)) + R.exp (R.ofQ (-(l * invSucc 1)))))) :=
  eqv_trans (mul_respects (eqv_refl _) (add_respects
    (eqv_trans (exp_respects (eqv_trans (sp_frz l _) (ofR_respR (R.ofQ_eqv (sp_mlneg l))))) (exp_ofR _))
    (eqv_trans (exp_respects (eqv_trans (sp_frz' l _) (ofR_respR (R.ofQ_eqv (sp_mlneg' l))))) (exp_ofR _))))
    (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (ofR_add _ _))) (iq_rr (rq_refl _) (rq_refl _)))

theorem spXs_zp : ∀ L : List (Q × Q), Eqv (spXs L zp) (ofR (spChP L))
  | [] => eqv_refl _
  | p :: L => eqv_trans (add_respects (spX_zp p.1 p.2) (spXs_zp L)) (eqv_symm (ofR_add _ _))

theorem spXs_zm : ∀ L : List (Q × Q), Eqv (spXs L zm) (ofR (spChM L))
  | [] => eqv_refl _
  | p :: L => eqv_trans (add_respects (spX_zm p.1 p.2) (spXs_zm L)) (eqv_symm (ofR_add _ _))

theorem sp_div4 {z H T : Cx} (h : Eqv (z * z * z * z * H) T) (hz : Eqv (ofR (R.ofQ (mq 16)) * (z * z * z * z)) (ofR (R.ofQ 1))) :
    Eqv H (ofR (R.ofQ (mq 16)) * T) := by
  have e1 : Eqv H ((ofR (R.ofQ (mq 16)) * (z * z * z * z)) * H) :=
    eqv_trans (CE.eqv [H] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) (fun v => by cering) (fun v => by cering))
      (mul_respects (eqv_symm hz) (eqv_refl _))
  refine eqv_trans e1 (eqv_trans ?_ (mul_respects (eqv_refl _) h))
  exact CE.eqv [z, H] (e1 := .mul (.mul (.const (mq 16)) (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0))) (.var 1))
    (e2 := .mul (.const (mq 16)) (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 1)))
    (fun v => by cering) (fun v => by cering)

theorem sp_z4q (y : Q) (hy : Q.Eqv (mq 16 * (y * y * (y * y))) 1) :
    Eqv (ofR (R.ofQ (mq 16)) * ((⟨R.ofQ 0, R.ofQ y⟩ : Cx) * ⟨R.ofQ 0, R.ofQ y⟩ * ⟨R.ofQ 0, R.ofQ y⟩ * ⟨R.ofQ 0, R.ofQ y⟩))
      (ofR (R.ofQ 1)) := by
  have h2 := iq_ii (iq_refl (R.ofQ y)) (iq_refl (R.ofQ y))
  have h3 := iq_ri h2 (iq_refl (R.ofQ y))
  have h4 := iq_ii h3 (iq_refl (R.ofQ y))
  refine eqv_trans (iq_rr (rq_refl _) h4) (ofR_respR (R.eqv_trans ?_ (R.ofQ_eqv hy)))
  exact RE.eqv [] (e1 := .mul (.const (mq 16)) (.neg (.mul (.mul (.neg (.mul (.const y) (.const y))) (.const y)) (.const y))))
    (e2 := .const (mq 16 * (y * y * (y * y)))) fun v => by qkw

theorem adW_c0 (A : AdmW) : Eqv (adW A (ctr 0 0)) (A.H zp) :=
  A.ent.eF ⟨RE.eqv [] (e1 := .add (.add (.mul (.const 0) (.const 0)) (.neg (.mul (.const (-mq 2)) (.const 0)))) (.const 0))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide,
    RE.eqv [] (e1 := .add (.add (.mul (.const 0) (.const 0)) (.mul (.const (-mq 2)) (.const 0))) (.const (invSucc 1)))
      (e2 := .const (invSucc 1)) fun v => by simp only [RE.ev]; decide⟩

theorem adW_c1 (A : AdmW) : Eqv (adW A (ctr hfQ 0)) (A.H zm) :=
  A.ent.eF ⟨RE.eqv [] (e1 := .add (.add (.mul (.const 0) (.const hfQ)) (.neg (.mul (.const (-mq 2)) (.const 0)))) (.const 0))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide,
    RE.eqv [] (e1 := .add (.add (.mul (.const 0) (.const 0)) (.mul (.const (-mq 2)) (.const hfQ))) (.const (invSucc 1)))
      (e2 := .const (-invSucc 1)) fun v => by simp only [RE.ev]; decide⟩

/-- **`H(i/2) = 16(Σ c_j(e^{−λ_j/2} + e^{λ_j/2}) + c₀)`.** -/
theorem spH_zp (S : Spec) : Eqv (spH S.L zp) (ofR (R.ofQ (mq 16) * (spChP S.L + R.ofQ (-(spM0q S.L * mq 2))))) :=
  eqv_trans (sp_div4 (spec_closed S zp) (sp_z4q (invSucc 1) (by unfold Q.Eqv; decide)))
    (iq_rr (rq_refl _) (eqv_trans (add_respects (spXs_zp S.L) (sp_c0 S)) (eqv_symm (ofR_add _ _))))

/-- **`H(−i/2) = 16(Σ c_j(e^{λ_j/2} + e^{−λ_j/2}) + c₀)`.** -/
theorem spH_zm (S : Spec) : Eqv (spH S.L zm) (ofR (R.ofQ (mq 16) * (spChM S.L + R.ofQ (-(spM0q S.L * mq 2))))) :=
  eqv_trans (sp_div4 (spec_closed S zm) (sp_z4q (-invSucc 1) (by unfold Q.Eqv; decide)))
    (iq_rr (rq_refl _) (eqv_trans (add_respects (spXs_zm S.L) (sp_c0 S)) (eqv_symm (ofR_add _ _))))

/-- **The pole term of a spectral weight**: `gwPole S.adm = π·(H(i/2) + H(−i/2))`, in closed form. -/
theorem spPole (S : Spec) : Eqv (gwPole S.adm) (ofR (R.pi * (R.ofQ (mq 16) * (spChP S.L + R.ofQ (-(spM0q S.L * mq 2))) +
    R.ofQ (mq 16) * (spChM S.L + R.ofQ (-(spM0q S.L * mq 2)))))) :=
  eqv_trans (gwPole_val S.adm) (iq_rr (rq_refl _) (eqv_trans (add_respects (eqv_trans (adW_c0 S.adm) (spH_zp S))
    (eqv_trans (adW_c1 S.adm) (spH_zm S))) (eqv_symm (ofR_add _ _))))

end Cx

end TDLean.Constructive
