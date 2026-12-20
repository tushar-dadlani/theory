/-
  TDLean.Constructive.CxWeilPrimeW -- **W981: Weil positivity from a pointwise inequality with the prime term of n = 2
  (2a ≤ log 3)** (move 11).

  For `f ∈ PWL a` with sorted knots and `2a ≤ log 3`, only the prime power `n = 2` contributes to the prime side:
  * **`Cx.wp_shift`**: `∫_ℝ H(x + i)e^{ib(x+i)} dx = ∫_ℝ H(x)e^{ibx} dx` for every real `b ≥ 0` (contour shift,
    `|e^{ibz}| ≤ 2` on `Im z ≥ 0`);
  * **`Cx.wp_lam`**: `gwLam = Λ(2)·e^{−log 2/2}·½·∫_ℝ H(x)e^{ix log 2} dx`;
  * **`Cx.wp_G_int`**: `∫_ℝ H(x)·(−wpK·e^{ix log 2}) dx = −4·gwLam` with `wpK = 2·Λ(2)·e^{−log 2/2} = √2·log 2`;
  * **`Cx.wb_pos3P`**: if `Re W₃(u) − wpK·cos(u log 2) ≥ ε` for every real `u` then `ε·∫_ℝ |f̂|² ≤ 2 Re gWArith`;
  * enclosures `Cx.wp_lnat1_enc` (log 2), `Cx.wp_K_enc` (wpK) with endpoints `m/2^40`, and the Boolean test
    `Cx.wpHb3B` for `2a ≤ log 3` (`Cx.wp_hb3B`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilOsc
import TDLean.Constructive.CxExpCert
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

local macro "wqrc" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; try (push_cast; iring)))

/-! ## The factor `e^{ibz}` -/

/-- **`|e^{ibz}| ≤ 2`** for `b ≥ 0`, `Im z ≥ 0`. -/
theorem wp_eb {b : R} (hb : R.Le (R.ofQ 0) b) {z : Cx} (hy : R.Le (R.ofQ 0) z.im) :
    R.Le (norm (eIm b z)) (R.ofQ (mq 2)) := by
  have hre : R.Le (cIm b * z).re (R.ofQ 0) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [b, z.re, z.im]
      (e1 := .add (.mul (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))) (.var 1))
        (.neg (.mul (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) (.var 2))))
      (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by qrc)) ?_
    refine R.le_trans (R.neg_le_neg (R.mul_nonneg hb hy)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide
  refine R.le_trans (R.le_of_eqv (norm_respects (eqv_symm (paE_eqv (cIm b) z)))) ?_
  refine R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
    (R.le_trans (R.exp_mono hre) (R.le_of_eqv R.exp_zero))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq 2)) (.const 1)) (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; decide

/-- `Re e^{ibu} = cos(bu)` on the real line. -/
theorem wp_cos (b u : R) : R.Eqv (eIm b ⟨u, R.ofQ 0⟩).re (R.cos (b * u)) := by
  have e := eqv_symm (paE_eqv (cIm b) ⟨u, R.ofQ 0⟩)
  have hre : R.Eqv (cIm b * ⟨u, R.ofQ 0⟩).re (R.ofQ 0) :=
    RE.eqv [b, u] (e1 := .add (.mul (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))) (.var 1))
        (.neg (.mul (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) (.const 0))))
      (e2 := .const 0) fun v => by qrc
  have him : R.Eqv (cIm b * ⟨u, R.ofQ 0⟩).im (b * u) :=
    RE.eqv [b, u] (e1 := .add (.mul (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))) (.const 0))
        (.mul (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) (.var 1)))
      (e2 := .mul (.var 0) (.var 1)) fun v => by qrc
  have ex1 : R.Eqv (R.exp (cIm b * ⟨u, R.ofQ 0⟩).re) (R.ofQ 1) := R.eqv_trans (R.exp_respects hre) R.exp_zero
  refine R.eqv_trans e.1 ?_
  show R.Eqv (R.exp (cIm b * ⟨u, R.ofQ 0⟩).re * R.cos (cIm b * ⟨u, R.ofQ 0⟩).im) _
  refine R.eqv_trans (R.mul_respects ex1 (R.cos_respects him)) ?_
  exact RE.eqv [R.cos (b * u)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc

/-! ## The entire function `H(z)e^{ibz}` and its lines -/

/-- `H(z)·e^{ibz}`. -/
abbrev wpHF (A : AdmW) (b : R) (z : Cx) : Cx := A.H z * eIm b z

def wpEnt (A : AdmW) (b : R) := A.ent.mul (paEEnt (cIm b) (norm_le_cxM (cIm b)))

def wp_loc (A : AdmW) (b : R) (y0 : Q) (hy : R.Le (R.abs (R.ofQ y0)) (R.ofQ (mq 1))) :
    (ω : Nat → Nat → Nat) ×' LocUC (fun u => wpHF A b ⟨u, R.ofQ y0⟩) ω :=
  ⟨_, ps_locE (wpEnt A b) y0 hy⟩

theorem wp_q2 (c n : Nat) (i : Q) : R.Eqv (R.ofQ (mq c * i) * R.ofQ (mq 2)) (R.ofQ (mq (c * 2) * i)) := by
  refine R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv ?_)
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem wp_dec (A : AdmW) {b : R} (hb : R.Le (R.ofQ 0) b) (y0 : Q) (h0 : Q.Le 0 y0)
    (hy : R.Le (R.abs (R.ofQ y0)) (R.ofQ (mq 1))) : TDecay (fun u => wpHF A b ⟨u, R.ofQ y0⟩) (A.CH * 2) :=
  pu_tdec fun n _ hu => R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (ps_H_bd A hy hu) (wp_eb hb (R.ofQ_le h0))
    (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))) (norm_nonneg _))
    (R.le_of_eqv (wp_q2 A.CH n _)))

theorem wp_vside (A : AdmW) {b : R} (hb : R.Le (R.ofQ 0) b) (N : Nat) {x : Q} (hx : Q.Le (mq (N + 1)) (Q.abs x)) (t : R) :
    R.Le (norm (wpHF A b (vp x 0 (mq 1) t))) (R.ofQ (mq (A.CH * 2) * invSucc N)) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (ps_vside_one A N hx t) (wp_eb hb (ps_vim N t).1)
    (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))) (norm_nonneg _)) (R.le_of_eqv (wp_q2 A.CH N _)))

/-- **The contour shift**: `∫ H(x + i)e^{ib(x+i)} dx = ∫ H(x)e^{ibx} dx` for real `b ≥ 0`. -/
theorem wp_shift (A : AdmW) {b : R} (hb : R.Le (R.ofQ 0) b) {ω1 ω0 : Nat → Nat → Nat} {K1 K0 : Nat}
    (hU1 : LocUC (fun u => wpHF A b ⟨u, R.ofQ (mq 1)⟩) ω1) (hD1 : TDecay (fun u => wpHF A b ⟨u, R.ofQ (mq 1)⟩) K1)
    (hU0 : LocUC (fun u => wpHF A b ⟨u, R.ofQ 0⟩) ω0) (hD0 : TDecay (fun u => wpHF A b ⟨u, R.ofQ 0⟩) K0) :
    Eqv (LInt _ hU1 hD1) (LInt _ hU0 hD0) :=
  ps_lim_alg _ _ (shift_gen (F := wpHF A b) (fun h => (wpEnt A b).eF h) ps_hy ps_hb1 ps_hb2
    (fun N => (((wpEnt A b).holo (sgR_bd N ps_hy ps_hb1 ps_hb2)).uF.mono (fun _ h => h)))
    (fun N => rect_cauchy (F := wpHF A b) (fun e => (wpEnt A b).eF e) ((wpEnt A b).holo (sgR_bd N ps_hy ps_hb1 ps_hb2)).uF
      ((wpEnt A b).holo (sgR_bd N ps_hy ps_hb1 ps_hb2)).der (show 1 ≤ N + 1 + 1 by omega) (sgR N ps_hy) (fun _ h => h)
      (sgR_bd N ps_hy ps_hb1 ps_hb2))
    hU1 hD1 hU0 hD0 (C := A.CH * 2) (fun N t => wp_vside A hb N (Q.le_abs_self _) t)
    (fun N t => wp_vside A hb N (Q.le_trans (Q.le_abs_self _) (Q.le_of_eqv (Q.eqv_symm (Q.abs_neg _)))) t))

/-! ## The prime side for `2a ≤ log 3` -/

section Prime
variable {a : Q} (f : PWL a)

/-- Line data on the real axis for `b = log 2`. -/
abbrev wpU0 := (wp_loc f.spec.adm (R.lnat 1) 0 ps_abs0).2
abbrev wpD0 := wp_dec f.spec.adm (R.lnat_nonneg 1) 0 (Q.le_refl 0) ps_abs0

/-- **The prime side**: `gwLam = Λ(2)·e^{−log 2/2}·½·∫_ℝ H(x)e^{ix log 2} dx`. -/
theorem wp_lam (hpos : ∀ q, q ∈ f.spec.L → Q.Le 0 q.1) (hb3 : R.Le (R.ofQ (a + a)) (R.lnat 2)) :
    Eqv (gwLam f.spec.adm) (ofR (R.vonM (1 + 1)) * (ofR (R.exp (-(R.lnat 1 * R.ofQ (invSucc 1)))) *
      (ofR (R.ofQ (invSucc 1)) * LInt (fun u => wpHF f.spec.adm (R.lnat 1) ⟨u, R.ofQ 0⟩) (wpU0 f) (wpD0 f)))) := by
  have hz : ∀ m, 1 < m → Eqv (gwPrimeT f.spec.adm m) (ofR (R.ofQ 0)) := fun m hm =>
    spPrimeT_zero f.spec m (wf_knotle _ _ fun q hq => ⟨hpos q hq, R.le_trans (R.ofQ_le (Q.le_trans (Q.le_abs_self _)
      (f.freq q hq))) (R.le_trans hb3 (R.lnat_le (by omega)))⟩)
  have s := gwLam_sum f.spec.adm hz
  have p0 := wf_pt0 f hpos
  have p1 := gwPrimeT_line f.spec.adm 1 (wp_loc f.spec.adm (R.lnat 1) (mq 1) ps_abs1).2
    (wp_dec f.spec.adm (R.lnat_nonneg 1) (mq 1) (by decide) ps_abs1)
  have sh := wp_shift f.spec.adm (R.lnat_nonneg 1) (wp_loc f.spec.adm (R.lnat 1) (mq 1) ps_abs1).2
    (wp_dec f.spec.adm (R.lnat_nonneg 1) (mq 1) (by decide) ps_abs1) (wpU0 f) (wpD0 f)
  refine eqv_trans s (eqv_trans (add_respects p0 p1) ?_)
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) sh)))
  generalize ofR (R.vonM (1 + 1)) * (ofR (R.exp (-(R.lnat 1 * R.ofQ (invSucc 1)))) * (ofR (R.ofQ (invSucc 1)) *
    LInt (fun u => wpHF f.spec.adm (R.lnat 1) ⟨u, R.ofQ (mq 1)⟩) (wp_loc f.spec.adm (R.lnat 1) (mq 1) ps_abs1).2
      (wp_dec f.spec.adm (R.lnat_nonneg 1) (mq 1) (by decide) ps_abs1))) = X
  exact CE.eqv [X] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) (fun v => by pwcer) (fun v => by pwcer)

/-- **The prime constant** `wpK = 2·Λ(2)·e^{−log 2/2}` (`= √2·log 2`). -/
abbrev wpK : R := R.ofQ (qr 2 0) * (R.vonM (1 + 1) * R.exp (-(R.lnat 1 * R.ofQ (invSucc 1))))

/-- The prime integrand `H(x)·(−wpK·e^{ix log 2})`. -/
abbrev wpG (u : R) : Cx := ofR (-wpK) * wpHF f.spec.adm (R.lnat 1) ⟨u, R.ofQ 0⟩

def wpG_loc : (ω : Nat → Nat → Nat) ×' LocUC (wpG f) ω := ⟨_, locuc_cmul (ofR (-wpK)) (wpU0 f)⟩

theorem wpG_dec : TDecay (wpG f) (cxM (ofR (-wpK)) * (f.spec.adm.CH * 2)) := decay_cmul (ofR (-wpK)) (wpD0 f)

theorem wp_ofR_mul (x y : R) : Eqv (ofR (x * y)) (ofR x * ofR y) :=
  ⟨RE.eqv [x, y] (e1 := .mul (.var 0) (.var 1)) (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0))))
      fun v => by qrc,
   RE.eqv [x, y] (e1 := .const 0) (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) fun v => by qrc⟩

theorem wp_ofR_neg (x : R) : Eqv (ofR (-x)) (-ofR x) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by simp only [RE.ev]; decide⟩

/-- **`∫_ℝ H(x)·(−wpK e^{ix log 2}) dx = −4·gwLam`.** -/
theorem wp_G_int (hpos : ∀ q, q ∈ f.spec.L → Q.Le 0 q.1) (hb3 : R.Le (R.ofQ (a + a)) (R.lnat 2)) :
    Eqv (LInt (wpG f) (wpG_loc f).2 (wpG_dec f)) (-(ofR (R.ofQ (mq 4)) * gwLam f.spec.adm)) := by
  have c := LInt_cmul (ofR (-wpK)) (wpU0 f) (wpD0 f) (wpG_loc f).2 (wpG_dec f)
  refine eqv_trans c (eqv_trans ?_ (neg_respects (mul_respects (eqv_refl _) (eqv_symm (wp_lam f hpos hb3)))))
  have k : Eqv (ofR (-wpK)) (-(ofR (R.ofQ (qr 2 0)) * (ofR (R.vonM (1 + 1)) * ofR (R.exp (-(R.lnat 1 * R.ofQ (invSucc 1))))))) :=
    eqv_trans (wp_ofR_neg _) (neg_respects (eqv_trans (wp_ofR_mul _ _) (mul_respects (eqv_refl _) (wp_ofR_mul _ _))))
  refine eqv_trans (mul_respects k (eqv_refl _)) ?_
  generalize LInt (fun u => wpHF f.spec.adm (R.lnat 1) ⟨u, R.ofQ 0⟩) (wpU0 f) (wpD0 f) = X
  exact CE.eqv [ofR (R.vonM (1 + 1)), ofR (R.exp (-(R.lnat 1 * R.ofQ (invSucc 1)))), X]
    (e1 := .mul (.neg (.mul (.const (qr 2 0)) (.mul (.var 0) (.var 1)))) (.var 2))
    (e2 := .neg (.mul (.const (mq 4)) (.mul (.var 0) (.mul (.var 1) (.mul (.const (invSucc 1)) (.var 2))))))
    (fun v => by pwcer) (fun v => by pwcer)

end Prime

/-! ## The main inequality with the prime term -/

section Main
variable {a : Q} (f : PWL a) (ha : Q.Le 0 a)

/-- **`Re ∫_ℝ H·W ≤ 2 Re gWArith + 4 Re gwLam`** (no hypothesis on `a`). -/
theorem wp_main0 (K : Nat) (L : List WbX) :
    R.Le (LInt (wbF f K L) (wbF_loc f ha K L).2 (wbF_dec f ha K L).2).re
      (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re + R.ofQ (mq 4) * (gwLam f.spec.adm).re) := by
  have e := (wbF_int f ha K L).1
  have g0 := R.eqv_trans (R.eqv_symm (wf_two_re _)) (ps_int0 f.spec.adm).1
  have psi := wf_psi_lb f K
  refine R.le_trans (R.le_of_eqv e) ?_
  have r1 : R.Eqv (ofR (R.ofQ (qr 2 0)) * gwPole f.spec.adm + (ofR (wbc0 K) * wfI0 f + ofR (R.ofQ (qr 2 0)) * dsum (wfA f) K)).re
      (R.ofQ (qr 2 0) * (gwPole f.spec.adm).re + (wbc0 K * (wfI0 f).re + R.ofQ (qr 2 0) * (dsum (wfA f) K).re)) :=
    RE.eqv [(gwPole f.spec.adm).re, (gwPole f.spec.adm).im, wbc0 K, (wfI0 f).re, (wfI0 f).im, (dsum (wfA f) K).re, (dsum (wfA f) K).im]
      (e1 := .add (.add (.mul (.const (qr 2 0)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
        (.add (.add (.mul (.var 2) (.var 3)) (.neg (.mul (.const 0) (.var 4))))
          (.add (.mul (.const (qr 2 0)) (.var 5)) (.neg (.mul (.const 0) (.var 6))))))
      (e2 := .add (.mul (.const (qr 2 0)) (.var 0)) (.add (.mul (.var 2) (.var 3)) (.mul (.const (qr 2 0)) (.var 5)))) fun v => by qrc
  have r2 : R.Eqv (gWArith f.spec.adm).re ((gwPole f.spec.adm).re + -(R.lpi * (gwInt0 f.spec.adm).re) + (gwPsi f.spec.adm).re +
      -(R.ofQ 2 * (gwLam f.spec.adm).re + -(R.ofQ 0 * (gwLam f.spec.adm).im))) :=
    RE.eqv [(gwPole f.spec.adm).re, R.lpi, (gwInt0 f.spec.adm).re, (gwInt0 f.spec.adm).im, (gwPsi f.spec.adm).re,
        (gwLam f.spec.adm).re, (gwLam f.spec.adm).im]
      (e1 := .add (.add (.add (.var 0) (.neg (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))) (.var 4))
        (.neg (.add (.mul (.const 2) (.var 5)) (.neg (.mul (.const 0) (.var 6))))))
      (e2 := .add (.add (.add (.var 0) (.neg (.mul (.var 1) (.var 2)))) (.var 4))
        (.neg (.add (.mul (.const 2) (.var 5)) (.neg (.mul (.const 0) (.var 6)))))) fun v => by qrc
  refine R.le_trans (R.le_of_eqv r1) (R.le_trans ?_ (R.le_of_eqv (R.add_respects
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm r2)) (R.eqv_refl _))))
  generalize (gwLam f.spec.adm).re = lre
  generalize (gwLam f.spec.adm).im = lim
  generalize (gwPole f.spec.adm).re = P
  generalize (wfI0 f).re = I at g0 psi ⊢
  generalize (gwInt0 f.spec.adm).re = g at g0 ⊢
  generalize (dsum (wfA f) K).re = sK at psi ⊢
  generalize (gwPsi f.spec.adm).re = ps at psi ⊢
  have key := R.add_le_add (R.le_refl (R.ofQ (qr 2 0) * P + -(R.lpi * I))) psi
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans key (R.le_of_eqv ?_))
  · exact RE.eqv [P, R.lpi, eulerGamma.re, I, sK] (e1 := .add (.mul (.const (qr 2 0)) (.var 0))
        (.add (.mul (.add (.add (.neg (.var 1)) (.neg (.var 2))) (.neg (.const (mq 3 * invSucc 3 * invSucc K)))) (.var 3))
          (.mul (.const (qr 2 0)) (.var 4))))
      (e2 := .add (.add (.mul (.const (qr 2 0)) (.var 0)) (.neg (.mul (.var 1) (.var 3))))
        (.add (.add (.mul (.const (qr 2 0)) (.var 4)) (.neg (.mul (.const (mq 3 * invSucc 3 * invSucc K)) (.var 3))))
          (.neg (.mul (.var 2) (.var 3))))) fun v => by qrc
  · refine R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm g0))))
      (R.eqv_refl _)) ?_
    exact RE.eqv [P, R.lpi, g, ps, lre, lim]
      (e1 := .add (.add (.mul (.const (qr 2 0)) (.var 0)) (.neg (.mul (.var 1) (.mul (.const (qr 2 0)) (.var 2)))))
        (.mul (.const (qr 2 0)) (.var 3)))
      (e2 := .add (.mul (.const (qr 2 0)) (.add (.add (.add (.var 0) (.neg (.mul (.var 1) (.var 2)))) (.var 3))
          (.neg (.add (.mul (.const 2) (.var 4)) (.neg (.mul (.const 0) (.var 5)))))))
        (.mul (.const (mq 4)) (.var 4))) fun v => by wqrc

/-- The integrand of generation 3 with the prime term. -/
abbrev wpF3 (K : Nat) (L : List WbX) (Y : List WbY) (u : R) : Cx := wbF3 f K L Y u + wpG f u

def wpF3_loc (K : Nat) (L : List WbX) (Y : List WbY) : (ω : Nat → Nat → Nat) ×' LocUC (wpF3 f K L Y) ω :=
  ⟨_, locuc_add (wbF3_loc f ha K L Y).2 (wpG_loc f).2⟩

def wpF3_dec (K : Nat) (L : List WbX) (Y : List WbY) : (D : Nat) ×' TDecay (wpF3 f K L Y) D :=
  ⟨_, tdecay_add' (wbF3_dec f ha K L Y).2 (wpG_dec f)⟩

/-- **`Re ∫_ℝ H·(W₃ − wpK e^{ix log 2}) ≤ 2 Re gWArith`** for `2a ≤ log 3`. -/
theorem wp_main (hpos : ∀ q, q ∈ f.spec.L → Q.Le 0 q.1) (hb3 : R.Le (R.ofQ (a + a)) (R.lnat 2)) (K : Nat) (L : List WbX)
    (Y : List WbY) :
    R.Le (LInt (wpF3 f K L Y) (wpF3_loc f ha K L Y).2 (wpF3_dec f ha K L Y).2).re
      (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re) := by
  have e := (LInt_add' (wbF3_loc f ha K L Y).2 (wbF3_dec f ha K L Y).2 (wpG_loc f).2 (wpG_dec f)
    (wpF3_loc f ha K L Y).2 (wpF3_dec f ha K L Y).2).1
  have e3 := (wbF3_int f ha K L Y).1
  have eg := (wp_G_int f hpos hb3).1
  have m0 := wp_main0 f ha K L
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv e3) m0) (R.le_of_eqv eg))
    (R.le_of_eqv ?_))
  exact RE.eqv [(gWArith f.spec.adm).re, (gwLam f.spec.adm).re, (gwLam f.spec.adm).im]
    (e1 := .add (.add (.mul (.const (qr 2 0)) (.var 0)) (.mul (.const (mq 4)) (.var 1)))
      (.neg (.add (.mul (.const (mq 4)) (.var 1)) (.neg (.mul (.const 0) (.var 2))))))
    (e2 := .mul (.const (qr 2 0)) (.var 0)) fun v => by qrc

end Main

/-! ### The weight with the prime term and positivity -/

/-- **The weight of generation 3 with the prime term** `W₃ − wpK·e^{iu log 2}`. -/
abbrev wpW (a : Q) (K : Nat) (L : List WbX) (Y : List WbY) (u : R) : Cx :=
  wbWt3 a K L Y u + ofR (-wpK) * eIm (R.lnat 1) ⟨u, R.ofQ 0⟩

/-- `Re (W₃ − wpK e^{iu log 2}) = Re W₃ − wpK·cos(u log 2)`. -/
theorem wp_W_re (a : Q) (K : Nat) (L : List WbX) (Y : List WbY) (u : R) :
    R.Eqv (wpW a K L Y u).re ((wbWt3 a K L Y u).re + -(wpK * R.cos (R.lnat 1 * u))) := by
  refine R.add_respects (R.eqv_refl _) (R.eqv_trans (RE.eqv [wpK, (eIm (R.lnat 1) ⟨u, R.ofQ 0⟩).re,
      (eIm (R.lnat 1) ⟨u, R.ofQ 0⟩).im] (e1 := .add (.mul (.neg (.var 0)) (.var 1)) (.neg (.mul (.const 0) (.var 2))))
    (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qrc) (R.neg_respects (R.mul_respects (R.eqv_refl _) (wp_cos _ _))))

section Pos
variable {a : Q} (f : PWL a) (ha : Q.Le 0 a)

theorem wp_pt (K : Nat) (L : List WbX) (Y : List WbY) (u : R) :
    Eqv (wpF3 f K L Y u) (psP f.spec.adm 0 u * wpW a K L Y u) := by
  refine eqv_trans (add_respects (wbF3_pt f K L Y u) (eqv_refl _)) ?_
  exact CE.eqv [psP f.spec.adm 0 u, wbWt3 a K L Y u, ofR (-wpK), eIm (R.lnat 1) ⟨u, R.ofQ 0⟩]
    (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 0) (.var 3))))
    (e2 := .mul (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3)))) (fun v => by pwcer) (fun v => by pwcer)

theorem wp_hpt (K : Nat) (L : List WbX) (Y : List WbY) (ε : Q) (hW : ∀ u : R, R.Le (R.ofQ ε) (wpW a K L Y u).re) (u : R) :
    R.Le (R.ofQ 0) (wpF3 f K L Y u + ofR (R.ofQ (-ε)) * psP f.spec.adm 0 u).re := by
  have p := wp_pt f K L Y u
  have hre : ∀ w, R.Eqv (psP f.spec.adm 0 u * w).re ((psP f.spec.adm 0 u).re * w.re) := fun w => f.re_mul u w
  have h0 : R.Le (R.ofQ 0) (psP f.spec.adm 0 u).re := f.re_nonneg u
  have r : R.Eqv (wpF3 f K L Y u + ofR (R.ofQ (-ε)) * psP f.spec.adm 0 u).re
      ((psP f.spec.adm 0 u).re * (wpW a K L Y u).re + R.ofQ (-ε) * (psP f.spec.adm 0 u).re) :=
    R.add_respects (R.eqv_trans p.1 (hre _)) (RE.eqv [(psP f.spec.adm 0 u).re, (psP f.spec.adm 0 u).im]
      (e1 := .add (.mul (.const (-ε)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (e2 := .mul (.const (-ε)) (.var 0)) fun v => by qrc)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm r))
  have hw := hW u
  generalize (psP f.spec.adm 0 u).re = h at h0 ⊢
  generalize (wpW a K L Y u).re = w at hw ⊢
  have := R.mul_nonneg h0 (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const ε) (.neg (.const ε)))
    fun v => by qrc)) (R.add_le_add hw (R.le_refl _)))
  refine R.le_trans this (R.le_of_eqv ?_)
  exact RE.eqv [h, w] (e1 := .mul (.var 0) (.add (.var 1) (.neg (.const ε))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.const (-ε)) (.var 0))) fun v => by qrc

include ha in
/-- **Weil positivity from a pointwise inequality with the prime term of `n = 2`**: for sorted knots and `2a ≤ log 3`,
`Re W₃(u) − wpK·cos(u log 2) ≥ ε` on `ℝ` ⇒ `ε·∫_ℝ |f̂|² ≤ 2 Re gWArith(|f̂|²)`. -/
theorem wb_pos3P (hpos : ∀ q, q ∈ f.spec.L → Q.Le 0 q.1) (hb3 : R.Le (R.ofQ (a + a)) (R.lnat 2)) (K : Nat) (L : List WbX)
    (Y : List WbY) (ε : Q) (hW : ∀ u : R, R.Le (R.ofQ ε) ((wbWt3 a K L Y u).re + -(wpK * R.cos (R.lnat 1 * u)))) :
    R.Le (R.ofQ ε * (wfI0 f).re) (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re) := by
  have hW' : ∀ u : R, R.Le (R.ofQ ε) (wpW a K L Y u).re := fun u =>
    R.le_trans (hW u) (R.le_of_eqv (R.eqv_symm (wp_W_re a K L Y u)))
  have p3 := wb_int_gen f (wpF3_loc f ha K L Y).2 (wpF3_dec f ha K L Y).2 ε (wp_hpt f K L Y ε hW')
  have m := wp_main f ha hpos hb3 K L Y
  generalize (LInt (wpF3 f K L Y) (wpF3_loc f ha K L Y).2 (wpF3_dec f ha K L Y).2).re = x at p3 m
  generalize (wfI0 f).re = I at p3 ⊢
  refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [I] (e1 := .mul (.const ε) (.var 0))
    (e2 := .add (.const 0) (.mul (.const ε) (.var 0))) fun v => by qrc)) (R.le_trans (R.add_le_add p3 (R.le_refl _))
      (R.le_of_eqv (RE.eqv [x, I] (e1 := .add (.add (.var 0) (.mul (.const (-ε)) (.var 1))) (.mul (.const ε) (.var 1)))
        (e2 := .var 0) fun v => by qrc)))) m

end Pos

/-! ## Enclosures -/

theorem wp_lnat_geQ {d : Nat} {c : Q} (h : R.Le (R.exp (R.ofQ c)) (R.ofQ (mq (d + 1)))) : R.Le (R.ofQ c) (R.lnat d) :=
  R.le_of_exp_le (R.le_trans h (R.le_of_eqv (R.eqv_symm (R.exp_lnat d))))

theorem wp_lnat_leQ {d : Nat} {c : Q} (h : R.Le (R.ofQ (mq (d + 1))) (R.exp (R.ofQ c))) : R.Le (R.lnat d) (R.ofQ c) :=
  R.le_of_exp_le (R.le_trans (R.le_of_eqv (R.exp_lnat d)) h)

/-- `log 2 ∈ [wpLL, wpLH]`, endpoints `m/2^40`. -/
abbrev wpLL : Q := ⟨762123384785, 1099511627776, by decide⟩
abbrev wpLH : Q := ⟨762123384786, 1099511627776, by decide⟩

theorem wp_lnat1_enc : R.Le (R.ofQ wpLL) (R.lnat 1) ∧ R.Le (R.lnat 1) (R.ofQ wpLH) :=
  ⟨wp_lnat_geQ (d := 1) (R.le_trans (R.exp_ofQ_le wpLL (K := 30) (by decide)) (R.ofQ_le (by decide +kernel))),
   wp_lnat_leQ (d := 1) (R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge wpLH (K := 30) (by decide)))⟩

/-- `e^{−log 2/2}` bounds at Taylor degree 30. -/
abbrev wpEL : Q := tay (-(wpLH * invSucc 1)) 30 + -(tm (mq (R.bound (R.ofQ (-(wpLH * invSucc 1))))) 30)
abbrev wpEH : Q := tay (-(wpLL * invSucc 1)) 30 + tm (mq (R.bound (R.ofQ (-(wpLL * invSucc 1))))) 30

/-- `wpK ∈ [wpKL, wpKH]`, endpoints `m/2^40`. -/
abbrev wpKL : Q := ⟨1077805226963, 1099511627776, by decide⟩
abbrev wpKH : Q := ⟨1077805226968, 1099511627776, by decide⟩

theorem wp_vm : R.Eqv (R.vonM (1 + 1)) (R.lnat 1) := vm1

theorem wp_half_le {x : R} {q : Q} (h : R.Le x (R.ofQ q)) : R.Le (R.ofQ (-(q * invSucc 1))) (-(x * R.ofQ (invSucc 1))) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(q * invSucc 1))) (e2 := .neg (.mul (.const q) (.const (invSucc 1))))
    fun v => by qrc)) (R.neg_le_neg (R.mul_le_mul_nonneg h (R.ofQ_le (invSucc_nonneg 1))))

theorem wp_half_ge {x : R} {q : Q} (h : R.Le (R.ofQ q) x) : R.Le (-(x * R.ofQ (invSucc 1))) (R.ofQ (-(q * invSucc 1))) := by
  refine R.le_trans (R.neg_le_neg (R.mul_le_mul_nonneg h (R.ofQ_le (invSucc_nonneg 1)))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e2 := .const (-(q * invSucc 1))) (e1 := .neg (.mul (.const q) (.const (invSucc 1)))) fun v => by qrc

theorem wp_E_enc : R.Le (R.ofQ wpEL) (R.exp (-(R.lnat 1 * R.ofQ (invSucc 1)))) ∧
    R.Le (R.exp (-(R.lnat 1 * R.ofQ (invSucc 1)))) (R.ofQ wpEH) :=
  ⟨R.le_trans (R.exp_ofQ_ge _ (K := 30) (by decide)) (R.exp_mono (wp_half_le wp_lnat1_enc.2)),
   R.le_trans (R.exp_mono (wp_half_ge wp_lnat1_enc.1)) (R.exp_ofQ_le _ (K := 30) (by decide))⟩

theorem wp_K_nn : R.Le (R.ofQ 0) wpK :=
  R.mul_nonneg (R.ofQ_le (by decide)) (R.mul_nonneg (R.le_trans (R.lnat_nonneg 1) (R.le_of_eqv (R.eqv_symm wp_vm)))
    (R.exp_nonneg _))

theorem wp_K_enc : R.Le (R.ofQ wpKL) wpK ∧ R.Le wpK (R.ofQ wpKH) := by
  have hV1 : R.Le (R.ofQ wpLL) (R.vonM (1 + 1)) := R.le_trans wp_lnat1_enc.1 (R.le_of_eqv (R.eqv_symm wp_vm))
  have hV2 : R.Le (R.vonM (1 + 1)) (R.ofQ wpLH) := R.le_trans (R.le_of_eqv wp_vm) wp_lnat1_enc.2
  have hE := wp_E_enc
  have hEL : Q.Le 0 wpEL := by decide +kernel
  have h2 : R.Le (R.ofQ 0) (R.ofQ (qr 2 0)) := R.ofQ_le (by decide)
  have lo := R.mul_le_mul_left' h2 (rmul_le2 hV1 hE.1 (R.le_trans (R.ofQ_le (by decide)) hV1) (R.ofQ_le hEL))
  have hi := R.mul_le_mul_left' h2 (rmul_le2 hV2 hE.2 (R.ofQ_le (by decide)) (R.exp_nonneg _))
  have qlo : Q.Le wpKL (qr 2 0 * (wpLL * wpEL)) := by decide +kernel
  have qhi : Q.Le (qr 2 0 * (wpLH * wpEH)) wpKH := by decide +kernel
  constructor
  · refine R.le_trans (R.ofQ_le qlo) (R.le_trans (R.le_of_eqv ?_) lo)
    exact R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (R.eqv_refl _) (ofQ_mul2 _ _))
  · refine R.le_trans hi (R.le_trans (R.le_of_eqv ?_) (R.ofQ_le qhi))
    exact R.eqv_symm (R.eqv_trans (ofQ_mul2 _ _) (R.mul_respects (R.eqv_refl _) (ofQ_mul2 _ _)))

/-- `2a ≤ log 3` by `e^{2a} ≤ T_KE(2a) + M^KE/KE! ≤ 3`. -/
def wpHb3B (a : Q) (KE : Nat) : Bool :=
  decide (2 * R.bound (R.ofQ (a + a)) ≤ KE) && decide (Q.Le (tay (a + a) KE + tm (mq (R.bound (R.ofQ (a + a)))) KE) (mq (2 + 1)))

theorem wp_hb3B {a : Q} {KE : Nat} (h : wpHb3B a KE = true) : R.Le (R.ofQ (a + a)) (R.lnat 2) := by
  simp only [wpHb3B, Bool.and_eq_true, decide_eq_true_eq] at h
  exact wp_lnat_geQ (R.le_trans (R.exp_ofQ_le (a + a) h.1) (R.ofQ_le h.2))

end Cx

end TDLean.Constructive
