/-
  TDLean.Constructive.CxWeilFourierB -- **W938: Weil's functional of a piecewise-linear test function as one integral
  over the critical line, and positivity from a pointwise inequality** (move 11).

  For `f ∈ PWL a` with sorted knots, `a ≥ 0`, `2a ≤ log 2`, every `K` and every list of extension terms
  `c·i·e^{2iax}/(x − i·py)` (`py < 0`), with the weight
  `W(x) = −2i e^{a} e^{2iax}/(x − i/2) + (−log π − γ − 3/(4(K+1))) + Σ_{k ≤ K} (1/(k+1) − 2i/(x + i(2k+½)))
          + Σ_j c_j i e^{2iax}/(x − i·py_j)`:
  * **`Cx.wb_main`**: `Re ∫_ℝ H(x) W(x) dx ≤ 2 Re gWArith(H)`;
  * **`Cx.wb_pos`**: if `Re W(x) ≥ ε` for every real `x` then `2 Re gWArith(H) ≥ ε·∫_ℝ H ≥ 0`.
  This is the dual-certificate form of Weil positivity on `PWL a`; the certificate is the inequality `Re W ≥ ε`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilFourier

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- An extension term `c·i·e^{2iax}/(x − i·py)` with `py ≤ −1/(E+1)`. -/
structure WbX where
  py : Q
  E : Nat
  C : Nat
  c : Q
  hpy : Q.Le (invSucc E) (-py)
  hC : Q.Le (Q.abs py) (mq C)

theorem wb_absp (e : WbX) : R.Le (R.abs (R.ofQ 0 + -R.ofQ e.py)) (R.ofQ (mq e.C)) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [] (e1 := .add (.const 0) (.neg (.const e.py))) (e2 := .neg (.const e.py))
    fun v => by qrc))) (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.ofQ_le e.hC)))

section Main
variable {a : Q} (f : PWL a) (ha : Q.Le 0 a)

include ha in
theorem wb_hb : Q.Le 0 (a + a) := Q.le_trans (Q.le_of_eqv (show Q.Eqv 0 (0 + 0) by decide)) (Q.add_le_add ha ha)

/-! ### The Weierstrass sum -/

/-- The `k`-th Weierstrass atom `H(x)(1/(k+1) − 2i/(x + i(2k+½)))`. -/
abbrev wbT (k : Nat) (u : R) : Cx :=
  ofR (R.ofQ (invSucc k)) * psP f.spec.adm 0 u + -(ofR (R.ofQ (mq 2)) * cI) * psK f.spec.adm 0 (psy k) 1 0 u

def wbT_loc (k : Nat) : (ω : Nat → Nat → Nat) ×' LocUC (wbT f k) ω :=
  ⟨_, locuc_add (locuc_cmul _ (psP_loc f.spec.adm 0 ps_abs0).2) (locuc_cmul _ (psK0_loc f.spec.adm k).2)⟩

def wbT_dec (k : Nat) : (K : Nat) ×' TDecay (wbT f k) K :=
  ⟨_, tdecay_add' (tdecay_cmul' _ (psP_dec f.spec.adm 0 ps_abs0)) (tdecay_cmul' _ (psK0_dec f.spec.adm k))⟩

theorem wbT_int (k : Nat) : Eqv (LInt (wbT f k) (wbT_loc f k).2 (wbT_dec f k).2) (ofR (R.ofQ (qr 2 0)) * wfA f k) := by
  have U1 := locuc_cmul (ofR (R.ofQ (invSucc k))) (psP_loc f.spec.adm 0 ps_abs0).2
  have D1 := tdecay_cmul' (ofR (R.ofQ (invSucc k))) (psP_dec f.spec.adm 0 ps_abs0)
  have U2 := locuc_cmul (-(ofR (R.ofQ (mq 2)) * cI)) (psK0_loc f.spec.adm k).2
  have D2 := tdecay_cmul' (-(ofR (R.ofQ (mq 2)) * cI)) (psK0_dec f.spec.adm k)
  refine eqv_trans (LInt_add' U1 D1 U2 D2 _ _) (eqv_trans (add_respects
    (LInt_cmul _ (psP_loc f.spec.adm 0 ps_abs0).2 (psP_dec f.spec.adm 0 ps_abs0) U1 D1)
    (LInt_cmul _ (psK0_loc f.spec.adm k).2 (psK0_dec f.spec.adm k) U2 D2)) (eqv_symm (ps_ws f.spec.adm k)))

/-- `Σ_{k ≤ K}` of the Weierstrass atoms. -/
def wbW : Nat → R → Cx
  | 0 => wbT f 0
  | K + 1 => fun u => wbW K u + wbT f (K + 1) u

def wbW_loc : (K : Nat) → (ω : Nat → Nat → Nat) ×' LocUC (wbW f K) ω
  | 0 => wbT_loc f 0
  | K + 1 => ⟨_, locuc_add (wbW_loc K).2 (wbT_loc f (K + 1)).2⟩

def wbW_dec : (K : Nat) → (D : Nat) ×' TDecay (wbW f K) D
  | 0 => wbT_dec f 0
  | K + 1 => ⟨_, tdecay_add' (wbW_dec K).2 (wbT_dec f (K + 1)).2⟩

theorem wbW_int : ∀ K, Eqv (LInt (wbW f K) (wbW_loc f K).2 (wbW_dec f K).2) (ofR (R.ofQ (qr 2 0)) * dsum (wfA f) K)
  | 0 => wbT_int f 0
  | K + 1 => by
    refine eqv_trans (LInt_add' (wbW_loc f K).2 (wbW_dec f K).2 (wbT_loc f (K + 1)).2 (wbT_dec f (K + 1)).2 _ _)
      (eqv_trans (add_respects (wbW_int K) (wbT_int f (K + 1))) ?_)
    exact CE.eqv [dsum (wfA f) K, wfA f (K + 1)]
      (e1 := .add (.mul (.const (qr 2 0)) (.var 0)) (.mul (.const (qr 2 0)) (.var 1)))
      (e2 := .mul (.const (qr 2 0)) (.add (.var 0) (.var 1))) (fun v => by pwcer) (fun v => by pwcer)

/-! ### The pole atom -/

theorem wb_absh : R.Le (R.abs (R.ofQ 0 + -R.ofQ (invSucc 1))) (R.ofQ (mq 1)) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [] (e1 := .add (.const 0) (.neg (.const (invSucc 1))))
    (e2 := .const (-invSucc 1)) fun v => by simp only [RE.ev]; decide))) (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.ofQ_le (by decide)))

theorem wb_farh : PuFar 0 (invSucc 1) 3 := pu_farU (by decide) (by decide)

/-- The pole atom `−2i e^{a}·H(x)e^{2iax}/(x − i/2)`. -/
abbrev wbP (u : R) : Cx := (-(ofR (R.ofQ (mq 2)) * cI) * ofR (R.exp (R.ofQ a))) * puF f.spec (a + a) 0 (invSucc 1) 3 ⟨u, R.ofQ 0⟩

def wbP_loc : (ω : Nat → Nat → Nat) ×' LocUC (wbP f) ω :=
  ⟨_, locuc_cmul _ (pu_L0_loc f.spec (wb_hb ha) wb_farh (C := 1) (zero_abs_le 1) wb_absh).2⟩

def wbP_dec : (D : Nat) ×' TDecay (wbP f) D := ⟨_, tdecay_cmul' _ (pu_L0_dec f.spec (wb_hb ha) wb_farh)⟩

include ha in
theorem wbP_int : Eqv (LInt (wbP f) (wbP_loc f ha).2 (wbP_dec f ha).2) (ofR (R.ofQ (qr 2 0)) * gwPole f.spec.adm) := by
  have U := (pu_L0_loc f.spec (wb_hb ha) wb_farh (C := 1) (zero_abs_le 1) wb_absh).2
  have D := pu_L0_dec f.spec (wb_hb ha) wb_farh
  refine eqv_trans (LInt_cmul _ U D _ _) (eqv_symm (eqv_trans (mul_respects (eqv_refl _) (wf_pole f ha U D)) ?_))
  exact CE.eqv [ofR (R.exp (R.ofQ a)), LInt (fun u => puF f.spec (a + a) 0 (invSucc 1) 3 ⟨u, R.ofQ 0⟩) U D]
    (e1 := .mul (.const (qr 2 0)) (.mul (.mul (.neg .ci) (.var 0)) (.var 1)))
    (e2 := .mul (.mul (.neg (.mul (.const (mq 2)) .ci)) (.var 0)) (.var 1)) (fun v => by pwcer) (fun v => by pwcer)

/-! ### The extension atoms -/

/-- An extension atom `c·i·H(x)e^{2iax}/(x − i·py)`. -/
abbrev wbXa (e : WbX) (u : R) : Cx := (ofR (R.ofQ e.c) * cI) * puF f.spec (a + a) 0 e.py e.E ⟨u, R.ofQ 0⟩

def wbXa_loc (e : WbX) : (ω : Nat → Nat → Nat) ×' LocUC (wbXa f e) ω :=
  ⟨_, locuc_cmul _ (pu_L0_loc f.spec (wb_hb ha) (px := 0) (fun z h _ => pu_farL e.hpy z h) (zero_abs_le e.C) (wb_absp e)).2⟩

def wbXa_dec (e : WbX) : (D : Nat) ×' TDecay (wbXa f e) D :=
  ⟨_, tdecay_cmul' _ (pu_L0_dec f.spec (wb_hb ha) (px := 0) (fun z h _ => pu_farL e.hpy z h))⟩

include ha in
theorem wbXa_int (e : WbX) : Eqv (LInt (wbXa f e) (wbXa_loc f ha e).2 (wbXa_dec f ha e).2) (ofR (R.ofQ 0)) := by
  have U := (pu_L0_loc f.spec (wb_hb ha) (px := 0) (fun z h _ => pu_farL e.hpy z h) (zero_abs_le e.C) (wb_absp e)).2
  have D := pu_L0_dec f.spec (wb_hb ha) (px := 0) (fun z h _ => pu_farL e.hpy z h)
  refine eqv_trans (LInt_cmul _ U D _ _) (eqv_trans (mul_respects (eqv_refl _)
    (pw_zero f.spec (wb_hb ha) f.freq e.hpy (zero_abs_le e.C) e.hC U D)) ?_)
  exact CE.eqv [] (e1 := .mul (.mul (.const e.c) .ci) (.const 0)) (e2 := .const 0) (fun v => by pwcer) (fun v => by pwcer)

/-- `Σ` of the extension atoms (`0·H` for the empty list). -/
def wbX : List WbX → R → Cx
  | [] => fun u => ofR (R.ofQ 0) * psP f.spec.adm 0 u
  | e :: L => fun u => wbXa f e u + wbX L u

def wbX_loc : (L : List WbX) → (ω : Nat → Nat → Nat) ×' LocUC (wbX f L) ω
  | [] => ⟨_, locuc_cmul _ (psP_loc f.spec.adm 0 ps_abs0).2⟩
  | e :: L => ⟨_, locuc_add (wbXa_loc f ha e).2 (wbX_loc L).2⟩

def wbX_dec : (L : List WbX) → (D : Nat) ×' TDecay (wbX f L) D
  | [] => ⟨_, tdecay_cmul' _ (psP_dec f.spec.adm 0 ps_abs0)⟩
  | e :: L => ⟨_, tdecay_add' (wbXa_dec f ha e).2 (wbX_dec L).2⟩

theorem wbX_int : ∀ L : List WbX, Eqv (LInt (wbX f L) (wbX_loc f ha L).2 (wbX_dec f ha L).2) (ofR (R.ofQ 0))
  | [] => eqv_trans (LInt_cmul _ (psP_loc f.spec.adm 0 ps_abs0).2 (psP_dec f.spec.adm 0 ps_abs0) _ _)
      (CE.eqv [wfI0 f] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) (fun v => by pwcer) (fun v => by pwcer))
  | e :: L => eqv_trans (LInt_add' (wbXa_loc f ha e).2 (wbXa_dec f ha e).2 (wbX_loc f ha L).2 (wbX_dec f ha L).2 _ _)
      (eqv_trans (add_respects (wbXa_int f ha e) (wbX_int L)) (CE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0)
        (fun v => by pwcer) (fun v => by pwcer)))

/-! ### The whole integrand -/

/-- The constant `−log π − γ − 3/(4(K+1))`. -/
abbrev wbc0 (K : Nat) : R := -R.lpi + -eulerGamma.re + -R.ofQ (mq 3 * invSucc 3 * invSucc K)

/-- **The integrand** `H·W`. -/
abbrev wbF (K : Nat) (L : List WbX) (u : R) : Cx :=
  wbP f u + (ofR (wbc0 K) * psP f.spec.adm 0 u + (wbW f K u + wbX f L u))

def wbF_loc (K : Nat) (L : List WbX) : (ω : Nat → Nat → Nat) ×' LocUC (wbF f K L) ω :=
  ⟨_, locuc_add (wbP_loc f ha).2 (locuc_add (locuc_cmul _ (psP_loc f.spec.adm 0 ps_abs0).2)
    (locuc_add (wbW_loc f K).2 (wbX_loc f ha L).2))⟩

def wbF_dec (K : Nat) (L : List WbX) : (D : Nat) ×' TDecay (wbF f K L) D :=
  ⟨_, tdecay_add' (wbP_dec f ha).2 (tdecay_add' (tdecay_cmul' _ (psP_dec f.spec.adm 0 ps_abs0))
    (tdecay_add' (wbW_dec f K).2 (wbX_dec f ha L).2))⟩

include ha in
theorem wbF_int (K : Nat) (L : List WbX) : Eqv (LInt (wbF f K L) (wbF_loc f ha K L).2 (wbF_dec f ha K L).2)
    (ofR (R.ofQ (qr 2 0)) * gwPole f.spec.adm + (ofR (wbc0 K) * wfI0 f + ofR (R.ofQ (qr 2 0)) * dsum (wfA f) K)) := by
  have Uc := locuc_cmul (ofR (wbc0 K)) (psP_loc f.spec.adm 0 ps_abs0).2
  have Dc := tdecay_cmul' (ofR (wbc0 K)) (psP_dec f.spec.adm 0 ps_abs0)
  have UWX := locuc_add (wbW_loc f K).2 (wbX_loc f ha L).2
  have DWX := tdecay_add' (wbW_dec f K).2 (wbX_dec f ha L).2
  refine eqv_trans (LInt_add' (wbP_loc f ha).2 (wbP_dec f ha).2 (locuc_add Uc UWX) (tdecay_add' Dc DWX) _ _)
    (add_respects (wbP_int f ha) (eqv_trans (LInt_add' Uc Dc UWX DWX _ _) (add_respects
      (LInt_cmul _ (psP_loc f.spec.adm 0 ps_abs0).2 (psP_dec f.spec.adm 0 ps_abs0) Uc Dc)
      (eqv_trans (LInt_add' (wbW_loc f K).2 (wbW_dec f K).2 (wbX_loc f ha L).2 (wbX_dec f ha L).2 _ _)
        (eqv_trans (add_respects (wbW_int f K) (wbX_int f ha L)) (CE.eqv [ofR (R.ofQ (qr 2 0)) * dsum (wfA f) K]
          (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) (fun v => by pwcer) (fun v => by pwcer)))))))


/-! ### The main inequality -/

include ha in
/-- **`Re ∫_ℝ H·W ≤ 2 Re gWArith(H)`.** -/
theorem wb_main (hpos : ∀ q, q ∈ f.spec.L → Q.Le 0 q.1) (hb : R.Le (R.ofQ (a + a)) (R.lnat 1)) (K : Nat) (L : List WbX) :
    R.Le (LInt (wbF f K L) (wbF_loc f ha K L).2 (wbF_dec f ha K L).2).re (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re) := by
  have e := (wbF_int f ha K L).1
  have lam := wf_lam_zero f hpos hb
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
  refine R.le_trans (R.le_of_eqv r1) (R.le_trans ?_ (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm r2))))
  have lr := lam.1
  have li := lam.2
  generalize (gwLam f.spec.adm).re = lre at lr ⊢
  generalize (gwLam f.spec.adm).im = lim at li ⊢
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
    refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (R.neg_respects (R.add_respects
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm lr)) (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm li)))))))
    exact RE.eqv [P, R.lpi, g, ps] (e1 := .add (.add (.mul (.const (qr 2 0)) (.var 0)) (.neg (.mul (.var 1) (.mul (.const (qr 2 0)) (.var 2)))))
        (.mul (.const (qr 2 0)) (.var 3)))
      (e2 := .mul (.const (qr 2 0)) (.add (.add (.add (.var 0) (.neg (.mul (.var 1) (.var 2)))) (.var 3))
        (.neg (.add (.mul (.const 2) (.const 0)) (.neg (.mul (.const 0) (.const 0))))))) fun v => by qrc


/-! ### The weight and positivity -/

/-- The Weierstrass part of the weight: `Σ_{k ≤ K} (1/(k+1) − 2i/(x + i(2k+½)))`. -/
def wtW : Nat → R → Cx
  | 0 => fun u => ofR (R.ofQ (invSucc 0)) + -(ofR (R.ofQ (mq 2)) * cI) * kern 0 (psy 0) (1 + 1) ⟨u, R.ofQ 0⟩
  | K + 1 => fun u => wtW K u + (ofR (R.ofQ (invSucc (K + 1))) + -(ofR (R.ofQ (mq 2)) * cI) * kern 0 (psy (K + 1)) (1 + 1) ⟨u, R.ofQ 0⟩)

/-- The extension part of the weight. -/
def wtX (a : Q) : List WbX → R → Cx
  | [] => fun _ => ofR (R.ofQ 0)
  | e :: L => fun u => (ofR (R.ofQ e.c) * cI) * (paE (spFr (a + a)) ⟨u, R.ofQ 0⟩ * kern 0 e.py (e.E + 1) ⟨u, R.ofQ 0⟩) + wtX a L u

/-- **The weight** `W`. -/
abbrev wbWt (a : Q) (K : Nat) (L : List WbX) (u : R) : Cx :=
  (-(ofR (R.ofQ (mq 2)) * cI) * ofR (R.exp (R.ofQ a))) * (paE (spFr (a + a)) ⟨u, R.ofQ 0⟩ * kern 0 (invSucc 1) (3 + 1) ⟨u, R.ofQ 0⟩) +
    (ofR (wbc0 K) + (wtW K u + wtX a L u))

theorem wtW_pt (u : R) : ∀ K, Eqv (wbW f K u) (psP f.spec.adm 0 u * wtW K u)
  | 0 => CE.eqv [psP f.spec.adm 0 u, kern 0 (psy 0) (1 + 1) ⟨u, R.ofQ 0⟩]
      (e1 := .add (.mul (.const (invSucc 0)) (.var 0)) (.mul (.neg (.mul (.const (mq 2)) .ci)) (.mul (.var 0) (.var 1))))
      (e2 := .mul (.var 0) (.add (.const (invSucc 0)) (.mul (.neg (.mul (.const (mq 2)) .ci)) (.var 1))))
      (fun v => by pwcer) (fun v => by pwcer)
  | K + 1 => by
    show Eqv (wbW f K u + wbT f (K + 1) u) (psP f.spec.adm 0 u * (wtW K u + (ofR (R.ofQ (invSucc (K + 1))) +
      -(ofR (R.ofQ (mq 2)) * cI) * kern 0 (psy (K + 1)) (1 + 1) ⟨u, R.ofQ 0⟩)))
    refine eqv_trans (add_respects (wtW_pt u K) (eqv_refl _)) ?_
    exact CE.eqv [psP f.spec.adm 0 u, wtW K u, kern 0 (psy (K + 1)) (1 + 1) ⟨u, R.ofQ 0⟩]
      (e1 := .add (.mul (.var 0) (.var 1)) (.add (.mul (.const (invSucc (K + 1))) (.var 0))
        (.mul (.neg (.mul (.const (mq 2)) .ci)) (.mul (.var 0) (.var 2)))))
      (e2 := .mul (.var 0) (.add (.var 1) (.add (.const (invSucc (K + 1))) (.mul (.neg (.mul (.const (mq 2)) .ci)) (.var 2)))))
      (fun v => by pwcer) (fun v => by pwcer)

theorem wtX_pt (u : R) : ∀ L : List WbX, Eqv (wbX f L u) (psP f.spec.adm 0 u * wtX a L u)
  | [] => CE.eqv [psP f.spec.adm 0 u] (e1 := .mul (.const 0) (.var 0)) (e2 := .mul (.var 0) (.const 0))
      (fun v => by pwcer) (fun v => by pwcer)
  | e :: L => by
    show Eqv (wbXa f e u + wbX f L u) (psP f.spec.adm 0 u * ((ofR (R.ofQ e.c) * cI) *
      (paE (spFr (a + a)) ⟨u, R.ofQ 0⟩ * kern 0 e.py (e.E + 1) ⟨u, R.ofQ 0⟩) + wtX a L u))
    refine eqv_trans (add_respects (eqv_refl _) (wtX_pt u L)) ?_
    exact CE.eqv [psP f.spec.adm 0 u, paE (spFr (a + a)) ⟨u, R.ofQ 0⟩, kern 0 e.py (e.E + 1) ⟨u, R.ofQ 0⟩, wtX a L u]
      (e1 := .add (.mul (.mul (.const e.c) .ci) (.mul (.mul (.var 0) (.var 1)) (.var 2))) (.mul (.var 0) (.var 3)))
      (e2 := .mul (.var 0) (.add (.mul (.mul (.const e.c) .ci) (.mul (.var 1) (.var 2))) (.var 3)))
      (fun v => by pwcer) (fun v => by pwcer)

theorem wbF_pt (K : Nat) (L : List WbX) (u : R) : Eqv (wbF f K L u) (psP f.spec.adm 0 u * wbWt a K L u) := by
  show Eqv (wbP f u + (ofR (wbc0 K) * psP f.spec.adm 0 u + (wbW f K u + wbX f L u))) _
  refine eqv_trans (add_respects (eqv_refl _) (add_respects (eqv_refl _) (add_respects (wtW_pt f u K) (wtX_pt f u L)))) ?_
  exact CE.eqv [psP f.spec.adm 0 u, ofR (R.exp (R.ofQ a)), paE (spFr (a + a)) ⟨u, R.ofQ 0⟩, kern 0 (invSucc 1) (3 + 1) ⟨u, R.ofQ 0⟩,
      ofR (wbc0 K), wtW K u, wtX a L u]
    (e1 := .add (.mul (.mul (.neg (.mul (.const (mq 2)) .ci)) (.var 1)) (.mul (.mul (.var 0) (.var 2)) (.var 3)))
      (.add (.mul (.var 4) (.var 0)) (.add (.mul (.var 0) (.var 5)) (.mul (.var 0) (.var 6)))))
    (e2 := .mul (.var 0) (.add (.mul (.mul (.neg (.mul (.const (mq 2)) .ci)) (.var 1)) (.mul (.var 2) (.var 3)))
      (.add (.var 4) (.add (.var 5) (.var 6))))) (fun v => by pwcer) (fun v => by pwcer)

theorem wb_hpt (K : Nat) (L : List WbX) (ε : Q) (hW : ∀ u : R, R.Le (R.ofQ ε) (wbWt a K L u).re) (u : R) :
    R.Le (R.ofQ 0) (wbF f K L u + ofR (R.ofQ (-ε)) * psP f.spec.adm 0 u).re := by
  have p := wbF_pt f K L u
  have hre : ∀ w, R.Eqv (psP f.spec.adm 0 u * w).re ((psP f.spec.adm 0 u).re * w.re) := fun w => f.re_mul u w
  have h0 : R.Le (R.ofQ 0) (psP f.spec.adm 0 u).re := f.re_nonneg u
  have r : R.Eqv (wbF f K L u + ofR (R.ofQ (-ε)) * psP f.spec.adm 0 u).re
      ((psP f.spec.adm 0 u).re * (wbWt a K L u).re + R.ofQ (-ε) * (psP f.spec.adm 0 u).re) :=
    R.add_respects (R.eqv_trans p.1 (hre _)) (RE.eqv [(psP f.spec.adm 0 u).re, (psP f.spec.adm 0 u).im]
      (e1 := .add (.mul (.const (-ε)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (e2 := .mul (.const (-ε)) (.var 0)) fun v => by qrc)
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm r))
  have hw := hW u
  generalize (psP f.spec.adm 0 u).re = h at h0 ⊢
  generalize (wbWt a K L u).re = w at hw ⊢
  have := R.mul_nonneg h0 (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const ε) (.neg (.const ε)))
    fun v => by qrc)) (R.add_le_add hw (R.le_refl _)))
  refine R.le_trans this (R.le_of_eqv ?_)
  exact RE.eqv [h, w] (e1 := .mul (.var 0) (.add (.var 1) (.neg (.const ε))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.const (-ε)) (.var 0))) fun v => by qrc

theorem wb_int_gen {F : R → Cx} {ωF : Nat → Nat → Nat} {KF : Nat} (UF : LocUC F ωF) (DF : TDecay F KF) (ε : Q)
    (hpt : ∀ u, R.Le (R.ofQ 0) (F u + ofR (R.ofQ (-ε)) * psP f.spec.adm 0 u).re) :
    R.Le (R.ofQ 0) ((LInt F UF DF).re + R.ofQ (-ε) * (wfI0 f).re) := by
  have Ue := locuc_cmul (ofR (R.ofQ (-ε))) (psP_loc f.spec.adm 0 ps_abs0).2
  have De := tdecay_cmul' (ofR (R.ofQ (-ε))) (psP_dec f.spec.adm 0 ps_abs0)
  have pos := wf_LInt_re_nonneg (locuc_add UF Ue) (tdecay_add' DF De) hpt
  have e := eqv_trans (LInt_add' UF DF Ue De (locuc_add UF Ue) (tdecay_add' DF De)) (add_respects (eqv_refl _)
    (LInt_cmul _ (psP_loc f.spec.adm 0 ps_abs0).2 (psP_dec f.spec.adm 0 ps_abs0) Ue De))
  refine R.le_trans pos (R.le_trans (R.le_of_eqv e.1) (R.le_of_eqv ?_))
  exact RE.eqv [(LInt F UF DF).re, (wfI0 f).re, (wfI0 f).im]
    (e1 := .add (.var 0) (.add (.mul (.const (-ε)) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
    (e2 := .add (.var 0) (.mul (.const (-ε)) (.var 1))) fun v => by qrc

include ha in
theorem wb_int_eps (K : Nat) (L : List WbX) (ε : Q) (hW : ∀ u : R, R.Le (R.ofQ ε) (wbWt a K L u).re) :
    R.Le (R.ofQ 0) ((LInt (wbF f K L) (wbF_loc f ha K L).2 (wbF_dec f ha K L).2).re + R.ofQ (-ε) * (wfI0 f).re) :=
  wb_int_gen f (wbF_loc f ha K L).2 (wbF_dec f ha K L).2 ε (wb_hpt f K L ε hW)

include ha in
/-- **Weil positivity from a pointwise inequality**: `Re W ≥ ε` on `ℝ` ⇒ `2 Re gWArith(|f̂|²) ≥ ε·∫_ℝ |f̂|²`. -/
theorem wb_pos (hpos : ∀ q, q ∈ f.spec.L → Q.Le 0 q.1) (hb : R.Le (R.ofQ (a + a)) (R.lnat 1)) (K : Nat) (L : List WbX)
    (ε : Q) (hW : ∀ u : R, R.Le (R.ofQ ε) (wbWt a K L u).re) :
    R.Le (R.ofQ ε * (wfI0 f).re) (R.ofQ (qr 2 0) * (gWArith f.spec.adm).re) := by
  have p3 := wb_int_eps f ha K L ε hW
  have m := wb_main f ha hpos hb K L
  generalize (LInt (wbF f K L) (wbF_loc f ha K L).2 (wbF_dec f ha K L).2).re = x at p3 m
  generalize (wfI0 f).re = I at p3 ⊢
  refine R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [I] (e1 := .mul (.const ε) (.var 0))
    (e2 := .add (.const 0) (.mul (.const ε) (.var 0))) fun v => by qrc)) (R.le_trans (R.add_le_add p3 (R.le_refl _))
      (R.le_of_eqv (RE.eqv [x, I] (e1 := .add (.add (.var 0) (.mul (.const (-ε)) (.var 1))) (.mul (.const ε) (.var 1)))
        (e2 := .var 0) fun v => by qrc)))) m

end Main

end Cx

end TDLean.Constructive
