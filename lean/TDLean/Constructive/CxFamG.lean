/-
  TDLean.Constructive.CxFamG -- **W1292: the test kernel `g = f ∗ f̃` on the prime side, as a critical-line integral,
  and `|g(u)| ≤ g(0)`** (family track F1).

  STATEMENTS ABOUT EXPLICIT-FORMULA FUNCTIONALS ON THE ARITHMETIC SIDE, NOT ABOUT ZEROS; RH and GRH are open.
  For an admissible weight `A` and real `u` (with a natural bound `|u| ≤ B`):
  * `Cx.famE u x = e^{iux}` (`Cx.eIm u` on the real line), `Cx.famE_re_abs`: `|Re e^{iux}| ≤ 1`;
  * line data `Cx.famF_loc`, `Cx.famF_dec` of `x ↦ H(x) e^{iux}`, and **`Cx.famG A hu = ∫_ℝ H(x) e^{iux} dx`**
    (`= 2π g(u)`, `g = f ∗ f̃`, `H = ĝ = |f̂|²`: this is the definition of `g` from `H`, by Fourier inversion);
  * for `f ∈ PWL a` (so `H ≥ 0` and real on `ℝ`): **`Cx.famG_le`**: `Re famG(u) ≤ Re I₀` and **`Cx.famG_ge`**:
    `−Re I₀ ≤ Re famG(u)` (`I₀ = ∫ H = famG(0)`), i.e. `|g(u)| ≤ g(0)`, from `H(x)(1 ± cos ux) ≥ 0` alone;
  * `Cx.famG_congr`: the value does not depend on the bound data.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFamOdd2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- `e^{iux}` on the real line. -/
def famE (u x : R) : Cx := eIm u ⟨x, R.ofQ 0⟩

theorem famE_exp (u x : R) : Eqv (famE u x) (exp (cIm u * ⟨x, R.ofQ 0⟩ + ofR (R.ofQ 0))) := eqv_symm (exp_eqv_expS _)

theorem fam_exp_re_abs (w : Cx) (h : R.Eqv w.re (R.ofQ 0)) : R.Le (R.abs (exp w).re) (R.ofQ 1) := by
  show R.Le (R.abs (R.exp w.re * R.cos w.im)) _
  have h0 : R.Eqv (R.exp w.re) (R.ofQ 1) := R.eqv_trans (R.exp_respects h) R.exp_zero
  generalize R.exp w.re = X at h0
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_trans (R.abs_respects h0)
    (R.abs_of_nonneg (R.ofQ_le (by decide)))) (R.eqv_refl _)))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs (R.cos w.im)] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc)) (R.abs_cos_le_one _)

theorem famE_re_abs (u x : R) : R.Le (R.abs (famE u x).re) (R.ofQ 1) :=
  R.le_trans (R.le_of_eqv (R.abs_respects (famE_exp u x).1)) (fam_exp_re_abs _ (R.eqv_trans (re_cIm u _)
    (RE.eqv [u] (e1 := .neg (.mul (.var 0) (.const 0))) (e2 := .const 0) fun v => by qrc)))

theorem fam_abs0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq 0)) :=
  R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv 0)) (R.ofQ_le (by decide))

/-- Line data of `x ↦ H(x) e^{iux}`. -/
def famF_loc (A : AdmW) {u : R} {Bu : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq Bu))) :
    (ω : Nat → Nat → Nat) ×' LocUC (fun x => psP A 0 x * famE u x) ω :=
  ⟨_, locuc_mul (psP_loc A 0 ps_abs0).2 (ps_locE (phiEnt u hu) 0 ps_abs0) (fun x => ps_H_bd0 A ps_abs0)
    (fun x => eIm_bd hu (z := ⟨x, R.ofQ 0⟩) fam_abs0)⟩

theorem famF_pt (A : AdmW) {u : R} {Bu : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq Bu))) (n : Nat) (x : R)
    (hx : R.Le (R.ofQ (mq n)) (R.abs x)) :
    R.Le (norm (psP A 0 x * famE u x)) (R.ofQ (mq (A.CH * (2 * eB (Bu * 0))) * (invSucc n * invSucc n))) := by
  refine R.le_trans (qbd_mul (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))
    (ps_H_bd A ps_abs0 (z := ⟨x, R.ofQ 0⟩) hx) (eIm_bd hu (z := ⟨x, R.ofQ 0⟩) fam_abs0)) (R.le_of_eqv (R.ofQ_eqv ?_))
  generalize invSucc n = i; generalize A.CH = c; generalize eB (Bu * 0) = e
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring

theorem famF_dec (A : AdmW) {u : R} {Bu : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq Bu))) :
    TDecay (fun x => psP A 0 x * famE u x) (A.CH * (2 * eB (Bu * 0))) :=
  pu_tdec (famF_pt A hu)

/-- **`famG A u = ∫_ℝ H(x) e^{iux} dx`** (`= 2π g(u)`). -/
def famG (A : AdmW) {u : R} {Bu : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq Bu))) : Cx :=
  LInt (fun x => psP A 0 x * famE u x) (famF_loc A hu).2 (famF_dec A hu)

theorem famG_congr (A : AdmW) {u : R} {B B' : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq B)))
    (hu' : R.Le (R.abs u) (R.ofQ (mq B'))) : Eqv (famG A hu) (famG A hu') :=
  LInt_congr _ _ _ _ fun _ => eqv_refl _

section G
variable {a : Q} (f : PWL a)

theorem famG_pt (s : Q) (hs : Q.Le (Q.abs s) 1) (u x : R) :
    R.Le (R.ofQ 0) (psP f.spec.adm 0 x + ofR (R.ofQ s) * (psP f.spec.adm 0 x * famE u x)).re := by
  have hre : R.Eqv (psP f.spec.adm 0 x * famE u x).re ((psP f.spec.adm 0 x).re * (famE u x).re) := f.re_mul x (famE u x)
  have h0 : R.Le (R.ofQ 0) (psP f.spec.adm 0 x).re := f.re_nonneg x
  have hc := famE_re_abs u x
  generalize psP f.spec.adm 0 x = Hx at hre h0 ⊢
  generalize famE u x = E at hre hc ⊢
  have e : R.Eqv (Hx + ofR (R.ofQ s) * (Hx * E)).re (Hx.re + R.ofQ s * (Hx * E).re) :=
    RE.eqv [Hx.re, (Hx * E).re, (Hx * E).im] (e1 := .add (.var 0) (.add (.mul (.const s) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
      (e2 := .add (.var 0) (.mul (.const s) (.var 1))) fun v => by qrc
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (R.eqv_trans e (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) hre)))))
  -- `|s·Re E| ≤ 1`
  have hsE : R.Le (R.abs (R.ofQ s * E.re)) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (rmul_le2 (R.abs_ofQ_le hs) hc (R.ofQ_le (by decide))
      (R.abs_nonneg _)) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (ofQ_mul2 1 1)) (R.ofQ_eqv (by decide)))))
  have hneg : R.Le (-(R.ofQ s * E.re)) (R.ofQ 1) :=
    R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) hsE
  have h1 : R.Le (R.ofQ 0) (R.ofQ 1 + R.ofQ s * E.re) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ s * E.re] (e1 := .const 0) (e2 := .add (.neg (.var 0)) (.var 0)) fun v => by qrc))
      (R.add_le_add hneg (R.le_refl _))
  refine R.le_trans (R.mul_nonneg h0 h1) (R.le_of_eqv ?_)
  generalize R.ofQ s = S
  exact RE.eqv [Hx.re, S, E.re] (e1 := .mul (.var 0) (.add (.const 1) (.mul (.var 1) (.var 2))))
    (e2 := .add (.var 0) (.mul (.var 1) (.mul (.var 0) (.var 2)))) fun v => by qrc

theorem famG_int (s : Q) (hs : Q.Le (Q.abs s) 1) {u : R} {Bu : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq Bu))) :
    R.Le (R.ofQ 0) ((wfI0 f).re + R.ofQ s * (famG f.spec.adm hu).re) := by
  have U2 := locuc_cmul (ofR (R.ofQ s)) (famF_loc f.spec.adm hu).2
  have D2 := tdecay_cmul' (ofR (R.ofQ s)) (famF_dec f.spec.adm hu)
  have U1 := (psP_loc f.spec.adm 0 ps_abs0).2
  have D1 := psP_dec f.spec.adm 0 ps_abs0
  have pos := wf_LInt_re_nonneg (locuc_add U1 U2) (tdecay_add' D1 D2) (famG_pt f s hs u)
  have e := eqv_trans (LInt_add' U1 D1 U2 D2 (locuc_add U1 U2) (tdecay_add' D1 D2))
    (add_respects (eqv_refl _) (LInt_cmul _ (famF_loc f.spec.adm hu).2 (famF_dec f.spec.adm hu) U2 D2))
  refine R.le_trans pos (R.le_trans (R.le_of_eqv e.1) (R.le_of_eqv ?_))
  show R.Eqv (wfI0 f + ofR (R.ofQ s) * famG f.spec.adm hu).re _
  generalize wfI0 f = I; generalize famG f.spec.adm hu = G
  exact RE.eqv [I.re, G.re, G.im] (e1 := .add (.var 0) (.add (.mul (.const s) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
    (e2 := .add (.var 0) (.mul (.const s) (.var 1))) fun v => by qrc

/-- **`Re famG(u) ≤ Re I₀`** (`g(u) ≤ g(0)`). -/
theorem famG_le {u : R} {Bu : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq Bu))) :
    R.Le (famG f.spec.adm hu).re (wfI0 f).re := by
  have h := famG_int f (-1) (by decide) hu
  generalize (famG f.spec.adm hu).re = G at h ⊢
  generalize (wfI0 f).re = I at h ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [G] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc))
    (R.le_trans (R.add_le_add (R.le_refl _) h) (R.le_of_eqv ?_))
  exact RE.eqv [G, I] (e1 := .add (.var 0) (.add (.var 1) (.mul (.const (-1)) (.var 0)))) (e2 := .var 1) fun v => by qrc

/-- **`−Re I₀ ≤ Re famG(u)`** (`−g(0) ≤ g(u)`). -/
theorem famG_ge {u : R} {Bu : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq Bu))) :
    R.Le (-(wfI0 f).re) (famG f.spec.adm hu).re := by
  have h := famG_int f 1 (by decide) hu
  generalize (famG f.spec.adm hu).re = G at h ⊢
  generalize (wfI0 f).re = I at h ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [I] (e1 := .neg (.var 0)) (e2 := .add (.neg (.var 0)) (.const 0)) fun v => by qrc))
    (R.le_trans (R.add_le_add (R.le_refl _) h) (R.le_of_eqv ?_))
  exact RE.eqv [G, I] (e1 := .add (.neg (.var 1)) (.add (.var 1) (.mul (.const 1) (.var 0)))) (e2 := .var 0) fun v => by qrc

end G

end Cx

end TDLean.Constructive
