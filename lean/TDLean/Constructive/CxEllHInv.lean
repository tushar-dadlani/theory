/-
  TDLean.Constructive.CxEllHInv -- **C3-7 remainder, part 1: an inverse of `h = H(z₂)`**
  (docs/c3_scoping.md §4, "`h` apart from 0"), choice-free.

  Route: instead of enclosing the two-dimensional split series `Hs(z₂)`, use the link (`Cx.ell_link`,
  C3-4) at `z₂ = (1−i)/4`, where `Im z₂ = −¼`:
      `θ₁(πz₂)·(h + iπ/2) = π·θ₁′(πz₂)`,  i.e.  `θ₁(πz₂)·h = (π/2)·G(πz₂)`  (`Cx.hi_link`),
  with the **single** theta-type series (`θ₁ = −i·D₀`, `θ₁′ = −i·D₁`, `Dₚ = ellD F₁ p`)
      `G(x) = −i(2D₁(x) − iD₀(x)) = Σ_n (−1)ⁿ(4n+1) e^{−π(2n+1)²/4} e^{i(2n+1)x}`  (`Cx.hiG`, `Cx.hiG_eq`).
  `θ₁(πz₂)` is invertible by C3-7 (`Cx.ap_th1_inv`), so it suffices to bound `G(a)`, `a = πz₂`, away from `0`.
  * Divide by the leading term `M = e^{−π/4}e^{ia}` (`Cx.hiM`, invertible): the terms become
    `f(n) = (−1)ⁿ(4n+1) e^{−π(j²−1)/4} e^{i(j−1)a}`, `j = 2n+1`.
  * **The pair `n = 0, −1`** (`Cx.hi_pair0`): `1 + 3e^{−2ia} = 1 − 3i·e^{−π/2}` (`e^{−iπ/2} = −i`), real part `1`.
  * **The tail** (`Cx.hi_term_bd`): `‖f(n)‖ ≤ 2(4m+7)e^{−4(m+1)}` for `zi n = m+1`, since
    `π(j² − j)/4 ≥ 3·6(m+1)/4 ≥ 4(m+1)`; with `e⁴ ≥ 50` and a ratio-`1/8` majorant (`Cx.hi_geo8`) the tail is
    `≤ 32e^{−4} ≤ 16/25` (`Cx.hi_tail_bd`).
  * Hence `‖G(a)·M⁻¹‖ ≥ 1/3` (`Cx.hi_G_ge`), and **`Cx.id4h_inv : CInv id4h`**.

  This is much cheaper than a two-dimensional enclosure of `Hs(z₂)`: one geometric tail of a one-sided
  series, as for `θ₁` in `CxEllApart`. (The route through `ell_ID0` is circular: ID0 takes `h⁻¹` as data.)

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllID4b
import TDLean.Constructive.CxEllApart
import TDLean.Constructive.CxEllDist
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.style.show false

namespace Cx

local notation "c0" => ofR (R.ofQ 0)
local notation "c1" => ofR (R.ofQ 1)
local notation "c2" => ofR (R.ofQ 2)

/-! ## The series `G` -/

/-- The terms of `G`: `(−1)ⁿ(4n+1) e^{−π(2n+1)²/4} e^{i(2n+1)x}`. -/
abbrev hiT (x : Cx) (n : Int) : Cx := ofZ (bsgn n) * (ofZ (4 * n + 1) * ellTm 1 (2 * n + 1) x)

/-- The combination `2·T₁ − i·T₀` of the `θ₁`-family terms. -/
abbrev hiC (x : Cx) (n : Int) : Cx := c2 * ellT ellF1 1 x n + -(cI * ellT ellF1 0 x n)

theorem hiC_dom (x : Cx) : BZD (hiC x) (cxM c2 * (ellC (cxM x + 1) * latKP 7) + cxM cI * (ellC (cxM x + 0) * latKP 7)) 0 :=
  zd_add (zd_cmul c2 (zd_ellT ellF1 1 (imB_cxM x))) (zd_neg (zd_cmul cI (zd_ellT ellF1 0 (imB_cxM x))))

theorem hiT_C (x : Cx) (n : Int) : Eqv (hiT x n) (-cI * hiC x n) := by
  show Eqv _ (-cI * (c2 * (ofZ (bsgn n) * ((ofZ (2 * n + 1) * cI) * ellTm 1 (2 * n + 1) x)) +
    -(cI * (ofZ (bsgn n) * ellTm 1 (2 * n + 1) x))))
  exact CE.eqv [ofZ (bsgn n), ellTm 1 (2 * n + 1) x]
    (e1 := .mul (.var 0) (.mul (.const (ofInt (4 * n + 1))) (.var 1)))
    (e2 := .mul (.neg .ci) (.add (.mul (.const 2) (.mul (.var 0) (.mul (.mul (.const (ofInt (2 * n + 1))) .ci) (.var 1))))
      (.neg (.mul .ci (.mul (.var 0) (.var 1))))))
    (fun v => by ceringE) (fun v => by ceringE)

/-- The constant of `hiT_dom`. -/
abbrev hiTK (x : Cx) : Nat :=
  cxM (-cI) * (cxM c2 * (ellC (cxM x + 1) * latKP 7) + cxM cI * (ellC (cxM x + 0) * latKP 7))

theorem hiT_dom (x : Cx) : BZD (hiT x) (hiTK x) 0 :=
  zd_of_eqv (zd_cmul (-cI) (hiC_dom x)) (hiT_C x)

/-- **`G(x) = Σ_n (−1)ⁿ(4n+1) e^{−π(2n+1)²/4} e^{i(2n+1)x}`.** -/
def hiG (x : Cx) : Cx := bzs (hiT x) (hiT_dom x)

/-- `G = −i(2D₁ − iD₀)`. -/
theorem hiG_eq (x : Cx) : Eqv (hiG x) (-cI * (c2 * ellD ellF1 1 x + -(cI * ellD ellF1 0 x))) := by
  have h1 := zd_cmul c2 (zd_ellT ellF1 1 (imB_cxM x))
  have h0 := zd_cmul cI (zd_ellT ellF1 0 (imB_cxM x))
  have e1 : Eqv (hiG x) (bzs (fun n => -cI * hiC x n) (zd_cmul (-cI) (hiC_dom x))) :=
    bzs_congr _ _ (hiT_C x)
  refine eqv_trans e1 (eqv_trans (bzs_cmul (-cI) (hiC_dom x) _) (mul_respects (eqv_refl _) ?_))
  refine eqv_trans (bzs_add h1 (zd_neg h0) (hiC_dom x)) (add_respects ?_ ?_)
  · exact eqv_trans (bzs_cmul c2 (zd_ellT ellF1 1 (imB_cxM x)) h1) (eqv_refl _)
  · exact eqv_trans (bzs_neg h0 (zd_neg h0)) (neg_respects (bzs_cmul cI (zd_ellT ellF1 0 (imB_cxM x)) h0))

/-! ## The link at `z₂` -/

/-- `a = πz₂`. -/
abbrev hiA : Cx := ofR R.pi * ellZ2

theorem hi_im2 : Eqv (ofR (R.ofQ 2 * R.pi * ellZ2.im)) (ofR R.pi * ofR (R.ofQ (-invSucc 1))) := by
  refine eqv_trans (id4_ofR (R.mul_respects (R.eqv_refl _) ellZ2_im)) ?_
  exact ⟨RE.eqv [R.pi] (e1 := .mul (.mul (.const 2) (.var 0)) (.const (-invSucc 3)))
      (e2 := .add (.mul (.var 0) (.const (-invSucc 1))) (.neg (.mul (.const 0) (.const 0)))) fun v => by qrell,
    RE.eqv [R.pi] (e1 := .const 0) (e2 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.const (-invSucc 1))))
      fun v => by qrell⟩

theorem hi_link_alg {T0 T1 h p Y : Cx} (hY : Eqv Y (p * ofR (R.ofQ (-invSucc 1))))
    (hL : Eqv (-(cI * T0) * (h + -(cI * Y))) (p * -(cI * T1))) :
    Eqv (-(cI * T0) * h) ((p * ofR (R.ofQ (invSucc 1))) * (-cI * (c2 * T1 + -(cI * T0)))) := by
  have hL' : Eqv (-(cI * T0) * (h + -(cI * (p * ofR (R.ofQ (-invSucc 1)))))) (p * -(cI * T1)) :=
    eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _) (eqv_symm hY))))) hL
  refine id4_of_sub (eqv_trans ?_ (id4_dz hL'))
  exact CE.eqv [T0, T1, h, p]
    (e1 := .add (.mul (.neg (.mul .ci (.var 0))) (.var 2)) (.neg (.mul (.mul (.var 3) (.const (invSucc 1)))
      (.mul (.neg .ci) (.add (.mul (.const 2) (.var 1)) (.neg (.mul .ci (.var 0))))))))
    (e2 := .add (.mul (.neg (.mul .ci (.var 0))) (.add (.var 2) (.neg (.mul .ci (.mul (.var 3) (.const (-invSucc 1)))))))
      (.neg (.mul (.var 3) (.neg (.mul .ci (.var 1))))))
    (fun v => by ceringE) (fun v => by ceringE)

/-- **The link at `z₂`**: `θ₁(πz₂)·h = (π/2)·G(πz₂)`. -/
theorem hi_link : Eqv (ellTh1 hiA * id4h) ((ofR R.pi * ofR (R.ofQ (invSucc 1))) * hiG hiA) := by
  have hL := ell_link 3 ellZ2 la_z2
  have hT := ellD1_eq hiA
  have hL' : Eqv (-(cI * ellD ellF1 0 hiA) * (id4h + -(cI * ofR (R.ofQ 2 * R.pi * ellZ2.im))))
      (ofR R.pi * -(cI * ellD ellF1 1 hiA)) :=
    eqv_trans (mul_respects hT (eqv_refl _)) hL
  exact eqv_trans (mul_respects (eqv_symm hT) (eqv_refl _))
    (eqv_trans (hi_link_alg hi_im2 hL') (mul_respects (eqv_refl _) (eqv_symm (hiG_eq hiA))))

/-! ## Inverses as data (the `CxEllApart2.CInv` pattern; written when `CxEllApart2` and `CxEllWr` clashed on `Cx.ellHD`) -/

/-- **An inverse of `z`, as data.** -/
structure Inv4 (z : Cx) where
  v : Cx
  spec : Eqv (z * v) c1

namespace Inv4

def ofApart {z : Cx} (a : Apart0 z) : Inv4 z := ⟨inv z a, mul_inv z a⟩

def congr {z z' : Cx} (a : Inv4 z) (h : Eqv z z') : Inv4 z' :=
  ⟨a.v, eqv_trans (mul_respects (eqv_symm h) (eqv_refl _)) a.spec⟩

def mul {z w : Cx} (a : Inv4 z) (b : Inv4 w) : Inv4 (z * w) :=
  ⟨a.v * b.v, eqv_trans (CE.eqv [z, w, a.v, b.v] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (fun v => by ceringE) (fun v => by ceringE))
    (eqv_trans (mul_respects a.spec b.spec) (one_mul_eqv _))⟩

def neg {z : Cx} (a : Inv4 z) : Inv4 (-z) :=
  ⟨-a.v, eqv_trans (CE.eqv [z, a.v] (e1 := .mul (.neg (.var 0)) (.neg (.var 1))) (e2 := .mul (.var 0) (.var 1))
    (fun v => by ceringE) (fun v => by ceringE)) a.spec⟩

/-- Cancel a factor on the left: `zw` invertible gives `w` invertible. -/
def right {z w : Cx} (a : Inv4 (z * w)) : Inv4 w :=
  ⟨z * a.v, eqv_trans (CE.eqv [z, w, a.v] (e1 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (fun v => by ceringE) (fun v => by ceringE)) a.spec⟩

/-- Cancel a factor on the right: `zw` invertible gives `z` invertible. -/
def left {z w : Cx} (a : Inv4 (z * w)) : Inv4 z :=
  ⟨w * a.v, eqv_trans (CE.eqv [z, w, a.v] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (fun v => by ceringE) (fun v => by ceringE)) a.spec⟩

def ofExp (z : Cx) : Inv4 (exp z) := ⟨exp (-z), eqv_trans (mul_comm _ _) (exp_neg_mul z)⟩

def ofRexp (t : R) : Inv4 (ofR (R.exp t)) :=
  ⟨ofR (R.exp (-t)), ⟨R.eqv_trans (RE.eqv [R.exp t, R.exp (-t)]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0)))) (e2 := .mul (.var 0) (.var 1))
      fun v => by qrell) (R.exp_mul_exp_neg t),
    RE.eqv [R.exp t, R.exp (-t)] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))) (e2 := .const 0)
      fun v => by qrell⟩⟩

def ofI : Inv4 cI :=
  ⟨-cI, CE.eqv [] (e1 := .mul .ci (.neg .ci)) (e2 := .const 1) (fun v => by cering0) (fun v => by cering0)⟩

/-- The inverse of an inverse. -/
def flip {z : Cx} (a : Inv4 z) : Inv4 a.v := ⟨z, eqv_trans (mul_comm _ _) a.spec⟩

end Inv4

/-! ## Dividing by the leading term -/

/-- The leading term `M = e^{−π/4}e^{ia}`. -/
abbrev hiM : Cx := ellTm 1 1 hiA

/-- `M` is invertible. -/
def hiMinv : Inv4 hiM := (Inv4.ofRexp _).mul (Inv4.ofExp _)

/-- `M⁻¹`. -/
def hiMi : Cx := hiMinv.v

theorem hiMi_spec : Eqv (hiM * hiMi) c1 := hiMinv.spec

/-- **The normalised terms** `f(n) = M⁻¹·T(n)`. -/
abbrev hiF (n : Int) : Cx := hiMi * hiT hiA n

theorem hiF_dom : BZD hiF (cxM hiMi * hiTK hiA) 0 := zd_cmul hiMi (hiT_dom hiA)

theorem hiF_sum : Eqv (bzs hiF hiF_dom) (hiMi * hiG hiA) := bzs_cmul hiMi (hiT_dom hiA) hiF_dom

/-! ## The pair `n = 0, −1` -/

theorem hi_f0 : Eqv (hiF ((0 : Nat) : Int)) c1 := by
  show Eqv (hiMi * (ofZ 1 * (ofZ 1 * hiM))) c1
  exact eqv_trans (CE.eqv [hiMi, hiM] (e1 := .mul (.var 0) (.mul (.const (ofInt 1)) (.mul (.const (ofInt 1)) (.var 1))))
    (e2 := .mul (.var 1) (.var 0)) (fun v => by ceringE) (fun v => by ceringE)) hiMi_spec

/-- `e^{−iπ/2} = −i`. -/
theorem hi_Pm1 : Eqv (ellPh (-1) ellHR) (-cI) := by
  have e : Eqv (ellPh 1 ellHR * ellPh (-1) ellHR) c1 :=
    eqv_trans (eqv_symm (ellPh_addI 1 (-1) ellHR)) (eqv_trans (ellPh_idx ellHR (by decide : (1 + -1 : Int) = 0))
      (eqv_trans (ellPh0 _) ofZ_one))
  have e' : Eqv (cI * ellPh (-1) ellHR) c1 := eqv_trans (mul_respects (eqv_symm ell_2i_cI) (eqv_refl _)) e
  refine eqv_trans (CE.eqv [ellPh (-1) ellHR] (e1 := .var 0) (e2 := .mul (.neg .ci) (.mul .ci (.var 0)))
    (fun v => by ceringE) (fun v => by ceringE)) (eqv_trans (mul_respects (eqv_refl _) e') ?_)
  exact CE.eqv [] (e1 := .mul (.neg .ci) (.const 1)) (e2 := .neg .ci) (fun v => by cering0) (fun v => by cering0)

/-- `e^{−2ia} = −i·e^{−π/2}`. -/
theorem hi_P2 : Eqv (ellPh (-2) hiA) (-cI * ofR (R.exp (-R.piHalf))) := by
  have earg : Eqv (ofZ (-2) * (cI * hiA)) (ofZ (-1) * (cI * ellHR) + -ellHR) := by
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects elx2_pi (eqv_refl _)))) ?_
    unfold ellZ2
    exact CE.eqv [ofR R.piHalf]
      (e1 := .mul (.const (ofInt (-2))) (.mul .ci (.mul (.add (.var 0) (.var 0))
        (.add (.const (invSucc 3)) (.neg (.mul .ci (.const (invSucc 3))))))))
      (e2 := .add (.mul (.const (ofInt (-1))) (.mul .ci (.var 0))) (.neg (.var 0)))
      (fun v => by ceringE) (fun v => by ceringE)
  have eneg : Eqv (exp (-ellHR)) (ofR (R.exp (-R.piHalf))) :=
    eqv_trans (exp_respects (show Eqv (-ellHR) (ofR (-R.piHalf)) from
      ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qrell⟩)) (exp_ofR _)
  exact eqv_trans (exp_respects earg) (eqv_trans (exp_add _ _) (mul_respects hi_Pm1 eneg))

theorem hi_fm1_alg {Mi g P1 P2 : Cx} (hs : Eqv (g * P1 * Mi) c1) :
    Eqv (Mi * (ofZ (-1) * (ofZ (-3) * (g * (P1 * P2))))) (ofZ 3 * P2) := by
  refine eqv_trans (CE.eqv [Mi, g, P1, P2]
    (e1 := .mul (.var 0) (.mul (.const (ofInt (-1))) (.mul (.const (ofInt (-3))) (.mul (.var 1) (.mul (.var 2) (.var 3))))))
    (e2 := .mul (.mul (.const (ofInt 3)) (.mul (.mul (.var 1) (.var 2)) (.var 0))) (.var 3))
    (fun v => by ceringE) (fun v => by ceringE)) ?_
  refine eqv_trans (mul_respects (mul_respects (eqv_refl _) hs) (eqv_refl _)) ?_
  exact CE.eqv [P2] (e1 := .mul (.mul (.const (ofInt 3)) (.const 1)) (.var 0))
    (e2 := .mul (.const (ofInt 3)) (.var 0)) (fun v => by ceringE) (fun v => by ceringE)

theorem hi_fm1 : Eqv (hiF (Int.negSucc 0)) (ofZ 3 * ellPh (-2) hiA) := by
  show Eqv (hiMi * (ofZ (-1) * (ofZ (-3) * (gq (R.ofQ (invSucc 3)) (1 * (1 * 1)) * ellPh (-1) hiA)))) _
  have e1 : Eqv (ellPh (-1) hiA) (ellPh 1 hiA * ellPh (-2) hiA) :=
    eqv_trans (ellPh_idx hiA (by decide : (-1 : Int) = 1 + -2)) (ellPh_addI 1 (-2) hiA)
  refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (mul_respects (eqv_refl _) e1)))) ?_
  exact hi_fm1_alg hiMi_spec

theorem hi_pair0 : Eqv (bzt hiF 0) (c1 + ofZ 3 * (-cI * ofR (R.exp (-R.piHalf)))) :=
  add_respects hi_f0 (eqv_trans hi_fm1 (mul_respects (eqv_refl _) hi_P2))

theorem hi_re1 (E : R) : R.Eqv (c1 + ofZ 3 * (-cI * ofR E)).re (R.ofQ 1) :=
  RE.eqv [E] (e1 := .add (.const 1) (.add (.mul (.const (ofInt 3)) (.add (.mul (.neg (.const 0)) (.var 0))
      (.neg (.mul (.neg (.const 1)) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.neg (.const 0)) (.const 0))
        (.mul (.neg (.const 1)) (.var 0)))))))
    (e2 := .const 1) fun v => by qrell

/-- **The pair `n = 0, −1` has norm `≥ 1`** (its real part is `1`). -/
theorem hi_pair0_ge : R.Le (R.ofQ 1) (norm (bzt hiF 0)) := by
  have e : R.Eqv (bzt hiF 0).re (R.ofQ 1) := R.eqv_trans hi_pair0.1 (hi_re1 _)
  refine R.le_trans (R.le_of_eqv ?_) (abs_re_le _)
  exact R.eqv_symm (R.eqv_trans (R.abs_respects e) (R.abs_of_nonneg (R.ofQ_le (by unfold Q.Le; decide))))

/-! ## The tail -/

/-- `E = e^{−4}`. -/
abbrev hiE : R := R.exp (-(R.ofQ (mq 4)))

theorem hiE_nn : R.Le (R.ofQ 0) hiE := R.exp_nonneg _

/-- **`e^{−4} ≤ 1/50`.** -/
theorem hiE_le : R.Le hiE (R.ofQ (invSucc 49)) := by
  have h := R.exp_mul_exp_neg (R.ofQ (mq 4))
  have e4 : R.Le (R.ofQ (mq 50)) (R.exp (R.ofQ (mq 4))) :=
    R.le_trans (R.ofQ_le (by decide +kernel)) (R.exp_ofQ_ge (mq 4) (K := 30) (by decide))
  refine R.le_trans (R.le_of_eqv (RE.eqv [hiE] (e1 := .var 0) (e2 := .mul (.const (invSucc 49)) (.mul (.const (mq 50)) (.var 0)))
    fun v => by qrell)) (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg 49) (R.le_trans
      (R.mul_le_mul_nonneg e4 (R.exp_nonneg _)) (R.le_of_eqv h))) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (invSucc 49)) (.const 1)) (e2 := .const (invSucc 49)) fun v => by qrell)))

/-- `Im a = −π/4`. -/
theorem hi_Aim : R.Eqv hiA.im (R.pi * R.ofQ (-invSucc 3)) := by
  show R.Eqv (R.pi * ellZ2.im + R.ofQ 0 * ellZ2.re) _
  refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) ellZ2_im) (R.eqv_refl _)) ?_
  exact RE.eqv [R.pi, ellZ2.re] (e1 := .add (.mul (.var 0) (.const (-invSucc 3))) (.mul (.const 0) (.var 1)))
    (e2 := .mul (.var 0) (.const (-invSucc 3))) fun v => by qrell

/-- **The exponent estimate**: `π/4 − πj²/4 + (j−1)π/4 ≤ −4(m+1)` when `j² − j ≥ 6(m+1)` (`π ≥ 3`). -/
theorem hi_expo (n : Int) (m : Nat) (hj : 6 * ((m : Int) + 1) ≤ (2 * n + 1) * (2 * n + 1) - (2 * n + 1)) :
    R.Le (-(-(R.pi * R.ofQ (ofInt (1 * (1 * 1))) * R.ofQ (invSucc 3))) +
        -(R.pi * R.ofQ (ofInt (1 * ((2 * n + 1) * (2 * n + 1)))) * R.ofQ (invSucc 3)) +
        (-(R.ofQ (ofInt (2 * n + 1)) * (R.pi * R.ofQ (-invSucc 3))) + -(-(R.ofQ (ofInt 1) * (R.pi * R.ofQ (-invSucc 3))))))
      (-(R.ofQ (mq (m + 1)) * R.ofQ (mq 4))) := by
  have h2 : R.Le (R.ofQ 0) ((R.pi + -R.ofQ (mq 3)) * (R.ofQ (ofInt ((2 * n + 1) * (2 * n + 1) - (2 * n + 1))) * R.ofQ (invSucc 3))) :=
    R.mul_nonneg (R.sub_nonneg ap_pi3) (R.mul_nonneg (R.ofQ_le (ell_ofInt_nn (by omega))) (R.ofQ_le (invSucc_nonneg 3)))
  have h3 : R.Le (R.ofQ 0) (R.ofQ (ofInt (3 * ((2 * n + 1) * (2 * n + 1) - (2 * n + 1)) - 16 * ((m : Int) + 1))) * R.ofQ (invSucc 3)) :=
    R.mul_nonneg (R.ofQ_le (ell_ofInt_nn (by omega))) (R.ofQ_le (invSucc_nonneg 3))
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (ell_add_nn h2 h3) ?_)
  exact RE.eqv [R.pi]
    (e1 := .add (.mul (.add (.var 0) (.neg (.const (mq 3)))) (.mul (.const (ofInt ((2 * n + 1) * (2 * n + 1) - (2 * n + 1)))) (.const (invSucc 3))))
      (.mul (.const (ofInt (3 * ((2 * n + 1) * (2 * n + 1) - (2 * n + 1)) - 16 * ((m : Int) + 1)))) (.const (invSucc 3))))
    (e2 := .add (.neg (.mul (.const (mq (m + 1))) (.const (mq 4))))
      (.neg (.add (.add (.neg (.neg (.mul (.mul (.var 0) (.const (ofInt (1 * (1 * 1))))) (.const (invSucc 3)))))
          (.neg (.mul (.mul (.var 0) (.const (ofInt (1 * ((2 * n + 1) * (2 * n + 1)))))) (.const (invSucc 3)))))
        (.add (.neg (.mul (.const (ofInt (2 * n + 1))) (.mul (.var 0) (.const (-invSucc 3)))))
          (.neg (.neg (.mul (.const (ofInt 1)) (.mul (.var 0) (.const (-invSucc 3))))))))))
    fun v => by qrell

theorem hi_R_alg (A B C : R) :
    R.Eqv (R.exp A * (R.exp B * (R.ofQ (mq 2) * R.exp C))) (R.ofQ (mq 2) * R.exp (A + B + C)) := by
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.eqv_trans (R.exp_add _ _)
    (R.mul_respects (R.exp_add _ _) (R.eqv_refl _)))))
  exact RE.eqv [R.exp A, R.exp B, R.exp C] (e1 := .mul (.var 0) (.mul (.var 1) (.mul (.const (mq 2)) (.var 2))))
    (e2 := .mul (.const (mq 2)) (.mul (.mul (.var 0) (.var 1)) (.var 2))) fun v => by qrell

theorem hi_F_alg (A E1 s c B E2 : Cx) :
    Eqv ((A * E1) * (s * (c * (B * E2)))) (s * (c * (A * (B * (E2 * E1))))) :=
  CE.eqv [A, E1, s, c, B, E2]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.mul (.var 3) (.mul (.var 4) (.var 5)))))
    (e2 := .mul (.var 2) (.mul (.var 3) (.mul (.var 0) (.mul (.var 4) (.mul (.var 5) (.var 1))))))
    (fun v => by ceringE) (fun v => by ceringE)

/-- `M⁻¹`, `T(n)` written out. -/
theorem hi_F_eq (n : Int) : Eqv (hiF n) (ofZ (bsgn n) * (ofZ (4 * n + 1) *
    (ofR (R.exp (-(-(R.pi * R.ofQ (ofInt (1 * (1 * 1))) * R.ofQ (invSucc 3))))) *
      (ofR (R.exp (-(R.pi * R.ofQ (ofInt (1 * ((2 * n + 1) * (2 * n + 1)))) * R.ofQ (invSucc 3)))) *
        exp (ofZ (2 * n + 1) * (cI * hiA) + -(ofZ 1 * (cI * hiA))))))) := by
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (eqv_symm (exp_add _ _))))))
  exact hi_F_alg _ _ _ _ _ _

/-- **The tail terms**: `‖f(n)‖ ≤ (4m+7)·2e^{−4(m+1)}` when `j² − j ≥ 6(m+1)` and `|4n+1| ≤ 4m+7`. -/
theorem hi_term_bd (n : Int) (m : Nat) (hj : 6 * ((m : Int) + 1) ≤ (2 * n + 1) * (2 * n + 1) - (2 * n + 1))
    (hc : (4 * n + 1).natAbs ≤ 4 * m + 7) :
    R.Le (norm (hiF n)) (R.ofQ (mq (4 * m + 7)) * (R.ofQ (mq 2) * R.pw hiE (m + 1))) := by
  refine R.le_of_eqv_of_le (norm_respects (hi_F_eq n)) ?_
  refine R.le_trans (ell_sgn_le _ _) ?_
  refine R.le_trans (norm_mul_le _ _) ?_
  refine R.le_trans (R.mul_le_mul_nonneg (ofZ_nat_le hc) (norm_nonneg _)) ?_
  refine R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) ?_
  refine R.le_of_eqv_of_le (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (R.exp_nonneg _))
    (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (R.exp_nonneg _)) (R.eqv_refl _))))) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.exp_nonneg _) (R.mul_le_mul_left' (R.exp_nonneg _) (norm_exp_le2 _))) ?_
  refine R.le_trans (R.le_of_eqv (hi_R_alg _ _ _)) ?_
  refine R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) ?_
  refine R.le_trans (R.exp_mono ?_) (R.le_of_eqv (R.exp_neg_mq_mul (R.ofQ (mq 4)) (m + 1)))
  refine R.le_of_eqv_of_le ?_ (hi_expo n m hj)
  refine R.add_respects (R.eqv_refl _) (R.add_respects (R.eqv_trans (ell_re _ _) (R.neg_respects
    (R.mul_respects (R.eqv_refl _) hi_Aim))) (R.neg_respects (R.eqv_trans (ell_re _ _) (R.neg_respects
      (R.mul_respects (R.eqv_refl _) hi_Aim)))))

theorem hi_natAbs_le {z : Int} {M : Nat} (h1 : -(M : Int) ≤ z) (h2 : z ≤ (M : Int)) : z.natAbs ≤ M := by
  rcases Int.natAbs_eq z with h | h
  · have : ((z.natAbs : Nat) : Int) ≤ (M : Int) := by omega
    exact Int.ofNat_le.mp this
  · have : ((z.natAbs : Nat) : Int) ≤ (M : Int) := by omega
    exact Int.ofNat_le.mp this

theorem hi_mm (m : Nat) : 0 ≤ (m : Int) * (m : Int) := Int.mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg m)

theorem hi_j1 (m : Nat) : 6 * ((m : Int) + 1) ≤
    (2 * ((m + 1 : Nat) : Int) + 1) * (2 * ((m + 1 : Nat) : Int) + 1) - (2 * ((m + 1 : Nat) : Int) + 1) := by
  have e : (2 * ((m + 1 : Nat) : Int) + 1) * (2 * ((m + 1 : Nat) : Int) + 1) - (2 * ((m + 1 : Nat) : Int) + 1) =
      4 * ((m : Int) * (m : Int)) + 10 * (m : Int) + 6 := by push_cast; iring
  rw [e]; have h := hi_mm m; generalize (m : Int) * (m : Int) = Y at h ⊢; omega

theorem hi_j2 (m : Nat) : 6 * ((m : Int) + 1) ≤
    (2 * Int.negSucc (m + 1) + 1) * (2 * Int.negSucc (m + 1) + 1) - (2 * Int.negSucc (m + 1) + 1) := by
  have e : (2 * Int.negSucc (m + 1) + 1) * (2 * Int.negSucc (m + 1) + 1) - (2 * Int.negSucc (m + 1) + 1) =
      4 * ((m : Int) * (m : Int)) + 14 * (m : Int) + 12 := by rw [Int.negSucc_eq]; push_cast; iring
  rw [e]; have h := hi_mm m; generalize (m : Int) * (m : Int) = Y at h ⊢; omega

theorem hi_c1 (m : Nat) : (4 * ((m + 1 : Nat) : Int) + 1).natAbs ≤ 4 * m + 7 :=
  hi_natAbs_le (by push_cast; omega) (by push_cast; omega)

theorem hi_c2 (m : Nat) : (4 * Int.negSucc (m + 1) + 1).natAbs ≤ 4 * m + 7 :=
  hi_natAbs_le (by rw [Int.negSucc_eq]; push_cast; omega) (by rw [Int.negSucc_eq]; push_cast; omega)

/-- The pair majorant `β_m = 4(4m+7)e^{−4(m+1)}`. -/
abbrev hiB (m : Nat) : R := R.ofQ (mq (4 * (4 * m + 7))) * R.pw hiE (m + 1)

theorem hi_pair_bd (m : Nat) : R.Le (norm (bzt hiF (m + 1))) (hiB m) := by
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (hi_term_bd _ m (hi_j1 m) (hi_c1 m))
    (hi_term_bd _ m (hi_j2 m) (hi_c2 m))) (R.le_of_eqv ?_))
  exact RE.eqv [R.pw hiE (m + 1)]
    (e1 := .add (.mul (.const (mq (4 * m + 7))) (.mul (.const (mq 2)) (.var 0)))
      (.mul (.const (mq (4 * m + 7))) (.mul (.const (mq 2)) (.var 0))))
    (e2 := .mul (.const (mq (4 * (4 * m + 7)))) (.var 0)) fun v => by qrell

/-- **`8β_{m+1} ≤ β_m`.** -/
theorem hiB_ratio (m : Nat) : R.Le (R.ofQ (mq 8) * hiB (m + 1)) (hiB m) := by
  have hW : R.Le (R.ofQ 0) (R.pw hiE (m + 1)) := R.pw_nonneg hiE_nn _
  have h1 : R.Le (R.ofQ 0) (R.pw hiE (m + 1) * (R.ofQ (mq (672 * m + 1048)) * R.ofQ (invSucc 49))) :=
    R.mul_nonneg hW (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (invSucc_nonneg 49)))
  have h2 : R.Le (R.ofQ 0) (R.ofQ (mq (32 * (4 * m + 11))) * (R.pw hiE (m + 1) * (R.ofQ (invSucc 49) + -hiE))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg hW (R.sub_nonneg hiE_le))
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (ell_add_nn h1 h2) ?_)
  show R.Eqv _ (R.ofQ (mq (4 * (4 * m + 7))) * R.pw hiE (m + 1) +
    -(R.ofQ (mq 8) * (R.ofQ (mq (4 * (4 * (m + 1) + 7))) * (R.pw hiE (m + 1) * hiE))))
  exact RE.eqv [R.pw hiE (m + 1), hiE]
    (e1 := .add (.mul (.var 0) (.mul (.const (mq (672 * m + 1048))) (.const (invSucc 49))))
      (.mul (.const (mq (32 * (4 * m + 11)))) (.mul (.var 0) (.add (.const (invSucc 49)) (.neg (.var 1))))))
    (e2 := .add (.mul (.const (mq (4 * (4 * m + 7)))) (.var 0))
      (.neg (.mul (.const (mq 8)) (.mul (.const (mq (4 * (4 * (m + 1) + 7)))) (.mul (.var 0) (.var 1))))))
    fun v => by qrell

/-- Partial sums under a ratio-`1/8` majorant: `7‖Σ_{n≤M} fₙ‖ + β_M ≤ 8β₀`. -/
theorem hi_geo8 {f : Nat → Cx} {β : Nat → R} (hf : ∀ n, R.Le (norm (f n)) (β n))
    (hβ : ∀ n, R.Le (R.ofQ (mq 8) * β (n + 1)) (β n)) :
    ∀ M, R.Le (R.ofQ (mq 7) * norm (dsum f M) + β M) (R.ofQ (mq 8) * β 0)
  | 0 => R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (hf 0)) (R.le_refl _))
      (R.le_of_eqv (RE.eqv [β 0] (e1 := .add (.mul (.const (mq 7)) (.var 0)) (.var 0))
        (e2 := .mul (.const (mq 8)) (.var 0)) fun v => by qrell))
  | M + 1 => by
    have ih := hi_geo8 hf hβ M
    refine R.le_trans (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (hf (M + 1))))) (R.le_refl _)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm (dsum f M), β (M + 1)]
      (e1 := .add (.mul (.const (mq 7)) (.add (.var 0) (.var 1))) (.var 1))
      (e2 := .add (.mul (.const (mq 7)) (.var 0)) (.mul (.const (mq 8)) (.var 1))) fun v => by qrell)) ?_
    exact R.le_trans (R.add_le_add (R.le_refl _) (hβ M)) ih

/-- **The tail** `Σ_{m≥1}` (pairs) has norm `≤ 32e^{−4}`. -/
theorem hi_tail_bd {K j : Nat} (hf' : DBound (fun n => bzt hiF (n + 1)) K j) :
    R.Le (norm (dLim (fun n => bzt hiF (n + 1)) hf')) (R.ofQ (mq 32) * hiE) := by
  refine ap_dLim_le hf' fun M => ?_
  have g := hi_geo8 (f := fun n => bzt hiF (n + 1)) (β := hiB) hi_pair_bd hiB_ratio M
  have hb : R.Le (R.ofQ 0) (hiB M) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.pw_nonneg hiE_nn _)
  generalize norm (dsum (fun n => bzt hiF (n + 1)) M) = x at g ⊢
  generalize hiB M = b at g hb
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (ell_add_nn (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 6)) (R.sub_nonneg g))
    (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 6)) hb)) ?_)
  show R.Eqv _ (R.ofQ (mq 32) * hiE + -x)
  refine RE.eqv [x, b, hiE]
    (e1 := .add (.mul (.const (invSucc 6)) (.add (.mul (.const (mq 8)) (.mul (.const (mq (4 * (4 * 0 + 7)))) (.mul (.const 1) (.var 2))))
      (.neg (.add (.mul (.const (mq 7)) (.var 0)) (.var 1))))) (.mul (.const (invSucc 6)) (.var 1)))
    (e2 := .add (.mul (.const (mq 32)) (.var 2)) (.neg (.var 0))) fun v => by qrell

/-! ## `‖G(a)·M⁻¹‖ ≥ 1/3` and the inverse of `h` -/

/-- **`‖M⁻¹·G(πz₂)‖ ≥ 1/3`.** -/
theorem hi_G_ge : R.Le (R.ofQ (invSucc 2)) (norm (hiMi * hiG hiA)) := by
  refine R.le_of_le_of_eqv ?_ (norm_respects hiF_sum)
  have hf := zd_bzt hiF_dom
  have hf' := dbound_succ hf
  have hs := dLim_succ hf hf'
  have hT := hi_tail_bd hf'
  have h0 := hi_pair0_ge
  show R.Le _ (norm (dLim (bzt hiF) hf))
  generalize dLim (bzt hiF) hf = S at hs ⊢
  generalize dLim (fun n => bzt hiF (n + 1)) hf' = T at hs hT
  have hle : R.Le (R.ofQ 1) (norm S + norm T) :=
    R.le_trans h0 (R.le_of_eqv_of_le (norm_respects (ap_split_alg _ _ _ hs))
      (R.le_trans (norm_add_le _ _) (R.le_of_eqv (R.add_respects (R.eqv_refl _) (norm_neg _)))))
  have h4 : R.Le (R.ofQ 0) (R.ofQ (invSucc 74) + R.ofQ (invSucc 74)) :=
    ell_add_nn (R.ofQ_le (invSucc_nonneg 74)) (R.ofQ_le (invSucc_nonneg 74))
  have hsum := ell_add_nn (ell_add_nn (ell_add_nn (R.sub_nonneg hle) (R.sub_nonneg hT))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 32)) (R.sub_nonneg hiE_le))) h4
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv hsum ?_)
  exact RE.eqv [norm S, norm T, hiE]
    (e1 := .add (.add (.add (.add (.add (.var 0) (.var 1)) (.neg (.const 1))) (.add (.mul (.const (mq 32)) (.var 2)) (.neg (.var 1))))
      (.mul (.const (mq 32)) (.add (.const (invSucc 49)) (.neg (.var 2))))) (.add (.const (invSucc 74)) (.const (invSucc 74))))
    (e2 := .add (.var 0) (.neg (.const (invSucc 2)))) fun v => by qrell

/-- `M⁻¹·G(πz₂)` is apart from `0`. -/
def hiG_apart : Apart0 (hiMi * hiG hiA) := ⟨2, hi_G_ge⟩

/-- **An inverse of `G(πz₂)`.** -/
def hiG_inv : Inv4 (hiG hiA) := (Inv4.ofApart hiG_apart).right

theorem hi_pi_ge : R.Le (R.ofQ (invSucc 0)) (norm (ofR R.pi * ofR (R.ofQ (invSucc 1)))) := by
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects
    (R.abs_of_nonneg (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) ap_pi3))
    (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1)))))))
  refine R.le_trans ?_ (R.mul_le_mul_nonneg ap_pi3 (R.ofQ_le (invSucc_nonneg 1)))
  exact R.le_trans (R.ofQ_le (by unfold Q.Le invSucc mq ofInt; decide))
    (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 3 * invSucc 1)) (e2 := .mul (.const (mq 3)) (.const (invSucc 1)))
      fun v => by qrell))

/-- **An inverse of `h = H(z₂)`** (`θ₁(πz₂)·h = (π/2)·G(πz₂)`, cancel `θ₁(πz₂)`; no inverse of `θ₁` is needed). -/
def id4h_inv : Inv4 id4h :=
  (((Inv4.ofApart ⟨0, hi_pi_ge⟩).mul hiG_inv).congr (eqv_symm hi_link)).right

/-- `h·h⁻¹ = 1`, in the form `ell_ID0`/`ell_ORB` take it. -/
theorem id4h_inv_spec : Eqv (id4h * id4h_inv.v) c1 := id4h_inv.spec

end Cx

end TDLean.Constructive
