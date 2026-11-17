/-
  TDLean.Constructive.CxPsiResA -- **W895: the rectangle values of `e^{cz}K²`, `e^{cz}K³` and `e^{cz}K⁴K_a`**
  (Move 10, digamma identity, stage C, part 1).

  `K = kern 0 0 (E₀+1)` (`= 1/z` on the boundary), `K_a = kern 0 p (E₀+1)` (`= 1/(z − a)`, `a = i p`), on a rectangle `r`
  containing `0` and `a` with margin `1/(E₀+1)`:
  * `Cx.pa_exp1`, `Cx.pa_exp2`: `e^{w} = 1 + w S₁(w) = 1 + w(1 + w S₂(w))`, `S₁, S₂` entire (`Cx.paS1Ent`, `Cx.paS2Ent`);
  * **`Cx.pa_cifE`**: `∮ e^{cz} K_a = 2πi e^{ca}` (from `Cx.rect_cif`);
  * **`Cx.pa_res2`**: `∮ e^{cz} K² = 2πi c` and **`Cx.pa_res3`**: `∮ e^{cz} K³ = 2πi c²/2` (as `resid4`);
  * `Cx.pa_pf_alg`: on the boundary (`zK = 1`, `(z − a)K_a = 1`, `ab = 1`)
    `e^{cz}K⁴K_a = b⁴(e^{cz}K_a − e^{cz}K − a e^{cz}K² − a² e^{cz}K³ − a³ e^{cz}K⁴)`;
  * **`Cx.pa_resA`**: `∮ e^{cz}K⁴K_a = b⁴·2πi(e^{ca} − 1 − a c − a²c²/2 − a³c³/6)` (`Cx.paVA`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxResid4

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `e^{w} = 1 + w S₁(w) = 1 + w(1 + w S₂(w))` -/

/-- `S₁(w) = Σ wⁿ/(n+1)!`. -/
abbrev paS1c : Nat → Cx := rstl ecoef

theorem paS1_exp : ExpCoeffs paS1c 1 := expC_rstl ecoef_exp

def paS1 (w : Cx) : Cx := psum paS1c 1 paS1_exp w

def paS1Ent : Ent paS1 (psum (dCoeffs paS1c) 1 (dCoeffs_exp paS1_exp)) := psumEnt paS1_exp

/-- `S₂(w) = Σ wⁿ/(n+2)!`. -/
abbrev paS2c : Nat → Cx := rstl (rstl ecoef)

theorem paS2_exp : ExpCoeffs paS2c 1 := expC_rstl (expC_rstl ecoef_exp)

def paS2 (w : Cx) : Cx := psum paS2c 1 paS2_exp w

def paS2Ent : Ent paS2 (psum (dCoeffs paS2c) 1 (dCoeffs_exp paS2_exp)) := psumEnt paS2_exp

theorem pa_exp1 (w : Cx) : Eqv (exp w) (ecoef 0 + w * paS1 w) := by
  refine eqv_trans (exp_eqv_expS w) (eqv_trans (rs_head ecoef_exp w) (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) ?_)))
  exact psum_coeff _ _ (fun _ => eqv_refl _) w

theorem pa_exp2 (w : Cx) : Eqv (exp w) (ecoef 0 + w * (ecoef 1 + w * paS2 w)) := by
  refine eqv_trans (exp_eqv_expS w) (eqv_trans (rs_head ecoef_exp w) (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (eqv_trans (rs_head (expC_rstl ecoef_exp) w) (add_respects (eqv_refl _)
      (mul_respects (eqv_refl _) ?_))))))
  exact psum_coeff _ _ (fun _ => eqv_refl _) w

theorem paS1_zero : Eqv (paS1 (ofR (R.ofQ 0))) (paS1c 0) := psum_at_zero paS1_exp

theorem paS2_zero : Eqv (paS2 (ofR (R.ofQ 0))) (paS2c 0) := psum_at_zero paS2_exp

/-! ## `e^{cz}` as an entire function -/

/-- `e^{cz}`, in the series form. -/
abbrev paE (c : Cx) (z : Cx) : Cx := expS (c * z + ofR (R.ofQ 0))

def paEEnt (c : Cx) {Bc : Nat} (hc : R.Le (norm c) (R.ofQ (mq Bc))) :
    Ent (paE c) (fun z => psum (dCoeffs ecoef) 1 (dCoeffs_exp ecoef_exp) (c * z + ofR (R.ofQ 0)) * c) :=
  (psumEnt ecoef_exp).affine c (ofR (R.ofQ 0)) hc norm_ofR0

theorem pa_cz0 (c z : Cx) : Eqv (c * z) (c * z + ofR (R.ofQ 0)) :=
  CE.eqv [c, z] (e1 := .mul (.var 0) (.var 1)) (e2 := .add (.mul (.var 0) (.var 1)) (.const 0))
    (fun v => by cering) (fun v => by cering)

theorem paE_eqv (c z : Cx) : Eqv (exp (c * z)) (paE c z) :=
  eqv_trans (exp_respects (pa_cz0 c z)) (exp_eqv_expS _)

theorem pa_e00 (c : Cx) : Eqv (exp (c * ctr 0 0)) (ofR (R.ofQ 1)) :=
  eqv_trans (exp_respects (CE.eqv [c] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) (fun v => by cering)
    (fun v => by cering))) exp_zero

/-! ## Boxes around `(0, p)` -/

theorem pa_box {r : Rct} {M C : Nat} (hM : r.Bd M) {py : Q} (hpy : Q.Le (Q.abs py) (mq C)) {z : Cx} (hz : r.In z) :
    PBox 0 py (rxBB M + C) z := by
  have hb := rxin_box hM hz
  refine ⟨R.le_trans hb.1 (R.ofQ_le (mq_le_of (Nat.le_add_right _ _))), ?_⟩
  have e : R.Eqv (z.im + -R.ofQ py) ((z.im + -R.ofQ 0) + -R.ofQ py) :=
    RE.eqv [z.im] (e1 := .add (.var 0) (.neg (.const py)))
      (e2 := .add (.add (.var 0) (.neg (.const 0))) (.neg (.const py))) fun v => by qrc
  exact R.le_trans (R.le_of_eqv (R.abs_respects e)) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hb.2
    (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.abs_ofQ_le hpy))) (R.le_of_eqv (mq_add _ _))))

theorem pa_q0 : Q.Le (Q.abs 0) (mq 0) := by decide

/-! ## The residues -/

section Res
variable {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {E0 : Nat}
  (hx1 : Q.Lt r.x1 (0 + -invSucc E0)) (hx2 : Q.Lt (0 + invSucc E0) r.x2)

include hM hM1 hx1 hx2 in
/-- **`∮ e^{cz} K_a = 2πi e^{ca}`**, `a = (0, p)` inside `r`. -/
theorem pa_cifE (c : Cx) {Bc : Nat} (hc : R.Le (norm c) (R.ofQ (mq Bc))) {py : Q} {C : Nat}
    (hpy : Q.Le (Q.abs py) (mq C)) (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2)
    {ω : Nat → Nat} (hU : UCS r.In (fun z => exp (c * z) * kern 0 py (E0 + 1) z) ω) :
    Eqv (rint (fun z => exp (c * z) * kern 0 py (E0 + 1) z) r hU hM) (c2pi * exp (c * ctr 0 py)) := by
  have hF := (paEEnt c hc).holo hM
  have uK : UCS r.In (kern 0 py (E0 + 1)) _ := (kern_ucs 0 py (E0 + 1) (rxBB M + C)).mono fun z hz => pa_box hM hpy hz
  have uFK := ucs_mul hF.uF uK (fun z hz => hF.bF z hz) (fun z hz => kern_bd_box (pa_box hM hpy hz))
  have cif := rect_cif (F := paE c) (fun e => hF.eF e) hF.uF hF.der (fun z hz => hF.bF z hz)
    (fun z hz => hF.bF' z hz) hM1 (px := 0) (py := py) (C := C)
    (Q.le_trans pa_q0 (mq_le_of (Nat.zero_le C))) hpy r (fun z hz => hz) hM (fun z hz => pa_box hM hpy hz)
    hx1 hx2 hy1 hy2 uFK
  refine eqv_trans (rint_congr _ uFK hM hM fun z _ => mul_respects (paE_eqv c z) (eqv_refl _)) (eqv_trans cif ?_)
  exact mul_respects (eqv_refl _) (eqv_symm (paE_eqv c _))

variable (hy1 : Q.Lt r.y1 (0 + -invSucc E0)) (hy2 : Q.Lt (0 + invSucc E0) r.y2)

theorem pa_zK {E0 : Nat} {z : Cx} (h : Far 0 0 E0 z) : Eqv (z * rxKK E0 z) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_respects (eqv_symm (wsub0 z)) (eqv_refl _)) (kern_mul (far_dsq (Nat.le_refl E0) h))

theorem pa2_alg (z K c S : Cx) (hX : Eqv (z * K) (ofR (R.ofQ 1))) :
    Eqv ((ecoef 0 + (c * z) * S) * (K * K)) (K * K + c * (S * K)) := by
  refine eqv_trans (CE.eqv [z, K, c, S]
    (e1 := .mul (.add (.const 1) (.mul (.mul (.var 2) (.var 0)) (.var 3))) (.mul (.var 1) (.var 1)))
    (e2 := .add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.mul (.var 3) (.mul (.mul (.var 0) (.var 1)) (.var 1)))))
    (fun v => by cering) (fun v => by cering)) ?_
  refine add_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (eqv_trans (mul_respects hX (eqv_refl _)) ?_)))
  exact CE.eqv [K] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

theorem pa3_alg (z K c e1 S : Cx) (hX : Eqv (z * K) (ofR (R.ofQ 1))) :
    Eqv ((ecoef 0 + (c * z) * (e1 + (c * z) * S)) * (K * K * K))
      (K * K * K + (c * e1) * (K * K) + (c * c) * (S * K)) := by
  refine eqv_trans (CE.eqv [z, K, c, e1, S]
    (e1 := .mul (.add (.const 1) (.mul (.mul (.var 2) (.var 0)) (.add (.var 3) (.mul (.mul (.var 2) (.var 0)) (.var 4)))))
      (.mul (.mul (.var 1) (.var 1)) (.var 1)))
    (e2 := .add (.add (.mul (.mul (.var 1) (.var 1)) (.var 1))
      (.mul (.mul (.var 2) (.var 3)) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 1)))))
      (.mul (.mul (.var 2) (.var 2)) (.mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.var 4) (.var 1)))))
    (fun v => by cering) (fun v => by cering)) ?_
  have o1 : ∀ A : Cx, Eqv ((z * K) * A) A := fun A => eqv_trans (mul_respects hX (eqv_refl _))
    (CE.eqv [A] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering))
  have o2 : ∀ A : Cx, Eqv ((z * K) * (z * K) * A) A := fun A => eqv_trans (mul_respects (mul_respects hX hX) (eqv_refl _))
    (CE.eqv [A] (e1 := .mul (.mul (.const 1) (.const 1)) (.var 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering))
  exact add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (o1 _))) (mul_respects (eqv_refl _) (o2 _))

/-- `S₁(c z)` as an entire function of `z`. -/
abbrev paF1 (c : Cx) (z : Cx) : Cx := paS1 (c * z + ofR (R.ofQ 0))

/-- `S₂(c z)` as an entire function of `z`. -/
abbrev paF2 (c : Cx) (z : Cx) : Cx := paS2 (c * z + ofR (R.ofQ 0))

theorem pa_ctr0 (c : Cx) : Eqv (c * ctr 0 0 + ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  CE.eqv [c] (e1 := .add (.mul (.var 0) (.const 0)) (.const 0)) (e2 := .const 0) (fun v => by cering)
    (fun v => by cering)

include hM hM1 hx1 hx2 hy1 hy2 in
/-- **`∮ e^{cz} K² = 2πi c`** (`S₁(0) = 1`). -/
theorem pa_res2 (c : Cx) {Bc : Nat} (hc : R.Le (norm c) (R.ofQ (mq Bc))) {ω : Nat → Nat}
    (hU : UCS r.In (fun z => exp (c * z) * (rxKK E0 z * rxKK E0 z)) ω) :
    Eqv (rint (fun z => exp (c * z) * (rxKK E0 z * rxKK E0 z)) r hU hM) (c2pi * (c * paS1c 0)) := by
  have hF := (paS1Ent.affine c (ofR (R.ofQ 0)) hc norm_ofR0).holo hM
  have uK : UCS r.In (rxKK E0) _ := (kern_ucs 0 0 (E0 + 1) (rxBB M)).mono fun z hz => rxin_box hM hz
  have bK : ∀ z, r.In z → R.Le (norm (rxKK E0 z)) (R.ofQ (mq (rxBK E0 (rxBB M)))) := fun z hz => rxK_bd (rxin_box hM hz)
  have uK2 := ucs_mul uK uK bK bK
  have uFK := ucs_mul hF.uF uK (fun z hz => hF.bF z hz) bK
  have uA := ucs_add uK2 (ucs_cmulC c uFK)
  have pt : ∀ z, Far 0 0 E0 z →
      Eqv (exp (c * z) * (rxKK E0 z * rxKK E0 z)) (rxKK E0 z * rxKK E0 z + c * (paF1 c z * rxKK E0 z)) := by
    intro z hz
    refine eqv_trans (mul_respects (pa_exp1 (c * z)) (eqv_refl _)) (eqv_trans (pa2_alg _ _ _ _ (pa_zK hz)) ?_)
    exact add_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (paS1Ent.eF (pa_cz0 c z)) (eqv_refl _)))
  refine eqv_trans (rint_congr_bd _ uA hM hM ?_ ?_) ?_
  · intro y t hy
    rcases hy with rfl | rfl
    · exact pt _ (Or.inr (far_re_le (R.ofQ_le (Q.le_of_lt hy1))))
    · exact pt _ (Or.inr (far_re_ge (R.ofQ_le (Q.le_of_lt hy2))))
  · intro x t hx
    rcases hx with rfl | rfl
    · exact pt _ (Or.inl (far_re_le (R.ofQ_le (Q.le_of_lt hx1))))
    · exact pt _ (Or.inl (far_re_ge (R.ofQ_le (Q.le_of_lt hx2))))
  have s1 := rint_add uK2 (ucs_cmulC c uFK) uA hM
  have m1 := rint_cmul c uFK (ucs_cmulC c uFK) hM
  have k2 := rint_K2 hM hM1 hx1 hx2 hy1 hy2 uK2
  have cif := rect_cif (F := paF1 c) (fun e => hF.eF e) hF.uF hF.der (fun z hz => hF.bF z hz) (fun z hz => hF.bF' z hz) hM1
    (px := 0) (py := 0) (C := 0) (by decide) (by decide) r (fun z hz => hz) hM (fun z hz => rxin_box hM hz) hx1 hx2 hy1 hy2 uFK
  have e0 : Eqv (paF1 c (ctr 0 0)) (paS1c 0) := eqv_trans (paS1Ent.eF (pa_ctr0 c)) paS1_zero
  refine eqv_trans s1 (eqv_trans (add_respects k2 (eqv_trans m1 (mul_respects (eqv_refl _)
    (eqv_trans cif (mul_respects (eqv_refl _) e0))))) ?_)
  exact CE.eqv [c, c2pi, paS1c 0] (e1 := .add (.const 0) (.mul (.var 0) (.mul (.var 1) (.var 2))))
    (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) (fun v => by cering) (fun v => by cering)

include hM hM1 hx1 hx2 hy1 hy2 in
/-- **`∮ e^{cz} K³ = 2πi c²/2`** (`S₂(0) = 1/2`). -/
theorem pa_res3 (c : Cx) {Bc : Nat} (hc : R.Le (norm c) (R.ofQ (mq Bc))) {ω : Nat → Nat}
    (hU : UCS r.In (fun z => exp (c * z) * (rxKK E0 z * rxKK E0 z * rxKK E0 z)) ω) :
    Eqv (rint (fun z => exp (c * z) * (rxKK E0 z * rxKK E0 z * rxKK E0 z)) r hU hM) (c2pi * (c * c * paS2c 0)) := by
  have hF := (paS2Ent.affine c (ofR (R.ofQ 0)) hc norm_ofR0).holo hM
  have uK : UCS r.In (rxKK E0) _ := (kern_ucs 0 0 (E0 + 1) (rxBB M)).mono fun z hz => rxin_box hM hz
  have bK : ∀ z, r.In z → R.Le (norm (rxKK E0 z)) (R.ofQ (mq (rxBK E0 (rxBB M)))) := fun z hz => rxK_bd (rxin_box hM hz)
  have uK2 := ucs_mul uK uK bK bK
  have uK3 := ucs_mul uK2 uK (fun z hz => bd_mul (bK z hz) (bK z hz)) bK
  have uFK := ucs_mul hF.uF uK (fun z hz => hF.bF z hz) bK
  have uA := ucs_add (ucs_add uK3 (ucs_cmulC (c * ecoef 1) uK2)) (ucs_cmulC (c * c) uFK)
  have pt : ∀ z, Far 0 0 E0 z →
      Eqv (exp (c * z) * (rxKK E0 z * rxKK E0 z * rxKK E0 z))
        (rxKK E0 z * rxKK E0 z * rxKK E0 z + (c * ecoef 1) * (rxKK E0 z * rxKK E0 z) + (c * c) * (paF2 c z * rxKK E0 z)) := by
    intro z hz
    refine eqv_trans (mul_respects (pa_exp2 (c * z)) (eqv_refl _)) (eqv_trans (pa3_alg _ _ _ _ _ (pa_zK hz)) ?_)
    exact add_respects (eqv_refl _) (mul_respects (eqv_refl _) (mul_respects (paS2Ent.eF (pa_cz0 c z)) (eqv_refl _)))
  refine eqv_trans (rint_congr_bd _ uA hM hM ?_ ?_) ?_
  · intro y t hy
    rcases hy with rfl | rfl
    · exact pt _ (Or.inr (far_re_le (R.ofQ_le (Q.le_of_lt hy1))))
    · exact pt _ (Or.inr (far_re_ge (R.ofQ_le (Q.le_of_lt hy2))))
  · intro x t hx
    rcases hx with rfl | rfl
    · exact pt _ (Or.inl (far_re_le (R.ofQ_le (Q.le_of_lt hx1))))
    · exact pt _ (Or.inl (far_re_ge (R.ofQ_le (Q.le_of_lt hx2))))
  have s1 := rint_add (ucs_add uK3 (ucs_cmulC (c * ecoef 1) uK2)) (ucs_cmulC (c * c) uFK) uA hM
  have s2 := rint_add uK3 (ucs_cmulC (c * ecoef 1) uK2) (ucs_add uK3 (ucs_cmulC (c * ecoef 1) uK2)) hM
  have m2 := rint_cmul (c * ecoef 1) uK2 (ucs_cmulC (c * ecoef 1) uK2) hM
  have m1 := rint_cmul (c * c) uFK (ucs_cmulC (c * c) uFK) hM
  have k3 := rint_K3 hM hM1 hx1 hx2 hy1 hy2 uK3
  have k2 := rint_K2 hM hM1 hx1 hx2 hy1 hy2 uK2
  have cif := rect_cif (F := paF2 c) (fun e => hF.eF e) hF.uF hF.der (fun z hz => hF.bF z hz) (fun z hz => hF.bF' z hz) hM1
    (px := 0) (py := 0) (C := 0) (by decide) (by decide) r (fun z hz => hz) hM (fun z hz => rxin_box hM hz) hx1 hx2 hy1 hy2 uFK
  have e0 : Eqv (paF2 c (ctr 0 0)) (paS2c 0) := eqv_trans (paS2Ent.eF (pa_ctr0 c)) paS2_zero
  refine eqv_trans s1 (eqv_trans (add_respects (eqv_trans s2 (add_respects k3 (eqv_trans m2 (mul_respects (eqv_refl _) k2))))
    (eqv_trans m1 (mul_respects (eqv_refl _) (eqv_trans cif (mul_respects (eqv_refl _) e0))))) ?_)
  exact CE.eqv [c, ecoef 1, c2pi, paS2c 0] (e1 := .add (.add (.const 0) (.mul (.mul (.var 0) (.var 1)) (.const 0)))
      (.mul (.mul (.var 0) (.var 0)) (.mul (.var 2) (.var 3))))
    (e2 := .mul (.var 2) (.mul (.mul (.var 0) (.var 0)) (.var 3))) (fun v => by cering) (fun v => by cering)

/-! ## Partial fractions and the value of `∮ e^{cz} K⁴ K_a` -/

/-- `K_a − K = a K K_a` where `zK = 1`, `(z − a)K_a = 1`. -/
theorem pa_D (z a K Ka : Cx) (hX : Eqv (z * K) (ofR (R.ofQ 1))) (hY : Eqv ((z + -a) * Ka) (ofR (R.ofQ 1))) :
    Eqv (Ka + -K) (a * K * Ka) := by
  have e : Eqv (Ka + -K) (Ka * (z * K) + -(K * ((z + -a) * Ka))) := by
    refine eqv_trans ?_ (add_respects (mul_respects (eqv_refl _) (eqv_symm hX))
      (neg_respects (mul_respects (eqv_refl _) (eqv_symm hY))))
    exact CE.eqv [Ka, K] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .add (.mul (.var 0) (.const 1)) (.neg (.mul (.var 1) (.const 1)))) (fun v => by cering) (fun v => by cering)
  refine eqv_trans e ?_
  exact CE.eqv [z, a, K, Ka] (e1 := .add (.mul (.var 3) (.mul (.var 0) (.var 2)))
      (.neg (.mul (.var 2) (.mul (.add (.var 0) (.neg (.var 1))) (.var 3)))))
    (e2 := .mul (.mul (.var 1) (.var 2)) (.var 3)) (fun v => by cering) (fun v => by cering)

/-- The telescoped form in `u = aK`. -/
theorem pa_tel (u K Ka : Cx) (hD : Eqv (Ka + -K) (u * Ka)) :
    Eqv (u * u * u * u * Ka) (Ka + -K + -(K * u) + -(K * (u * u)) + -(K * (u * u * u))) := by
  have e : Eqv (Ka + -K + -(K * u) + -(K * (u * u)) + -(K * (u * u * u)))
      ((Ka + -K + -(u * Ka)) * (ofR (R.ofQ 1) + u + u * u + u * u * u) + u * u * u * u * Ka) :=
    CE.eqv [u, K, Ka]
      (e1 := .add (.add (.add (.add (.var 2) (.neg (.var 1))) (.neg (.mul (.var 1) (.var 0))))
        (.neg (.mul (.var 1) (.mul (.var 0) (.var 0))))) (.neg (.mul (.var 1) (.mul (.mul (.var 0) (.var 0)) (.var 0)))))
      (e2 := .add (.mul (.add (.add (.var 2) (.neg (.var 1))) (.neg (.mul (.var 0) (.var 2))))
          (.add (.add (.add (.const 1) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.var 0) (.var 0)) (.var 0))))
        (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 2)))
      (fun v => by cering) (fun v => by cering)
  have z0 : Eqv (Ka + -K + -(u * Ka)) (ofR (R.ofQ 0)) :=
    eqv_trans (add_respects hD (eqv_refl _)) (add_neg _)
  refine eqv_symm (eqv_trans e (eqv_trans (add_respects (mul_respects z0 (eqv_refl _)) (eqv_refl _)) ?_))
  exact CE.eqv [ofR (R.ofQ 1) + u + u * u + u * u * u, u * u * u * u * Ka] (e1 := .add (.mul (.const 0) (.var 0)) (.var 1))
    (e2 := .var 1) (fun v => by cering) (fun v => by cering)

theorem pa_pow4 (a b : Cx) (hW : Eqv (a * b) (ofR (R.ofQ 1))) :
    Eqv ((a * a * a * a) * (b * b * b * b)) (ofR (R.ofQ 1)) := by
  refine eqv_trans (CE.eqv [a, b] (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0))
      (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1)))
    (e2 := .mul (.mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.var 0) (.var 1)))
      (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (mul_respects (mul_respects (mul_respects hW hW) hW) hW) ?_
  exact CE.eqv [] (e1 := .mul (.mul (.mul (.const 1) (.const 1)) (.const 1)) (.const 1)) (e2 := .const 1)
    (fun v => by simp only [CE.ri, RE.ev]; decide) (fun v => by simp only [CE.ri, RE.ev]; decide)

theorem pa_u1 (a K : Cx) : Eqv (K * (a * K)) (a * (K * K)) :=
  CE.eqv [a, K] (e1 := .mul (.var 1) (.mul (.var 0) (.var 1))) (e2 := .mul (.var 0) (.mul (.var 1) (.var 1)))
    (fun v => by cering) (fun v => by cering)

theorem pa_u2 (a K : Cx) : Eqv (K * ((a * K) * (a * K))) ((a * a) * (K * K * K)) :=
  CE.eqv [a, K] (e1 := .mul (.var 1) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.mul (.var 1) (.var 1)) (.var 1))) (fun v => by cering) (fun v => by cering)

theorem pa_u3 (a K : Cx) : Eqv (K * ((a * K) * (a * K) * (a * K))) ((a * a * a) * (K * K * K * K)) :=
  CE.eqv [a, K] (e1 := .mul (.var 1) (.mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.var 0) (.var 1))))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1)))
    (fun v => by cering) (fun v => by cering)

theorem pa_u4 (a K : Cx) : Eqv ((a * K) * (a * K) * (a * K) * (a * K)) ((a * a * a * a) * (K * K * K * K)) :=
  CE.eqv [a, K] (e1 := .mul (.mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.var 0) (.var 1)))
      (.mul (.var 0) (.var 1)))
    (e2 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.mul (.mul (.mul (.var 1) (.var 1)) (.var 1)) (.var 1)))
    (fun v => by cering) (fun v => by cering)

/-- **Partial fractions on the boundary**: `E K⁴K_a = b⁴(E K_a − E K − a E K² − a² E K³ − a³ E K⁴)`. -/
theorem pa_pf_alg (z a b K Ka E : Cx) (hX : Eqv (z * K) (ofR (R.ofQ 1))) (hY : Eqv ((z + -a) * Ka) (ofR (R.ofQ 1)))
    (hW : Eqv (a * b) (ofR (R.ofQ 1))) :
    Eqv (E * (K * K * K * K * Ka))
      (b * b * b * b * (E * Ka + ofR (R.ofQ (-mq 1)) * (E * K) + -a * (E * (K * K)) + -(a * a) * (E * (K * K * K)) +
        -(a * a * a) * (E * (K * K * K * K)))) := by
  have hT := pa_tel (a * K) K Ka (pa_D z a K Ka hX hY)
  have h4 : Eqv ((a * a * a * a) * (K * K * K * K * Ka)) ((a * K) * (a * K) * (a * K) * (a * K) * Ka) :=
    eqv_trans (CE.eqv [a * a * a * a, K * K * K * K, Ka] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (fun v => by cering) (fun v => by cering))
      (mul_respects (eqv_symm (pa_u4 a K)) (eqv_refl _))
  have hS : Eqv ((a * a * a * a) * (K * K * K * K * Ka))
      (Ka + -K + -(a * (K * K)) + -((a * a) * (K * K * K)) + -((a * a * a) * (K * K * K * K))) :=
    eqv_trans h4 (eqv_trans hT (add_respects (add_respects (add_respects (eqv_refl _) (neg_respects (pa_u1 a K)))
      (neg_respects (pa_u2 a K))) (neg_respects (pa_u3 a K))))
  have hB : Eqv (E * (K * K * K * K * Ka)) (b * b * b * b * (E * ((a * a * a * a) * (K * K * K * K * Ka)))) := by
    refine eqv_trans (CE.eqv [E * (K * K * K * K * Ka)] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
      (fun v => by cering) (fun v => by cering)) (eqv_trans (mul_respects (eqv_symm (pa_pow4 a b hW)) (eqv_refl _)) ?_)
    exact CE.eqv [a * a * a * a, b * b * b * b, E, K * K * K * K * Ka]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.var 1) (.mul (.var 2) (.mul (.var 0) (.var 3)))) (fun v => by cering) (fun v => by cering)
  refine eqv_trans hB (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) hS) ?_))
  exact CE.eqv [E, Ka, K, a, a * a, a * a * a, K * K, K * K * K, K * K * K * K]
    (e1 := .mul (.var 0) (.add (.add (.add (.add (.var 1) (.neg (.var 2))) (.neg (.mul (.var 3) (.var 6))))
      (.neg (.mul (.var 4) (.var 7)))) (.neg (.mul (.var 5) (.var 8)))))
    (e2 := .add (.add (.add (.add (.mul (.var 0) (.var 1)) (.mul (.const (-mq 1)) (.mul (.var 0) (.var 2))))
      (.mul (.neg (.var 3)) (.mul (.var 0) (.var 6)))) (.mul (.neg (.var 4)) (.mul (.var 0) (.var 7))))
      (.mul (.neg (.var 5)) (.mul (.var 0) (.var 8)))) (fun v => by cering) (fun v => by cering)

/-- **The value** `b⁴·2πi(e^{ca} − 1 − a c S₁(0) − a²c² S₂(0) − a³c³ S₃(0))`. -/
abbrev paVA (c a b : Cx) : Cx :=
  b * b * b * b * (c2pi * exp (c * a) + ofR (R.ofQ (-mq 1)) * c2pi + -a * (c2pi * (c * paS1c 0)) +
    -(a * a) * (c2pi * (c * c * paS2c 0)) + -(a * a * a) * (c2pi * (c * c * c * rsS3c 0)))

theorem pa_fin_alg (a b R1 R0 R2 R3 R4 V1 V2 V3 V4 : Cx) (h1 : Eqv R1 V1) (h0 : Eqv R0 (c2pi * ofR (R.ofQ 1)))
    (h2 : Eqv R2 V2) (h3 : Eqv R3 V3) (h4 : Eqv R4 V4) :
    Eqv (b * b * b * b * (R1 + ofR (R.ofQ (-mq 1)) * R0 + -a * R2 + -(a * a) * R3 + -(a * a * a) * R4))
      (b * b * b * b * (V1 + ofR (R.ofQ (-mq 1)) * c2pi + -a * V2 + -(a * a) * V3 + -(a * a * a) * V4)) := by
  refine mul_respects (eqv_refl _) (add_respects (add_respects (add_respects (add_respects h1
    (mul_respects (eqv_refl _) (eqv_trans h0 ?_))) (mul_respects (eqv_refl _) h2)) (mul_respects (eqv_refl _) h3))
    (mul_respects (eqv_refl _) h4))
  exact CE.eqv [c2pi] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

include hM hM1 hx1 hx2 hy1 hy2 in
/-- **`∮ e^{cz}K⁴K_a = b⁴·2πi(e^{ca} − 1 − ac − a²c²/2 − a³c³/6)`**, `a = (0, p)`, `ab = 1`. -/
theorem pa_resA (c : Cx) {Bc : Nat} (hc : R.Le (norm c) (R.ofQ (mq Bc))) {py : Q} {C : Nat}
    (hpy : Q.Le (Q.abs py) (mq C)) (hy1a : Q.Lt r.y1 (py + -invSucc E0)) (hy2a : Q.Lt (py + invSucc E0) r.y2)
    (b : Cx) (hab : Eqv (ctr 0 py * b) (ofR (R.ofQ 1))) {ω : Nat → Nat}
    (hU : UCS r.In (fun z => exp (c * z) * (rxKK E0 z * rxKK E0 z * rxKK E0 z * rxKK E0 z * kern 0 py (E0 + 1) z)) ω) :
    Eqv (rint (fun z => exp (c * z) * (rxKK E0 z * rxKK E0 z * rxKK E0 z * rxKK E0 z * kern 0 py (E0 + 1) z)) r hU hM)
      (paVA c (ctr 0 py) b) := by
  have hE := (paEEnt c hc).holo hM
  have uE : UCS r.In (fun z => exp (c * z)) _ := rxucs_congr hE.uF (fun z => eqv_symm (paE_eqv c z))
  have bE : ∀ z, r.In z → R.Le (norm (exp (c * z))) (R.ofQ (mq hE.B)) := fun z hz =>
    R.le_of_eqv_of_le (norm_respects (paE_eqv c z)) (hE.bF z hz)
  have uK : UCS r.In (rxKK E0) _ := (kern_ucs 0 0 (E0 + 1) (rxBB M)).mono fun z hz => rxin_box hM hz
  have bK : ∀ z, r.In z → R.Le (norm (rxKK E0 z)) (R.ofQ (mq (rxBK E0 (rxBB M)))) := fun z hz => rxK_bd (rxin_box hM hz)
  have uKa : UCS r.In (kern 0 py (E0 + 1)) _ := (kern_ucs 0 py (E0 + 1) (rxBB M + C)).mono fun z hz => pa_box hM hpy hz
  have bKa : ∀ z, r.In z → R.Le (norm (kern 0 py (E0 + 1) z)) (R.ofQ (mq (2 * (rxBB M + C) * ((E0 + 1) * (E0 + 1))))) :=
    fun z hz => kern_bd_box (pa_box hM hpy hz)
  have uK2 := ucs_mul uK uK bK bK
  have bK2 : ∀ z, r.In z → _ := fun z hz => bd_mul (bK z hz) (bK z hz)
  have uK3 := ucs_mul uK2 uK bK2 bK
  have bK3 : ∀ z, r.In z → _ := fun z hz => bd_mul (bK2 z hz) (bK z hz)
  have uK4 := ucs_mul uK3 uK bK3 bK
  have bK4 : ∀ z, r.In z → _ := fun z hz => bd_mul (bK3 z hz) (bK z hz)
  have u1 := ucs_mul uE uKa bE bKa
  have u0 := ucs_mul uE uK bE bK
  have u2 := ucs_mul uE uK2 bE bK2
  have u3 := ucs_mul uE uK3 bE bK3
  have u4 := ucs_mul uE uK4 bE bK4
  have uA1 := ucs_add u1 (ucs_cmulC (ofR (R.ofQ (-mq 1))) u0)
  have uA2 := ucs_add uA1 (ucs_cmulC (-ctr 0 py) u2)
  have uA3 := ucs_add uA2 (ucs_cmulC (-(ctr 0 py * ctr 0 py)) u3)
  have uA4 := ucs_add uA3 (ucs_cmulC (-(ctr 0 py * ctr 0 py * ctr 0 py)) u4)
  have uB := ucs_cmulC (b * b * b * b) uA4
  have pt : ∀ z, Far 0 0 E0 z → Far 0 py E0 z →
      Eqv (exp (c * z) * (rxKK E0 z * rxKK E0 z * rxKK E0 z * rxKK E0 z * kern 0 py (E0 + 1) z))
        (b * b * b * b * (exp (c * z) * kern 0 py (E0 + 1) z + ofR (R.ofQ (-mq 1)) * (exp (c * z) * rxKK E0 z) +
          -ctr 0 py * (exp (c * z) * (rxKK E0 z * rxKK E0 z)) +
          -(ctr 0 py * ctr 0 py) * (exp (c * z) * (rxKK E0 z * rxKK E0 z * rxKK E0 z)) +
          -(ctr 0 py * ctr 0 py * ctr 0 py) * (exp (c * z) * (rxKK E0 z * rxKK E0 z * rxKK E0 z * rxKK E0 z)))) :=
    fun z h0 ha => pa_pf_alg z (ctr 0 py) b _ _ _ (pa_zK h0) (kern_mul (far_dsq (Nat.le_refl E0) ha)) hab
  refine eqv_trans (rint_congr_bd _ uB hM hM ?_ ?_) ?_
  · intro y t hy
    rcases hy with rfl | rfl
    · exact pt _ (Or.inr (far_re_le (R.ofQ_le (Q.le_of_lt hy1)))) (Or.inr (far_re_le (R.ofQ_le (Q.le_of_lt hy1a))))
    · exact pt _ (Or.inr (far_re_ge (R.ofQ_le (Q.le_of_lt hy2)))) (Or.inr (far_re_ge (R.ofQ_le (Q.le_of_lt hy2a))))
  · intro x t hx
    rcases hx with rfl | rfl
    · exact pt _ (Or.inl (far_re_le (R.ofQ_le (Q.le_of_lt hx1)))) (Or.inl (far_re_le (R.ofQ_le (Q.le_of_lt hx1))))
    · exact pt _ (Or.inl (far_re_ge (R.ofQ_le (Q.le_of_lt hx2)))) (Or.inl (far_re_ge (R.ofQ_le (Q.le_of_lt hx2))))
  have mB := rint_cmul (b * b * b * b) uA4 uB hM
  have s4 := rint_add uA3 (ucs_cmulC (-(ctr 0 py * ctr 0 py * ctr 0 py)) u4) uA4 hM
  have s3 := rint_add uA2 (ucs_cmulC (-(ctr 0 py * ctr 0 py)) u3) uA3 hM
  have s2 := rint_add uA1 (ucs_cmulC (-ctr 0 py) u2) uA2 hM
  have s1 := rint_add u1 (ucs_cmulC (ofR (R.ofQ (-mq 1))) u0) uA1 hM
  have m4 := rint_cmul (-(ctr 0 py * ctr 0 py * ctr 0 py)) u4 (ucs_cmulC _ u4) hM
  have m3 := rint_cmul (-(ctr 0 py * ctr 0 py)) u3 (ucs_cmulC _ u3) hM
  have m2 := rint_cmul (-ctr 0 py) u2 (ucs_cmulC _ u2) hM
  have m0 := rint_cmul (ofR (R.ofQ (-mq 1))) u0 (ucs_cmulC _ u0) hM
  have v1 := pa_cifE hM hM1 hx1 hx2 c hc hpy hy1a hy2a u1
  have v0 := pa_cifE hM hM1 hx1 hx2 c hc (py := 0) (C := 0) pa_q0 hy1 hy2 u0
  have v2 := pa_res2 hM hM1 hx1 hx2 hy1 hy2 c hc u2
  have v3 := pa_res3 hM hM1 hx1 hx2 hy1 hy2 c hc u3
  have v4 := resid4 hM hM1 hx1 hx2 hy1 hy2 c hc u4
  refine eqv_trans mB (eqv_trans (mul_respects (eqv_refl _) (eqv_trans s4 (add_respects (eqv_trans s3 (add_respects
    (eqv_trans s2 (add_respects (eqv_trans s1 (add_respects (eqv_refl _) m0)) m2)) m3)) m4))) ?_)
  exact pa_fin_alg (ctr 0 py) b _ _ _ _ _ _ _ _ _ v1 (eqv_trans v0 (mul_respects (eqv_refl _) (pa_e00 c))) v2 v3 v4

end Res

end Cx

end TDLean.Constructive
