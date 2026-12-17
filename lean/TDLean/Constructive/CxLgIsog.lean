/-
  TDLean.Constructive.CxLgIsog -- **heH′ step S2: the `(1−i)`-isogeny, the class mod `g` is one class
  mod `M`** (docs/heH_scoping.md §2 L2, §5 S2), choice-free.

  Setting: `M = P + 1 = 4n` (`n = q + 1`), `d = 2n`, `g = (2+2i)n`, `β = b₁ + b₂ i`; `(R₁, R₂)` the class of
  `(1−i)β = (b₁ + b₂) + (b₂ − b₁) i` mod `M` (`R₁, R₂ < M`).
  * **`Cx.clsG_isog`** (fixed `y`): `ClsG P d b₁ b₂ (y) = (1+i)·Cls1 P R₁ R₂ (y/2)`.
    Proof: `α ↦ (1−i)α` maps `β + gℤ[i]` onto `(1−i)β + Mℤ[i]` (`(1−i)g = M`); the class `(1−i)β + Mℤ[i]`
    lies in `(1−i)ℤ[i] = {2 ∣ v₁ − v₂}`; the rotation rearrangement `Cx.rot_sum` at `π = 1+i` (`p = 2`,
    `a₀ = b₀ = 1`) and `(1+i)e^{−π|(1−i)α|²y/2}/conj((1−i)α) = e^{−π|α|²y}/ᾱ` (`Cx.wgt_pi`).
  * **`Cx.lgG_isog`** (L2): `LgG P d b₁ b₂ = (1+i)·LgC P R₁ R₂`, from `clsG_isog` at `y = 1/(T+1)` and the
    class limits `Cx.clsG_lim`, `Cx.cls_lim`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLgHs2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The function reindexed by `Cx.rot_sum`: `[v ≡ (R₁, R₂) (M)] e^{−π|v|²y/2}/v̄`. -/
abbrev FvI (P R1 R2 : Nat) (y : R) (v1 v2 : Int) : Cx :=
  ifc (v1 % ((P : Int) + 1) = (R1 : Int) % ((P : Int) + 1) ∧ v2 % ((P : Int) + 1) = (R2 : Int) % ((P : Int) + 1)) *
    cgT (R.ofQ (invSucc 1) * y) v1 v2

theorem FvI_bd (P R1 R2 : Nat) (y : R) (v1 v2 : Int) (_h : v1 * v1 + v2 * v2 ≠ 0) :
    R.Le (norm (FvI P R1 R2 y v1 v2))
      (R.ofQ (mq 2) * norm (gq (R.ofQ (invSucc (1 * 1 + 2 * 1)) * y) (((1 + 1 : Nat) : Int) * (v1 * v1 + v2 * v2)))) :=
  R.le_trans (ifc_mul_le _ _) (R.le_trans (norm_mul_le_of (wA_le v1 v2)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2))
    (R.le_of_eqv (norm_respects (eqv_trans (gq_mul _ _ _) (gq_rs2 1 y _))))))

theorem FvI_zero (P R1 R2 : Nat) (y : R) : Eqv (FvI P R1 R2 y 0 0) (ofR (R.ofQ 0)) := by
  have z : Eqv (cgT (R.ofQ (invSucc 1) * y) 0 0) (ofR (R.ofQ 0)) := by
    unfold cgT; exact eqv_trans (mul_respects wA_zero (eqv_refl _)) (zero_mul_eqv _)
  exact eqv_trans (mul_respects (eqv_refl _) z) (mul_zero_eqv _)

theorem isog_hp : ((1 + 1 : Nat) : Int) = 1 * 1 + 1 * 1 := by decide
theorem isog_ha0 : (1 : Int) ≠ 0 := by decide
theorem isog_hbez : (1 : Int) * 1 + 0 * 1 = 1 := by decide

section Isog

variable {q P : Nat} (hP : P + 1 = 4 * (q + 1)) {b1 b2 R1 R2 : Nat}
  (hR1 : (R1 : Int) % ((P : Int) + 1) = ((b1 : Int) + b2) % ((P : Int) + 1))
  (hR2 : (R2 : Int) % ((P : Int) + 1) = ((b2 : Int) - b1) % ((P : Int) + 1))
  (hR1lt : R1 < P + 1) (hR2lt : R2 < P + 1)

include hR1lt hR2lt in
/-- The summand of `Cls1 P R₁ R₂ (y/2)` in indicator form. -/
theorem cgS_FvI (y : R) (v1 v2 : Int) :
    Eqv (cgS P R1 R2 (R.ofQ (invSucc 1) * y) v1 v2) (FvI P R1 R2 y v1 v2) := by
  have i1 := icl_ifc P R1 v1
  have i2 := icl_ifc P R2 v2
  rw [Nat.mod_eq_of_lt hR1lt] at i1
  rw [Nat.mod_eq_of_lt hR2lt] at i2
  exact eqv_trans (mul_respects i1 (mul_respects i2 (eqv_refl _)))
    (eqv_trans (ifc2_alg _ _ _) (mul_respects ifc_and (eqv_refl _)))

include hP hR1 hR2 in
/-- **Inserting `[(1−i) ∣ v]`**: the class `(1−i)β + Mℤ[i]` lies in `{2 ∣ v₁ − v₂}`. -/
theorem isog_absorb (y : R) (v1 v2 : Int) :
    Eqv (dvI ((1 + 1 : Nat) : Int) (1 * v1 - 1 * v2) * FvI P R1 R2 y v1 v2) (FvI P R1 R2 y v1 v2) := by
  by_cases h : v1 % ((P : Int) + 1) = (R1 : Int) % ((P : Int) + 1) ∧ v2 % ((P : Int) + 1) = (R2 : Int) % ((P : Int) + 1)
  · have hd : (1 * v1 - 1 * v2) % ((1 + 1 : Nat) : Int) = 0 := by
      have hM := hM4 hP
      obtain ⟨h1, h2⟩ := h
      rw [emod_eq_iff_dvd, hM] at h1 h2
      obtain ⟨k1, hk1⟩ := h1
      obtain ⟨k2, hk2⟩ := h2
      have g1 := hR1
      have g2 := hR2
      rw [emod_eq_iff_dvd, hM] at g1 g2
      obtain ⟨k3, hk3⟩ := g1
      obtain ⟨k4, hk4⟩ := g2
      rw [emz_iff]
      exact ⟨2 * ((q + 1 : Nat) : Int) * (k1 - k2 + k3 - k4) + b1,
        by ilinear_combination hk1 - hk2 + hk3 - hk4⟩
    exact dvI_pos hd _
  · have z : Eqv (FvI P R1 R2 y v1 v2) (ofR (R.ofQ 0)) :=
      eqv_trans (mul_respects (ifc_neg h) (eqv_refl _)) (zero_mul_eqv _)
    exact eqv_trans (mul_respects (eqv_refl _) z) (eqv_trans (mul_zero_eqv _) (eqv_symm z))

include hR1 hR2 in
/-- The label congruence: `(1−i)α ≡ (1−i)β (M)` iff `α ∈ β + gℤ[i]`. -/
theorem isog_iff (x1 x2 : Int) :
    ((1 * x1 + 1 * x2) % ((P : Int) + 1) = (R1 : Int) % ((P : Int) + 1) ∧
      (1 * x2 - 1 * x1) % ((P : Int) + 1) = (R2 : Int) % ((P : Int) + 1)) ↔
      cGc ((P : Int) + 1) (x1 - b1) (x2 - b2) := by
  have g1 := hR1
  have g2 := hR2
  rw [emod_eq_iff_dvd] at g1 g2
  unfold cGc
  rw [emod_eq_iff_dvd, emod_eq_iff_dvd, emz_iff, emz_iff]
  have d1 : ((P : Int) + 1) ∣ (1 * x1 + 1 * x2 - R1) - ((x1 - b1) + (x2 - b2)) := by
    have e : (1 * x1 + 1 * x2 - R1) - ((x1 - b1) + (x2 - b2)) = -((R1 : Int) - ((b1 : Int) + b2)) := by iring
    rw [e]; exact Int.dvd_neg.2 g1
  have d2 : ((P : Int) + 1) ∣ (1 * x2 - 1 * x1 - R2) - ((x2 - b2) - (x1 - b1)) := by
    have e : (1 * x2 - 1 * x1 - R2) - ((x2 - b2) - (x1 - b1)) = -((R2 : Int) - ((b2 : Int) - b1)) := by iring
    rw [e]; exact Int.dvd_neg.2 g2
  rw [dvd_iff_of_dvd_sub d1, dvd_iff_of_dvd_sub d2]

include hP hR1 hR2 hR1lt hR2lt in
/-- **The isogeny at fixed `y`**: `ClsG P d b₁ b₂ (y) = (1+i)·Cls1 P R₁ R₂ (y/2)`. -/
theorem clsG_isog {L L' : Nat} {y : R} (hy : R.Le (R.ofQ (invSucc L)) y)
    (hy' : R.Le (R.ofQ (invSucc L')) (R.ofQ (invSucc 1) * y)) :
    Eqv (ClsG P (2 * (q + 1)) b1 b2 hy) ((ofZ 1 + I * ofZ 1) * Cls1 P R1 R2 hy') := by
  -- the common lattice sum `Σ_α [α ∈ β + gℤ[i]] e^{−π|α|²y}/ᾱ`
  have dX : ∀ a b, R.Le (norm (ifc (cGc ((P : Int) + 1) (a - b1) (b - b2)) * cgT y a b))
      ((R.ofQ (mq (2 * (latKP L + 1))) * bRp 0 (zi a)) * (R.ofQ (mq (latKP L + 1)) * bRp 0 (zi b))) := fun a b =>
    R.le_trans (ifc_mul_le _ _) (cgT_dom hy a b)
  -- the left side
  have L1 : Eqv (ClsG P (2 * (q + 1)) b1 b2 hy) (bzs _ (pd_R dX)) :=
    eqv_trans (ClsG_lat P _ b1 b2 hy) (bzs_congr _ _ fun a => bzs_congr _ _ fun b => gS_ifc hP b1 b2 y a b)
  -- the right side
  have hs := hs_lb 1 hy
  have hF := fun v1 v2 h => FvI_bd P R1 R2 y v1 v2 h
  have d1 := pdg hs (rgb1 isog_hp isog_ha0 (FvI P R1 R2 y) hF (FvI_zero P R1 R2 y))
  have d4 := pdg hs (rgb4 isog_hp isog_ha0 (FvI P R1 R2 y) hF (FvI_zero P R1 R2 y))
  have pt4 : ∀ v1 v2, Eqv (cgS P R1 R2 (R.ofQ (invSucc 1) * y) v1 v2)
      (rT4 1 1 ((1 + 1 : Nat) : Int) (FvI P R1 R2 y) v1 v2) := fun v1 v2 =>
    eqv_trans (cgS_FvI hR1lt hR2lt y v1 v2) (eqv_symm (isog_absorb hP hR1 hR2 y v1 v2))
  have Rr2 : Eqv (Cls1 P R1 R2 hy') (bzs _ (pd_R d4)) := by
    unfold Cls1
    exact bzs_congr _ _ fun v1 => bzs_congr _ _ fun v2 => pt4 v1 v2
  have hr1 : ∀ x1, BZD (fun x2 => FvI P R1 R2 y (1 * x1 + 1 * x2) (1 * x2 - 1 * x1)) _ _ := fun x1 =>
    zd_of_eqv (pd_row d1 x1) fun _ => eqv_refl _
  have hR1' : BZD (fun x1 => bzs _ (hr1 x1)) _ _ :=
    zd_of_eqv (pd_R d1) fun x1 => bzs_congr _ _ fun _ => eqv_refl _
  have hr4 : ∀ v1, BZD (fun v2 => dvI ((1 + 1 : Nat) : Int) (1 * v1 - 1 * v2) * FvI P R1 R2 y v1 v2) _ _ :=
    fun v1 => zd_of_eqv (pd_row d4 v1) fun _ => eqv_refl _
  have hR4 : BZD (fun v1 => bzs _ (hr4 v1)) _ _ :=
    zd_of_eqv (pd_R d4) fun v1 => bzs_congr _ _ fun _ => eqv_refl _
  have rot := rot_sum isog_hp isog_ha0 isog_hbez (FvI P R1 R2 y) hF (FvI_zero P R1 R2 y) hs hr1 hR1' hr4 hR4
  have c4 : Eqv (bzs _ hR4) (bzs _ (pd_R d4)) := bzs_congr _ _ fun v1 => bzs_congr _ _ fun _ => eqv_refl _
  -- the factor `1 + i`
  have innerπ : ∀ x1, Eqv ((ofZ 1 + I * ofZ 1) * bzs _ (hr1 x1)) (bzs _ (pd_row dX x1)) := fun x1 => by
    have s1 := bzs_cmul (ofZ 1 + I * ofZ 1) (hr1 x1) (zd_cmul (ofZ 1 + I * ofZ 1) (hr1 x1))
    have s2 := bzs_congr (zd_cmul (ofZ 1 + I * ofZ 1) (hr1 x1)) (pd_row dX x1) fun x2 =>
      eqv_trans (comm3 _ _ _) (mul_respects (ifc_congr (isog_iff hR1 hR2 x1 x2)) (wgt_pi isog_hp y x1 x2))
    exact eqv_trans (eqv_symm s1) s2
  have πout : Eqv ((ofZ 1 + I * ofZ 1) * bzs _ hR1') (bzs _ (pd_R dX)) := by
    have s1 := bzs_cmul (ofZ 1 + I * ofZ 1) hR1' (zd_cmul (ofZ 1 + I * ofZ 1) hR1')
    have s2 := bzs_congr (zd_cmul (ofZ 1 + I * ofZ 1) hR1') (pd_R dX) innerπ
    exact eqv_trans (eqv_symm s1) s2
  have RHS : Eqv ((ofZ 1 + I * ofZ 1) * Cls1 P R1 R2 hy') (bzs _ (pd_R dX)) :=
    eqv_trans (mul_respects (eqv_refl _) (eqv_trans Rr2 (eqv_trans (eqv_symm c4) (eqv_symm rot)))) πout
  exact eqv_trans L1 (eqv_symm RHS)

include hP hR1 hR2 hR1lt hR2lt in
/-- **L2: `LgG P d b₁ b₂ = (1+i)·LgC P R₁ R₂`** for `(R₁, R₂) ≡ (1−i)β (M)`. -/
theorem lgG_isog : Eqv (LgG P (2 * (q + 1)) b1 b2) ((ofZ 1 + I * ofZ 1) * LgC P R1 R2) := by
  apply eqv_of_norm_sub
  apply R.le_of_le_add_all
  intro i
  let E := (1 + cxM (ofZ 1 + I * ofZ 1)) * (i + 1)
  obtain ⟨T1, h1⟩ := clsG_lim P (2 * (q + 1)) b1 b2 E
  obtain ⟨T2, h2⟩ := cls_lim P R1 R2 hR1lt hR2lt E
  have hy : R.Le (R.ofQ (invSucc (T1 + T2))) (R.ofQ (invSucc (T1 + T2))) := R.le_refl _
  have hy' := y_pair 1 (T1 + T2)
  have dt := clsG_isog hP hR1 hR2 hR1lt hR2lt hy hy'
  have bL0 : R.Le (norm (ClsG P (2 * (q + 1)) b1 b2 hy + -LgG P (2 * (q + 1)) b1 b2)) (R.ofQ (invSucc E)) :=
    h1 _ _ hy (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
  have bL : R.Le (norm (ClsG P (2 * (q + 1)) b1 b2 hy + -LgG P (2 * (q + 1)) b1 b2))
      (R.ofQ (mq 1) * R.ofQ (invSucc E)) :=
    R.le_of_le_of_eqv bL0 (RE.eqv [] (e1 := .const (invSucc E)) (e2 := .mul (.const (mq 1)) (.const (invSucc E)))
      fun v => by qrell)
  have bR : R.Le (norm (Cls1 P R1 R2 hy' + -LgC P R1 R2)) (R.ofQ (invSucc E)) :=
    h2 _ _ hy' (R.le_trans (y_le 1 _) (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))
  have bπ : R.Le (norm ((ofZ 1 + I * ofZ 1) * (Cls1 P R1 R2 hy' + -LgC P R1 R2)))
      (R.ofQ (mq (cxM (ofZ 1 + I * ofZ 1))) * R.ofQ (invSucc E)) :=
    R.le_trans (norm_mul_le_of (norm_le_cxM _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) bR)
  have bA : R.Le (norm (LgG P (2 * (q + 1)) b1 b2 + -((ofZ 1 + I * ofZ 1) * Cls1 P R1 R2 hy')))
      (R.ofQ (mq 1) * R.ofQ (invSucc E)) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm dt))))
      (norm_sub_comm _ _)) bL
  exact R.le_of_eqv_of_le (norm_respects (lim_split_alg _ _ _ _)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add bA bπ) (R.le_of_eqv_of_le (lim_fin_alg _ _ _) (R.ofQ_le (qfin _ i)))))

end Isog

end Cx

end TDLean.Constructive

/-! ## Axiom audit -/

/-- info: 'TDLean.Constructive.Cx.isog_absorb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.isog_absorb

/-- info: 'TDLean.Constructive.Cx.isog_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.isog_iff

/-- info: 'TDLean.Constructive.Cx.clsG_isog' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.clsG_isog

/-- info: 'TDLean.Constructive.Cx.lgG_isog' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lgG_isog
