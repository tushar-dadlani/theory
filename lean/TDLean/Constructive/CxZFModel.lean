/-
  TDLean.Constructive.CxZFModel -- **W366: the zero-free region for the roots of the model**.

  W295–W297 with `Cx.point_root` (W365) in place of Landau at a zero: no zero of `ζ` is assumed, the root `a₀` of the
  polynomial model at height `T₁` (precision `T₁ + 8`) is data.
  * `Cx.zf_core_root`: `σ − β ≥ 4/K` for `β = Re(c + a₀)`;
  * `Cx.zf_log_root_gen`: the parameters of `Cx.zf_log_gen`, the precision conditions at `T₁` in the plain-model form;
  * **`Cx.zero_free_model`**: every root `a₀` of the model at height `T₁` past the threshold, inside its box and level
    with `T₁` (`|Im(c + a₀) − T₁| ≤ 11/20`), has **`Re(c + a₀) ≤ 1 − 1/(7M + 7)`**, `M = 8(aL + b) + 6C₀ + 47`,
    `L = blen(2T₁ + 10) = O(log T₁)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFRoot
import TDLean.Constructive.CxZFRound
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option maxHeartbeats 1000000 in
/-- **The core of the zero-free region at a root of the model**: `σ − β ≥ 4/K`. -/
theorem zf_core_root (z1 T1 z2 T2 Mm KK1 KK2 : Nat) (hT1 : 6 ≤ T1) (hT2 : 6 ≤ T2) (hMm : 1 ≤ Mm)
    (hB : 2 * etaB 0 2 ≤ Mm + 1) {a₀ : Cx}
    (ha : a₀ ∈ (pfactor (DM z1 T1 + 3) (zpT z1 T1) (zpT_hlp z1 T1) (zpT_hlead z1 T1)).1)
    (hza : R.Le (norm a₀) (R.ofQ (mq 4)))
    (hγ1 : R.Le (R.abs ((zcT T1 + a₀).im + -R.ofQ (mq T1))) (R.ofQ qH))
    (hγ2 : R.Le (R.abs (((zcT T1 + a₀).im + (zcT T1 + a₀).im) + -R.ofQ (mq T2))) (R.ofQ qH))
    (hX1 : Q.Lt (mq 4 * (eM z1 T1 * eM z1 T1)) (ℓx Mm * ℓx Mm))
    (hK1 : Q.Le (mq (KK1 + 1) * eM z1 T1) (mq 1))
    (hC1 : Q.Le (mq 2 * ((εd KK1 + qbF z1 T1 Mm * eM z1 T1) * (εd KK1 + qbF z1 T1 Mm * eM z1 T1)))
      ((gMz Mm * 1) * (gMz Mm * 1)))
    (hX2 : Q.Lt (mq 4 * (eM z2 T2 * eM z2 T2)) (ℓx Mm * ℓx Mm))
    (hK2 : Q.Le (mq (KK2 + 1) * eM z2 T2) (mq 1))
    (hC2 : Q.Le (mq 2 * ((εd KK2 + qbF z2 T2 Mm * eM z2 T2) * (εd KK2 + qbF z2 T2 Mm * eM z2 T2)))
      ((gMz Mm * 1) * (gMz Mm * 1)))
    (hg : 0 < (gMz Mm).num) (heg : 0 < (gMz Mm * 1).num) (hK : 0 < (KZ z1 T1 z2 T2 Mm).num) :
    R.Le (R.ofQ (Q.inv (KZ z1 T1 z2 T2 Mm) hK * 4)) (σM Mm + -(zcT T1 + a₀).re) := by
  obtain ⟨w, hw, hd, h1⟩ := point_root z1 T1 Mm KK1 hT1 hMm ha hza (τ := (zcT T1 + a₀).im) (R.eqv_refl _) hγ1
    hX1 hK1 hg heg hC1
  have h2 := point_free z2 T2 Mm KK2 hT2 hMm hγ2 hX2 hK2 hg heg hC2
  have h0 := lam_pole hB
  have h341 := lam_341 (j := Mm) (σ := σM Mm) (R.le_refl _) (zcT T1 + a₀).im
  exact landau_341 h341 (R.le_trans h0 (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (Mm + 1) + mq (2 * (etaB 0 2 + etaDB 0 2))))
    (e2 := .const (mq (Mm + 1) + mq (2 * (etaB 0 2 + etaDB 0 2)))) fun _ => Q.eqv_refl _))) h1 h2 hw hd hK

set_option maxHeartbeats 4000000 in
/-- **The zero-free region for the model's roots**, generic in the degree bound. -/
theorem zf_log_root_gen (a b : Nat) (hdeg : ∀ S, bpD (S + 2) S ≤ a * blen (S + 2) + b) {T1 T2 : Nat} (hT1 : 6 ≤ T1)
    (h12 : T1 ≤ T2) (h21 : T2 ≤ 2 * T1 + 2) (hbig : 2 * blen (4 * CcZ a b C0n) + 32 ≤ blen (T1 + 8)) {a₀ : Cx}
    (ha : a₀ ∈ (pfactor (DM (T1 + 6 + 2) T1 + 3) (zpT (T1 + 6 + 2) T1) (zpT_hlp _ _) (zpT_hlead _ _)).1)
    (hza : R.Le (norm a₀) (R.ofQ (mq 4)))
    (hγ1 : R.Le (R.abs ((zcT T1 + a₀).im + -R.ofQ (mq T1))) (R.ofQ qH))
    (hγ2 : R.Le (R.abs (((zcT T1 + a₀).im + (zcT T1 + a₀).im) + -R.ofQ (mq T2))) (R.ofQ qH)) :
    R.Le (zcT T1 + a₀).re (R.ofQ 1 + -R.ofQ (invSucc (7 * MmL a b C0n (blen (T2 + 8)) + 6))) := by
  have hbig' := big_ok a b C0n h12 h21 hbig
  generalize hL : blen (T2 + 8) = L at hbig' ⊢
  -- the degrees
  have hD1 : DM (T1 + 6 + 2) T1 ≤ DmL a b L := by
    have h := hdeg (T1 + 6)
    have hm : blen (T1 + 6 + 2) ≤ L := hL ▸ blen_mono (by omega)
    exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left a hm) b)
  have hD2 : DM (T2 + 6 + 2) T2 ≤ DmL a b L := by
    have h := hdeg (T2 + 6)
    have hm : blen (T2 + 6 + 2) ≤ L := hL ▸ blen_mono (by omega)
    exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left a hm) b)
  -- the precisions
  have hA1 := bpA_ge (T1 + 6 + 2) (T1 + 6)
  have hA2 := bpA_ge (T2 + 6 + 2) (T2 + 6)
  have hMm1 : MmL a b C0n L + 1 = 8 * DmL a b L + 6 * C0n + 48 := by unfold MmL; omega
  generalize MmL a b C0n L = Mm at hbig' hMm1 ⊢
  generalize DmL a b L = Dm at hbig' hD1 hD2 hMm1
  -- the size facts
  have hy : 4 * Mm + 8 ≤ 4 * Mm + 12 := by omega
  have hbX : 2 * 116 * (4 * Mm + 12) ≤ T1 + 8 :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_add_right 116 _))) hbig'
  have hq1 : 116 + 2 * (2 * (2 * Mm + 2) + (DM (T1 + 6 + 2) T1 + 2) * (2 * (2 * Mm + 2))) ≤
      116 + 8 * (Mm + 1) * (Dm + 3) := by
    have e : 2 * (2 * (2 * Mm + 2) + (DM (T1 + 6 + 2) T1 + 2) * (2 * (2 * Mm + 2))) =
        8 * (Mm + 1) * (DM (T1 + 6 + 2) T1 + 3) := by iring
    rw [e]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  have hq2 : 116 + 1 * ((DM (T2 + 6 + 2) T2 + 3) * (2 * (2 * Mm + 2))) ≤ 116 + 8 * (Mm + 1) * (Dm + 3) := by
    have e : 1 * ((DM (T2 + 6 + 2) T2 + 3) * (2 * (2 * Mm + 2))) = 4 * (Mm + 1) * (DM (T2 + 6 + 2) T2 + 3) := by iring
    rw [e]
    have := Nat.mul_le_mul_left (4 * (Mm + 1)) (show DM (T2 + 6 + 2) T2 + 3 ≤ Dm + 3 by omega)
    have e2 : 8 * (Mm + 1) * (Dm + 3) = 2 * (4 * (Mm + 1) * (Dm + 3)) := by iring
    omega
  -- the Cauchy scales
  have hKK1 : 2 * (T1 + 7 + 1) ≤ bpA (T1 + 6 + 2) (T1 + 6) ∧ T1 + 8 ≤ T1 + 7 + 1 := ⟨by omega, by omega⟩
  have hA1' : 1 ≤ bpA (T1 + 6 + 2) (T1 + 6) := by omega
  have hA2' : 1 ≤ bpA (T2 + 6 + 2) (T2 + 6) := by omega
  -- the conditions
  have hX1 := condX2 (A := bpA (T1 + 6 + 2) (T1 + 6)) (X := 2 * ((2 * Mm + 1) + 2) + 2 - 1) hA1'
    (by have := xs_cond (A := bpA (T1 + 6 + 2) (T1 + 6)) (X := 2 * ((2 * Mm + 1) + 2) + 2 - 1) (by omega) (by omega); omega)
  have hX2 := condX2 (A := bpA (T2 + 6 + 2) (T2 + 6)) (X := 2 * ((2 * Mm + 1) + 2) + 2 - 1) hA2'
    (by have := xs_cond (A := bpA (T2 + 6 + 2) (T2 + 6)) (X := 2 * ((2 * Mm + 1) + 2) + 2 - 1) (by omega) (by omega); omega)
  have hK1 := condK2 (KK := bpA (T1 + 6 + 2) (T1 + 6) - 1) hA1' (by omega)
  have hK2 := condK2 (KK := bpA (T2 + 6 + 2) (T2 + 6) - 1) hA2' (by omega)
  have hq1' : 116 + 1 * ((DM (T1 + 6 + 2) T1 + 3) * (2 * (2 * Mm + 2))) ≤ 116 + 8 * (Mm + 1) * (Dm + 3) := by
    have e : 1 * ((DM (T1 + 6 + 2) T1 + 3) * (2 * (2 * Mm + 2))) = 4 * (Mm + 1) * (DM (T1 + 6 + 2) T1 + 3) := by iring
    rw [e]
    have := Nat.mul_le_mul_left (4 * (Mm + 1)) (show DM (T1 + 6 + 2) T1 + 3 ≤ Dm + 3 by omega)
    have e2 : 8 * (Mm + 1) * (Dm + 3) = 2 * (4 * (Mm + 1) * (Dm + 3)) := by iring
    omega
  have hC1 := condC_core (hqb := qbF_eqv (T1 + 6 + 2) T1 Mm) (hε := one_e (bpA (T1 + 6 + 2) (T1 + 6) - 1))
    (KK := bpA (T1 + 6 + 2) (T1 + 6) - 1) (hKA := Nat.le_refl _) (hg := gMz_sq Mm) (h := by
      rw [kprod_G Mm]
      refine sq_cond (Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hq1')) hbig') ?_)
      omega)
  have hC2 := condC_core (hqb := qbF_eqv (T2 + 6 + 2) T2 Mm) (hε := one_e (bpA (T2 + 6 + 2) (T2 + 6) - 1))
    (KK := bpA (T2 + 6 + 2) (T2 + 6) - 1) (hKA := Nat.le_refl _) (hg := gMz_sq Mm) (h := by
      rw [kprod_G Mm]
      refine sq_cond (Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hq2)) hbig') ?_)
      omega)
  have hg : 0 < (gMz Mm).num := by unfold gMz; simp only [mul_num, invSucc]; decide
  have heg : 0 < (gMz Mm * 1).num := by unfold gMz; simp only [mul_num, invSucc, show (1 : Q).num = 1 from rfl]; decide
  have hB : 2 * etaB 0 2 ≤ Mm + 1 := by unfold C0n at hMm1; omega
  have zfc := zf_core_root (T1 + 6 + 2) T1 (T2 + 6 + 2) T2 Mm (bpA (T1 + 6 + 2) (T1 + 6) - 1)
    (bpA (T2 + 6 + 2) (T2 + 6) - 1) hT1 (by omega) (by omega) hB ha hza hγ1 hγ2 hX1 hK1 hC1 hX2 hK2 hC2 hg heg kz_pos
  have kb := kz_bound (z1 := T1 + 6 + 2) (T1 := T1) (z2 := T2 + 6 + 2) (T2 := T2) hD1 hD2 hMm1
  exact final_re (R.le_trans (R.ofQ_le (inv_bound kz_pos kb)) zfc)


theorem lo_of_absQ {y : R} {t e : Q} (h : R.Le (R.abs (y + -R.ofQ t)) (R.ofQ e)) : R.Le (R.ofQ (t + -e)) y := by
  have h1 : R.Le (-(y + -R.ofQ t)) (R.ofQ e) := R.le_trans (R.neg_le_abs _) h
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (t + -e)) (e2 := .add (.const t) (.neg (.const e)))
    fun _ => Q.eqv_refl _)) (R.le_trans (R.add_le_add (R.le_refl (R.ofQ t)) (R.neg_le_neg h1)) (R.le_of_eqv ?_))
  exact RE.eqv [y] (e1 := .add (.const t) (.neg (.neg (.add (.var 0) (.neg (.const t)))))) (e2 := .var 0) fun v => by qrc

theorem hi_of_absQ {y : R} {t e : Q} (h : R.Le (R.abs (y + -R.ofQ t)) (R.ofQ e)) : R.Le y (R.ofQ (t + e)) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [y] (e1 := .var 0) (e2 := .add (.const t) (.add (.var 0) (.neg (.const t))))
    fun v => by qrc)) (R.le_trans (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) h)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const t) (.const e)) (e2 := .const (t + e)) fun _ => Q.eqv_refl _

set_option maxHeartbeats 1000000 in
/-- The zero-free region for the model's roots, generic in the degree bound: a root `a₀` of the model at height `T₁` (precision `T₁ + 8`),
inside its box and with `|Im(c + a₀) − T₁| ≤ 11/20`, `T₁` past the threshold, has
**`Re(c + a₀) ≤ 1 − 1/(7M + 7)`**, `M = 8(aL + b) + 6C₀ + 47`, `L = blen(2T₁ + 10)`. -/
theorem zf_model_gen (a b : Nat) (hdeg : ∀ S, bpD (S + 2) S ≤ a * blen (S + 2) + b) {T1 : Nat} (hT1 : 6 ≤ T1)
    (hbig : 2 * blen (4 * CcZ a b C0n) + 32 ≤ blen (T1 + 8)) {a₀ : Cx}
    (ha : a₀ ∈ (pfactor (DM (T1 + 6 + 2) T1 + 3) (zpT (T1 + 6 + 2) T1) (zpT_hlp _ _) (zpT_hlead _ _)).1)
    (hza : R.Le (norm a₀) (R.ofQ (mq 4)))
    (hγ1 : R.Le (R.abs ((zcT T1 + a₀).im + -R.ofQ (mq T1))) (R.ofQ qH)) :
    R.Le (zcT T1 + a₀).re
      (R.ofQ 1 + -R.ofQ (invSucc (7 * MmL a b C0n (blen (2 * T1 + 10)) + 6))) := by
  have g1 : R.Le (R.ofQ (mq T1 + -qH)) (zcT T1 + a₀).im := lo_of_absQ hγ1
  have g2 : R.Le (zcT T1 + a₀).im (R.ofQ (mq T1 + qH)) := hi_of_absQ hγ1
  have q2 : Q.Le (mq T1) ((mq T1 + -qH) + (mq T1 + -qH)) := by
    unfold Q.Le mq ofInt qH; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega
  have hγγ : R.Le (R.ofQ (mq T1)) ((zcT T1 + a₀).im + (zcT T1 + a₀).im) :=
    R.le_trans (R.le_trans (R.ofQ_le q2)
      (R.le_of_eqv (RE.eqv [] (e1 := .const ((mq T1 + -qH) + (mq T1 + -qH)))
        (e2 := .add (.const (mq T1 + -qH)) (.const (mq T1 + -qH))) fun _ => Q.eqv_refl _))) (R.add_le_add g1 g1)
  obtain ⟨g3, g4⟩ := round_near (by omega) hγγ
  generalize rnd (((zcT T1 + a₀).im + (zcT T1 + a₀).im).seq 999) = T2 at g3 g4
  have hγ2 := abs_sub_le_Q g3 g4
  have h12 : T1 ≤ T2 := by
    have h := R.ofQ_le_reflect (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const ((mq T1 + -qH) + (mq T1 + -qH))) (e2 := .add (.const (mq T1 + -qH)) (.const (mq T1 + -qH)))
      fun _ => Q.eqv_refl _)) (R.add_le_add g1 g1)) g4)
    unfold Q.Le mq ofInt at h; simp only [qH, add_num, add_den, neg_num, neg_den] at h; push_cast at h; omega
  have h21 : T2 ≤ 2 * T1 + 2 := by
    have h := R.ofQ_le_reflect (R.le_trans g3 (R.le_trans (R.add_le_add g2 g2) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (mq T1 + qH)) (.const (mq T1 + qH))) (e2 := .const ((mq T1 + qH) + (mq T1 + qH)))
      fun _ => Q.eqv_refl _))))
    unfold Q.Le mq ofInt at h; simp only [qH, add_num, add_den, neg_num, neg_den] at h; push_cast at h; omega
  have res := zf_log_root_gen a b hdeg hT1 h12 h21 hbig ha hza hγ1 hγ2
  have hM := MmL_mono a b C0n (blen_mono (show T2 + 8 ≤ 2 * T1 + 10 by omega))
  exact R.le_trans res (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le (invSucc_anti (by omega)))))

/-- **The zero-free region for the roots of the model**: a root `a₀` of the model at height `T₁` (precision `T₁ + 8`),
inside its box and with `|Im(c + a₀) − T₁| ≤ 11/20`, `T₁` past the threshold, has
**`Re(c + a₀) ≤ 1 − 1/(7M + 7)`**, `M = 8(aL + b) + 6C₀ + 47`, `L = blen(2T₁ + 10)`. -/
theorem zero_free_model {T1 : Nat} (hT1 : 6 ≤ T1)
    (hbig : 2 * blen (4 * CcZ (kDz * pbz_C.e) (kDz * blen pbz_C.c + b0Dz) C0n) + 32 ≤ blen (T1 + 8)) {a₀ : Cx}
    (ha : a₀ ∈ (pfactor (DM (T1 + 6 + 2) T1 + 3) (zpT (T1 + 6 + 2) T1) (zpT_hlp _ _) (zpT_hlead _ _)).1)
    (hza : R.Le (norm a₀) (R.ofQ (mq 4)))
    (hγ1 : R.Le (R.abs ((zcT T1 + a₀).im + -R.ofQ (mq T1))) (R.ofQ qH)) :
    R.Le (zcT T1 + a₀).re
      (R.ofQ 1 + -R.ofQ (invSucc (7 * MmL (kDz * pbz_C.e) (kDz * blen pbz_C.c + b0Dz) C0n (blen (2 * T1 + 10)) + 6))) :=
  zf_model_gen (kDz * pbz_C.e) (kDz * blen pbz_C.c + b0Dz) degZ_le hT1 hbig ha hza hγ1

end Cx

end TDLean.Constructive
