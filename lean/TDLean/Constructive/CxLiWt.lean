/-
  TDLean.Constructive.CxLiWt -- **W1059: the damped Li weight as a holomorphic weight, and its size**
  (move 14, L4).

  * `Cx.lwV`: `(1 + K/2)^n` with the clamped kernel `K = 1/(w − 1/2)` of `Cx.lbK`; **`Cx.lw_holoV`**: on every
    rectangle avoiding the clamp square around `w = 1/2` it is holomorphic in the sense of `Cx.HoloR` (as a
    `Nonempty`; the moduli come from `∃`-lemmas);
  * **`Cx.lw_holo`**: the damped weight `(V − 1)·(−φ_C) = W_n·φ_C` is `HoloR` there (`Cx.lw_eqv`: it agrees with
    `Cx.lbW n E₀ · Cx.dpPhi C` pointwise);
  * `Cx.lw_pow_sub`: `‖(1 + u)^n − 1‖ ≤ (1 + ‖u‖)^n − 1`; `Cx.lw_W_le`: `≤ 2n·x` for `‖u‖ ≤ x`, `2nx ≤ 1`;
  * `Cx.lw_K_le`: from `v·K = 1` and `|v|² ≥ A²`, `‖K/2‖ ≤ 1/A`.

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiRot
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Products of holomorphic functions on a rectangle -/

/-- **The product of two `HoloR` functions** (a copy of `HoloR.mul`, CxRolleBox, not in the import chain). -/
def HoloR.lwmul {r : Rct} {A A' B B' : Cx → Cx} (hA : HoloR r A A') (hB : HoloR r B B') :
    HoloR r (fun z => A z * B z) (fun z => A' z * B z + A z * B' z) :=
  ⟨_, _, _, hA.B * hB.B, hA.B' * hB.B + hA.B * hB.B',
    mulD hA.der hB.der (fun z hz => hA.bF z hz) (fun z hz => hA.bF' z hz) (fun z hz => hB.bF z hz)
      (fun z hz => hB.bF' z hz),
    ucs_mul hA.uF hB.uF hA.bF hB.bF,
    ucs_add (ucs_mul hA.uF' hB.uF hA.bF' hB.bF) (ucs_mul hA.uF hB.uF' hA.bF hB.bF'),
    fun z hz => bd_mul (hA.bF z hz) (hB.bF z hz),
    fun z hz => bd_add (bd_mul (hA.bF' z hz) (hB.bF z hz)) (bd_mul (hA.bF z hz) (hB.bF' z hz)),
    fun e => mul_respects (hA.eF e) (hB.eF e),
    fun e => add_respects (mul_respects (hA.eF' e) (hB.eF e)) (mul_respects (hA.eF e) (hB.eF' e))⟩

/-! ## The power `(1 + K/2)^n` -/

/-- `1 + K/2` (`= s/(s−1)` away from the clamp). -/
abbrev lwI (E0 : Nat) (z : Cx) : Cx := ofR (R.ofQ 1) + hf * lbK E0 z

/-- `(1 + K/2)^n`. -/
abbrev lwV (n E0 : Nat) (z : Cx) : Cx := pow (lwI E0 z) n

/-- Its derivative `(m+1)(1 + K/2)^m · (0 + (1/2)(−K²))`, `n = m + 1`. -/
abbrev lwV' (m E0 : Nat) (z : Cx) : Cx :=
  (ofR (R.ofQ (mq (m + 1))) * pow (lwI E0 z) m) * (ofR (R.ofQ 0) + hf * -(lbK E0 z * lbK E0 z))

theorem hpx_half : Q.Le (Q.abs (invSucc 1)) (mq 1) := by decide

theorem hpy_zero : Q.Le (Q.abs 0) (mq 1) := by decide

section V
variable {r : Rct} {M : Nat} (hM : r.Bd M) {E0 : Nat} (hfar : ∀ z, r.In z → Far (invSucc 1) 0 E0 z)

include hM in
theorem lw_box {z : Cx} (hz : r.In z) : PBox (invSucc 1) 0 (roBB M 1) z := ro_in_box hM hpx_half hpy_zero hz

include hM in
theorem lw_Kb {z : Cx} (hz : r.In z) : R.Le (norm (lbK E0 z)) (R.ofQ (mq (rxBK E0 (roBB M 1)))) :=
  roK_bd (lw_box hM hz)

include hM in
theorem lw_Ib {z : Cx} (hz : r.In z) : R.Le (norm (lwI E0 z)) (R.ofQ (mq (1 + 1 * rxBK E0 (roBB M 1)))) :=
  bd_add one_bd1 (bd_mul norm_hf_le (lw_Kb hM hz))

include hM hfar in
theorem lw_Kd : HasDerivOnD r.In (fun z _ => lbK E0 z) (fun z _ => -(lbK E0 z * lbK E0 z))
    (fun k => rxBK E0 (roBB M 1) * rxBK E0 (roBB M 1) * rxBK E0 (roBB M 1) * (k + 1)) :=
  fun k z h hz hzh hh => roK_hasDeriv _ _ E0 (roBB M 1) k z h ⟨hfar z hz, lw_box hM hz⟩
    ⟨hfar _ hzh, lw_box hM hzh⟩ hh

include hM in
theorem lw_Ku : UCS r.In (lbK E0) (fun k => kL (E0 + 1) (roBB M 1) * (k + 1)) :=
  fun k z w hz hw h => roK_ucs _ _ E0 (roBB M 1) k z w (lw_box hM hz) (lw_box hM hw) h

include hM hfar in
/-- **`(1 + K/2)^{m+1}` is holomorphic away from the clamp square.** -/
theorem lw_holoV (m : Nat) : Nonempty (HoloR r (lwV (m + 1) E0) (lwV' m E0)) := by
  have hId := addD (const_hasDerivOnD r.In (ofR (R.ofQ 1))) (cmulD (lw_Kd hM hfar) hf (C := 1) norm_hf_le)
  obtain ⟨ωp, hp⟩ := pow_hasDB (1 + 1 * rxBK E0 (roBB M 1)) m
  have hD := compD (E := DBall (1 + 1 * rxBK E0 (roBB M 1))) dball_respects hp (fun e => pow_respects e _) hId
    (fun z hz => lw_Ib hM hz)
    (B := (m + 1) * (1 + 1 * rxBK E0 (roBB M 1)) ^ m + (0 + 1 * (rxBK E0 (roBB M 1) * rxBK E0 (roBB M 1))))
    (fun z hz => ro_bd_big (bd_mul (norm_ofQ_le (m + 1)) (pow_DB (lw_Ib hM hz) m)) (Nat.le_add_right _ _))
    (fun z hz => ro_bd_big (bd_add (R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))))
      (bd_mul norm_hf_le (bd_neg (bd_mul (lw_Kb hM hz) (lw_Kb hM hz))))) (Nat.le_add_left _ _))
  have uK := lw_Ku hM (E0 := E0)
  have uI : UCS r.In (lwI E0) _ := ucs_add (ro_ucs_const r.In (ofR (R.ofQ 1))) (ucs_cmulC hf uK)
  obtain ⟨ω1, u1⟩ := ro_pow_ucs uI (fun z hz => lw_Ib hM hz) (m + 1)
  obtain ⟨ω2, u2⟩ := ro_pow_ucs uI (fun z hz => lw_Ib hM hz) m
  have uKK := ucs_mul uK uK (fun z hz => lw_Kb hM hz) (fun z hz => lw_Kb hM hz)
  have uG := ucs_add (ro_ucs_const r.In (ofR (R.ofQ 0))) (ucs_cmulC hf (ucs_neg uKK))
  have uV' := ucs_mul (ucs_cmulC (ofR (R.ofQ (mq (m + 1)))) u2) uG
    (fun z hz => bd_mul (norm_ofQ_le (m + 1)) (pow_DB (lw_Ib hM hz) m))
    (fun z hz => bd_add (R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))))
      (bd_mul norm_hf_le (bd_neg (bd_mul (lw_Kb hM hz) (lw_Kb hM hz)))))
  exact ⟨⟨_, _, _, _, _, hD, u1, uV', fun z hz => pow_DB (lw_Ib hM hz) (m + 1),
    fun z hz => bd_mul (bd_mul (norm_ofQ_le (m + 1)) (pow_DB (lw_Ib hM hz) m))
      (bd_add (R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv (R.abs_of_nonneg (R.le_refl _))))
        (bd_mul norm_hf_le (bd_neg (bd_mul (lw_Kb hM hz) (lw_Kb hM hz))))),
    fun e => pow_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (kern_respects _ _ _ e))) _,
    fun e => mul_respects (mul_respects (eqv_refl _) (pow_respects (add_respects (eqv_refl _)
      (mul_respects (eqv_refl _) (kern_respects _ _ _ e))) _)) (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
        (neg_respects (mul_respects (kern_respects _ _ _ e) (kern_respects _ _ _ e)))))⟩⟩

end V

/-! ## The damped weight -/

/-- `−1`. -/
abbrev lwm1 : Cx := -ofR (R.ofQ 1)

theorem norm_lwm1 : R.Le (norm lwm1) (R.ofQ 1) :=
  R.le_of_eqv_of_le (R.eqv_trans (norm_neg _) norm_ofR_one) (R.le_refl _)

/-- **The damped Li weight** in the `HoloR` form: `((1 + K/2)^n − 1)·(−φ_C)`. -/
abbrev lwG (n E0 C : Nat) (z : Cx) : Cx := (lwV n E0 z + -ofR (R.ofQ 1)) * (lwm1 * dpPhi C z)

/-- Its derivative. -/
abbrev lwG' (m E0 C : Nat) (z : Cx) : Cx :=
  lwV' m E0 z * (lwm1 * dpPhi C z) + (lwV (m + 1) E0 z + -ofR (R.ofQ 1)) * (lwm1 * dpPhi' C z)

/-- **`W_n·φ_C` is holomorphic** on every rectangle avoiding the clamp square around `w = 1/2`. -/
theorem lw_holo {r : Rct} {M : Nat} (hM : r.Bd M) {E0 : Nat} (hfar : ∀ z, r.In z → Far (invSucc 1) 0 E0 z)
    (m C : Nat) : Nonempty (HoloR r (lwG (m + 1) E0 C) (lwG' m E0 C)) :=
  match lw_holoV hM hfar m with
  | ⟨hV⟩ => ⟨(hV.subcW (ofR (R.ofQ 1)) one_bd1).lwmul (((dpEnt C).holo hM).smul lwm1 norm_lwm1)⟩

/-- **The `HoloR` form is `W_n·φ_C`.** -/
theorem lw_eqv (n E0 C : Nat) (z : Cx) : Eqv (lwG n E0 C z) (lbW n E0 z * dpPhi C z) := by
  refine eqv_trans ?_ (mul_respects (eqv_symm (lr_W n E0 z)) (eqv_refl _))
  exact CE.eqv [lwV n E0 z, dpPhi C z] (e1 := .mul (.add (.var 0) (.neg (.const 1))) (.mul (.neg (.const 1)) (.var 1)))
    (e2 := .mul (.add (.const 1) (.neg (.var 0))) (.var 1)) (fun v => by cering) (fun v => by cering)

/-! ## The size of `(1 + u)^n − 1` -/

theorem lw_ps_alg (P u : Cx) : Eqv (P * (ofR (R.ofQ 1) + u) + -ofR (R.ofQ 1))
    ((P + -ofR (R.ofQ 1)) * (ofR (R.ofQ 1) + u) + u) :=
  CE.eqv [P, u] (e1 := .add (.mul (.var 0) (.add (.const 1) (.var 1))) (.neg (.const 1)))
    (e2 := .add (.mul (.add (.var 0) (.neg (.const 1))) (.add (.const 1) (.var 1))) (.var 1))
    (fun v => by cering) (fun v => by cering)

theorem lw_1u (u : Cx) : R.Le (norm (ofR (R.ofQ 1) + u)) (R.ofQ 1 + norm u) :=
  R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv norm_ofR_one) (R.le_refl _))

/-- **`‖(1 + u)^n − 1‖ ≤ (1 + ‖u‖)^n − 1`.** -/
theorem lw_pow_sub (u : Cx) : ∀ n, R.Le (norm (pow (ofR (R.ofQ 1) + u) n + -ofR (R.ofQ 1)))
    (R.pw (R.ofQ 1 + norm u) n + -R.ofQ 1)
  | 0 => R.le_of_eqv (R.eqv_trans (norm_zero_eqv (CE.eqv [] (e1 := .add (.const 1) (.neg (.const 1)))
      (e2 := .const 0) (fun v => by simp only [CE.ri, RE.ev]; decide) (fun v => by simp only [CE.ri, RE.ev]; decide)))
      (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 1) (.neg (.const 1))) fun v => by simp only [RE.ev]; decide))
  | n + 1 => by
    have ih := lw_pow_sub u n
    have h0 : R.Le (R.ofQ 0) (R.pw (R.ofQ 1 + norm u) n + -R.ofQ 1) := R.le_trans (norm_nonneg _) ih
    refine R.le_of_eqv_of_le (norm_respects (lw_ps_alg _ u)) (R.le_trans (norm_add_le _ _) ?_)
    refine R.le_trans (R.add_le_add (R.le_trans (norm_mul_le _ _) (rmul_le2 ih (lw_1u u) h0 (norm_nonneg _)))
      (R.le_refl _)) (R.le_of_eqv ?_)
    show R.Eqv _ (R.pw (R.ofQ 1 + norm u) n * (R.ofQ 1 + norm u) + -R.ofQ 1)
    exact RE.eqv [R.pw (R.ofQ 1 + norm u) n, norm u]
      (e1 := .add (.mul (.add (.var 0) (.neg (.const 1))) (.add (.const 1) (.var 1))) (.var 1))
      (e2 := .add (.mul (.var 0) (.add (.const 1) (.var 1))) (.neg (.const 1))) fun v => by qrc

/-- **`‖(1 + u)^n − 1‖ ≤ 2n·x`** for `‖u‖ ≤ x`, `2n·x ≤ 1`. -/
theorem lw_W_le {u : Cx} {x : Q} (hx0 : Q.Le 0 x) {n : Nat} (hn : Q.Le (mq (2 * n) * x) 1)
    (hu : R.Le (norm u) (R.ofQ x)) :
    R.Le (norm (pow (ofR (R.ofQ 1) + u) n + -ofR (R.ofQ 1))) (R.ofQ (mq (2 * n) * x)) := by
  have h1 : R.Le (R.ofQ 1 + norm u) (R.ofQ (1 + x)) :=
    R.le_trans (R.add_le_add (R.le_refl _) hu) (R.le_of_eqv R.ofQ_add)
  have h0 : R.Le (R.ofQ 0) (R.ofQ 1 + norm u) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
      simp only [RE.ev]; decide)) (R.add_le_add (R.ofQ_le (by decide)) (norm_nonneg u))
  have h2 := R.le_trans (R.pw_mono h0 h1 n) (lr_bern hx0 hn n (Nat.le_refl n))
  refine R.le_trans (lw_pow_sub u n) (R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const (1 + mq (2 * n) * x)) (.neg (.const 1))) (e2 := .const (mq (2 * n) * x))
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem lw_pw2 : ∀ n, R.Le (R.pw (R.ofQ (1 + 1)) n) (R.ofQ (mq (2 ^ n)))
  | 0 => R.ofQ_le (by decide)
  | n + 1 => by
    refine R.le_trans (R.mul_le_mul_nonneg (lw_pw2 n) (R.ofQ_le (by decide))) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv ?_)
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, add_num, add_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl, Nat.pow_succ]; push_cast; iring

/-- **`‖(1 + u)^n − 1‖ ≤ 2^n`** for `‖u‖ ≤ 1`. -/
theorem lw_W_crude {u : Cx} (hu : R.Le (norm u) (R.ofQ 1)) (n : Nat) :
    R.Le (norm (pow (ofR (R.ofQ 1) + u) n + -ofR (R.ofQ 1))) (R.ofQ (mq (2 ^ n))) := by
  have h1 : R.Le (R.ofQ 1 + norm u) (R.ofQ (1 + 1)) :=
    R.le_trans (R.add_le_add (R.le_refl _) hu) (R.le_of_eqv R.ofQ_add)
  have h0 : R.Le (R.ofQ 0) (R.ofQ 1 + norm u) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by
      simp only [RE.ev]; decide)) (R.add_le_add (R.ofQ_le (by decide)) (norm_nonneg u))
  refine R.le_trans (lw_pow_sub u n) (R.le_trans (R.add_le_add (R.le_trans (R.pw_mono h0 h1 n) (lw_pw2 n))
    (R.neg_le_neg (R.ofQ_le (by decide : Q.Le 0 1)))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const (mq (2 ^ n))) (.neg (.const 0))) (e2 := .const (mq (2 ^ n))) fun v => by qrc

/-! ## From `|v|² ≥ A²` and `vK = 1` to `‖K/2‖ ≤ 1/A` -/

/-- `x ≤ b` from `x² ≤ b²`, `0 ≤ b`, `c(2b) = 1`. -/
theorem lw_le_of_sq {x : R} {b c : Q} (hc : Q.Le 0 c) (hcb : Q.Eqv (c * (b + b)) 1)
    (hx : R.Le (x * x) (R.ofQ (b * b))) : R.Le x (R.ofQ b) := by
  have h1 : R.Le (R.ofQ (b + b) * x) (R.ofQ ((b + b) * b)) := by
    refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
      (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide))
        (R.add_le_add (R.mul_self_nonneg (x + -R.ofQ b)) (R.sub_nonneg hx))) ?_)
    exact RE.eqv [x] (e1 := .add (.mul (.add (.var 0) (.neg (.const b))) (.add (.var 0) (.neg (.const b))))
      (.add (.const (b * b)) (.neg (.mul (.var 0) (.var 0)))))
      (e2 := .add (.const ((b + b) * b)) (.neg (.mul (.const (b + b)) (.var 0)))) fun v => by qrc
  have e1 : R.Eqv x (R.ofQ c * (R.ofQ (b + b) * x)) :=
    R.eqv_trans (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qrc)
      (R.eqv_trans (R.mul_respects (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm hcb)) (ofQ_mul2 _ _)) (R.eqv_refl x))
        (RE.eqv [x, R.ofQ c, R.ofQ (b + b)] (e1 := .mul (.mul (.var 1) (.var 2)) (.var 0))
          (e2 := .mul (.var 1) (.mul (.var 2) (.var 0))) fun v => by qrc))
  refine R.le_of_eqv_of_le e1 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hc) h1) (R.le_of_eqv ?_))
  refine R.eqv_trans (R.eqv_symm (ofQ_mul2 _ _)) (R.ofQ_eqv ?_)
  have e2 : Q.Eqv (c * ((b + b) * b)) ((c * (b + b)) * b) := by
    unfold Q.Eqv; simp only [mul_num, mul_den, add_num, add_den]; push_cast; iring
  refine Q.eqv_trans e2 (Q.eqv_trans (Q.mul_respects hcb (Q.eqv_refl b)) ?_)
  unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring

theorem lw_qA (a : Nat) : Q.Eqv (mq (a + 1) * mq (a + 1) * (invSucc a * invSucc a)) 1 := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem lw_qc (a : Nat) : Q.Eqv (mq (a + 1) * invSucc 1 * (invSucc a + invSucc a)) 1 := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, add_num, add_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem norm_hf_eqv : R.Eqv (norm hf) (R.ofQ (invSucc 1)) :=
  R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1)))

/-- **`‖K/2‖ ≤ 1/(a+1)`** when `v·K = 1` and `|v|² ≥ (a+1)²`. -/
theorem lw_K_le {v K : Cx} {a : Nat} (hK : Eqv (v * K) (ofR (R.ofQ 1)))
    (hv : R.Le (R.ofQ (mq (a + 1) * mq (a + 1))) (normSq v)) : R.Le (norm (hf * K)) (R.ofQ (invSucc a)) := by
  have e1 : R.Eqv (normSq v * normSq K) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (normSq_mul _ _)) (R.eqv_trans (normSq_respects hK)
      (RE.eqv [] (e1 := .add (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 0))) (e2 := .const 1)
        fun v => by first | decide | (simp only [RE.ev]; decide)))
  have hι : Q.Le 0 (invSucc a * invSucc a) := Q.mul_nonneg (invSucc_nonneg a) (invSucc_nonneg a)
  have h1 : R.Le (R.ofQ 1) (normSq v * R.ofQ (invSucc a * invSucc a)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm (lw_qA a))) (ofQ_mul2 _ _)))
      (R.mul_le_mul_nonneg hv (R.ofQ_le hι))
  have h2 : R.Le (normSq K) (R.ofQ (invSucc a * invSucc a)) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [normSq K] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qrc))
      (R.le_trans (R.mul_le_mul_left' (normSq_nonneg K) h1) (R.le_of_eqv ?_))
    refine R.eqv_trans (RE.eqv [normSq K, normSq v, R.ofQ (invSucc a * invSucc a)]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2)) fun v => by qrc) ?_
    exact R.eqv_trans (R.mul_respects e1 (R.eqv_refl _)) (RE.eqv [R.ofQ (invSucc a * invSucc a)]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrc)
  have hy : R.Le (norm (hf * K)) (R.ofQ (invSucc 1) * norm K) :=
    R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg (R.le_of_eqv norm_hf_eqv) (norm_nonneg _))
  have hy0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * norm K) := R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (norm_nonneg _)
  have hsq : R.Le (norm (hf * K) * norm (hf * K)) (R.ofQ (invSucc a * invSucc a)) := by
    refine R.le_trans (rmul_le2 hy hy hy0 (norm_nonneg _)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm K] (e1 := .mul (.mul (.const (invSucc 1)) (.var 0))
      (.mul (.const (invSucc 1)) (.var 0))) (e2 := .mul (.const (invSucc 1 * invSucc 1)) (.mul (.var 0) (.var 0)))
        fun v => by qrc)) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg 1) (invSucc_nonneg 1)))
      (R.le_trans (norm_sq_le_two K) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) h2))) ?_
    generalize invSucc a * invSucc a = ι at hι ⊢
    refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.ofQ_le (Q.mul_nonneg (by decide : Q.Le 0 (invSucc 1)) hι)) ?_)
    exact RE.eqv [] (e1 := .const (invSucc 1 * ι))
      (e2 := .add (.const ι) (.neg (.mul (.const (invSucc 1 * invSucc 1)) (.mul (.const (mq 2)) (.const ι)))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den,
        mq, ofInt, invSucc]; push_cast; iring
  exact lw_le_of_sq (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg 1)) (lw_qc a) hsq

/-! ## `W(w) + W(1/2 − w) = W(w)·W(1/2 − w)` -/

theorem lw_AB_alg (v1 v2 K1 K2 : Cx) :
    Eqv ((ofR (R.ofQ 1) + hf * K1) * (ofR (R.ofQ 1) + hf * K2))
      ((ofR (R.ofQ 1) + hf * K1 * K2 * (v1 + v2 + hf)) +
        (hf * K1 * (ofR (R.ofQ 1) + -(v2 * K2)) + hf * K2 * (ofR (R.ofQ 1) + -(v1 * K1)))) :=
  CE.eqv [v1, v2, K1, K2]
    (e1 := .mul (.add (.const 1) (.mul (.const (invSucc 1)) (.var 2))) (.add (.const 1) (.mul (.const (invSucc 1)) (.var 3))))
    (e2 := .add (.add (.const 1) (.mul (.mul (.mul (.const (invSucc 1)) (.var 2)) (.var 3))
        (.add (.add (.var 0) (.var 1)) (.const (invSucc 1)))))
      (.add (.mul (.mul (.const (invSucc 1)) (.var 2)) (.add (.const 1) (.neg (.mul (.var 1) (.var 3)))))
        (.mul (.mul (.const (invSucc 1)) (.var 3)) (.add (.const 1) (.neg (.mul (.var 0) (.var 2)))))))
    (fun v => by cering) (fun v => by cering)

theorem lw_AB_fin (K1 K2 : Cx) :
    Eqv ((ofR (R.ofQ 1) + hf * K1 * K2 * ofR (R.ofQ 0)) +
        (hf * K1 * (ofR (R.ofQ 1) + -ofR (R.ofQ 1)) + hf * K2 * (ofR (R.ofQ 1) + -ofR (R.ofQ 1)))) (ofR (R.ofQ 1)) :=
  CE.eqv [K1, K2]
    (e1 := .add (.add (.const 1) (.mul (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1)) (.const 0)))
      (.add (.mul (.mul (.const (invSucc 1)) (.var 0)) (.add (.const 1) (.neg (.const 1))))
        (.mul (.mul (.const (invSucc 1)) (.var 1)) (.add (.const 1) (.neg (.const 1))))))
    (e2 := .const 1) (fun v => by cering) (fun v => by cering)

/-- `(1 + K₁/2)(1 + K₂/2) = 1` when `v₁K₁ = v₂K₂ = 1` and `v₁ + v₂ = −1/2`. -/
theorem lw_AB {v1 v2 K1 K2 : Cx} (h1 : Eqv (v1 * K1) (ofR (R.ofQ 1))) (h2 : Eqv (v2 * K2) (ofR (R.ofQ 1)))
    (hs : Eqv (v1 + v2) (-hf)) :
    Eqv ((ofR (R.ofQ 1) + hf * K1) * (ofR (R.ofQ 1) + hf * K2)) (ofR (R.ofQ 1)) := by
  have z : Eqv (v1 + v2 + hf) (ofR (R.ofQ 0)) := eqv_trans (add_respects hs (eqv_refl _))
    (CE.eqv [] (e1 := .add (.neg (.const (invSucc 1))) (.const (invSucc 1))) (e2 := .const 0)
      (fun v => by simp only [CE.ri, RE.ev]; decide) (fun v => by simp only [CE.ri, RE.ev]; decide))
  refine eqv_trans (lw_AB_alg v1 v2 K1 K2) (eqv_trans (add_respects (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) z)) (add_respects (mul_respects (eqv_refl _) (add_respects (eqv_refl _)
      (neg_respects h2))) (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (neg_respects h1))))) (lw_AB_fin K1 K2))

theorem lw_H_alg (P1 P2 : Cx) :
    Eqv ((ofR (R.ofQ 1) + -P1) + (ofR (R.ofQ 1) + -P2))
      ((ofR (R.ofQ 1) + -P1) * (ofR (R.ofQ 1) + -P2) + (ofR (R.ofQ 1) + -(P1 * P2))) :=
  CE.eqv [P1, P2] (e1 := .add (.add (.const 1) (.neg (.var 0))) (.add (.const 1) (.neg (.var 1))))
    (e2 := .add (.mul (.add (.const 1) (.neg (.var 0))) (.add (.const 1) (.neg (.var 1))))
      (.add (.const 1) (.neg (.mul (.var 0) (.var 1))))) (fun v => by cering) (fun v => by cering)

/-- **`(1 − Aⁿ) + (1 − Bⁿ) = (1 − Aⁿ)(1 − Bⁿ)` when `AB = 1`.** -/
theorem lw_H {A B : Cx} (hAB : Eqv (A * B) (ofR (R.ofQ 1))) (n : Nat) :
    Eqv ((ofR (R.ofQ 1) + -pow A n) + (ofR (R.ofQ 1) + -pow B n))
      ((ofR (R.ofQ 1) + -pow A n) * (ofR (R.ofQ 1) + -pow B n)) := by
  have hp : Eqv (pow A n * pow B n) (ofR (R.ofQ 1)) :=
    eqv_trans (eqv_symm (pow_mul A B n)) (eqv_trans (pow_respects hAB n) (pow_one_base n))
  refine eqv_trans (lw_H_alg _ _) (eqv_trans (add_respects (eqv_refl _) (add_respects (eqv_refl _) (neg_respects hp))) ?_)
  exact CE.eqv [(ofR (R.ofQ 1) + -pow A n) * (ofR (R.ofQ 1) + -pow B n)]
    (e1 := .add (.var 0) (.add (.const 1) (.neg (.const 1)))) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

theorem lw_negsub (P : Cx) : R.Eqv (norm (ofR (R.ofQ 1) + -P)) (norm (P + -ofR (R.ofQ 1))) :=
  R.eqv_trans (norm_respects (CE.eqv [P] (e1 := .add (.const 1) (.neg (.var 0)))
    (e2 := .neg (.add (.var 0) (.neg (.const 1)))) (fun v => by cering) (fun v => by cering))) (norm_neg _)

/-- **The symmetric Li weight is small far out**: with `v₁K₁ = v₂K₂ = 1`, `v₁ + v₂ = −1/2`,
  `|v_i|² ≥ (a+1)²` and `2n ≤ a + 1`, `‖W(w) + W(1/2 − w)‖ ≤ (2n/(a+1))²`. -/
theorem lw_H_bd {v1 v2 K1 K2 : Cx} (h1 : Eqv (v1 * K1) (ofR (R.ofQ 1))) (h2 : Eqv (v2 * K2) (ofR (R.ofQ 1)))
    (hs : Eqv (v1 + v2) (-hf)) {a n : Nat} (hv1 : R.Le (R.ofQ (mq (a + 1) * mq (a + 1))) (normSq v1))
    (hv2 : R.Le (R.ofQ (mq (a + 1) * mq (a + 1))) (normSq v2)) (hn : 2 * n ≤ a + 1) :
    R.Le (norm ((ofR (R.ofQ 1) + -pow (ofR (R.ofQ 1) + hf * K1) n) + (ofR (R.ofQ 1) + -pow (ofR (R.ofQ 1) + hf * K2) n)))
      (R.ofQ (mq (2 * n) * invSucc a * (mq (2 * n) * invSucc a))) := by
  have hq : Q.Le (mq (2 * n) * invSucc a) 1 := by
    have h' : ((2 * n : Nat) : Int) ≤ ((a + 1 : Nat) : Int) := Int.ofNat_le.2 hn
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast at h' ⊢; omega
  have b1 := lw_W_le (invSucc_nonneg a) hq (lw_K_le h1 hv1)
  have b2 := lw_W_le (invSucc_nonneg a) hq (lw_K_le h2 hv2)
  refine R.le_of_eqv_of_le (norm_respects (lw_H (lw_AB h1 h2 hs) n)) (R.le_trans (norm_mul_le _ _) ?_)
  refine R.le_trans (rmul_le2 (R.le_of_eqv_of_le (lw_negsub _) b1) (R.le_of_eqv_of_le (lw_negsub _) b2)
    (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg a))) (norm_nonneg _)) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))

end Cx

end TDLean.Constructive
