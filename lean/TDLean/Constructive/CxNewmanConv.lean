/-
  TDLean.Constructive.CxNewmanConv -- **`∫₃^∞ (θ(u) − u)/u² du` converges**.

  From Newman's estimate (`Cx.newman_bound`): `‖g̃(1) − tsum(1, n)‖ ≤ 1/(k+1)` for an explicit
  rectangle size `T` and all large `n` (`Cx.tsum_close`), hence the truncated integrals at
  `s = 1` form a Cauchy sequence (`Cx.tsum_cauchy`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNewmanBound
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`‖w‖ ≤ ‖2πi w‖`.** -/
theorem norm_le_c2pi (w : Cx) : R.Le (norm w) (norm (c2pi * w)) := by
  have hp : R.Le (R.ofQ 1) (R.ofQ 2 * R.pi) :=
    R.le_trans (R.le_trans (R.ofQ_le (show Q.Le 1 4 by unfold Q.Le; decide)) (R.le_of_eqv
      (RE.eqv [] (e1 := .const 4) (e2 := .mul (.const 2) (.const 2)) fun v => by qr2)))
      (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi)
  have hp0 : R.Le (R.ofQ 0) (R.ofQ 2 * R.pi) :=
    R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hp
  have key : ∀ x : R, R.Le (R.abs x) (R.abs (R.ofQ 2 * R.pi * x)) := fun x =>
    R.le_trans (R.le_of_eqv (RE.eqv [R.abs x] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
      fun v => by qr2)) (R.le_trans (R.mul_le_mul_nonneg hp (R.abs_nonneg _)) (R.le_of_eqv
        (R.eqv_symm (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg hp0)
          (R.eqv_refl _))))))
  change R.Le (R.abs w.re + R.abs w.im) (R.abs (R.ofQ 0 * w.re + -(R.ofQ 2 * R.pi * w.im)) +
    R.abs (R.ofQ 0 * w.im + R.ofQ 2 * R.pi * w.re))
  have e1 : R.Eqv (R.abs (R.ofQ 0 * w.re + -(R.ofQ 2 * R.pi * w.im)))
      (R.abs (R.ofQ 2 * R.pi * w.im)) :=
    R.eqv_trans (R.abs_respects (RE.eqv [w.re, R.ofQ 2 * R.pi * w.im]
      (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.var 1))) (e2 := .neg (.var 1))
      fun v => by qr2)) (R.abs_neg_eqv _)
  have e2 : R.Eqv (R.abs (R.ofQ 0 * w.im + R.ofQ 2 * R.pi * w.re))
      (R.abs (R.ofQ 2 * R.pi * w.re)) :=
    R.abs_respects (RE.eqv [w.im, R.ofQ 2 * R.pi * w.re]
      (e1 := .add (.mul (.const 0) (.var 0)) (.var 1)) (e2 := .var 1) fun v => by qr2)
  exact R.le_trans (R.add_le_add (key w.re) (key w.im)) (R.le_of_eqv (R.eqv_trans
    (RE.eqv [R.abs (R.ofQ 2 * R.pi * w.re), R.abs (R.ofQ 2 * R.pi * w.im)]
      (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) fun v => by qring)
    (R.add_respects (R.eqv_symm e1) (R.eqv_symm e2))))

/-! ## The lengths -/

theorem len1 (T : Nat) : R.Eqv (R.ofQ (Q.abs (mq (T + 1 + 1) - 1))) (R.ofQ (mq (T + 1))) :=
  R.ofQ_eqv (Q.eqv_trans (Q.abs_of_nonneg (by
    unfold Q.Le mq ofInt; simp only [Q.sub_def', add_num, add_den, neg_num, neg_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega)) (by
    unfold Q.Eqv mq ofInt; simp only [Q.sub_def', add_num, add_den, neg_num, neg_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))

theorem len2 (T : Nat) : R.Eqv (R.ofQ (Q.abs (mq (T + 1) - -mq (T + 1))))
    (R.ofQ (mq (2 * (T + 1)))) :=
  R.ofQ_eqv (Q.eqv_trans (Q.abs_of_nonneg (by
    unfold Q.Le mq ofInt; simp only [Q.sub_def', add_num, add_den, neg_num, neg_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega)) (by
    unfold Q.Eqv mq ofInt; simp only [Q.sub_def', add_num, add_den, neg_num, neg_den]
    first | iring | (push_cast; iring)))

theorem len3 (T : Nat) : R.Le (R.ofQ (Q.abs (1 - (1 + -invSucc (nwE T))))) (R.ofQ 1) :=
  R.ofQ_le (Q.le_trans (Q.le_of_eqv (Q.eqv_trans (Q.abs_of_nonneg (by
    unfold Q.Le invSucc; simp only [Q.sub_def', add_num, add_den, neg_num, neg_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring_nf; omega))
    (by unfold Q.Eqv invSucc; simp only [Q.sub_def', add_num, add_den, neg_num, neg_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring) :
      Q.Eqv (1 - (1 + -invSucc (nwE T))) (invSucc (nwE T))))) (invSucc_le_one _))

theorem len4 (T : Nat) : R.Eqv (R.ofQ (Q.abs (1 - -mq T))) (R.ofQ (mq (T + 1))) :=
  R.ofQ_eqv (Q.eqv_trans (Q.abs_of_nonneg (by
    unfold Q.Le mq ofInt; simp only [Q.sub_def', add_num, add_den, neg_num, neg_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega)) (by
    unfold Q.Eqv mq ofInt; simp only [Q.sub_def', add_num, add_den, neg_num, neg_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))

/-- A natural bound of `e`. -/
abbrev eN1 : Nat := R.bound (R.exp (R.ofQ 1))

theorem e_le : R.Le (R.exp (R.ofQ 1)) (R.ofQ (mq eN1)) :=
  R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)

/-! ## Simplifying the right-hand side -/

/-- The constant of the `1/R` terms. -/
abbrev K0 : Nat := 4 * (288 * eN1 + 3) + 1920 * (eN1 * (eN1 + 1))

theorem g1_le (T : Nat) :
    R.Le (two (KB T) (mq (T + 1 + 1) - 1) + two (KR T) (mq (T + 1) - -mq (T + 1)) +
      two (KB T) (mq (T + 1 + 1) - 1)) (R.ofQ (mq (4 * (288 * eN1 + 3)) * invSucc T)) := by
  have l1 := len1 T
  have l2 := len2 T
  refine R.le_trans (R.le_of_eqv (R.add_respects (R.add_respects (R.add_respects
    (R.mul_respects (R.eqv_refl _) l1) (R.mul_respects (R.eqv_refl _) l1))
    (R.add_respects (R.mul_respects (R.eqv_refl _) l2) (R.mul_respects (R.eqv_refl _) l2)))
    (R.add_respects (R.mul_respects (R.eqv_refl _) l1) (R.mul_respects (R.eqv_refl _) l1)))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.ofQ 1)]
    (e1 := .add (.add (.add (.mul (.mul (.const (nq T)) (.add (.mul (.const (mq 144)) (.var 0))
        (.const (mq 3)))) (.const (mq (T + 1)))) (.mul (.mul (.const (nq T)) (.add (.mul
        (.const (mq 144)) (.var 0)) (.const (mq 3)))) (.const (mq (T + 1)))))
      (.add (.mul (.mul (.const (nq T)) (.mul (.const (mq 144)) (.var 0)))
        (.const (mq (2 * (T + 1))))) (.mul (.mul (.const (nq T)) (.mul (.const (mq 144))
        (.var 0))) (.const (mq (2 * (T + 1)))))))
      (.add (.mul (.mul (.const (nq T)) (.add (.mul (.const (mq 144)) (.var 0))
        (.const (mq 3)))) (.const (mq (T + 1)))) (.mul (.mul (.const (nq T)) (.add (.mul
        (.const (mq 144)) (.var 0)) (.const (mq 3)))) (.const (mq (T + 1))))))
    (e2 := .mul (.const (mq 4 * invSucc T)) (.add (.mul (.const (mq 288)) (.var 0))
      (.const (mq 3)))) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [add_num, add_den,
          mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring))) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
    (invSucc_nonneg _))) (R.add_le_add (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) e_le)
      (R.le_refl _))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq 4 * invSucc T)) (.add (.mul (.const (mq 288))
    (.const (mq eN1))) (.const (mq 3)))) (e2 := .const (mq (4 * (288 * eN1 + 3)) * invSucc T))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)

theorem g3_le (T : Nat) :
    R.Le (two (KW T) (1 - -mq T) + two (KW T) (1 - -mq T) + two (KW T) (mq (T + 1) - -mq (T + 1)))
      (R.ofQ (mq (1920 * (eN1 * (eN1 + 1))) * invSucc T)) := by
  have l4 := len4 T
  have l2 := len2 T
  refine R.le_trans (R.le_of_eqv (R.add_respects (R.add_respects
    (R.add_respects (R.mul_respects (R.eqv_refl _) l4) (R.mul_respects (R.eqv_refl _) l4))
    (R.add_respects (R.mul_respects (R.eqv_refl _) l4) (R.mul_respects (R.eqv_refl _) l4)))
    (R.add_respects (R.mul_respects (R.eqv_refl _) l2) (R.mul_respects (R.eqv_refl _) l2)))) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (R.ofQ 1) * (R.exp (R.ofQ 1) + R.ofQ 1)]
    (e1 := .add (.add (.add (.mul (.mul (.const (mq 3 * nq T)) (.mul (.const (mq 80)) (.var 0)))
        (.const (mq (T + 1)))) (.mul (.mul (.const (mq 3 * nq T)) (.mul (.const (mq 80))
        (.var 0))) (.const (mq (T + 1))))) (.add (.mul (.mul (.const (mq 3 * nq T)) (.mul
        (.const (mq 80)) (.var 0))) (.const (mq (T + 1)))) (.mul (.mul (.const (mq 3 * nq T))
        (.mul (.const (mq 80)) (.var 0))) (.const (mq (T + 1))))))
      (.add (.mul (.mul (.const (mq 3 * nq T)) (.mul (.const (mq 80)) (.var 0)))
        (.const (mq (2 * (T + 1))))) (.mul (.mul (.const (mq 3 * nq T)) (.mul (.const (mq 80))
        (.var 0))) (.const (mq (2 * (T + 1)))))))
    (e2 := .mul (.const (mq 1920 * invSucc T)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [add_num, add_den,
        mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring))) ?_
  have he := R.exp_nonneg (R.ofQ 1)
  have he1 : R.Le (R.exp (R.ofQ 1) + R.ofQ 1) (R.ofQ (mq eN1) + R.ofQ 1) :=
    R.add_le_add e_le (R.le_refl _)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
    (invSucc_nonneg _))) (rmul_le2 e_le he1 (R.ofQ_le (ofInt_nonneg _)) (R.le_trans
      (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0))
        fun v => by qr2)) (R.add_le_add he (R.ofQ_le (by unfold Q.Le; decide))))))
    (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq 1920 * invSucc T)) (.mul (.const (mq eN1))
    (.add (.const (mq eN1)) (.const 1))))
    (e2 := .const (mq (1920 * (eN1 * (eN1 + 1))) * invSucc T)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        Int.natCast_mul]; first | iring | (push_cast; iring)

theorem g2_le (T n J BG : Nat) (hA : R.Le (R.ofQ 0) (KA T n J BG)) :
    R.Le (two (KA T n J BG) (1 - (1 + -invSucc (nwE T))) +
        two (KA T n J BG) (1 - (1 + -invSucc (nwE T))) +
        two (KL T n BG) (mq (T + 1) - -mq (T + 1)))
      (R.ofQ (mq 4) * KA T n J BG + R.ofQ (mq (4 * (T + 1))) * KL T n BG) := by
  have l3 := len3 T
  have l2 := len2 T
  have hA1 : R.Le (KA T n J BG * R.ofQ (Q.abs (1 - (1 + -invSucc (nwE T)))))
      (KA T n J BG * R.ofQ 1) := R.mul_le_mul_left' hA l3
  refine R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add hA1 hA1) (R.add_le_add hA1 hA1))
    (R.le_of_eqv (R.add_respects (R.mul_respects (R.eqv_refl _) l2)
      (R.mul_respects (R.eqv_refl _) l2)))) (R.le_of_eqv ?_)
  exact RE.eqv [KA T n J BG, KL T n BG]
    (e1 := .add (.add (.add (.mul (.var 0) (.const 1)) (.mul (.var 0) (.const 1)))
      (.add (.mul (.var 0) (.const 1)) (.mul (.var 0) (.const 1))))
      (.add (.mul (.var 1) (.const (mq (2 * (T + 1))))) (.mul (.var 1)
        (.const (mq (2 * (T + 1)))))))
    (e2 := .add (.mul (.const (mq 4)) (.var 0)) (.mul (.const (mq (4 * (T + 1)))) (.var 1)))
    fun v => by
      simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv; simp only
        [add_num, add_den, mul_num, mul_den, mq, ofInt, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **The right-hand side, simplified**: `≤ K₀/(T+1) + 4 K_A + 4(T+1) K_L`. -/
theorem rhs_le (T n J BG : Nat) :
    R.Le (nRHS T n J BG) (R.ofQ (mq K0 * invSucc T) + (R.ofQ (mq 4) * KA T n J BG +
      R.ofQ (mq (4 * (T + 1))) * KL T n BG)) := by
  have hA : R.Le (R.ofQ 0) (KA T n J BG) := nn_mul (nn_q (Q.mul_nonneg (Q.mul_nonneg
    (ofInt_nonneg _) (ofInt_nonneg _)) (invSucc_nonneg _))) (nn_add (nn_q (invSucc_nonneg _))
      (R.exp_nonneg _))
  refine R.le_trans (R.add_le_add (R.add_le_add (g1_le T) (g2_le T n J BG hA)) (g3_le T)) ?_
  refine R.le_of_eqv (R.eqv_trans (RE.eqv [R.ofQ (mq 4) * KA T n J BG +
      R.ofQ (mq (4 * (T + 1))) * KL T n BG]
    (e1 := .add (.add (.const (mq (4 * (288 * eN1 + 3)) * invSucc T)) (.var 0))
      (.const (mq (1920 * (eN1 * (eN1 + 1))) * invSucc T)))
    (e2 := .add (.const (mq K0 * invSucc T)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv; simp only [add_num, add_den, mul_num,
        mul_den, mq, ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)) (R.eqv_refl _))

/-! ## Convergence at `s = 1` -/

theorem holo_gH (T X : Nat) : HoloOn (nwR T X).In (fun s _ => gH T X s) := by
  have hH : HoloOn (nwR T X).In (fun s _ => hd s) :=
    holo_mono (D := Ball (nM T X)) (D' := (nwR T X).In) (F := fun s _ => hd s)
      (fun _ hs => nw_ball hs) (holo_hd (nM T X))
  exact holo_add (holo_gTot T X) (holo_neg hH)

/-- The rectangle size for precision `1/(k+1)`. -/
abbrev Tk (k : Nat) : Nat := K0 * (3 * k + 3)

theorem quarter_sum (k : Nat) : Q.Eqv (invSucc (3 * k + 2) + (invSucc (3 * k + 2) +
    invSucc (6 * k + 5)) + invSucc (6 * k + 5)) (invSucc k) := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den, Int.natCast_mul]; first | iring | (push_cast; iring)

/-! ## An explicit bound of `g̃` on Newman's rectangle -/

theorem npow_ball {B n : Nat} {s : Cx} (hs : Ball B s) :
    R.Le (norm (npow s n)) (R.ofQ (mq (2 * eB (B * R.bound (R.lnat n))))) :=
  norm_exp_ball (bd_neg (bd_mul hs (ofRL_bd _)))

/-- The bound of `J` on the disk. -/
abbrev JB (B : Nat) (c : Cx) (L : R) : Nat :=
  R.bound L * (2 * eB (jBB B c L)) + R.bound L * (2 * eB (jBB B c L))

theorem J_ball {B : Nat} (c : Cx) (L : R) {s : Cx} (hs : Ball B s) :
    R.Le (norm (J c L s)) (R.ofQ (mq (JB B c L))) :=
  intI01_bd (jint_ucω c L s) fun τ _ => jint_ball hs c L τ

/-- The bound of the head on the disk. -/
abbrev hdB (B : Nat) : Nat :=
  R.bound (R.lnat 1) * (2 * eB (B * R.bound (R.lnat 1))) *
      JB B (ofR (R.ofQ 0)) (R.lnat 2 + -R.lnat 1) + JB B (-ofR (R.ofQ 1)) (R.lnat 2)

theorem hd_ball {B : Nat} {s : Cx} (hs : Ball B s) : R.Le (norm (hd s)) (R.ofQ (mq (hdB B))) :=
  bd_add (bd_mul (bd_mul (ofRL_bd _) (npow_ball hs)) (J_ball _ _ hs)) (bd_neg (J_ball _ _ hs))

/-- **An explicit bound of `g̃ = g − hd`** on Newman's rectangle. -/
abbrev gHB (T X : Nat) : Nat := (rQB (nwReg T X) + nRB + 1) * (2 * (1 + 1)) + hdB (nM T X)

theorem gH_bd {T X : Nat} {s : Cx} (hs : (nwR T X).In s) :
    R.Le (norm (gH T X s)) (R.ofQ (mq (gHB T X))) :=
  bd_add (gTot_bd T X s) (bd_neg (hd_ball (nw_ball hs)))

/-- The bound used at precision `1/(k+1)`. -/
abbrev BGk (k : Nat) : Nat := gHB (Tk k) (Tk k + 1)

/-- **The explicit threshold** for `‖g̃(1) − tsum(1, n)‖ ≤ 1/(k+1)`. -/
def nC (k : Nat) : Nat :=
  Tk k + (24 * BGk k * (6 * k + 6) + 1) ^ (4 * (24 * BGk k * (3 * k + 3)) + 3 + 1) +
    (4 * (Tk k + 1) * (2 * BGk k * (2 * (nwE (Tk k) + 1) + (Tk k + 2))) * (6 * k + 6) + 1) ^
      (nwE (Tk k) + 1)

/-- **Newman at `s = 1`**: for `T = T(k)` and all large `n`, `‖g̃(1) − tsum(1, n)‖ ≤ 1/(k+1)`. -/
theorem tsum_close (k : Nat) : ∀ n, nC k ≤ n →
    R.Le (norm (gH (Tk k) (Tk k + 1) (ctr 1 0) + -tsum (ctr 1 0) n)) (R.ofQ (invSucc k)) := by
  intro n hn
  unfold nC at hn
  generalize hBG : BGk k = BG at hn
  have hb : ∀ z, (nwR (Tk k) (Tk k + 1)).In z → R.Le (norm (gH (Tk k) (Tk k + 1) z))
      (R.ofQ (mq BG)) := fun z hz => hBG ▸ gH_bd hz
  have hTn : Tk k ≤ n := by omega
  have nb := newman_bound (Tk k) n (24 * BG * (3 * k + 3)) BG hTn (fun z hz => hb z hz)
  have rb := rhs_le (Tk k) n (24 * BG * (3 * k + 3)) BG
  have w1 : R.Le (norm (gH (Tk k) (Tk k + 1) (ctr 1 0) + -tsum (ctr 1 0) n))
      (norm (c2pi * nF (Tk k) (Tk k + 1) n (ctr 1 0))) :=
    R.le_of_eqv_of_le (norm_respects (eqv_symm (nF_one _ _ _))) (norm_le_c2pi _)
  -- the three groups
  have hK : Q.Le (mq K0 * invSucc (Tk k)) (invSucc (3 * k + 2)) :=
    ofInt_mul_invSucc_le (by unfold Tk; rw [show 3 * k + 2 + 1 = 3 * k + 3 by omega]; omega)
  have E1 := R.rpow_small (4 * (24 * BG * (3 * k + 3)) + 3) (24 * BG * (6 * k + 6)) (n + 2)
    (by omega)
  have E2 := R.rpow_small (nwE (Tk k)) (4 * (Tk k + 1) * (2 * BG * (2 * (nwE (Tk k) + 1) +
    (Tk k + 2))) * (6 * k + 6)) (n + 2) (by omega)
  have hA : R.Le (R.ofQ (mq 4) * KA (Tk k) n (24 * BG * (3 * k + 3)) BG)
      (R.ofQ (invSucc (3 * k + 2) + invSucc (6 * k + 5))) := by
    have hq : Q.Le (mq 4 * (mq 6 * mq BG * nq (Tk k))) (mq 24 * mq BG) := by
      refine Q.le_trans (Q.le_of_eqv (show Q.Eqv (mq 4 * (mq 6 * mq BG * nq (Tk k)))
          ((mq 24 * mq BG) * nq (Tk k)) by
        unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast
        iring)) ?_
      refine Q.le_trans (Q.mul_le_mul_left' (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))
        (invSucc_le_one _)) (Q.le_of_eqv (Q.mul_one_eqv _))
    have hY : R.Le (R.ofQ 0) (R.ofQ (invSucc (24 * BG * (3 * k + 3))) +
        R.exp (-(R.ofQ (invSucc (4 * (24 * BG * (3 * k + 3)) + 3)) * R.lnat (n + 2)))) :=
      nn_add (nn_q (invSucc_nonneg _)) (R.exp_nonneg _)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (invSucc (24 * BG * (3 * k + 3))) +
        R.exp (-(R.ofQ (invSucc (4 * (24 * BG * (3 * k + 3)) + 3)) * R.lnat (n + 2)))]
      (e1 := .mul (.const (mq 4)) (.mul (.const (mq 6 * mq BG * nq (Tk k))) (.var 0)))
      (e2 := .mul (.const (mq 4 * (mq 6 * mq BG * nq (Tk k)))) (.var 0)) fun v => by qr2))
      (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hq) hY) ?_)
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _)
      (ofInt_nonneg _))) (R.add_le_add (R.le_refl _) E1)) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (mq 24 * mq BG)) (.add (.const (invSucc (24 * BG * (3 * k + 3))))
          (.const (invSucc (24 * BG * (6 * k + 6))))))
        (e2 := .add (.const (ofInt ((24 * BG : Nat) : Int) * invSucc (24 * BG * (3 * k + 3))))
          (.const (ofInt ((24 * BG : Nat) : Int) * invSucc (24 * BG * (6 * k + 6)))))
        fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq,
            ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring))) (R.le_trans (R.add_le_add
          (R.ofQ_le (ofInt_mul_invSucc_le (by
            rw [show 3 * k + 2 + 1 = 3 * k + 3 by omega]; omega))) (R.ofQ_le (ofInt_mul_invSucc_le (by
              rw [show 6 * k + 5 + 1 = 6 * k + 6 by omega]; omega)))) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc (3 * k + 2)))
              (.const (invSucc (6 * k + 5)))) (e2 := .const (invSucc (3 * k + 2) +
                invSucc (6 * k + 5))) fun _ => Q.eqv_refl _))))
  have hL : R.Le (R.ofQ (mq (4 * (Tk k + 1))) * KL (Tk k) n BG) (R.ofQ (invSucc (6 * k + 5))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv
      [R.exp (-(R.ofQ (invSucc (nwE (Tk k))) * R.lnat (n + 2)))]
      (e1 := .mul (.const (mq (4 * (Tk k + 1)))) (.mul (.const (mq 2 * mq BG *
        mq (2 * (nwE (Tk k) + 1) + (Tk k + 2)))) (.var 0)))
      (e2 := .mul (.const (mq (4 * (Tk k + 1) * (2 * BG * (2 * (nwE (Tk k) + 1) +
        (Tk k + 2)))))) (.var 0)) fun v => by
          simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num, mul_den, mq,
            ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) E2) ?_)
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (4 * (Tk k + 1) *
      (2 * BG * (2 * (nwE (Tk k) + 1) + (Tk k + 2)))))) (.const (invSucc (4 * (Tk k + 1) *
        (2 * BG * (2 * (nwE (Tk k) + 1) + (Tk k + 2))) * (6 * k + 6)))))
      (e2 := .const (mq (4 * (Tk k + 1) * (2 * BG * (2 * (nwE (Tk k) + 1) + (Tk k + 2)))) *
        invSucc (4 * (Tk k + 1) * (2 * BG * (2 * (nwE (Tk k) + 1) + (Tk k + 2))) *
          (6 * k + 6)))) fun _ => Q.eqv_refl _)) (R.ofQ_le (ofInt_mul_invSucc_le (by
            rw [show 6 * k + 5 + 1 = 6 * k + 6 by omega]; omega)))
  refine R.le_trans w1 (R.le_trans nb (R.le_trans rb (R.le_trans (R.add_le_add (R.ofQ_le hK)
    (R.add_le_add hA hL)) (R.le_of_eqv (R.eqv_trans (RE.eqv []
      (e1 := .add (.const (invSucc (3 * k + 2))) (.add (.const (invSucc (3 * k + 2) +
        invSucc (6 * k + 5))) (.const (invSucc (6 * k + 5)))))
      (e2 := .const (invSucc (3 * k + 2) + (invSucc (3 * k + 2) + invSucc (6 * k + 5)) +
        invSucc (6 * k + 5))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, invSucc,
            Int.natCast_mul]; first | iring | (push_cast; iring)) (R.ofQ_eqv (quarter_sum k)))))))

theorem sub2_alg (G A B : Cx) : Eqv (A + -B) ((G + -B) + -(G + -A)) :=
  ⟨RE.eqv [G.re, A.re, B.re] (e1 := .add (.var 1) (.neg (.var 2)))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 0) (.neg (.var 1)))))
    fun v => by qring,
   RE.eqv [G.im, A.im, B.im] (e1 := .add (.var 1) (.neg (.var 2)))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 0) (.neg (.var 1)))))
    fun v => by qring⟩

/-- **`∫₃^{n+3} (θ(u) − u)/u² du` is a Cauchy sequence.** -/
theorem tsum_cauchy (k : Nat) : ∀ n m, nC k ≤ n → nC k ≤ m →
    R.Le (norm (tsum (ctr 1 0) n + -tsum (ctr 1 0) m))
      (R.ofQ (invSucc k) + R.ofQ (invSucc k)) := by
  have h := tsum_close k
  intro n m hn hm
  exact R.le_of_eqv_of_le (norm_respects (sub2_alg (gH (Tk k) (Tk k + 1) (ctr 1 0)) _ _))
    (R.le_trans (norm_add_le _ _) (R.add_le_add (h m hm) (R.le_of_eqv_of_le (norm_neg _)
      (h n hn))))

end Cx

end TDLean.Constructive
