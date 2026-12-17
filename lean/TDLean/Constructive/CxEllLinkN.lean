/-
  TDLean.Constructive.CxEllLinkN -- **C3-4, the analytic link, part 4: `D` stays bounded near the
  lattice point `0`** (the analytic input of step C4), choice-free.

  * **`Cx.ent_lip0`**: an entire function is Lipschitz from `0` on the unit disk,
    `‖F(z) − F(0)‖ ≤ L‖z‖` — the local estimate (`Cx.duc_lip`) chained along `z_i = (i/(m+1))z`;
    with `θ₁(0) = 0` this gives `‖θ₁(πz)‖ ≤ L‖z‖` (`Cx.lnkT_lip`);
  * `‖w‖·‖1/w‖ ≤ 2` (`Cx.lnk_nmi`; `‖·‖` is the `ℓ¹` norm);
  * **the masked first series**: `Hs1(z) = e^{−π|z|²}/z + Σ_{γ≠0} e^{−π|z+γ|²}/(z+γ)`
    (`Cx.Hs1_split`), and on `‖z‖ ≤ 1/2` the masked sum is bounded independently of the rate `k`
    (`Cx.lnkMk_dom`: `‖z + γ‖ ≥ 1/2` for `γ ≠ 0`);
  * **`Cx.lnkD_bd0`**: `‖D(z)‖ ≤ C` for every `z` off `L` with `‖z‖ ≤ 1/2` (any rate), and the same
    for the Fourier integrands (`Cx.lnkG_bd0`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllLinkF
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Lipschitz from `0` by telescoping -/

/-- The points `z_i = (i/(m+1)) z`. -/
abbrev telP (m i : Nat) (z : Cx) : Cx := ofR (R.ofQ (mq i * invSucc m)) * z

theorem tel_c0 (m i : Nat) : Q.Le 0 (mq i * invSucc m) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)

theorem tel_c1 {m i : Nat} (h : i ≤ m + 1) : Q.Le (mq i * invSucc m) 1 := by
  have h' : (i : Int) ≤ ((m + 1 : Nat) : Int) := Int.ofNat_le.mpr h
  unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]
  push_cast
  omega

theorem tel_step_q (m i : Nat) : Q.Eqv (mq (i + 1) * invSucc m) (mq i * invSucc m + invSucc m) := by
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; push_cast; iring

theorem tel_last_q (m : Nat) : Q.Eqv (mq (m + 1) * invSucc m) 1 := by
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem tel_zero_q (m : Nat) : Q.Eqv (mq 0 * invSucc m) 0 := by
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; iring

theorem tel_norm {c : Q} (hc : Q.Le 0 c) (z : Cx) : R.Eqv (norm (ofR (R.ofQ c) * z)) (R.ofQ c * norm z) :=
  R.eqv_trans (norm_ofR_mul _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le hc)) (R.eqv_refl _))

theorem tel_le1 {c : Q} (hc0 : Q.Le 0 c) (hc1 : Q.Le c 1) {X : R} (hX0 : R.Le (R.ofQ 0) X) :
    R.Le (R.ofQ c * X) X :=
  R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hc1) hX0) (R.le_of_eqv (RE.eqv [X] (e1 := .mul (.const 1) (.var 0))
    (e2 := .var 0) fun v => by qrell))

theorem tel_ball {m i : Nat} (h : i ≤ m + 1) {z : Cx} (hz : Ball 1 z) : Ball 1 (telP m i z) :=
  R.le_trans (R.le_of_eqv (tel_norm (tel_c0 m i) z)) (R.le_trans (tel_le1 (tel_c0 m i) (tel_c1 h)
    (norm_nonneg z)) hz)

theorem tel_diff (m i : Nat) (z : Cx) :
    Eqv (telP m (i + 1) z + -telP m i z) (ofR (R.ofQ (invSucc m)) * z) := by
  have e : Eqv (ofR (R.ofQ (mq (i + 1) * invSucc m))) (ofR (R.ofQ (mq i * invSucc m)) + ofR (R.ofQ (invSucc m))) :=
    eqv_trans (ofR_respects' (R.eqv_trans (R.ofQ_eqv (tel_step_q m i)) (R.eqv_symm R.ofQ_add))) (ofR_add _ _)
  refine eqv_trans (add_respects (mul_respects e (eqv_refl _)) (eqv_refl _)) ?_
  exact CE.eqv [ofR (R.ofQ (mq i * invSucc m)), ofR (R.ofQ (invSucc m)), z]
    (e1 := .add (.mul (.add (.var 0) (.var 1)) (.var 2)) (.neg (.mul (.var 0) (.var 2))))
    (e2 := .mul (.var 1) (.var 2)) (fun v => by cering) (fun v => by cering)

section tele
variable {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {m L : Nat}
  (hloc : ∀ a b, Ball 1 a → Ball 1 b → R.Le (norm (a + -b)) (R.ofQ (invSucc m)) →
    R.Le (norm (F a + -F b)) (R.ofQ (mq L) * norm (a + -b)))

include hFe hloc in
theorem tel_ind {z : Cx} (hz : Ball 1 z) : ∀ i, i ≤ m + 1 →
    R.Le (norm (F (telP m i z) + -F (ofR (R.ofQ 0)))) (R.ofQ (mq L) * (R.ofQ (mq i * invSucc m) * norm z))
  | 0, _ => by
    have e0 : Eqv (telP m 0 z) (ofR (R.ofQ 0)) :=
      eqv_trans (mul_respects (ofR_respects' (R.ofQ_eqv (tel_zero_q m))) (eqv_refl _)) (zero_mul_eqv z)
    refine R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (hFe e0) (eqv_refl _))
      (sub_self_zero _)))) ?_
    exact R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg (R.ofQ_le (tel_c0 m 0)) (norm_nonneg z))
  | i + 1, hi => by
    have ih := tel_ind hz i (Nat.le_of_succ_le hi)
    have hd : R.Le (norm (telP m (i + 1) z + -telP m i z)) (R.ofQ (invSucc m) * norm z) :=
      R.le_of_eqv (R.eqv_trans (norm_respects (tel_diff m i z)) (tel_norm (invSucc_nonneg m) z))
    have hd1 : R.Le (norm (telP m (i + 1) z + -telP m i z)) (R.ofQ (invSucc m)) :=
      R.le_trans hd (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg m)) hz) (R.le_of_eqv
        (RE.eqv [] (e1 := .mul (.const (invSucc m)) (.const (mq 1))) (e2 := .const (invSucc m)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul];
          push_cast; iring)))
    have st := hloc _ _ (tel_ball hi hz) (tel_ball (Nat.le_of_succ_le hi) hz) hd1
    refine R.le_trans (R.le_of_eqv (norm_respects (eqv_symm (bzodd_alg _ _ _)))) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add (R.le_trans st (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hd)) ih)
        (R.le_of_eqv ?_)))
    exact RE.eqv [norm z] (e1 := .add (.mul (.const (mq L)) (.mul (.const (invSucc m)) (.var 0)))
      (.mul (.const (mq L)) (.mul (.const (mq i * invSucc m)) (.var 0))))
      (e2 := .mul (.const (mq L)) (.mul (.const (mq (i + 1) * invSucc m)) (.var 0))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
          invSucc, Int.natCast_mul]; push_cast; iring

include hFe hloc in
/-- **Lipschitz from `0`** on the unit disk. -/
theorem tel_lip {z : Cx} (hz : Ball 1 z) :
    R.Le (norm (F z + -F (ofR (R.ofQ 0)))) (R.ofQ (mq L) * norm z) := by
  have h := tel_ind hFe hloc hz (m + 1) (Nat.le_refl _)
  have e : Eqv (telP m (m + 1) z) z :=
    eqv_trans (mul_respects (ofR_respects' (R.ofQ_eqv (tel_last_q m))) (eqv_refl _)) (one_mul_eqv z)
  refine R.le_of_eqv_of_le (norm_respects (add_respects (hFe (eqv_symm e)) (eqv_refl _))) (R.le_trans h
    (R.le_of_eqv ?_))
  exact R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_respects (R.ofQ_eqv (tel_last_q m)) (R.eqv_refl _))
    (RE.eqv [norm z] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qrell))

end tele

/-- **An entire function is Lipschitz from `0` on the unit disk.** -/
theorem ent_lip0 {F F' : Cx → Cx} (E : Ent F F') :
    ∃ L : Nat, ∀ z, Ball 1 z → R.Le (norm (F z + -F (ofR (R.ofQ 0)))) (R.ofQ (mq L) * norm z) :=
  ⟨E.B' 1 + 1, fun _ hz => tel_lip (m := E.ω 1 0) (fun e => E.eF e)
    (fun _ _ ha hb hab => duc_lip (D := Ball 1) (F := fun w _ => F w) (fun e h => Ball_respects 1 e h)
      (fun _ _ _ _ e => E.eF e) (E.der 1) (fun w hw => E.bF' 1 w hw) ha hb hab) hz⟩

theorem lnkT_zero : Eqv (lnkT (ofR (R.ofQ 0))) (ofR (R.ofQ 0)) :=
  eqv_trans (ellTh1_congr (mul_zero_eqv _)) ellTh1_zero

/-- **`‖θ₁(πz)‖ ≤ L‖z‖`** on the unit disk. -/
theorem lnkT_lip : ∃ L : Nat, ∀ z, Ball 1 z → R.Le (norm (lnkT z)) (R.ofQ (mq L) * norm z) := by
  obtain ⟨L, hL⟩ := ent_lip0 lnkTEnt
  exact ⟨L, fun z hz => R.le_of_eqv_of_le (norm_respects (eqv_trans (add_zero' _) (add_respects (eqv_refl _)
    (eqv_trans (eqv_symm neg_zero_eqv) (neg_respects (eqv_symm lnkT_zero)))))) (hL z hz)⟩

/-! ## `‖w‖·‖1/w‖ ≤ 2` -/

theorem lnk_nmi (w : Cx) (a : Apart0 w) : R.Le (norm w * norm (inv w a)) (R.ofQ (mq 2)) := by
  have hI := R.inv_nonneg (normSq w) (normSqPB a)
  have hNI := R.mul_inv (normSq w) (normSqPB a)
  have hX2 := R.le_of_le_of_eqv (sq_le_two_sq (R.abs w.re) (R.abs w.im)) (R.add_respects
    (R.add_respects (abs_sq_eqv _) (abs_sq_eqv _)) (R.add_respects (abs_sq_eqv _) (abs_sq_eqv _)))
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (norm_inv_eqv w a))) ?_
  show R.Le ((R.abs w.re + R.abs w.im) * ((R.abs w.re + R.abs w.im) * R.inv (normSq w) (normSqPB a))) _
  generalize R.inv (normSq w) (normSqPB a) = I at hI hNI ⊢
  unfold normSq at hNI
  generalize w.re * w.re + w.im * w.im = N at hNI hX2
  generalize R.abs w.re + R.abs w.im = X at hX2 ⊢
  refine R.le_trans (R.le_of_eqv (RE.eqv [X, I] (e1 := .mul (.var 0) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.var 1)) fun v => by qrell)) (R.le_trans
      (R.mul_le_mul_nonneg hX2 hI) (R.le_of_eqv ?_))
  refine R.eqv_trans (RE.eqv [N, I] (e1 := .mul (.add (.var 0) (.var 0)) (.var 1))
    (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1))) fun v => by qrell) ?_
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) hNI) (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const 1))
    (e2 := .const (mq 2)) fun v => by qrell)

/-! ## The masked first series -/

theorem lnk_int1 (a : Int) (h : a ≠ 0) : R.Le (R.ofQ 1) (R.abs (R.ofQ (ofInt a))) := by
  show R.Le (R.ofQ 1) (R.ofQ (Q.abs (ofInt a)))
  refine R.ofQ_le ?_
  have h1 : 1 ≤ a.natAbs := Nat.pos_of_ne_zero (fun e => h (Int.natAbs_eq_zero.mp e))
  unfold Q.Le Q.abs ofInt
  simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  omega

theorem lnk_lgm1 (a b : Int) (h : ¬ a * a + b * b = 0) : R.Le (R.ofQ 1) (norm (lgm a b)) := by
  show R.Le (R.ofQ 1) (R.abs (R.ofQ (ofInt a)) + R.abs (R.ofQ (ofInt b)))
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => h (by rw [ha, hb]; rfl)
    exact R.le_trans (lnk_int1 b hb) (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (R.ofQ (ofInt b))] (e1 := .var 0)
      (e2 := .add (.const 0) (.var 0)) fun v => by qrell)) (R.add_le_add (R.abs_nonneg _) (R.le_refl _)))
  · exact R.le_trans (lnk_int1 a ha) (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (R.ofQ (ofInt a))] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qrell)) (R.add_le_add (R.le_refl _) (R.abs_nonneg _)))

/-- **`‖z + γ‖ ≥ 1/2`** for `γ ≠ 0`, `‖z‖ ≤ 1/2`. -/
theorem lnk_far {z : Cx} (hz : R.Le (norm z) (R.ofQ (invSucc 1))) (a b : Int) (h : ¬ a * a + b * b = 0) :
    R.Le (R.ofQ (invSucc 1)) (norm (z + lgm a b)) := by
  have t : R.Le (norm (lgm a b)) (norm (z + lgm a b) + R.ofQ (invSucc 1)) :=
    R.le_trans (R.le_of_eqv (norm_respects (CE.eqv [z, lgm a b] (e1 := .var 1)
      (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (fun v => by cering) (fun v => by cering))))
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (norm_neg z) hz)))
  have t2 := R.add_le_add (R.le_trans (lnk_lgm1 a b h) t) (R.le_refl (-R.ofQ (invSucc 1)))
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans t2 (R.le_of_eqv ?_))
  · exact RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.const 1) (.neg (.const (invSucc 1)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, invSucc]; decide
  · exact RE.eqv [norm (z + lgm a b)] (e1 := .add (.add (.var 0) (.const (invSucc 1))) (.neg (.const (invSucc 1))))
      (e2 := .var 0) fun v => by qrell

/-- The masked term `(1 − [γ = 0]) e^{−π|z+γ|²}/(z+γ)`. -/
abbrev lnkMk (k : Nat) (z : Cx) (hz : LA k z) (a b : Int) : Cx := (ofR (R.ofQ 1) + -lzI a b) * hsT k z hz a b

/-- The point mass `[γ = 0] e^{−π|z+γ|²}/(z+γ)`. -/
abbrev lnkM0 (k : Nat) (z : Cx) (hz : LA k z) (a b : Int) : Cx := lzI a b * hsT k z hz a b


theorem lnk_alg4 (K : Nat) (x y : R) :
    R.Eqv (((R.ofQ (mq (2 * K)) * x) * (R.ofQ (mq K) * y)) * R.ofQ (mq (2 * (1 + 1))))
      ((R.ofQ (mq (4 * (2 * K))) * x) * (R.ofQ (mq K) * y)) :=
  RE.eqv [x, y] (e1 := .mul (.mul (.mul (.const (mq (2 * K))) (.var 0)) (.mul (.const (mq K)) (.var 1)))
      (.const (mq (2 * (1 + 1)))))
    (e2 := .mul (.mul (.const (mq (4 * (2 * K)))) (.var 0)) (.mul (.const (mq K)) (.var 1))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]; push_cast; iring

theorem lnk_alg5 (K : Nat) :
    R.Eqv ((R.ofQ (mq (2 * K)) * R.ofQ 1) * (R.ofQ (mq K) * R.ofQ 1)) (R.ofQ (mq (2 * K * K))) :=
  RE.eqv [] (e1 := .mul (.mul (.const (mq (2 * K))) (.const 1)) (.mul (.const (mq K)) (.const 1)))
    (e2 := .const (mq (2 * K * K))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem lnk_half_le1 : R.Le (R.ofQ (invSucc 1)) (R.ofQ (mq 1)) := R.ofQ_le (by unfold Q.Le invSucc mq ofInt; decide)

theorem lnk_dnn (a b : Int) {K1 K2 : Nat} :
    R.Le (R.ofQ 0) ((R.ofQ (mq K1) * bRp 0 (zi a)) * (R.ofQ (mq K2) * bRp 0 (zi b))) :=
  R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _))

theorem lnkM0_dom (k : Nat) (z : Cx) (hz : LA k z) : LPD (lnkM0 k z hz) (hsKA k (cxM z)) (hsKB (cxM z)) :=
  fun a b => R.le_trans (lzI_mul_le a b _) (hsT_dom k (norm_le_cxM z) hz a b)

/-- `Σ [γ = 0] t(γ) = t(0)`. -/
theorem lnkM0_sum (k : Nat) (z : Cx) (hz : LA k z) : Eqv (LS2 _ (lnkM0_dom k z hz)) (hsT k z hz 0 0) := by
  unfold LS2
  refine eqv_trans (bzs_single _ fun a ha => bzs_zero _ fun m =>
    eqv_trans (add_respects (lzI_off _ _ (Or.inl ha) _) (lzI_off _ _ (Or.inl ha) _)) (zero_add' _)) ?_
  refine eqv_trans (bzs_single _ fun b hb => lzI_off _ _ (Or.inr hb) _) ?_
  show Eqv (ofR (R.ofQ (if (0 : Int) * 0 + 0 * 0 = 0 then 1 else 0)) * hsT k z hz 0 0) _
  rw [if_pos (show (0 : Int) * 0 + 0 * 0 = 0 from rfl)]
  exact one_mul_eqv' _

section gauss
/-! The Gaussian domination on the unit disk, with its constant kept abstract (`K = shKc 1 0 * latKP 7`). -/
variable {lnkKc : Nat} (lnk_g0 : ∀ {z : Cx}, R.Le (norm z) (R.ofQ (mq 1)) → ∀ a b : Int,
  R.Le (norm (cgs (z + lgm a b))) ((R.ofQ (mq (2 * lnkKc)) * bRp 0 (zi a)) * (R.ofQ (mq lnkKc) * bRp 0 (zi b))))

include lnk_g0 in
/-- **The masked terms are dominated independently of the rate** on `‖z‖ ≤ 1/2`. -/
theorem lnkMk_dom (k : Nat) {z : Cx} (hz : LA k z) (hz2 : R.Le (norm z) (R.ofQ (invSucc 1))) :
    LPD (lnkMk k z hz) (4 * (2 * lnkKc)) lnkKc := fun a b => by
  show R.Le (norm ((ofR (R.ofQ 1) + -ofR (R.ofQ (if a * a + b * b = 0 then 1 else 0))) * hsT k z hz a b)) _
  by_cases hN : a * a + b * b = 0
  · rw [if_pos hN]
    exact R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (mul_respects (sub_self_zero _) (eqv_refl _))
      (zero_mul_eqv _)))) (lnk_dnn a b)
  · rw [if_neg hN]
    have e1 : Eqv ((ofR (R.ofQ 1) + -ofR (R.ofQ 0)) * hsT k z hz a b)
        (cgs (z + lgm a b) * inv (z + lgm a b) ⟨1, lnk_far hz2 a b hN⟩) :=
      eqv_trans (mul_respects (eqv_symm (eqv_trans (add_zero' _) (add_respects (eqv_refl _) (eqv_symm neg_zero_eqv))))
        (eqv_refl _)) (eqv_trans (one_mul_eqv _) (mul_respects (eqv_refl _) (inv_respects (eqv_refl _) _ _)))
    refine R.le_trans (R.le_of_eqv (norm_respects e1)) (R.le_trans (norm_mul_le _ _) (R.le_trans
      (R.mul_le_mul_nonneg (lnk_g0 (R.le_trans hz2 lnk_half_le1) a b) (norm_nonneg _)) ?_))
    exact R.le_trans (R.mul_le_mul_left' (lnk_dnn a b) (inv_bdK ⟨1, lnk_far hz2 a b hN⟩ rfl))
      (R.le_of_eqv (lnk_alg4 _ _ _))

include lnk_g0 in
/-- **`Hs1(z) = e^{−π|z|²}/z + Σ_{γ≠0}`** (masked sum). -/
theorem Hs1_split (k : Nat) {z : Cx} (hz : LA k z) (hz2 : R.Le (norm z) (R.ofQ (invSucc 1))) :
    Eqv (Hs1 k z hz) (hsT k z hz 0 0 + LS2 _ (lnkMk_dom lnk_g0 k hz hz2)) := by
  have h0 := lnkM0_dom k z hz
  have hm := lnkMk_dom lnk_g0 k hz hz2
  have hs := lpd_add h0 hm
  have e : Eqv (Hs1 k z hz) (LS2 _ hs) :=
    LS2_congr (hsT_dom k (norm_le_cxM z) hz) hs fun a b => CE.eqv [lzI a b, hsT k z hz a b] (e1 := .var 1)
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.add (.const 1) (.neg (.var 0))) (.var 1)))
      (fun v => by cering) (fun v => by cering)
  exact eqv_trans e (eqv_trans (LS2_add h0 hm hs) (add_respects (lnkM0_sum k z hz) (eqv_refl _)))

/-! ## `D` is bounded near `0` -/

theorem lnk_lgm00 (z : Cx) : Eqv (z + lgm 0 0) z :=
  eqv_symm (add_zero' z)

include lnk_g0 in
theorem lnk_cgs_bd (z : Cx) (hz : R.Le (norm z) (R.ofQ (mq 1))) :
    R.Le (norm (cgs (z + lgm 0 0))) (R.ofQ (mq (2 * lnkKc * lnkKc))) := by
  refine R.le_trans (lnk_g0 hz 0 0) (R.le_trans (rmul_le2 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (bRp_le1 0 (zi 0))) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (bRp_le1 0 (zi 0)))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (by unfold Q.Le; decide)))
    (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.rpow_nonneg _ _))) (R.le_of_eqv (lnk_alg5 _)))

theorem lnk_h00_alg (T c i : Cx) : Eqv (T * (c * i)) (c * (T * i)) :=
  CE.eqv [T, c, i] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun v => by cering) (fun v => by cering)

include lnk_g0 in
/-- **`‖θ₁(πz)·e^{−π|z|²}/z‖` is bounded** on `‖z‖ ≤ 1/2`. -/
theorem lnk_Th00 {L : Nat} (hL : ∀ z, Ball 1 z → R.Le (norm (lnkT z)) (R.ofQ (mq L) * norm z)) (k : Nat)
    {z : Cx} (hz : LA k z) (hz2 : R.Le (norm z) (R.ofQ (invSucc 1))) :
    R.Le (norm (lnkT z * hsT k z hz 0 0)) (R.ofQ (mq (2 * lnkKc * lnkKc * (L * 2)))) := by
  have hz1 : R.Le (norm z) (R.ofQ (mq 1)) := R.le_trans hz2 lnk_half_le1
  have hT : R.Le (norm (lnkT z)) (R.ofQ (mq L) * norm (z + lgm 0 0)) :=
    R.le_trans (hL z hz1) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (norm_respects (eqv_symm (lnk_lgm00 z)))))
  have hTi : R.Le (norm (lnkT z * inv (z + lgm 0 0) ⟨k, hz 0 0⟩)) (R.ofQ (mq (L * 2))) := by
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg hT (norm_nonneg _)) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm (z + lgm 0 0), norm (inv (z + lgm 0 0) ⟨k, hz 0 0⟩)]
      (e1 := .mul (.mul (.const (mq L)) (.var 0)) (.var 1)) (e2 := .mul (.const (mq L)) (.mul (.var 0) (.var 1)))
      fun v => by qrell)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (lnk_nmi _ _))
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq L)) (.const (mq 2))) (e2 := .const (mq (L * 2)))
          fun v => by qrell)))
  exact R.le_of_eqv_of_le (norm_respects (lnk_h00_alg _ _ _)) (bd_mul (lnk_cgs_bd lnk_g0 z hz1) hTi)


theorem lnk_im_bd {z : Cx} (hz : R.Le (norm z) (R.ofQ (mq 1))) :
    R.Le (norm (cI * ofR (R.ofQ 2 * R.pi * z.im))) (R.ofQ (mq (1 * (2 * 4 * 1)))) := by
  have e : Eqv (ofR (R.ofQ 2 * R.pi * z.im)) (ofR (R.ofQ 2) * ofR R.pi * ofR z.im) :=
    eqv_trans (ofR_mul' _ _) (mul_respects (ofR_mul' _ _) (eqv_refl _))
  have h2 : R.Le (norm (ofR (R.ofQ 2))) (R.ofQ (mq 2)) :=
    R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (by unfold Q.Le; decide)))
      (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))
  have hi : R.Le (norm (ofR z.im)) (R.ofQ (mq 1)) := R.le_of_eqv_of_le (norm_ofR _) (R.le_trans (abs_im_le z) hz)
  exact bd_mul sh3_cI_le (R.le_of_eqv_of_le (norm_respects e) (bd_mul (bd_mul h2 sh3_pi_le) hi))

theorem lnkD_bd_alg (T H1 H2 Y P Td : Cx) :
    Eqv (T * (H1 + -(cI * H2) + -Y) + -(P * Td)) (T * H1 + (-(T * (cI * H2)) + -(T * Y)) + -(P * Td)) :=
  CE.eqv [T, H1, H2, Y, P, Td]
    (e1 := .add (.mul (.var 0) (.add (.add (.var 1) (.neg (.mul .ci (.var 2)))) (.neg (.var 3))))
      (.neg (.mul (.var 4) (.var 5))))
    (e2 := .add (.add (.mul (.var 0) (.var 1)) (.add (.neg (.mul (.var 0) (.mul .ci (.var 2))))
      (.neg (.mul (.var 0) (.var 3))))) (.neg (.mul (.var 4) (.var 5))))
    (fun v => by cering) (fun v => by cering)

include lnk_g0 in
/-- **`D` is bounded near the lattice point `0`**: `‖D(z)‖ ≤ C` for `z` off `L`, `‖z‖ ≤ 1/2`,
  whatever the rate. -/
theorem lnkD_bdK {L BT BTd H2 : Nat} (hL : ∀ z, Ball 1 z → R.Le (norm (lnkT z)) (R.ofQ (mq L) * norm z))
    (hBT : ∀ z, Ball 1 z → R.Le (norm (lnkT z)) (R.ofQ (mq BT)))
    (hBTd : ∀ z, Ball 1 z → R.Le (norm (lnkTd z)) (R.ofQ (mq BTd)))
    (hH2 : ∀ z, R.Le (norm (Hs2 z)) (R.ofQ (mq H2))) :
    ∃ C : Nat, ∀ k z (hz : LA k z), R.Le (norm z) (R.ofQ (invSucc 1)) →
    R.Le (norm (lnkD k z hz)) (R.ofQ (mq C)) := by
  apply Exists.intro
  intro k z hz hz2
  have hz1 : R.Le (norm z) (R.ofQ (mq 1)) := R.le_trans hz2 lnk_half_le1
  have bT := hBT z hz1
  have bTd := hBTd z hz1
  have bH1 : R.Le (norm (lnkT z * Hs1 k z hz)) (R.ofQ (mq (2 * lnkKc * lnkKc * (L * 2) + BT * (16 * ((4 * (2 * lnkKc)) * lnkKc))))) :=
    R.le_of_eqv_of_le (norm_respects (eqv_trans (mul_respects (eqv_refl _) (Hs1_split lnk_g0 k hz hz2))
      (CE.eqv [lnkT z, hsT k z hz 0 0, LS2 _ (lnkMk_dom lnk_g0 k hz hz2)] (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
        (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (fun v => by cering) (fun v => by cering))))
      (bd_add (lnk_Th00 lnk_g0 hL k hz hz2) (bd_mul bT (ls2_bd (lnkMk_dom lnk_g0 k hz hz2))))
  have bH2 := bd_neg (bd_mul bT (bd_mul sh3_cI_le (hH2 z)))
  have bY := bd_neg (bd_mul bT (lnk_im_bd hz1))
  have bP := bd_neg (bd_mul sh3_pi_le bTd)
  have h := bd_add (bd_add bH1 (bd_add bH2 bY)) bP
  have e : Eqv (lnkD k z hz) (lnkT z * Hs1 k z hz + (-(lnkT z * (cI * Hs2 z)) +
      -(lnkT z * (cI * ofR (R.ofQ 2 * R.pi * z.im)))) + -(ofR R.pi * lnkTd z)) :=
    eqv_trans (lnkD_eq k z hz) (lnkD_bd_alg _ _ _ _ _ _)
  exact R.le_of_eqv_of_le (norm_respects e) h

end gauss

/-- **`D` is bounded near the lattice point `0`**: `‖D(z)‖ ≤ C` for `z` off `L`, `‖z‖ ≤ 1/2`,
  whatever the rate. -/
theorem lnkD_bd0 : ∃ C : Nat, ∀ k z (hz : LA k z), R.Le (norm z) (R.ofQ (invSucc 1)) →
    R.Le (norm (lnkD k z hz)) (R.ofQ (mq C)) := by
  obtain ⟨L, hL⟩ := lnkT_lip
  exact lnkD_bdK (lnkKc := shKc 1 0 * latKP 7) (BT := lnkTEnt.B 1) (BTd := lnkTdEnt.B 1)
    (H2 := 16 * (duKA * duKB)) (fun hz a b => sh_g0 hz a b) hL (lnkTEnt.bF 1) (lnkTdEnt.bF 1) Hs2_bdB

/-- **The Fourier integrands are bounded near `0`.** -/
theorem lnkG_bd0 (n : Int) : ∃ C : Nat, ∀ k z (hz : LA k z), R.Le (norm z) (R.ofQ (invSucc 1)) →
    R.Le (norm (lnkG n k z hz)) (R.ofQ (mq C)) := by
  obtain ⟨C, hC⟩ := lnkD_bd0
  exact ⟨_, fun k z hz hz2 => bd_mul (hC k z hz hz2) ((lnkPEnt (-(2 * n + 1))).bF 1 z
    (R.le_trans hz2 lnk_half_le1))⟩

end Cx

end TDLean.Constructive
