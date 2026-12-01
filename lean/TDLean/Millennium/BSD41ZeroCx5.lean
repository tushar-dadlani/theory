/-
  TDLean.Millennium.BSD41ZeroCx5 -- **`L(y² = x³ − 1681x, 1) = 0`, choice-free: the CM shift and the decay of
  the rotated Eichler integral `R`** (`BSD41ZeroCx1`).

  * `aW32_mod4Z41`: `a_n(32a2) ≠ 0` only for `n ≡ 1 (mod 4)` (from the primary-lattice form `tcP`);
  * for such a table, **`RZ41_shiftI`**: `R(w − i) = i R(w)` and `RZ41_shiftI'`: `R(w + i) = −i R(w)`, and
    **`RZ41_shiftInt`**: `R(w − k i) = iᵏ R(w)` for `k : ℤ` (`iᵏ` as `gZ41 (K41.ipow k)`);
  * **`RZ41_decay`**: `‖R(w)‖ ≤ 16B/(Y+1)²` for `Re w ≥ Y + 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSD41ZeroCx1
import TDLean.Constructive.CxThetaI

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## `aₙ(32a2) = 0` unless `n ≡ 1 (mod 4)` -/

theorem nrm_mod4Z41e {x y : Int} {n : Nat}
    (h : y % 2 = 0 ∧ (x + y) % 4 = 1 ∧ x ^ 2 + y ^ 2 = (n : Int)) : n % 4 = 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hx : x = 2 * (x / 2) + 1 := by omega
  have hy : y = 2 * (y / 2) := by omega
  generalize x / 2 = a at hx
  generalize y / 2 = b at hy
  have e : (n : Int) = 4 * (a * a + a + b * b) + 1 := by rw [← h3, hx, hy]; ring
  generalize a * a + a + b * b = t at e
  omega

theorem tcP_zeroZ41e {n : Nat} (h : ¬ n % 4 = 1) : CF.tcP n = 0 :=
  CF.tcBox_zero fun x y _ _ => by
    unfold CF.tcQw
    by_cases hc : y % 2 = 0 ∧ (x + y) % 4 = 1 ∧ x ^ 2 + y ^ 2 = (n : Int)
    · exact absurd (nrm_mod4Z41e hc) h
    · rw [if_neg hc]

/-- **`aₙ(y² = x³ − x) = 0` unless `n ≡ 1 (mod 4)`.** -/
theorem aW32_mod4Z41 (m : Nat) : CF.aN CF.W32 (m + 1) = 0 ∨ (m + 1) % 4 = 1 :=
  if h : (m + 1) % 4 = 1 then Or.inr h else
    Or.inl (by rw [CF.aN_W32_eq _ (Nat.succ_pos m), CF.thetaCoeff_eq_tcP]; exact tcP_zeroZ41e h)

/-! ## `e^{iΛₘ} = i` for `m + 1 ≡ 1 (mod 4)` -/

theorem lam4_eqvZ41e (j : Nat) : R.Eqv (LamZ41 (4 * j)) (R.pi * R.ofQ (mq (2 * j)) + R.piHalf) := by
  show R.Eqv ((R.piHalf + R.piHalf) * R.ofQ (mq (4 * j + 1) * invSucc 1))
    ((R.piHalf + R.piHalf) * R.ofQ (mq (2 * j)) + R.piHalf)
  exact RE.eqv [R.piHalf] (e1 := .mul (.add (.var 0) (.var 0)) (.const (mq (4 * j + 1) * invSucc 1)))
    (e2 := .add (.mul (.add (.var 0) (.var 0)) (.const (mq (2 * j)))) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq,
        ofInt, invSucc]; push_cast; ring

theorem alt_evenZ41e (j : Nat) : R.Eqv (R.ofQ (alt (2 * j))) (R.ofQ 1) := by
  have h := alt_add2 0 j
  rw [Nat.zero_add] at h
  exact h

theorem cos_lam4Z41e (j : Nat) : R.Eqv (R.cos (LamZ41 (4 * j))) (R.ofQ 0) := by
  obtain ⟨c, s⟩ := cos_pin (2 * j)
  refine R.eqv_trans (R.cos_respects (lam4_eqvZ41e j)) (R.eqv_trans (R.cos_add _ _) ?_)
  refine R.eqv_trans (R.add_respects (R.mul_respects c R.cos_piHalf) (R.neg_respects (R.mul_respects s R.sin_piHalf))) ?_
  exact RE.eqv [] (e1 := .add (.mul (.const (alt (2 * j))) (.const 0)) (.neg (.mul (.const 0) (.const 1))))
    (e2 := .const 0) fun v => by simp only [RE.ev]; qeq

theorem sin_lam4Z41e (j : Nat) : R.Eqv (R.sin (LamZ41 (4 * j))) (R.ofQ 1) := by
  obtain ⟨c, s⟩ := cos_pin (2 * j)
  refine R.eqv_trans (R.sin_respects (lam4_eqvZ41e j)) (R.eqv_trans (R.sin_add _ _) ?_)
  refine R.eqv_trans (R.add_respects (R.mul_respects s R.cos_piHalf) (R.mul_respects (R.eqv_trans c (alt_evenZ41e j))
    R.sin_piHalf)) ?_
  exact RE.eqv [] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.const 1)))
    (e2 := .const 1) fun v => by simp only [RE.ev]; decide

/-- `e^{iΛ_{4j}} = i`. -/
theorem expI_Z41e (j : Nat) : Eqv (exp ⟨R.ofQ 0, LamZ41 (4 * j)⟩) I :=
  ⟨R.eqv_trans (R.mul_respects R.exp_zero (cos_lam4Z41e j)) (RE.eqv [] (e1 := .mul (.const 1) (.const 0))
      (e2 := .const 0) fun v => by simp only [RE.ev]; decide),
   R.eqv_trans (R.mul_respects R.exp_zero (sin_lam4Z41e j)) (RE.eqv [] (e1 := .mul (.const 1) (.const 1))
      (e2 := .const 1) fun v => by simp only [RE.ev]; decide)⟩

/-! ## The shift `w ↦ w − i` -/

theorem clI_Z41e (k : Nat) (w : Cx) : Eqv (clZ41 k (w + -I)) (clZ41 k w + -I) :=
  ⟨R.eqv_trans (R.add_respects (R.eqv_refl _) (R.rpos_respects (RE.eqv [w.re]
      (e1 := .add (.add (.var 0) (.neg (.const 0))) (.neg (.const (invSucc k))))
      (e2 := .add (.var 0) (.neg (.const (invSucc k)))) fun v => by qrc)))
    (RE.eqv [R.rpos (w.re + -R.ofQ (invSucc k))] (e1 := .add (.const (invSucc k)) (.var 0))
      (e2 := .add (.add (.const (invSucc k)) (.var 0)) (.neg (.const 0))) fun v => by qrc),
   R.eqv_refl _⟩

theorem ofRI_Z41e (L : R) : Eqv (ofR L * I) ⟨R.ofQ 0, L⟩ :=
  ⟨RE.eqv [L] (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.const 0) (.const 1)))) (e2 := .const 0)
      fun v => by qrc,
   RE.eqv [L] (e1 := .add (.mul (.var 0) (.const 1)) (.mul (.const 0) (.const 0))) (e2 := .var 0)
      fun v => by qrc⟩

theorem exp_shiftZ41e (L : R) (c : Cx) :
    Eqv (exp (-(ofR L) * (c + -I))) (exp (-(ofR L) * c) * exp ⟨R.ofQ 0, L⟩) := by
  refine eqv_trans (exp_respects ?_) (exp_add _ _)
  refine eqv_trans (CE.eqv [ofR L, c] (e1 := .mul (.neg (.var 0)) (.add (.var 1) (.neg .ci)))
    (e2 := .add (.mul (.neg (.var 0)) (.var 1)) (.mul (.var 0) .ci)) (fun v => by cering) (fun v => by cering)) ?_
  exact add_respects (eqv_refl _) (ofRI_Z41e L)

theorem zero_termZ41e (x Y : Cx) : Eqv (ofZ 0 * x * Y) (ofR (R.ofQ 0)) :=
  eqv_trans (mul_respects (ofZ_zero_mul x) (eqv_refl _)) (zero_mul_eqv _)

theorem rt_shiftZ41e {a : Nat → Int} (ha4 : ∀ m, a (m + 1) = 0 ∨ (m + 1) % 4 = 1) (m : Nat) (c : Cx) :
    Eqv (rtZ41 a m (c + -I)) (I * rtZ41 a m c) := by
  rcases ha4 m with h | h
  · show TDLean.Constructive.Cx.Eqv (ofZ (a (m + 1)) * _ * _) (I * (ofZ (a (m + 1)) * _ * _))
    rw [h]
    exact eqv_trans (zero_termZ41e _ _) (eqv_symm (eqv_trans (mul_respects (eqv_refl _) (zero_termZ41e _ _))
      (mul_zero_eqv _)))
  · have hm : m = 4 * (m / 4) := by omega
    generalize m / 4 = j at hm
    subst hm
    show Cx.Eqv (ofZ (a (4 * j + 1)) * ofR (R.ofQ (invSucc (4 * j))) * exp (-(ofR (LamZ41 (4 * j))) * (c + -I)))
      (I * (ofZ (a (4 * j + 1)) * ofR (R.ofQ (invSucc (4 * j))) * exp (-(ofR (LamZ41 (4 * j))) * c)))
    refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (exp_shiftZ41e _ c) (mul_respects (eqv_refl _)
      (expI_Z41e j)))) ?_
    exact CE.eqv [ofZ (a (4 * j + 1)), ofR (R.ofQ (invSucc (4 * j))), exp (-(ofR (LamZ41 (4 * j))) * c)]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) .ci)) (e2 := .mul .ci (.mul (.mul (.var 0) (.var 1)) (.var 2)))
      (fun v => by cering) (fun v => by cering)

section Shift
variable {a : Nat → Int} {B : Nat} (hc : CBd a B) (ha4 : ∀ m, a (m + 1) = 0 ∨ (m + 1) % 4 = 1)

include ha4 in
/-- **The CM shift**: `R(w − i) = i R(w)`. -/
theorem RZ41_shiftI (k : Nat) (w : Cx) : Eqv (RZ41 a hc k (w + -I)) (I * RZ41 a hc k w) :=
  eqv_trans (dLim_congr (rtZ41_dbound hc k (w + -I)) (DBound_cmul I (rtZ41_dbound hc k w)) fun m =>
    eqv_trans (rtZ41_respects a m (clI_Z41e k w)) (rt_shiftZ41e ha4 m _)) (dLim_cmul I (rtZ41_dbound hc k w) _)

include ha4 in
/-- `R(w + i) = −i R(w)`. -/
theorem RZ41_shiftI' (k : Nat) (w : Cx) : Eqv (RZ41 a hc k (w + I)) (-(I * RZ41 a hc k w)) := by
  have h := RZ41_shiftI hc ha4 k (w + I)
  have e : Eqv (RZ41 a hc k (w + I + -I)) (RZ41 a hc k w) :=
    RZ41_respects a hc k (CE.eqv [w] (e1 := .add (.add (.var 0) .ci) (.neg .ci)) (e2 := .var 0)
      (fun v => by cering) (fun v => by cering))
  have h2 : Eqv (RZ41 a hc k w) (I * RZ41 a hc k (w + I)) := eqv_trans (eqv_symm e) h
  generalize RZ41 a hc k (w + I) = X at h2 ⊢
  exact eqv_trans (CE.eqv [X] (e1 := .var 0) (e2 := .neg (.mul .ci (.mul .ci (.var 0))))
    (fun v => by cering) (fun v => by cering)) (neg_respects (mul_respects (eqv_refl _) (eqv_symm h2)))

end Shift

/-! ## Integer shifts -/

/-- A Gaussian integer as a complex number. -/
def gZ41 (v : K41.GI) : Cx := ⟨R.ofQ (ofInt v.1), R.ofQ (ofInt v.2)⟩

theorem gZ41_eq (v : K41.GI) : Eqv (gZ41 v) (ofZ v.1 + ofZ v.2 * I) :=
  ⟨RE.eqv [] (e1 := .const (ofInt v.1)) (e2 := .add (.const (ofInt v.1)) (.add (.mul (.const (ofInt v.2)) (.const 0))
      (.neg (.mul (.const 0) (.const 1))))) fun v => by simp only [RE.ev]; unfold Q.Eqv ofInt; simp only [add_num,
        add_den, mul_num, mul_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; ring,
   RE.eqv [] (e1 := .const (ofInt v.2)) (e2 := .add (.const 0) (.add (.mul (.const (ofInt v.2)) (.const 1))
      (.mul (.const 0) (.const 0)))) fun v => by simp only [RE.ev]; unfold Q.Eqv ofInt; simp only [add_num,
        add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; ring⟩

theorem gZ41_gmul (a b : K41.GI) : Eqv (gZ41 (K41.gmul a b)) (gZ41 a * gZ41 b) :=
  ⟨RE.eqv [] (e1 := .const (ofInt (a.1 * b.1 - a.2 * b.2)))
      (e2 := .add (.mul (.const (ofInt a.1)) (.const (ofInt b.1))) (.neg (.mul (.const (ofInt a.2)) (.const (ofInt b.2)))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv ofInt; simp only [add_num, add_den, mul_num, mul_den, neg_num,
        neg_den]; push_cast; ring,
   RE.eqv [] (e1 := .const (ofInt (a.1 * b.2 + a.2 * b.1)))
      (e2 := .add (.mul (.const (ofInt a.1)) (.const (ofInt b.2))) (.mul (.const (ofInt a.2)) (.const (ofInt b.1))))
      fun v => by simp only [RE.ev]; unfold Q.Eqv ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; ring⟩

theorem gZ41_I : Eqv (gZ41 (0, 1)) I :=
  ⟨RE.eqv [] (e1 := .const (ofInt 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide,
   RE.eqv [] (e1 := .const (ofInt 1)) (e2 := .const 1) fun v => by simp only [RE.ev]; decide⟩

theorem gZ41_negI : Eqv (gZ41 (0, -1)) (-I) :=
  ⟨RE.eqv [] (e1 := .const (ofInt 0)) (e2 := .neg (.const 0)) fun v => by simp only [RE.ev]; decide,
   RE.eqv [] (e1 := .const (ofInt (-1))) (e2 := .neg (.const 1)) fun v => by simp only [RE.ev]; decide⟩

theorem gZ41_one : Eqv (gZ41 (1, 0)) (ofR (R.ofQ 1)) :=
  ⟨RE.eqv [] (e1 := .const (ofInt 1)) (e2 := .const 1) fun v => by simp only [RE.ev]; decide,
   RE.eqv [] (e1 := .const (ofInt 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide⟩

theorem ipow_modZ41e (k : Int) : K41.ipow k = K41.ipow (k % 4) := by
  unfold K41.ipow; rw [Int.emod_emod_of_dvd _ (by decide)]

theorem ipow_succ_smallZ41e : ∀ t : Nat, t < 4 → K41.ipow ((t : Int) + 1) = K41.gmul (0, 1) (K41.ipow t) := by
  decide +kernel

theorem ipow_pred_smallZ41e : ∀ t : Nat, t < 4 → K41.ipow ((t : Int) - 1) = K41.gmul (0, -1) (K41.ipow t) := by
  decide +kernel

theorem ipow_succZ41e (k : Int) : K41.ipow (k + 1) = K41.gmul (0, 1) (K41.ipow k) := by
  have h0 : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
  have h4 : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
  have ht : k % 4 = ((k % 4).toNat : Int) := (Int.toNat_of_nonneg h0).symm
  generalize (k % 4).toNat = t at ht
  have e1 : (k + 1) % 4 = ((t : Int) + 1) % 4 := by omega
  have htl : t < 4 := by omega
  rw [ipow_modZ41e (k + 1), e1, ← ipow_modZ41e ((t : Int) + 1), ipow_modZ41e k, ht,
    ipow_succ_smallZ41e t htl]

theorem ipow_predZ41e (k : Int) : K41.ipow (k - 1) = K41.gmul (0, -1) (K41.ipow k) := by
  have h0 : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
  have h4 : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
  have ht : k % 4 = ((k % 4).toNat : Int) := (Int.toNat_of_nonneg h0).symm
  generalize (k % 4).toNat = t at ht
  have e1 : (k - 1) % 4 = ((t : Int) - 1) % 4 := by omega
  have htl : t < 4 := by omega
  rw [ipow_modZ41e (k - 1), e1, ← ipow_modZ41e ((t : Int) - 1), ipow_modZ41e k, ht,
    ipow_pred_smallZ41e t htl]

theorem kI_succZ41e (w : Cx) (k : Int) :
    Eqv (w + -(ofR (R.ofQ (ofInt (k + 1))) * I)) ((w + -(ofR (R.ofQ (ofInt k)) * I)) + -I) := by
  have e : Eqv (ofR (R.ofQ (ofInt (k + 1)))) (ofR (R.ofQ (ofInt k)) + ofR (R.ofQ 1)) :=
    ⟨RE.eqv [] (e1 := .const (ofInt (k + 1))) (e2 := .add (.const (ofInt k)) (.const 1)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; push_cast; ring,
     RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide⟩
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects e (eqv_refl _)))) ?_
  exact CE.eqv [w, ofR (R.ofQ (ofInt k))] (e1 := .add (.var 0) (.neg (.mul (.add (.var 1) (.const 1)) .ci)))
    (e2 := .add (.add (.var 0) (.neg (.mul (.var 1) .ci))) (.neg .ci)) (fun v => by cering) (fun v => by cering)

theorem kI_predZ41e (w : Cx) (k : Int) :
    Eqv (w + -(ofR (R.ofQ (ofInt (k - 1))) * I)) ((w + -(ofR (R.ofQ (ofInt k)) * I)) + I) := by
  have e : Eqv (ofR (R.ofQ (ofInt (k - 1)))) (ofR (R.ofQ (ofInt k)) + -ofR (R.ofQ 1)) :=
    ⟨RE.eqv [] (e1 := .const (ofInt (k - 1))) (e2 := .add (.const (ofInt k)) (.neg (.const 1))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv ofInt; simp only [add_num, add_den, neg_num, neg_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; ring,
     RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0))) fun v => by simp only [RE.ev]; decide⟩
  refine eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects e (eqv_refl _)))) ?_
  exact CE.eqv [w, ofR (R.ofQ (ofInt k))] (e1 := .add (.var 0) (.neg (.mul (.add (.var 1) (.neg (.const 1))) .ci)))
    (e2 := .add (.add (.var 0) (.neg (.mul (.var 1) .ci))) .ci) (fun v => by cering) (fun v => by cering)

section ShiftInt
variable {a : Nat → Int} {B : Nat} (hc : CBd a B) (ha4 : ∀ m, a (m + 1) = 0 ∨ (m + 1) % 4 = 1)

include ha4 in
/-- **`R(w − k i) = iᵏ R(w)`** for every `k : ℤ`. -/
theorem RZ41_shiftInt (k0 : Int) (k : Nat) (w : Cx) :
    Eqv (RZ41 a hc k (w + -(ofR (R.ofQ (ofInt k0)) * I))) (gZ41 (K41.ipow k0) * RZ41 a hc k w) := by
  revert w
  refine Int.induction_on k0 ?_ ?_ ?_
  · intro w
    refine eqv_trans (RZ41_respects a hc k (CE.eqv [w] (e1 := .add (.var 0) (.neg (.mul (.const (ofInt 0)) .ci)))
      (e2 := .var 0) (fun v => by cering) (fun v => by cering))) ?_
    refine eqv_symm (eqv_trans (mul_respects gZ41_one (eqv_refl _)) ?_)
    exact CE.eqv [RZ41 a hc k w] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)
  · intro i ih w
    refine eqv_trans (RZ41_respects a hc k (kI_succZ41e w i)) (eqv_trans (RZ41_shiftI hc ha4 k _)
      (eqv_trans (mul_respects (eqv_refl _) (ih w)) ?_))
    rw [ipow_succZ41e]
    refine eqv_symm (eqv_trans (mul_respects (eqv_trans (gZ41_gmul _ _) (mul_respects gZ41_I (eqv_refl _))) (eqv_refl _)) ?_)
    exact CE.eqv [gZ41 (K41.ipow i), RZ41 a hc k w] (e1 := .mul (.mul .ci (.var 0)) (.var 1))
      (e2 := .mul .ci (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering)
  · intro i ih w
    refine eqv_trans (RZ41_respects a hc k (kI_predZ41e w (-(i : Int)))) (eqv_trans (RZ41_shiftI' hc ha4 k _)
      (eqv_trans (neg_respects (mul_respects (eqv_refl _) (ih w))) ?_))
    rw [ipow_predZ41e]
    refine eqv_symm (eqv_trans (mul_respects (eqv_trans (gZ41_gmul _ _) (mul_respects gZ41_negI (eqv_refl _))) (eqv_refl _)) ?_)
    exact CE.eqv [gZ41 (K41.ipow (-(i : Int))), RZ41 a hc k w] (e1 := .mul (.mul (.neg .ci) (.var 0)) (.var 1))
      (e2 := .neg (.mul .ci (.mul (.var 0) (.var 1)))) (fun v => by cering) (fun v => by cering)

end ShiftInt

/-! ## Decay -/

/-- `e^{−Λₘ x} ≤ 4/((m+1)²(Y+1)²)` for `x ≥ Y + 1`. -/
theorem expZ41_ge (m Y : Nat) {x : R} (hx : R.Le (R.ofQ (mq (Y + 1))) x) :
    R.Le (R.exp (-(LamZ41 m * x))) (R.ofQ (mq 4 * ((invSucc m * invSucc m) * (invSucc Y * invSucc Y)))) := by
  have hy0 : R.Le (R.ofQ 0) (R.ofQ (mq (m + 1) * mq (Y + 1))) :=
    R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))
  have hyx : R.Le (R.ofQ (mq (m + 1) * mq (Y + 1))) (LamZ41 m * x) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulE _ _))) (rmul_le2 (LamZ41_ge m) hx (LamZ41_nonneg m)
      (R.ofQ_le (ofInt_nonneg _)))
  have h1 : R.Le (R.exp (-(LamZ41 m * x))) (R.exp (-R.ofQ (mq (m + 1) * mq (Y + 1)))) :=
    R.exp_mono (R.neg_le_neg hyx)
  have h2 := exp_neg_sq hy0
  refine R.le_trans h1 ?_
  have hE0 := R.exp_nonneg (-R.ofQ (mq (m + 1) * mq (Y + 1)))
  generalize R.exp (-R.ofQ (mq (m + 1) * mq (Y + 1))) = E at h2 hE0 ⊢
  have hC : Q.Le 0 ((invSucc m * invSucc m) * (invSucc Y * invSucc Y)) :=
    Q.mul_nonneg (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
  refine R.le_trans (R.le_of_eqv (RE.eqv [E] (e1 := .var 0)
    (e2 := .mul (.const ((invSucc m * invSucc m) * (invSucc Y * invSucc Y)))
      (.mul (.var 0) (.mul (.const (mq (m + 1) * mq (Y + 1))) (.const (mq (m + 1) * mq (Y + 1))))))
    fun v => by simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
      invSucc]; push_cast; ring)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hC) h2) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const ((invSucc m * invSucc m) * (invSucc Y * invSucc Y))) (.const 4))
    (e2 := .const (mq 4 * ((invSucc m * invSucc m) * (invSucc Y * invSucc Y)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den,
        show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; push_cast; ring

theorem rtZ41_normY {a : Nat → Int} {B : Nat} (hc : CBd a B) (m Y : Nat) {w : Cx}
    (hw : R.Le (R.ofQ (mq (Y + 1))) w.re) :
    R.Le (norm (rtZ41 a m w)) (R.ofQ (mq (8 * B) * (invSucc Y * invSucc Y)) *
      R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) m) := by
  have h1 : R.Le (norm (ofZ (a (m + 1)) * ofR (R.ofQ (invSucc m))))
      ((R.ofQ (mq B) * R.ofQ (mq (m + 1))) * R.ofQ (invSucc m)) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 (norm_ofZ_le hc m) (norm_ofRinv m)
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _))
  have h2 : R.Le (norm (exp (-(ofR (LamZ41 m)) * w)))
      (R.ofQ (mq 2) * R.ofQ (mq 4 * ((invSucc m * invSucc m) * (invSucc Y * invSucc Y)))) :=
    R.le_trans (norm_expZ41 _ w) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (expZ41_ge m Y hw))
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 h1 h2 (R.mul_nonneg (R.mul_nonneg
    (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (R.ofQ_le (invSucc_nonneg _))) (norm_nonneg _))
    (R.le_of_eqv ?_))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rpow2 m)))
  exact RE.eqv [] (e1 := .mul (.mul (.mul (.const (mq B)) (.const (mq (m + 1)))) (.const (invSucc m)))
      (.mul (.const (mq 2)) (.const (mq 4 * ((invSucc m * invSucc m) * (invSucc Y * invSucc Y))))))
    (e2 := .mul (.const (mq (8 * B) * (invSucc Y * invSucc Y))) (.mul (.const (invSucc m)) (.const (invSucc m))))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; ring

/-- **Decay**: `‖R(w)‖ ≤ 16B/(Y+1)²` for `Re w ≥ Y + 1`. -/
theorem RZ41_decay {a : Nat → Int} {B : Nat} (hc : CBd a B) (Y k : Nat) (w : Cx)
    (hw : R.Le (R.ofQ (mq (Y + 1))) w.re) :
    R.Le (norm (RZ41 a hc k w)) (R.ofQ (mq (16 * B) * (invSucc Y * invSucc Y))) := by
  have hk : R.Le (R.ofQ (invSucc k)) w.re := R.le_trans (R.ofQ_le (Q.le_trans (invSucc_le_one k) (by
    unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega))) hw
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (mq (8 * B) * (invSucc Y * invSucc Y))) :=
    R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
  refine R.le_trans (R.le_of_eqv (norm_respects (RZ41_eq hc hk))) (R.le_trans
    (dLim_norm_real _ hc0 fun m => rtZ41_normY hc m Y hw) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq (8 * B) * (invSucc Y * invSucc Y))) (.const (mq (0 + 2))))
    (e2 := .const (mq (16 * B) * (invSucc Y * invSucc Y))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; ring

end TDLean.Millennium.BSD.MCx
