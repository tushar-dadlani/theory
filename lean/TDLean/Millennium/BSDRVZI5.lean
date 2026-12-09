import TDLean.Millennium.BSDRVZI3
import TDLean.Millennium.BSDRVZI4

/-!
# Route T, M1 (piece J4), part 5: the tools of the value identity, choice-free

* **`ie_ptU`**, **`ie_ptV`**: the row factor `u` of a `+` row (resp. `u'` of a `−` row) is the Hecke point
  `e(A + (j+1)/Q · ω)` with `A = ā/Q` (resp. `−ā/Q`).
* **`ie_tail`**: from the `q`-series clause of `IsEcal` and `hk_lambert_lim`,
  `2πi b̄/Q + C − 2πi Σ_{n<N} Row_n → E`.
* **`ie_esum_re`**, **`ie_esum_shift`**, **`ie_repa`**, **`ie_cotS_dn`** (the inverse `(1 − e(z))⁻¹` for
  `Im z < 0`, for `rc_cot_unique`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-! ## 1. Row factors at the Hecke points -/

theorem ie_jP (q : Nat) : jP (q + 1) = 2 * q + 1 := by simp only [jP]; omega

theorem ie_hB (q j : Nat) : Q.Eqv (mq (j + 1) * invSucc q) (mq 2 * (mq (j + 1) * invSucc (jP (q + 1)))) := by
  rw [ie_jP]
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, Int.natCast_add]; push_cast; ring

/-- **A `+` row at a Hecke point**: `u = e(ā/Q + (j+1)/Q · ω)` for `r₀ = 2a − (j+1) + 2QT`, `ā = a − eQ`. -/
theorem ie_ptU {q a j : Nat} (sg : Bool) {w : Cx} (abar e T : Int) (ha : abar = a - e * (q + 1))
    (hr : ((jR0 (q + 1) a (jS (q + 1) sg (j + 1)) : Nat) : Int) = 2 * a - (j + 1) + (q + 1) * 2 * T)
    (hw : Eqv w (ofR (R.ofQ (qOver (q + 1) abar)) + ofR (R.ofQ (mq (j + 1) * invSucc q)) * Wc)) :
    Eqv (ieU (jP (q + 1)) (jR0 (q + 1) a (jS (q + 1) sg (j + 1))) (jα j)) (exp (c2pi * w)) := by
  have hX : Q.Eqv (qOver (q + 1) abar + mq (j + 1) * invSucc q * qmhalf + -ofInt (-e - T))
      (mq (jR0 (q + 1) a (jS (q + 1) sg (j + 1))) * invSucc (jP (q + 1))) := by
    generalize jR0 (q + 1) a (jS (q + 1) sg (j + 1)) = r at hr ⊢
    subst ha
    rw [ie_jP]
    simp only [qOver, Nat.add_sub_cancel]
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, qmhalf,
      Int.natCast_mul, Int.natCast_add]
    push_cast
    rw [hr]
    ring
  exact eqv_symm (ie_pt' (-e - T) hw hX (ie_him j _ (ie_hB q j)))

/-- **A `−` row at a Hecke point**: `u' = e(−ā/Q + (j+1)/Q · ω)` for `r₀ = 2a + (j+1) + 2QT`. -/
theorem ie_ptV {q a j : Nat} (sg : Bool) {w : Cx} (abar e T : Int) (ha : abar = a - e * (q + 1))
    (hr : ((jR0 (q + 1) a (jS (q + 1) sg (j + 1)) : Nat) : Int) = 2 * a + (j + 1) + (q + 1) * 2 * T)
    (hw : Eqv w (ofR (R.ofQ (qOver (q + 1) (-abar))) + ofR (R.ofQ (mq (j + 1) * invSucc q)) * Wc)) :
    Eqv (ieU' (jP (q + 1)) (jR0 (q + 1) a (jS (q + 1) sg (j + 1))) (jα j)) (exp (c2pi * w)) := by
  have hX : Q.Eqv (qOver (q + 1) (-abar) + mq (j + 1) * invSucc q * qmhalf + -ofInt (e + T))
      (-(mq (jR0 (q + 1) a (jS (q + 1) sg (j + 1))) * invSucc (jP (q + 1)))) := by
    generalize jR0 (q + 1) a (jS (q + 1) sg (j + 1)) = r at hr ⊢
    subst ha
    rw [ie_jP]
    simp only [qOver, Nat.add_sub_cancel]
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, qmhalf,
      Int.natCast_mul, Int.natCast_add]
    push_cast
    rw [hr]
    ring
  exact eqv_symm (ie_pt' (e + T) hw hX (ie_him j _ (ie_hB q j)))

theorem ie_repa (Q a : Nat) : ∃ e : Int, repZ Q a = a - e * Q := by
  unfold repZ
  by_cases h : 2 * a ≤ Q
  · rw [if_pos h]; exact ⟨0, by omega⟩
  · rw [if_neg h]; exact ⟨1, by omega⟩

/-! ## 2. The tail and the real parts -/

/-- **The Hecke rows converge to `E`**: `2πi b̄/Q + C − 2πi Σ_{n<N} Row_n → E` from the `q`-series clause. -/
theorem ie_tail {z : Cx} (hz : hkStrip z) (E D C : Cx)
    (hq : ∀ k : Nat, ∃ M0 : Nat, ∀ M : Nat, M0 ≤ M →
      R.Le (norm (E + -(D + C + ofR (R.ofQ (mq 4) * R.pi) * qPart z M))) (R.ofQ (invSucc k))) :
    CvTo (fun N => D + C + -c2pi * esum (hkRow z hz) N) E := fun k => by
  obtain ⟨M0, h0⟩ := hq (2 * k + 1)
  refine ⟨4 * (2304 * (2 * k + 1 + 1) + 1), fun N hN => ?_⟩
  show R.Le (norm (D + C + -c2pi * esum (hkRow z hz) N + -E)) (R.ofQ (invSucc k))
  have hl := hk_lambert_lim hz (2 * k + 1) N (M0 + 4 * (2304 * (2 * k + 1 + 1) + 1)) hN (by omega)
  have hm := h0 (M0 + 4 * (2304 * (2 * k + 1 + 1) + 1) + 1) (by omega)
  generalize qPart z (M0 + 4 * (2304 * (2 * k + 1 + 1) + 1) + 1) = P at hl hm
  generalize -c2pi * esum (hkRow z hz) N = X at hl ⊢
  generalize ofR (R.ofQ (mq 4) * R.pi) * P = Y at hl hm
  have e : Eqv (D + C + X + -E) ((X + -Y) + -(E + -(D + C + Y))) :=
    CE.eqv [D, C, X, E, Y]
      (e1 := .add (.add (.add (.var 0) (.var 1)) (.var 2)) (.neg (.var 3)))
      (e2 := .add (.add (.var 2) (.neg (.var 4))) (.neg (.add (.var 3) (.neg (.add (.add (.var 0) (.var 1)) (.var 4))))))
      (fun _ => by hkce) (fun _ => by hkce)
  have hm' : R.Le (norm (-(E + -(D + C + Y)))) (R.ofQ (invSucc (2 * k + 1))) := R.le_of_eqv_of_le (norm_neg _) hm
  have hs : R.Le (norm ((X + -Y) + -(E + -(D + C + Y)))) (R.ofQ (invSucc (2 * k + 1)) + R.ofQ (invSucc (2 * k + 1))) :=
    R.le_trans (norm_add_le _ _) (R.add_le_add hl hm')
  have hq2 : R.Le (R.ofQ (invSucc (2 * k + 1)) + R.ofQ (invSucc (2 * k + 1))) (R.ofQ (invSucc k)) :=
    R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const (invSucc (2 * k + 1))) (.const (invSucc (2 * k + 1))))
      (e2 := .const (invSucc (2 * k + 1) + invSucc (2 * k + 1))) fun _ => Q.eqv_refl _)) (R.ofQ_le (ie_half k))
  exact R.le_of_eqv_of_le (norm_respects e) (R.le_trans hs hq2)

theorem ie_esum_re (X : Nat → Cx) : ∀ N, Eqv (esum (fun n => ofR (X n).re) N) (ofR (esum X N).re)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (add_respects (ie_esum_re X N) (eqv_refl _)) (eqv_symm (ofR_add _ _))

theorem ie_esum_shift (g : Nat → Cx) : ∀ N, Eqv (esum g (N + 1)) (g 0 + esum (fun n => g (n + 1)) N)
  | 0 => CE.eqv [g 0] (e1 := .add (.const 0) (.var 0)) (e2 := .add (.var 0) (.const 0)) (fun _ => by hkce) (fun _ => by hkce)
  | N + 1 => by
    show Eqv (esum g (N + 1) + g (N + 1)) (g 0 + (esum (fun n => g (n + 1)) N + g (N + 1)))
    exact eqv_trans (add_respects (ie_esum_shift g N) (eqv_refl _)) (CE.eqv [g 0, esum (fun n => g (n + 1)) N, g (N + 1)]
      (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.var 0) (.add (.var 1) (.var 2))) (fun _ => by hkce) (fun _ => by hkce))

/-- `Re(2πi x) = 0`. -/
theorem ie_re_c2pi (x : R) : Eqv (ofR (c2pi * ofR x).re) (ofR (R.ofQ 0)) :=
  ofR_respects' (RE.eqv [R.pi, x] (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const 2) (.var 0)) (.const 0))))
    (e2 := .const 0) fun _ => by hkq)

/-- The real part of the tail sequence: `Re(2πi x + C + X) = Re C' + Re X` for `C = C'`. -/
theorem ie_re_split (x : R) {C C' : Cx} (hC : Eqv C C') (X : Cx) :
    Eqv (ofR (c2pi * ofR x + C + X).re) (ofR C'.re + ofR X.re) := by
  refine eqv_trans (ofR_add _ _) (eqv_trans (add_respects (eqv_trans (ofR_add _ _) (add_respects (ie_re_c2pi x)
    (ofR_respects' hC.1))) (eqv_refl _)) ?_)
  exact CE.eqv [ofR C'.re, ofR X.re] (e1 := .add (.add (.const 0) (.var 0)) (.var 1)) (e2 := .add (.var 0) (.var 1))
    (fun _ => by hkce) (fun _ => by hkce)

/-- `(1 − e(z))⁻¹ = −e(−z) Σ e(−z)ⁿ` for `Im z < 0`. -/
theorem ie_cotS_dn {z : Cx} {B m : Nat} (h : hkGeoH (exp (c2pi * -z)) B m) :
    Eqv ((ofR (R.ofQ 1) + -exp (c2pi * z)) * -(exp (c2pi * -z) * hkS _ h)) (ofR (R.ofQ 1)) := by
  have hi := hkS_inv h
  have huv : Eqv (exp (c2pi * z) * exp (c2pi * -z)) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects (eqv_refl _) (exp_respects (CE.eqv [c2pi, z] (e1 := .mul (.var 0) (.neg (.var 1)))
      (e2 := .neg (.mul (.var 0) (.var 1))) (fun _ => by hkce) (fun _ => by hkce)))) (exp_mul_exp_neg' _)
  generalize hkS _ h = S at hi ⊢
  generalize exp (c2pi * z) = u at huv ⊢
  generalize exp (c2pi * -z) = v at hi huv ⊢
  have e : Eqv ((ofR (R.ofQ 1) + -u) * -(v * S)) ((ofR (R.ofQ 1) + -v) * S + (u * v + -ofR (R.ofQ 1)) * S) :=
    CE.eqv [u, v, S] (e1 := .mul (.add (.const 1) (.neg (.var 0))) (.neg (.mul (.var 1) (.var 2))))
      (e2 := .add (.mul (.add (.const 1) (.neg (.var 1))) (.var 2)) (.mul (.add (.mul (.var 0) (.var 1)) (.neg (.const 1))) (.var 2)))
      (fun _ => by hkce) (fun _ => by hkce)
  refine eqv_trans e (eqv_trans (add_respects hi (mul_respects (add_respects huv (eqv_refl _)) (eqv_refl _))) ?_)
  exact CE.eqv [S] (e1 := .add (.const 1) (.mul (.add (.const 1) (.neg (.const 1))) (.var 0))) (e2 := .const 1)
    (fun _ => by hkce) (fun _ => by hkce)

theorem ie_norm_pi : R.Le (norm piC) (R.ofQ (mq 4)) :=
  norm_ofR_nn hk_pi_nn (R.le_trans R.pi_le_four (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))

end TDLean.Millennium.BSD.RVZ
-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_jP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_jP

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_hB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_hB

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_ptU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_ptU

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_ptV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_ptV

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_repa' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_repa

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_tail

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_esum_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_esum_re

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_esum_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_esum_shift

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_re_c2pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_re_c2pi

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_re_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_re_split

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_cotS_dn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_cotS_dn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_norm_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_norm_pi
