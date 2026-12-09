import TDLean.Millennium.BSDRVZC1
import TDLean.Constructive.CxFejerPrep
import TDLean.Constructive.TrigId
import TDLean.Constructive.CxFourier

/-!
# Route T, M1, piece (b5), part 1: `π cot πx` at the real points, and the cotangent clause of `IsEcal` for every
class `g ≢ 0`, choice-free

The real classes `g = a + bω`, `b ≡ 0 (mod Q)`, have the point `z_{ab} = ā/Q` on the real axis, where the
geometric series of `BSDRVZC1` (`hkCotU`/`hkCotL`, `Im w ≠ 0`) is not available. Here `π cot πx` is built from a
**genuine inverse** instead: for `u = e(x) = e^{2πix}` with `1 − u` apart from `0`,

    `C = −iπ(1 + 2uS)`,  `S = (1 − u)⁻¹`  (`rcCot`),        `C sin πx = π cos πx`  (`rc_cot_gen`).

* **`rc_apart`**: for `1/(K+1) ≤ x ≤ 1 − 1/(K+1)` (`K ≥ 1`), `Re(1 − e(x)) = 2 sin² πx ≥ 1/(2(K+1)²)`, so `1 − e(x)`
  is apart from `0` (`sin πx ≥ 1/(2(K+1))` by `R.sin_ge_mid`).
* **`rc_sin_unit`**, **`rc_cot_unique`**: `sin πw · (−2i e^{iπw} S) = 1`, so `C sin πw = π cos πw` determines `C`;
  any two cotangent witnesses agree (this makes the `C` of `IsEcal` independent of how it was produced).
* **`rc_isEcal_cot`**: the cotangent clause of `IsEcal` for the real classes `b̄ = 0`, `ā ≠ 0`, and
  **`isEcal_cot_ne0`**: for every class `(a, b) ≠ (0, 0)` with `a, b < Q` (both kinds together with
  `BSDRVZC1.hk_isEcal_cot`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-! ## 1. `1 − e(x)` is apart from `0` -/

theorem rc_re_le_norm (z : Cx) : R.Le z.re (norm z) := by
  refine R.le_trans (R.le_abs_self' _) ?_
  show R.Le (R.abs z.re) (R.abs z.re + R.abs z.im)
  exact R.le_trans (R.le_of_eqv (RE.eqv [R.abs z.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun _ => by hkq))
    (R.add_le_add (R.le_refl _) (R.abs_nonneg _))

theorem rc_pi_nn : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi

theorem rc_one_le_pi : R.Le (R.ofQ 1) R.pi :=
  R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) R.one_le_pi

theorem rc_half {K : Nat} (hK : 1 ≤ K) : Q.Le (invSucc K) qhalf := by
  unfold Q.Le invSucc qhalf
  simp only
  push_cast
  omega

/-- `sin πx ≥ 1/(2(K+1))` for `1/(K+1) ≤ x ≤ 1 − 1/(K+1)`. -/
theorem rc_sin_ge {K : Nat} (hK : 1 ≤ K) {x : R} (h1 : R.Le (R.ofQ (invSucc K)) x)
    (h2 : R.Le x (R.ofQ 1 + -R.ofQ (invSucc K))) :
    R.Le (R.ofQ (invSucc K * qhalf)) (R.sin (R.pi * x)) := by
  have ha0 : Q.Le 0 (invSucc K) := invSucc_nonneg K
  have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le ha0) h1
  have ha0' : R.Le (R.ofQ 0) (R.ofQ (invSucc K)) := R.ofQ_le ha0
  refine R.sin_ge_mid ha0 (rc_half hK) ?_ ?_
  · -- `a ≤ x = 1·x ≤ π x`
    refine R.le_trans h1 (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun _ => by hkq)) ?_)
    exact R.le_trans (R.mul_le_mul_nonneg rc_one_le_pi hx0) (R.le_of_eqv (RE.eqv [R.pi, x] (e1 := .mul (.var 0) (.var 1))
      (e2 := .mul (.var 0) (.var 1)) fun _ => by hkq))
  · -- `π x ≤ π(1 − a) = π − aπ ≤ π − a`
    have s1 : R.Le (x * R.pi) ((R.ofQ 1 + -R.ofQ (invSucc K)) * R.pi) := R.mul_le_mul_nonneg h2 rc_pi_nn
    have s2 : R.Le (R.ofQ 1 * R.ofQ (invSucc K)) (R.pi * R.ofQ (invSucc K)) := R.mul_le_mul_nonneg rc_one_le_pi ha0'
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.pi, x] (e1 := .mul (.var 0) (.var 1)) (e2 := .mul (.var 1) (.var 0)) fun _ => by hkq)) ?_
    refine R.le_trans s1 (R.le_trans (R.le_of_eqv (RE.eqv [R.pi] (e1 := .mul (.add (.const 1) (.neg (.const (invSucc K)))) (.var 0))
      (e2 := .add (.var 0) (.neg (.mul (.var 0) (.const (invSucc K))))) fun _ => by hkq)) ?_)
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg s2)) (R.le_of_eqv ?_)
    exact RE.eqv [R.pi] (e1 := .add (.var 0) (.neg (.mul (.const 1) (.const (invSucc K)))))
      (e2 := .add (.var 0) (.neg (.const (invSucc K)))) fun _ => by hkq

/-- `Re(1 − e(x)) = 2 sin² πx`. -/
theorem rc_re_eq (x : R) :
    R.Eqv (ofR (R.ofQ 1) + -ee x).re (R.ofQ 2 * (R.sin (R.pi * x) * R.sin (R.pi * x))) := by
  have h1 : R.Eqv (ofR (R.ofQ 1) + -ee x).re (R.ofQ 1 + -R.cos (R.ofQ 2 * R.pi * x)) :=
    R.add_respects (R.eqv_refl _) (R.neg_respects (ee_trig x).1)
  have h2 : R.Eqv (R.ofQ 2 * R.pi * x) (R.pi * x + R.pi * x) :=
    RE.eqv [R.pi, x] (e1 := .mul (.mul (.const 2) (.var 0)) (.var 1))
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) fun _ => by hkq
  refine R.eqv_trans h1 (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects
    (R.eqv_trans (R.cos_respects h2) (R.cos_two_sin _)))) ?_)
  exact RE.eqv [R.sin (R.pi * x)] (e1 := .add (.const 1) (.neg (.add (.const 1) (.neg (.mul (.const 2) (.mul (.var 0) (.var 0)))))))
    (e2 := .mul (.const 2) (.mul (.var 0) (.var 0))) fun _ => by hkq

theorem rc_q_bound (K : Nat) :
    Q.Le (invSucc (2 * (K + 1) * (K + 1))) (mq 2 * (invSucc K * qhalf * (invSucc K * qhalf))) := by
  unfold Q.Le
  simp only [mul_num, mul_den, mq, ofInt, invSucc, qhalf]
  push_cast
  ring_nf
  generalize (K : Int) ^ 2 = X
  omega

theorem rc_q_nn (K : Nat) : Q.Le 0 (invSucc K * qhalf) := by
  unfold Q.Le
  simp only [mul_num, mul_den, invSucc, qhalf, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  push_cast
  omega

/-- **`1 − e(x)` is apart from `0`** for `1/(K+1) ≤ x ≤ 1 − 1/(K+1)`, `K ≥ 1`. -/
def rc_apart {K : Nat} (hK : 1 ≤ K) {x : R} (h1 : R.Le (R.ofQ (invSucc K)) x)
    (h2 : R.Le x (R.ofQ 1 + -R.ofQ (invSucc K))) : Apart0 (ofR (R.ofQ 1) + -ee x) :=
  ⟨2 * (K + 1) * (K + 1), by
    have hs := rc_sin_ge hK h1 h2
    have hq0 : R.Le (R.ofQ 0) (R.ofQ (invSucc K * qhalf)) := R.ofQ_le (rc_q_nn K)
    have hs0 : R.Le (R.ofQ 0) (R.sin (R.pi * x)) := R.le_trans hq0 hs
    have hsq : R.Le (R.ofQ (invSucc K * qhalf) * R.ofQ (invSucc K * qhalf)) (R.sin (R.pi * x) * R.sin (R.pi * x)) :=
      R.le_trans (R.mul_le_mul_nonneg hs hq0) (R.le_trans (R.le_of_eqv (RE.eqv [R.sin (R.pi * x)]
        (e1 := .mul (.var 0) (.const (invSucc K * qhalf))) (e2 := .mul (.const (invSucc K * qhalf)) (.var 0)) fun _ => by hkq))
        (R.mul_le_mul_nonneg hs hs0))
    refine R.le_trans (R.ofQ_le (rc_q_bound K)) (R.le_trans ?_ (rc_re_le_norm _))
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (rc_re_eq x)))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 2 * (invSucc K * qhalf * (invSucc K * qhalf))))
      (e2 := .mul (.const 2) (.mul (.const (invSucc K * qhalf)) (.const (invSucc K * qhalf)))) fun _ => by hkq)) ?_
    exact R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) hsq⟩

/-! ## 2. The cotangent from an inverse -/

/-- **`C sin πw = π cos πw`** for `C = −iπ(1 + 2uS)`, `u = e^{2πiw}`, `(1 − u)S = 1`. -/
theorem rc_cot_gen {w S : Cx} (hS : Eqv ((ofR (R.ofQ 1) + -exp (c2pi * w)) * S) (ofR (R.ofQ 1))) :
    Eqv ((-(I * piC) * (ofR (R.ofQ 1) + ofR (R.ofQ 2) * (exp (c2pi * w) * S))) * sin (piC * w))
      (piC * cos (piC * w)) :=
  hk_cot_core (exp_mul_exp_neg _) (hk_u_sq w) (hk_cotC hS)

/-- **`sin πw` is a unit**: `sin πw · (−2i e^{iπw} S) = 1` when `(1 − e^{2πiw})S = 1`. -/
theorem rc_sin_unit {w S : Cx} (hS : Eqv ((ofR (R.ofQ 1) + -exp (c2pi * w)) * S) (ofR (R.ofQ 1))) :
    Eqv (sin (piC * w) * (-(ofR (R.ofQ 2) * I) * (exp (I * (piC * w)) * S))) (ofR (R.ofQ 1)) := by
  have hef := exp_mul_exp_neg (piC * w)
  have hu := hk_u_sq w
  unfold sin
  refine eqv_trans (mul_respects (mul_respects hk_mhalfI (eqv_refl _)) (eqv_refl _)) ?_
  refine eqv_trans (CE.eqv [exp (I * (piC * w)), exp (-I * (piC * w)), S]
    (e1 := .mul (.mul (.mul (.const qmhalf) .ci) (.add (.var 0) (.neg (.var 1))))
      (.mul (.neg (.mul (.const 2) .ci)) (.mul (.var 0) (.var 2))))
    (e2 := .mul (.add (.mul (.var 1) (.var 0)) (.neg (.mul (.var 0) (.var 0)))) (.var 2))
    (fun _ => by hkce) (fun _ => by hkce)) ?_
  refine eqv_trans (mul_respects (add_respects (eqv_trans (mul_comm _ _) hef) (neg_respects (eqv_symm hu)))
    (eqv_refl _)) hS

/-- **The cotangent witness is unique**: two `C` with `C sin πw = π cos πw` agree (when `1 − e^{2πiw}` is a unit). -/
theorem rc_cot_unique {w S C C' : Cx} (hS : Eqv ((ofR (R.ofQ 1) + -exp (c2pi * w)) * S) (ofR (R.ofQ 1)))
    (hC : Eqv (C * sin (piC * w)) (piC * cos (piC * w))) (hC' : Eqv (C' * sin (piC * w)) (piC * cos (piC * w))) :
    Eqv C C' :=
  hk_cancel (rc_sin_unit hS) (eqv_trans hC (eqv_symm hC'))

/-- **`π cot πx` at a real point** `x` with `1 − e(x)` apart from `0`. -/
def rcCot (x : R) (A : Apart0 (ofR (R.ofQ 1) + -ee x)) : Cx :=
  -(I * piC) * (ofR (R.ofQ 1) + ofR (R.ofQ 2) * (ee x * inv _ A))

theorem rc_cot (x : R) (A : Apart0 (ofR (R.ofQ 1) + -ee x)) :
    Eqv (rcCot x A * sin (piC * ofR x)) (piC * cos (piC * ofR x)) :=
  rc_cot_gen (mul_inv _ A)

/-! ## 3. The real classes -/

/-- For `b̄ = 0`, `z_{ab} = ā/Q` is real. -/
theorem rc_zAB_real {P a b : Nat} (hb : repZ (P + 1) b = 0) :
    Eqv (zAB (P + 1) a b) (ofR (R.ofQ (qOver (P + 1) (repZ (P + 1) a)))) := by
  unfold zAB
  rw [hb]
  exact CE.eqv [ofR (R.ofQ (qOver (P + 1) (repZ (P + 1) a))), Wc]
    (e1 := .add (.var 0) (.mul (.const (qOver (P + 1) 0)) (.var 1))) (e2 := .var 0)
    (fun _ => by unfold qOver; hkce) (fun _ => by unfold qOver; hkce)

/-- `e(ā/Q) = e(a/Q)`. -/
theorem rc_ee_rep (P a : Nat) :
    Eqv (ee (R.ofQ (qOver (P + 1) (repZ (P + 1) a)))) (ee (R.ofQ (qOver (P + 1) a))) := by
  unfold repZ
  by_cases h : 2 * a ≤ P + 1
  · rw [if_pos h]
    exact eqv_refl _
  · rw [if_neg h]
    refine eqv_trans (eqv_symm (mul_one_eqv' _)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm ee_one))
      (eqv_trans (ee_add _ _) (ee_respects ?_)))
    exact RE.eqv [] (e1 := .add (.const (qOver (P + 1) ((a : Int) - ((P + 1 : Nat) : Int)))) (.const 1))
      (e2 := .const (qOver (P + 1) (a : Int))) fun _ => by
        simp only [qOver, Nat.add_sub_cancel]; hkq

theorem rc_q_lo {P : Nat} {a : Nat} (ha : 1 ≤ a) : Q.Le (invSucc P) (qOver (P + 1) (a : Int)) := by
  have h1 : Q.Le 1 (ofInt (a : Int)) := by
    unfold Q.Le ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega
  have h := Q.mul_le_mul (by unfold Q.Le; decide) h1 (invSucc_nonneg P) (Q.le_refl (invSucc P))
  refine Q.le_of_eqv_of_le (by unfold Q.Eqv; simp only [mul_num, mul_den, invSucc, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; ring) (Q.le_trans (Q.le_of_eqv_of_le (Q.eqv_refl _) h) ?_)
  · simp only [qOver, Nat.add_sub_cancel]; exact Q.le_refl _

theorem rc_q_hi {P : Nat} {a : Nat} (ha : a ≤ P) : Q.Le (qOver (P + 1) (a : Int)) (1 + -invSucc P) := by
  have h1 : Q.Le (ofInt (a : Int)) (ofInt (P : Int)) := by
    unfold Q.Le ofInt; simp only; push_cast; omega
  have h0 : Q.Le 0 (ofInt (a : Int)) := by
    unfold Q.Le ofInt; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  have h := Q.mul_le_mul h0 h1 (invSucc_nonneg P) (Q.le_refl (invSucc P))
  simp only [qOver, Nat.add_sub_cancel]
  refine Q.le_trans h (Q.le_of_eqv_of_le ?_ (Q.le_refl _))
  unfold Q.Eqv
  simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, ofInt, invSucc,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; ring

/-- **The cotangent clause of `IsEcal` for the real classes**: `b̄ = 0`, `ā ≠ 0` (`a < Q = P + 1`) give an explicit
`C` (`(1 − e(a/Q))⁻¹`, `rc_apart`) with `C sin π z_{ab} = π cos π z_{ab}`. -/
theorem rc_isEcal_cot {P a b : Nat} (ha : a < P + 1) (hb : repZ (P + 1) b = 0) (ha0 : repZ (P + 1) a ≠ 0) :
    ∃ C : Cx, Eqv (C * sin (piC * zAB (P + 1) a b)) (piC * cos (piC * zAB (P + 1) a b)) := by
  have h1a : 1 ≤ a := by
    rcases Nat.lt_or_ge a 1 with h | h
    · exfalso
      apply ha0
      have h0 : a = 0 := by omega
      subst h0
      unfold repZ
      rw [if_pos (by omega)]
      rfl
    · exact h
  have haP : a ≤ P := by omega
  have hP : 1 ≤ P := by omega
  have A := rc_apart hP (R.ofQ_le (rc_q_lo (P := P) h1a)) (R.le_trans (R.ofQ_le (rc_q_hi haP))
    (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + -invSucc P)) (e2 := .add (.const 1) (.neg (.const (invSucc P))))
      fun _ => by hkq)))
  have hz : Eqv (exp (c2pi * zAB (P + 1) a b)) (ee (R.ofQ (qOver (P + 1) (a : Int)))) :=
    eqv_trans (exp_respects (mul_respects (eqv_refl _) (rc_zAB_real hb))) (rc_ee_rep P a)
  have hS : Eqv ((ofR (R.ofQ 1) + -exp (c2pi * zAB (P + 1) a b)) * inv _ A) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects (add_respects (eqv_refl _) (neg_respects hz)) (eqv_refl _)) (mul_inv _ A)
  exact ⟨_, rc_cot_gen hS⟩

/-- **The cotangent clause of `IsEcal` for every class `≢ 0`** (real or not). -/
theorem isEcal_cot_ne0 {P a b : Nat} (ha : a < P + 1) (hne : repZ (P + 1) a ≠ 0 ∨ repZ (P + 1) b ≠ 0) :
    ∃ C : Cx, Eqv (C * sin (piC * zAB (P + 1) a b)) (piC * cos (piC * zAB (P + 1) a b)) := by
  by_cases hb : repZ (P + 1) b = 0
  · exact rc_isEcal_cot ha hb (hne.resolve_right fun h => h hb)
  · exact hk_isEcal_cot hb

theorem rc_repZ_ne0 {Q a : Nat} (ha : a < Q) (h : a ≠ 0) : repZ Q a ≠ 0 := by
  unfold repZ
  by_cases h2 : 2 * a ≤ Q
  · rw [if_pos h2]; omega
  · rw [if_neg h2]; omega

/-- **The cotangent clause in the form used by `t1aAgg_of_linesT`**: for `λ(0) = 0` and `λ(a + bω) ≠ 0`
(`a, b < Q`), the point `z_{ab}` has a cotangent witness. -/
theorem isEcal_cot_of_lam {Q a b : Nat} (ha : a < Q) (hb : b < Q) (lam : ZW → ZW) (h0 : lam 0 = 0)
    (hl : lam ⟨(a : Int), (b : Int)⟩ ≠ 0) :
    ∃ C : Cx, Eqv (C * sin (piC * zAB Q a b)) (piC * cos (piC * zAB Q a b)) := by
  obtain ⟨P, rfl⟩ : ∃ P, Q = P + 1 := ⟨Q - 1, by omega⟩
  refine isEcal_cot_ne0 ha ?_
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · subst ha0; subst hb0
      exact absurd h0 hl
    · exact Or.inr (rc_repZ_ne0 hb hb0)
  · exact Or.inl (rc_repZ_ne0 ha ha0)

end TDLean.Millennium.BSD.RVZ
-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rc_re_le_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rc_re_le_norm

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rc_sin_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rc_sin_ge

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rc_re_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rc_re_eq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rc_q_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rc_q_bound

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rc_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rc_apart

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rc_cot_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rc_cot_gen

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rc_sin_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rc_sin_unit

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rc_cot_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rc_cot_unique

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rcCot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rcCot

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rc_cot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rc_cot

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rc_zAB_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rc_zAB_real

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rc_ee_rep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rc_ee_rep

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rc_q_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rc_q_lo

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rc_q_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rc_q_hi

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rc_isEcal_cot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rc_isEcal_cot

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.isEcal_cot_ne0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isEcal_cot_ne0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rc_repZ_ne0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rc_repZ_ne0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.isEcal_cot_of_lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isEcal_cot_of_lam
