import TDLean.Millennium.BSDRVZ1
import TDLean.Constructive.CxRadius
import TDLean.Constructive.CxDirMul
import TDLean.Constructive.CxRoot
import TDLean.Constructive.CxRealPow
import TDLean.Constructive.CxCE
import TDLean.Millennium.BSDCubeFE3

/-!
# Route T, milestone M1 (T1a), piece (b6), part 1: geometric series and `π cot πw`, choice-free

For `Im w > 0` put `u = e^{2πiw}`. The geometric series `Σ_{k ≥ 0} uᵏ` converges with an explicit modulus, and
`C = −iπ(1 + 2 Σ_{k ≥ 1} uᵏ)` satisfies **`C sin πw = π cos πw`**, the characterisation of `π cot πw` used by
`IsEcal`. For `Im w < 0` the same holds with `v = e^{−2πiw}` and `C = iπ(1 + 2 Σ_{k ≥ 1} vᵏ)`.

* **`hkGeoH u B m`**: the term bound `‖uⁿ‖ ≤ B rⁿ`, `r = m/(m+1)` (the `norm` is `|Re| + |Im|`, so `B = 2` covers
  `|u| < 1` even when `‖u‖ ≥ 1`); **`hkS u h`** `= Σ_{n ≥ 0} uⁿ`, the limit of `psumN (fun _ => 1) u N` with modulus
  `radμ B m` (`hkS_spec`), and **`hkS_inv`**: `(1 − u) · hkS = 1`.
* **`hkGeoH_exp`**: `e^{Re v} ≤ m/(m+1)` gives `hkGeoH (e^v) 2 m`; **`hk_exp_rad`**: `x ≥ 1/(j+1)` gives
  `e^{−x} ≤ (j+1)/(j+2)`.
* **`hkCotU w hw`**, **`hk_cotU`** (`Im w ≥ 1/(j+1)`) and **`hkCotL w hw`**, **`hk_cotL`** (`Im w ≤ −1/(j+1)`):
  `C sin πw = π cos πw`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-- Rational identities: unfold the constants and `ring`. -/
macro "hkq" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, rad, qhalf, qmhalf, Int.natCast_mul, Int.natCast_add,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl] <;>
    push_cast <;> ring))

/-- Complex ring identities through `CE`, with `½`, `−½` unfolded. -/
macro "hkce" : tactic =>
  `(tactic| (simp only [CE.ri, RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, qhalf, qmhalf, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl] <;> push_cast <;> ring))

/-! ## 1. The geometric series with a term bound -/

/-- **The term bound** `‖uⁿ‖ ≤ B rⁿ`, `r = m/(m+1)` (with the unit coefficient of `psumT`). -/
abbrev hkGeoH (u : Cx) (B m : Nat) : Prop :=
  ∀ n, R.Le (norm (ofR (R.ofQ 1) * pow u n)) (R.ofQ (mq B * Constructive.qpw (rad m) n))

/-- **`Σ_{n ≥ 0} uⁿ`**. -/
def hkS (u : Cx) {B m : Nat} (h : hkGeoH u B m) : Cx := psumT (fun _ => ofR (R.ofQ 1)) B m u h

/-- **The modulus**: from `radμ B m k` on, `‖Σ_{n ≤ N} uⁿ − hkS‖ ≤ 2/(k+1)`. -/
theorem hkS_spec {u : Cx} {B m : Nat} (h : hkGeoH u B m) (k N : Nat) (hN : radμ B m k ≤ N) :
    R.Le (norm (psumN (fun _ => ofR (R.ofQ 1)) u N + -hkS u h)) (R.ofQ (invSucc k + invSucc k)) :=
  psumT_spec h k N hN

theorem hk_pow_le {u : Cx} {B m : Nat} (h : hkGeoH u B m) (n : Nat) :
    R.Le (norm (pow u n)) (R.ofQ (mq B * Constructive.qpw (rad m) n)) :=
  R.le_of_eqv_of_le (norm_respects (eqv_symm (one_mul_eqv _))) (h n)

theorem hk_norm_one_sub {u : Cx} {B m : Nat} (h : hkGeoH u B m) :
    R.Le (norm (ofR (R.ofQ 1) + -u)) (R.ofQ (mq (B + 1))) := by
  have h1 : R.Le (norm u) (R.ofQ (mq B * Constructive.qpw (rad m) 1)) :=
    R.le_of_eqv_of_le (norm_respects (eqv_symm (one_mul_eqv u))) (hk_pow_le h 1)
  have h2 : Q.Le (mq B * Constructive.qpw (rad m) 1) (mq B) :=
    Q.le_of_le_of_eqv (Q.mul_le_mul_left' (ofInt_nonneg _) (qpw_anti m 0 1)) (qmul_one _)
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add norm_one_le
    (R.le_of_eqv_of_le (norm_neg u) (R.le_trans h1 (R.ofQ_le h2)))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.const (mq 1)) (.const (mq B))) (e2 := .const (mq (B + 1))) fun _ => by hkq

/-- **`(1 − u) Σ uⁿ = 1`.** -/
theorem hkS_inv {u : Cx} {B m : Nat} (h : hkGeoH u B m) :
    Eqv ((ofR (R.ofQ 1) + -u) * hkS u h) (ofR (R.ofQ 1)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 3 * B + 2) fun k => ?_)
  have hs := hkS_spec h k (radμ B m k + (m + 1) * (k + 1)) (Nat.le_add_right _ _)
  have hp := hk_pow_le h (radμ B m k + (m + 1) * (k + 1) + 1)
  have hq := qpw_small m k (radμ B m k + (m + 1) * (k + 1) + 1)
    (Nat.le_succ_of_le (Nat.le_add_left _ _))
  have hpart := geo_partial u (radμ B m k + (m + 1) * (k + 1))
  have h2 := hk_norm_one_sub h
  generalize psumN (fun _ => ofR (R.ofQ 1)) u (radμ B m k + (m + 1) * (k + 1)) = S at hs hpart
  generalize hkS u h = L at hs ⊢
  generalize pow u (radμ B m k + (m + 1) * (k + 1) + 1) = W at hp hpart
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (geo_split u L S) (add_respects (eqv_refl _)
    (eqv_trans (add_respects hpart (eqv_refl _)) (geo_drop W))))) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add (R.le_trans (norm_mul_le_of h2) (R.mul_le_mul_ofQ (ofInt_nonneg _)
        (R.le_of_eqv_of_le (norm_neg _) hs))) (R.le_of_eqv_of_le (norm_neg W)
          (R.le_trans hp (R.ofQ_le (Q.mul_le_mul_left' (ofInt_nonneg _) hq))))) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.mul (.const (mq (B + 1))) (.const (invSucc k + invSucc k)))
    (.const (mq B * invSucc k)))
    (e2 := .add (.const 0) (.const (ofInt ((3 * B + 2 : Nat) : Int) * invSucc k))) fun _ => by hkq

/-! ## 2. Term bounds from the exponential -/

theorem hk_exp_nat {a : R} {ρ : Q} (hρ : Q.Le 0 ρ) (h : R.Le (R.exp a) (R.ofQ ρ)) : ∀ K,
    R.Le (R.exp (R.ofQ (mq K) * a)) (R.ofQ (Constructive.qpw ρ K))
  | 0 => R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [a] (e1 := .mul (.const (mq 0)) (.var 0))
      (e2 := .const 0) fun _ => by hkq)) R.exp_zero)
  | K + 1 => by
    refine R.le_of_eqv_of_le (R.eqv_trans (R.exp_respects (RE.eqv [a] (e1 := .mul (.const (mq (K + 1))) (.var 0))
      (e2 := .add (.mul (.const (mq K)) (.var 0)) (.var 0)) fun _ => by hkq)) (R.exp_add _ _))
      (R.le_trans (R.mul_le_mul_nonneg (hk_exp_nat hρ h K) (R.exp_nonneg a))
        (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (qpw_nonneg' hρ K)) h) (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .mul (.const (Constructive.qpw ρ K)) (.const ρ)) (e2 := .const (Constructive.qpw ρ (K + 1))) fun _ => Q.eqv_refl _

theorem hk_re_nat (n : Nat) (v : Cx) : R.Eqv (ofR (R.ofQ (mq n)) * v).re (R.ofQ (mq n) * v.re) :=
  RE.eqv [v.re, v.im] (e1 := .add (.mul (.const (mq n)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
    (e2 := .mul (.const (mq n)) (.var 0)) fun _ => by hkq

/-- **`e^{Re v} ≤ m/(m+1)` gives `‖(e^v)ⁿ‖ ≤ 2 (m/(m+1))ⁿ`.** -/
theorem hkGeoH_exp {v : Cx} {m : Nat} (h : R.Le (R.exp v.re) (R.ofQ (rad m))) : hkGeoH (exp v) 2 m := fun n =>
  R.le_of_eqv_of_le (norm_respects (eqv_trans (one_mul_eqv _) (pow_exp v n)))
    (R.le_trans (norm_exp_le2 _) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg 2)
      (R.le_of_eqv_of_le (R.exp_respects (hk_re_nat n v)) (hk_exp_nat (rad_nonneg m) h n)))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (Constructive.qpw (rad m) n)))
        (e2 := .const (mq 2 * Constructive.qpw (rad m) n)) fun _ => Q.eqv_refl _))))

/-- **`x ≥ 1/(j+1)` gives `e^{−x} ≤ (j+1)/(j+2)`**, from `e^x ≥ 1 + x`. -/
theorem hk_exp_rad {x : R} {j : Nat} (h : R.Le (R.ofQ (invSucc j)) x) :
    R.Le (R.exp (-x)) (R.ofQ (rad (j + 1))) := by
  have hx0 : R.Le (R.ofQ 0) x := R.le_trans (R.ofQ_le (invSucc_nonneg _)) h
  have he0 := R.exp_nonneg (-x)
  have h1 : R.Le (R.ofQ 1) (R.exp x * R.ofQ (rad (j + 1))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1)
      (e2 := .mul (.add (.const 1) (.const (invSucc j))) (.const (rad (j + 1)))) fun _ => by hkq))
      (R.mul_le_mul_nonneg (R.le_trans (R.add_le_add (R.le_refl _) h) (R.one_add_le_exp hx0))
        (R.ofQ_le (rad_nonneg _)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.exp (-x)] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
    fun _ => by hkq)) (R.le_trans (R.mul_le_mul_left' he0 h1) (R.le_of_eqv ?_))
  refine R.eqv_trans (RE.eqv [R.exp (-x), R.exp x, R.ofQ (rad (j + 1))] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2)) fun _ => by hkq) ?_
  refine R.eqv_trans (R.mul_respects (R.exp_mul_exp_neg x) (R.eqv_refl _)) ?_
  exact RE.eqv [R.ofQ (rad (j + 1))] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun _ => by hkq

/-! ## 3. The cotangent identity -/

theorem hk_mhalfI : Eqv mhalfI (ofR (R.ofQ qmhalf) * I) :=
  ⟨RE.eqv [] (e1 := .const 0) (e2 := .add (.mul (.const qmhalf) (.const 0)) (.neg (.mul (.const 0) (.const 1))))
      fun _ => by hkq,
    RE.eqv [] (e1 := .const qmhalf) (e2 := .add (.mul (.const qmhalf) (.const 1)) (.mul (.const 0) (.const 0)))
      fun _ => by hkq⟩

theorem hk_c2pi : Eqv c2pi (ofR (R.ofQ 2) * (I * piC)) :=
  ⟨RE.eqv [R.pi] (e1 := .const 0)
      (e2 := .add (.mul (.const 2) (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))))
        (.neg (.mul (.const 0) (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0)))))) fun _ => by hkq,
    RE.eqv [R.pi] (e1 := .mul (.const 2) (.var 0))
      (e2 := .add (.mul (.const 2) (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))))
        (.mul (.const 0) (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))))) fun _ => by hkq⟩

/-- Cancelling a unit: `X e = Y e` and `e f = 1` give `X = Y`. -/
theorem hk_cancel {X Y e f : Cx} (hef : Eqv (e * f) (ofR (R.ofQ 1))) (h : Eqv (X * e) (Y * e)) : Eqv X Y := by
  refine eqv_trans (eqv_trans (CE.eqv [X] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) (fun _ => by hkce)
    (fun _ => by hkce)) (mul_respects (eqv_refl X) (eqv_symm hef))) ?_
  refine eqv_trans (CE.eqv [X, e, f] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (fun _ => by hkce) (fun _ => by hkce)) ?_
  refine eqv_trans (mul_respects h (eqv_refl f)) ?_
  refine eqv_trans (CE.eqv [Y, e, f] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) (fun _ => by hkce) (fun _ => by hkce)) ?_
  exact eqv_trans (mul_respects (eqv_refl Y) hef) (CE.eqv [Y] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0)
    (fun _ => by hkce) (fun _ => by hkce))

/-- **The cotangent identity, upper form**: `e f = 1`, `u = e²`, `C · i(1 − u) = π(1 + u)` give
`C · (−i/2)(e − f) = π · ½(e + f)`. -/
theorem hk_cot_core {C e f u : Cx} (hef : Eqv (e * f) (ofR (R.ofQ 1))) (hu : Eqv u (e * e))
    (hC : Eqv (C * (I * (ofR (R.ofQ 1) + -u))) (piC * (ofR (R.ofQ 1) + u))) :
    Eqv (C * (mhalfI * (e + -f))) (piC * (half * (e + f))) := by
  refine hk_cancel hef (eqv_trans (?_ : Eqv _ (ofR (R.ofQ qhalf) * (piC * (ofR (R.ofQ 1) + u)))) (eqv_symm ?_))
  · refine eqv_trans (mul_respects (mul_respects (eqv_refl C) (mul_respects hk_mhalfI (eqv_refl _))) (eqv_refl e)) ?_
    refine eqv_trans (CE.eqv [C, e, f] (e1 := .mul (.mul (.var 0) (.mul (.mul (.const qmhalf) .ci) (.add (.var 1) (.neg (.var 2))))) (.var 1))
      (e2 := .mul (.var 0) (.mul (.mul (.const qmhalf) .ci) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 1) (.var 2))))))
      (fun _ => by hkce) (fun _ => by hkce)) ?_
    refine eqv_trans (mul_respects (eqv_refl C) (mul_respects (eqv_refl _) (add_respects (eqv_symm hu) (neg_respects hef)))) ?_
    refine eqv_trans (CE.eqv [C, u] (e1 := .mul (.var 0) (.mul (.mul (.const qmhalf) .ci) (.add (.var 1) (.neg (.const 1)))))
      (e2 := .mul (.const qhalf) (.mul (.var 0) (.mul .ci (.add (.const 1) (.neg (.var 1))))))
      (fun _ => by hkce) (fun _ => by hkce)) ?_
    exact mul_respects (eqv_refl _) hC
  · refine eqv_trans (CE.eqv [piC, e, f] (e1 := .mul (.mul (.var 0) (.mul (.const qhalf) (.add (.var 1) (.var 2)))) (.var 1))
      (e2 := .mul (.var 0) (.mul (.const qhalf) (.add (.mul (.var 1) (.var 1)) (.mul (.var 1) (.var 2)))))
      (fun _ => by hkce) (fun _ => by hkce)) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects (eqv_symm hu) hef))) ?_
    exact CE.eqv [piC, u] (e1 := .mul (.var 0) (.mul (.const qhalf) (.add (.var 1) (.const 1))))
      (e2 := .mul (.const qhalf) (.mul (.var 0) (.add (.const 1) (.var 1)))) (fun _ => by hkce) (fun _ => by hkce)

/-- **The cotangent identity, lower form**: `e f = 1`, `v = f²`, `C · (−i)(1 − v) = π(1 + v)` give the same. -/
theorem hk_cot_core' {C e f v : Cx} (hef : Eqv (e * f) (ofR (R.ofQ 1))) (hv : Eqv v (f * f))
    (hC : Eqv (C * (-I * (ofR (R.ofQ 1) + -v))) (piC * (ofR (R.ofQ 1) + v))) :
    Eqv (C * (mhalfI * (e + -f))) (piC * (half * (e + f))) := by
  have hfe : Eqv (f * e) (ofR (R.ofQ 1)) := eqv_trans (mul_comm f e) hef
  refine hk_cancel hfe (eqv_trans (?_ : Eqv _ (ofR (R.ofQ qhalf) * (piC * (ofR (R.ofQ 1) + v)))) (eqv_symm ?_))
  · refine eqv_trans (mul_respects (mul_respects (eqv_refl C) (mul_respects hk_mhalfI (eqv_refl _))) (eqv_refl f)) ?_
    refine eqv_trans (CE.eqv [C, e, f] (e1 := .mul (.mul (.var 0) (.mul (.mul (.const qmhalf) .ci) (.add (.var 1) (.neg (.var 2))))) (.var 2))
      (e2 := .mul (.var 0) (.mul (.mul (.const qmhalf) .ci) (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.var 2) (.var 2))))))
      (fun _ => by hkce) (fun _ => by hkce)) ?_
    refine eqv_trans (mul_respects (eqv_refl C) (mul_respects (eqv_refl _) (add_respects hef (neg_respects (eqv_symm hv))))) ?_
    refine eqv_trans (CE.eqv [C, v] (e1 := .mul (.var 0) (.mul (.mul (.const qmhalf) .ci) (.add (.const 1) (.neg (.var 1)))))
      (e2 := .mul (.const qhalf) (.mul (.var 0) (.mul (.neg .ci) (.add (.const 1) (.neg (.var 1))))))
      (fun _ => by hkce) (fun _ => by hkce)) ?_
    exact mul_respects (eqv_refl _) hC
  · refine eqv_trans (CE.eqv [piC, e, f] (e1 := .mul (.mul (.var 0) (.mul (.const qhalf) (.add (.var 1) (.var 2)))) (.var 2))
      (e2 := .mul (.var 0) (.mul (.const qhalf) (.add (.mul (.var 1) (.var 2)) (.mul (.var 2) (.var 2)))))
      (fun _ => by hkce) (fun _ => by hkce)) ?_
    refine eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects hef (eqv_symm hv)))) ?_
    exact CE.eqv [piC, v] (e1 := .mul (.var 0) (.mul (.const qhalf) (.add (.const 1) (.var 1))))
      (e2 := .mul (.const qhalf) (.mul (.var 0) (.add (.const 1) (.var 1)))) (fun _ => by hkce) (fun _ => by hkce)

/-- `C = −iπ(1 + 2uS)` with `(1 − u)S = 1` satisfies `C · i(1 − u) = π(1 + u)`. -/
theorem hk_cotC {u S : Cx} (hS : Eqv ((ofR (R.ofQ 1) + -u) * S) (ofR (R.ofQ 1))) :
    Eqv ((-(I * piC) * (ofR (R.ofQ 1) + ofR (R.ofQ 2) * (u * S))) * (I * (ofR (R.ofQ 1) + -u)))
      (piC * (ofR (R.ofQ 1) + u)) := by
  refine eqv_trans (CE.eqv [piC, u, S]
    (e1 := .mul (.mul (.neg (.mul .ci (.var 0))) (.add (.const 1) (.mul (.const 2) (.mul (.var 1) (.var 2)))))
      (.mul .ci (.add (.const 1) (.neg (.var 1)))))
    (e2 := .mul (.var 0) (.add (.add (.const 1) (.neg (.var 1)))
      (.mul (.const 2) (.mul (.var 1) (.mul (.add (.const 1) (.neg (.var 1))) (.var 2))))))
    (fun _ => by hkce) (fun _ => by hkce)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (mul_respects (eqv_refl u) hS)))) ?_
  exact CE.eqv [piC, u] (e1 := .mul (.var 0) (.add (.add (.const 1) (.neg (.var 1))) (.mul (.const 2) (.mul (.var 1) (.const 1)))))
    (e2 := .mul (.var 0) (.add (.const 1) (.var 1))) (fun _ => by hkce) (fun _ => by hkce)

/-- `C = iπ(1 + 2vS)` with `(1 − v)S = 1` satisfies `C · (−i)(1 − v) = π(1 + v)`. -/
theorem hk_cotC' {v S : Cx} (hS : Eqv ((ofR (R.ofQ 1) + -v) * S) (ofR (R.ofQ 1))) :
    Eqv (((I * piC) * (ofR (R.ofQ 1) + ofR (R.ofQ 2) * (v * S))) * (-I * (ofR (R.ofQ 1) + -v)))
      (piC * (ofR (R.ofQ 1) + v)) := by
  refine eqv_trans (CE.eqv [piC, v, S]
    (e1 := .mul (.mul (.mul .ci (.var 0)) (.add (.const 1) (.mul (.const 2) (.mul (.var 1) (.var 2)))))
      (.mul (.neg .ci) (.add (.const 1) (.neg (.var 1)))))
    (e2 := .mul (.var 0) (.add (.add (.const 1) (.neg (.var 1)))
      (.mul (.const 2) (.mul (.var 1) (.mul (.add (.const 1) (.neg (.var 1))) (.var 2))))))
    (fun _ => by hkce) (fun _ => by hkce)) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (mul_respects (eqv_refl v) hS)))) ?_
  exact CE.eqv [piC, v] (e1 := .mul (.var 0) (.add (.add (.const 1) (.neg (.var 1))) (.mul (.const 2) (.mul (.var 1) (.const 1)))))
    (e2 := .mul (.var 0) (.add (.const 1) (.var 1))) (fun _ => by hkce) (fun _ => by hkce)

/-- `e^{2πiw} = (e^{iπw})²`. -/
theorem hk_u_sq (w : Cx) : Eqv (exp (c2pi * w)) (exp (I * (piC * w)) * exp (I * (piC * w))) := by
  refine eqv_trans (exp_respects ?_) (exp_add _ _)
  refine eqv_trans (mul_respects hk_c2pi (eqv_refl w)) ?_
  exact CE.eqv [piC, w] (e1 := .mul (.mul (.const 2) (.mul .ci (.var 0))) (.var 1))
    (e2 := .add (.mul .ci (.mul (.var 0) (.var 1))) (.mul .ci (.mul (.var 0) (.var 1)))) (fun _ => by hkce) (fun _ => by hkce)

/-- `e^{2πi(−w)} = (e^{−iπw})²`. -/
theorem hk_v_sq (w : Cx) : Eqv (exp (c2pi * -w)) (exp (-I * (piC * w)) * exp (-I * (piC * w))) := by
  refine eqv_trans (exp_respects ?_) (exp_add _ _)
  refine eqv_trans (mul_respects hk_c2pi (eqv_refl _)) ?_
  exact CE.eqv [piC, w] (e1 := .mul (.mul (.const 2) (.mul .ci (.var 0))) (.neg (.var 1)))
    (e2 := .add (.mul (.neg .ci) (.mul (.var 0) (.var 1))) (.mul (.neg .ci) (.mul (.var 0) (.var 1)))) (fun _ => by hkce) (fun _ => by hkce)

/-! ## 4. `π cot πw` off the real axis -/

theorem hk_one_le_2pi : R.Le (R.ofQ 1) (R.ofQ 2 * R.pi) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 2) (.const (invSucc 1)))
    fun _ => by hkq)) (R.mul_le_mul_ofQ (by unfold Q.Le; decide) (R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide))
      R.one_le_pi))

/-- `Im w ≥ 1/(j+1)` gives `e^{Re(2πiw)} ≤ (j+1)/(j+2)`. -/
theorem hk_exp_up {w : Cx} {j : Nat} (hw : R.Le (R.ofQ (invSucc j)) w.im) :
    R.Le (R.exp (c2pi * w).re) (R.ofQ (rad (j + 1))) := by
  have hw0 : R.Le (R.ofQ 0) w.im := R.le_trans (R.ofQ_le (invSucc_nonneg _)) hw
  have e : R.Eqv (c2pi * w).re (-(R.ofQ 2 * R.pi * w.im)) :=
    RE.eqv [R.pi, w.re, w.im] (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const 2) (.var 0)) (.var 2))))
      (e2 := .neg (.mul (.mul (.const 2) (.var 0)) (.var 2))) fun _ => by hkq
  have h2 : R.Le (R.ofQ (invSucc j)) (R.ofQ 2 * R.pi * w.im) :=
    R.le_trans hw (R.le_trans (R.le_of_eqv (RE.eqv [w.im] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun _ => by hkq))
      (R.mul_le_mul_nonneg hk_one_le_2pi hw0))
  exact R.le_of_eqv_of_le (R.exp_respects e) (hk_exp_rad h2)

/-- **`Σ_{n ≥ 0} e^{2πinw}`, `Im w ≥ 1/(j+1)`**: the term bound. -/
theorem hkGeoH_up {w : Cx} {j : Nat} (hw : R.Le (R.ofQ (invSucc j)) w.im) : hkGeoH (exp (c2pi * w)) 2 (j + 1) :=
  hkGeoH_exp (hk_exp_up hw)

/-- **`π cot πw` for `Im w ≥ 1/(j+1)`**: `C = −iπ(1 + 2 Σ_{k ≥ 1} e^{2πikw})`. -/
def hkCotU (w : Cx) {j : Nat} (hw : R.Le (R.ofQ (invSucc j)) w.im) : Cx :=
  -(I * piC) * (ofR (R.ofQ 1) + ofR (R.ofQ 2) * (exp (c2pi * w) * hkS _ (hkGeoH_up hw)))

/-- **`C sin πw = π cos πw`** for `C = hkCotU w`, `Im w ≥ 1/(j+1)`. -/
theorem hk_cotU (w : Cx) {j : Nat} (hw : R.Le (R.ofQ (invSucc j)) w.im) :
    Eqv (hkCotU w hw * sin (piC * w)) (piC * cos (piC * w)) :=
  hk_cot_core (exp_mul_exp_neg _) (hk_u_sq w) (hk_cotC (hkS_inv _))

/-- **`π cot πw` for `Im w ≤ −1/(j+1)`**: `C = iπ(1 + 2 Σ_{k ≥ 1} e^{−2πikw})`. -/
def hkCotL (w : Cx) {j : Nat} (hw : R.Le (R.ofQ (invSucc j)) (-w).im) : Cx :=
  (I * piC) * (ofR (R.ofQ 1) + ofR (R.ofQ 2) * (exp (c2pi * -w) * hkS _ (hkGeoH_up hw)))

/-- **`C sin πw = π cos πw`** for `C = hkCotL w`, `Im w ≤ −1/(j+1)`. -/
theorem hk_cotL (w : Cx) {j : Nat} (hw : R.Le (R.ofQ (invSucc j)) (-w).im) :
    Eqv (hkCotL w hw * sin (piC * w)) (piC * cos (piC * w)) :=
  hk_cot_core' (exp_mul_exp_neg _) (hk_v_sq w) (hk_cotC' (hkS_inv _))

/-! ## 5. The cotangent clause of `IsEcal` -/

/-- `Im ω ≥ 1/3`. -/
theorem hk_Wc_im : R.Le (R.ofQ qthird) Wc.im :=
  R.le_of_le_of_eqv SX.CS.sin3_ge (R.eqv_symm SX.CS.Wc_trig.2)

theorem hk_zAB_im (Q a b : Nat) :
    R.Eqv (zAB Q a b).im (R.ofQ (qOver Q (repZ Q b)) * Wc.im) :=
  RE.eqv [Wc.re, Wc.im] (e1 := .add (.const 0) (.add (.mul (.const (qOver Q (repZ Q b))) (.var 1)) (.mul (.const 0) (.var 0))))
    (e2 := .mul (.const (qOver Q (repZ Q b))) (.var 1)) fun _ => by hkq

theorem hk_qOver_ge {P : Nat} {z : Int} (hz : 1 ≤ z) :
    Q.Le (invSucc (3 * P + 2)) (qOver (P + 1) z * qthird) := by
  unfold qOver
  rw [show P + 1 - 1 = P by omega]
  unfold Q.Le
  simp only [mul_num, mul_den, ofInt, invSucc, qthird]
  have h1 : ((P + 1 : Nat) : Int) * 3 ≤ z * ((3 * P + 2 + 1 : Nat) : Int) := by
    have e : ((3 * P + 2 + 1 : Nat) : Int) = ((P + 1 : Nat) : Int) * 3 := by push_cast; ring
    rw [e]
    have h0 : (0 : Int) ≤ ((P + 1 : Nat) : Int) * 3 := by omega
    have := Int.mul_le_mul_of_nonneg_right hz h0
    rw [Int.one_mul] at this
    exact this
  push_cast at h1 ⊢
  have e2 : (1 : Int) * ((1 : Nat) * (P + 1 : Nat) * (3 : Nat) : Nat) = ((P + 1 : Nat) : Int) * 3 := by push_cast; ring
  simpa [Int.mul_one, Int.one_mul, Int.mul_comm, Int.mul_assoc, Int.mul_left_comm] using h1

theorem hk_qOver_nn {P : Nat} {z : Int} (hz : 0 ≤ z) : Q.Le 0 (qOver (P + 1) z) := by
  unfold qOver Q.Le
  simp only [mul_num, mul_den, ofInt, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  push_cast
  omega

/-- `b̄ ≥ 1` gives `Im z_{ab} ≥ 1/(3Q)`, `Q = P + 1`. -/
theorem hk_zAB_up {P a b : Nat} (hb : 1 ≤ repZ (P + 1) b) :
    R.Le (R.ofQ (invSucc (3 * P + 2))) (zAB (P + 1) a b).im :=
  R.le_trans (R.ofQ_le (hk_qOver_ge hb)) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const (qOver (P + 1) (repZ (P + 1) b) * qthird))
    (e2 := .mul (.const (qOver (P + 1) (repZ (P + 1) b))) (.const qthird)) fun _ => Q.eqv_refl _))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (hk_qOver_nn (by omega))) hk_Wc_im)
      (R.le_of_eqv (R.eqv_symm (hk_zAB_im _ _ _)))))

theorem hk_qOver_neg {P : Nat} (z : Int) : Q.Eqv (-(qOver (P + 1) z)) (qOver (P + 1) (-z)) := by
  unfold qOver Q.Eqv
  simp only [neg_num, neg_den, mul_num, mul_den, ofInt, invSucc]
  push_cast; ring

/-- `b̄ ≤ −1` gives `Im(−z_{ab}) ≥ 1/(3Q)`, `Q = P + 1`. -/
theorem hk_zAB_dn {P a b : Nat} (hb : repZ (P + 1) b ≤ -1) :
    R.Le (R.ofQ (invSucc (3 * P + 2))) (-(zAB (P + 1) a b)).im := by
  have hz : (1 : Int) ≤ -repZ (P + 1) b := by omega
  refine R.le_trans (R.ofQ_le (hk_qOver_ge hz)) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .const (qOver (P + 1) (-repZ (P + 1) b) * qthird))
    (e2 := .mul (.const (qOver (P + 1) (-repZ (P + 1) b))) (.const qthird)) fun _ => Q.eqv_refl _))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (hk_qOver_nn (by omega))) hk_Wc_im) (R.le_of_eqv ?_)))
  refine R.eqv_trans (R.mul_respects (R.ofQ_eqv (Q.eqv_symm (hk_qOver_neg _))) (R.eqv_refl _)) ?_
  refine R.eqv_trans ?_ (R.neg_respects (R.eqv_symm (hk_zAB_im _ _ _)))
  exact RE.eqv [Wc.im] (e1 := .mul (.const (-(qOver (P + 1) (repZ (P + 1) b)))) (.var 0))
    (e2 := .neg (.mul (.const (qOver (P + 1) (repZ (P + 1) b))) (.var 0))) fun _ => by hkq

/-- **The cotangent clause of `IsEcal`**: for `b̄ ≠ 0` an explicit `C` (`hkCotU`/`hkCotL`, geometric series in
`e^{±2πi z_{ab}}`) with `C sin π z_{ab} = π cos π z_{ab}`. -/
theorem hk_isEcal_cot {P a b : Nat} (hb : repZ (P + 1) b ≠ 0) :
    ∃ C : Cx, Eqv (C * sin (piC * zAB (P + 1) a b)) (piC * cos (piC * zAB (P + 1) a b)) := by
  rcases Int.lt_or_le (repZ (P + 1) b) 0 with h | h
  · exact ⟨_, hk_cotL _ (hk_zAB_dn (a := a) (show repZ (P + 1) b ≤ -1 by omega))⟩
  · exact ⟨_, hk_cotU _ (hk_zAB_up (a := a) (show 1 ≤ repZ (P + 1) b by omega))⟩

end TDLean.Millennium.BSD.RVZ
-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hkS_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hkS_spec

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_pow_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_pow_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_norm_one_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_norm_one_sub

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hkS_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hkS_inv

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_exp_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_exp_nat

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_re_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_re_nat

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hkGeoH_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hkGeoH_exp

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_exp_rad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_exp_rad

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_mhalfI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_mhalfI

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_c2pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_c2pi

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_cancel

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_cot_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_cot_core

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_cot_core'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_cot_core'

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_cotC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_cotC

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_cotC'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_cotC'

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_u_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_u_sq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_v_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_v_sq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_one_le_2pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_one_le_2pi

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_exp_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_exp_up

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hkGeoH_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hkGeoH_up

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_cotU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_cotU

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_cotL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_cotL

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_Wc_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_Wc_im

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_zAB_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_zAB_im

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_qOver_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_qOver_ge

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_qOver_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_qOver_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_zAB_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_zAB_up

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_qOver_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_qOver_neg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_zAB_dn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_zAB_dn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hk_isEcal_cot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hk_isEcal_cot
