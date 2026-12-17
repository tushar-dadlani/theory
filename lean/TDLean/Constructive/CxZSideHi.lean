/-
  TDLean.Constructive.CxZSideHi -- **the upper side in natural logarithms** (W737, sharp Turing sides 20).

  `Cx.zeta_int_hi` bounds `log|ζ| = ½ log|ζ|²` pointwise by `lg zUB²`, losing `ln 2 ≤ 1` and a factor `2`
  (`½ log(B²) = log B ≈ 0.69 lg B` against `lg B² ≈ 2 lg B`). With `B ≤ 2^{lg B}` and `e^{7/10} ≥ 2`
  (`Cx.exp_kL2`): **`½ log y ≤ (7/10) lg B`** for `y ≤ B²` (`Cx.half_log_le_lg`), so
  **`∫_{½}^{17/10} log|ζ(σ + ih)| dσ ≤ u · 6/5`**, `u = ⌈(7/10) lg zUB⌉ ≤ (49L + 86)/10` (`Cx.zeta_int_hi7`, `Cx.zUu`,
  `Cx.lg_zUB1`), against `lg zUB² ≤ 14L + 22`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZSidePJ
import TDLean.Constructive.CxZetaLogJ
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`½ log y ≤ (7/10) lg B`** for `0 < y ≤ B²`. -/
theorem half_log_le_lg {y : R} (pb : R.PosBound y) {B : Nat} (hy : R.Le y (R.ofQ (mq (B * B)))) :
    R.Le (R.ofQ qhalf * R.log y pb) (R.ofQ (mq (lg2N B)) * R.ofQ L2q) := by
  have hB : B < 2 ^ lg2N B := Nat.lt_log2_self
  have hBB : B * B ≤ 2 ^ (lg2N B + lg2N B) := by
    rw [Nat.pow_add]; exact Nat.mul_le_mul (Nat.le_of_lt hB) (Nat.le_of_lt hB)
  have h1 : R.Le y (R.exp (R.ofQ (mq (lg2N B + lg2N B)) * R.ofQ L2q)) :=
    R.le_trans hy (R.le_trans (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr hBB))) (exp_kL2 _))
  have h2 : R.Le (R.log y pb) (R.ofQ (mq (lg2N B + lg2N B)) * R.ofQ L2q) :=
    R.le_of_exp_le (R.le_of_eqv_of_le (R.exp_log _ _) h1)
  have hq : Q.Le 0 qhalf := by unfold qhalf Q.Le; decide
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le hq) h2) (R.le_of_eqv ?_)
  refine RE.eqv [] (e1 := .mul (.const qhalf) (.mul (.const (mq (lg2N B + lg2N B))) (.const L2q)))
    (e2 := .mul (.const (mq (lg2N B))) (.const L2q)) fun v => ?_
  simp only [RE.ev]; generalize L2q = l; unfold Q.Eqv qhalf mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- `u = ⌈(7/10) lg zUB⌉`. -/
abbrev zUu (T : Nat) : Nat := (7 * lg2N (zUB T) + 9) / 10

theorem zUu_ge (T : Nat) : Q.Le (mq (lg2N (zUB T)) * L2q) (mq (zUu T)) := by
  have h : 7 * lg2N (zUB T) ≤ 10 * zUu T := by unfold zUu; omega
  unfold Q.Le L2q mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega

/-- `lg zUB ≤ 7L + 11`. -/
theorem lg_zUB1 (T : Nat) : lg2N (zUB T) ≤ 7 * lg2N (T + 8) + 11 := by
  have z := lg_zEB7 (T + 1 + 2) 0
  have c : lg2N (12 + 300 * (0 + 2)) ≤ 10 := lg_lt (k := 9) (by decide)
  have l : lg2N (T + 1 + 2 + 2) ≤ lg2N (T + 8) := lg2N_mono (by omega)
  have e : lg2N (zUB T) = lg2N (zEB (T + 1 + 2) 0 0 (T + 1 + 2)) := rfl
  omega

/-- **The upper side**: `∫_{½}^{17/10} log |ζ(σ + ih)| dσ ≤ u · 6/5`, `u = ⌈(7/10) lg zUB⌉` (pointwise
  `log |ζ| ≤ (7/10) lg zUB`). -/
theorem zeta_int_hi7 {T iy : Nat} (hT : 5 ≤ T) (hiy : iy ≤ zKc T)
    (hl : ∀ x, R.Le (R.ofQ (invSucc (zLB T))) (norm (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy) x)))
    {M : Nat} (hM1 : Q.Le (Q.abs (invSucc 1)) (mq M)) (hM2 : Q.Le (Q.abs s17) (mq M)) {ω : Nat → Nat}
    (hU : R.UCOn (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy)) (zLB T)) M ω) :
    R.Le (R.integral hU hM1 hM2) (R.ofQ (mq (zUu T)) * (R.ofQ s17 + -R.ofQ (invSucc 1))) := by
  have hpt : ∀ q, Q.Le (invSucc 1) q → Q.Le q s17 →
      R.Le (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy)) (zLB T) (R.ofQ q))
        (R.ofQ (mq (zUu T))) := fun q _ _ => by
    have hK := normSq_low (hl (R.ofQ q))
    have pb := R.posBound_of_ge _ hK
    have e : R.Eqv (R.logC (c2i (zLB T)) (normSq (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy) (R.ofQ q))))
        (R.log _ pb) := R.log_respects _ _ (R.clamp_eqv hK)
    have hu := zseg_upper (zHt_ge hT) (zHt_abs hT hiy) (R.ofQ q)
    have hy : R.Le (normSq (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy) (R.ofQ q))) (R.ofQ (mq (zUB T * zUB T))) :=
      R.le_trans (normSq_le_norm_sq _) (R.le_of_le_of_eqv (rmul_le2 hu hu (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
        (lq_mul_eqv _ _))
    have hq : Q.Le 0 qhalf := by unfold qhalf Q.Le; decide
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le hq) (R.le_of_eqv e)) (R.le_trans (half_log_le_lg pb hy)
      (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le (zUu_ge T))))
  have hmono := R.integral_mono' hU (R.ucOn_constR (R.ofQ (mq (zUu T))) M) hM1 hM2 q_half_le_s17 hpt
  exact R.le_trans hmono (R.le_of_eqv (R.integral_constR _ q_half_le_s17 hM1 hM2))

end Cx

end TDLean.Constructive
