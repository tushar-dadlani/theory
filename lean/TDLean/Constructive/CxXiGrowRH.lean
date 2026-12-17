/-
  TDLean.Constructive.CxXiGrowRH -- **(L-RH), (G) `ξ` from below under RH at every height:
  `1 ≤ e^{7k + B}·|ξ(w)|²`** in the band `½ + 1/(d+1) ≤ Re 2w ≤ 2` and on `¼ + 1/(2(d+1)) ≤ Re w ≤ X`, `|Im w| ≤ k`
  (consequences of RH; RH stays open).

  `Xi w = ξ(2w)`. Under RH, `Cx.xi_sharpUnifRH` gives `1 ≤ C(T)·e^{½ log(T+2) + πT}·|ξ(v)|²` in the band, with
  `C(T) = 4000·C_ε(n)·2^{log₂(2T+7)/(n+1)} + C₄₈`. With `n = 0` the constant is at most `(4000·C_ε(0) + C₄₈)·(2T+7)`;
  with `c·m ≤ e^{c+m}`, `½ log(T+2) ≤ T + 2` and `π ≤ 4` the bound is of exponential type in the height. On
  `Re w ≥ 1` the bound (L) of `CxXiGrowLow`, which needs no hypothesis, takes over; the two are glued by the sign of
  `Re w − 1`.

  * `Cx.xiBandC`, `Cx.xiSharpDelta_le`: the constant of the band, and `xiSharpDeltaRH hRH d 0 k ≤ xiBandC hRH d·(2k+7)`.
  * `Cx.lnat_le_succ`, `Cx.xShT_le`: `log(n+1) ≤ n+1`; `½ log(k+2) + πk ≤ 5k + 2`.
  * **(L-RH) `Cx.xi_band_lowE`**: under RH, `1 ≤ e^{xiBandA·k + xiBandB hRH d}·|ξ(w)|²` for `XiBandD d w`, `|Im w| ≤ k`,
    with `xiBandA = 7` and `xiBandB hRH d = xiBandC hRH d + 9` (computable relative to RH). `Cx.xi_band_low_orE` is
    the same for `w` or `½ − w` in the band; **`Cx.xi_band_low`** is the `∃ A B` form.
  * **(G) `Cx.xi_low_RHE`**: under RH, `1 ≤ e^{xiBandA·k + xiGlueB hRH d X}·|ξ(w)|²` for `¼ + 1/(2(d+1)) ≤ Re w ≤ X`,
    `|Im w| ≤ k`, with `xiGlueB hRH d X = xiBandB hRH d + xiLowB X`. `Cx.xi_low_RH_bandE` is the same with the left
    condition in the form of `XiBandD`, `½ + 1/(d+1) ≤ Re 2w`; **`Cx.xi_low_RH`** and `Cx.xi_low_RH_band` are the
    `∃ A B` forms.

  Label: consequences of RH (RH stays open). Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiGrowLow
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The constant of the band -/

/-- The constant of the band under RH (computable relative to RH): `4000·C_ε(0) + C₄₈` at `δ = 1/(d+1)`. -/
def xiBandC (hRH : RiemannHypothesis) (d : Nat) : Nat :=
  4000 * epsCD (rh_zfhpUD hRH) (12 * d + 11) 1 (12 * d + 11) 0 +
    xiFullC (rh_zfhpUD hRH) (12 * d + 11) 1 (12 * d + 11) 0 48

theorem pow_log2_div_le (m n : Nat) (h : m ≠ 0) : 2 ^ (Nat.log2 m / (n + 1)) ≤ m :=
  Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)) (Nat.log2_self_le h)

/-- The sharp constant at `n = 0` is linear in the height: `xiSharpDeltaRH hRH d 0 k ≤ xiBandC hRH d·(2k+7)`. -/
theorem xiSharpDelta_le (hRH : RiemannHypothesis) (d k : Nat) :
    xiSharpDeltaRH hRH d 0 k ≤ xiBandC hRH d * (k + k + 7) := by
  unfold xiSharpDeltaRH xiAllRH xiAllC xiBandC
  generalize epsCD (rh_zfhpUD hRH) (12 * d + 11) 1 (12 * d + 11) 0 = E
  generalize xiFullC (rh_zfhpUD hRH) (12 * d + 11) 1 (12 * d + 11) 0 48 = F
  have hP : 2 ^ (Nat.log2 ((k + k) + 7) / (0 + 1)) ≤ k + k + 7 := pow_log2_div_le _ 0 (by omega)
  have h1 : 4000 * (E * 2 ^ (Nat.log2 ((k + k) + 7) / (0 + 1))) ≤ 4000 * (E * (k + k + 7)) :=
    Nat.mul_le_mul_left 4000 (Nat.mul_le_mul_left E hP)
  have h2 : F ≤ F * (k + k + 7) := Nat.le_mul_of_pos_right F (by omega)
  have e : (4000 * E + F) * (k + k + 7) = 4000 * (E * (k + k + 7)) + F * (k + k + 7) := by
    rw [Nat.add_mul, Nat.mul_assoc]
  rw [e]; exact Nat.add_le_add h1 h2

/-! ## The exponent -/

theorem lnat_le_succ (n : Nat) : R.Le (R.lnat n) (R.ofQ (mq (n + 1))) :=
  R.le_of_exp_le (R.le_trans (R.le_of_eqv (R.exp_lnat n)) (mq_le_exp (n + 1)))

/-- `½ log(k+2) + πk ≤ 5k + 2`. -/
theorem xShT_le (k : Nat) : R.Le (xShT k) (R.ofQ (mq (5 * k + 2))) := by
  have hL : R.Le (R.ofQ (invSucc 1) * R.lnat (k + 1)) (R.ofQ (mq 1) * R.ofQ (mq (k + 1 + 1))) :=
    rmul_le2 (R.ofQ_le (by unfold Q.Le; decide)) (lnat_le_succ (k + 1)) (R.ofQ_le (ofInt_nonneg 1)) (R.lnat_nonneg _)
  have hL' : R.Le (R.ofQ (invSucc 1) * R.lnat (k + 1)) (R.ofQ (mq (1 * (k + 1 + 1)))) :=
    R.le_trans hL (R.le_of_eqv (mq_mul 1 (k + 1 + 1)))
  have hp : R.Le (R.ofQ (mq k) * R.piHalf) (R.ofQ (mq (k * 2))) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg k)) piHalf_le2) (R.le_of_eqv (mq_mul k 2))
  have hs : R.Le (xShT k) (R.ofQ (mq (1 * (k + 1 + 1))) + (R.ofQ (mq (k * 2)) + R.ofQ (mq (k * 2)))) :=
    R.add_le_add hL' (R.add_le_add hp hp)
  have e : R.Eqv (R.ofQ (mq (1 * (k + 1 + 1))) + (R.ofQ (mq (k * 2)) + R.ofQ (mq (k * 2))))
      (R.ofQ (mq (1 * (k + 1 + 1) + (k * 2 + k * 2)))) :=
    R.eqv_trans (R.add_respects (R.eqv_refl _) (mq_add _ _)) (mq_add _ _)
  have hm : 1 * (k + 1 + 1) + (k * 2 + k * 2) ≤ 5 * k + 2 := by omega
  exact R.le_trans hs (R.le_trans (R.le_of_eqv e) (mq_mono hm))

/-! ## (L-RH) The band -/

/-- The slope of the exponent in the band. -/
def xiBandA : Nat := 7

/-- The constant term of the exponent in the band (computable relative to RH). -/
def xiBandB (hRH : RiemannHypothesis) (d : Nat) : Nat := xiBandC hRH d + 9

/-- **(L-RH), for `w` or `½ − w` in the band.** Under RH: `1 ≤ e^{7k + xiBandB}·|ξ(w)|²` when `|Im w| ≤ k` and
`½ + 1/(d+1) ≤ Re 2w ≤ 2` (or the same for `½ − w`). A consequence of RH. -/
theorem xi_band_low_orE (hRH : RiemannHypothesis) (d : Nat) {k : Nat} {w : Cx}
    (hw : XiBandD d w ∨ XiBandD d (hf + -w)) (hk : R.Le (R.abs w.im) (R.ofQ (mq k))) :
    R.Le (R.ofQ 1) (R.exp (R.ofQ (mq (xiBandA * k + xiBandB hRH d))) * normSq (Xi w)) := by
  have hnn : R.Le (R.ofQ 0) (normSq (Xi w)) := normSq_nonneg' _
  have h : R.Le (R.ofQ 1) (R.ofQ (mq (xiSharpDeltaRH hRH d 0 k)) * (R.exp (xShT k) * normSq (Xi w))) :=
    xi_sharpUnifRH hRH d 0 hw hk
  have hC : xiSharpDeltaRH hRH d 0 k ≤ xiBandC hRH d * (k + k + 7) := xiSharpDelta_le hRH d k
  have hb : (xiBandC hRH d + (k + k + 7)) + (5 * k + 2) ≤ xiBandA * k + xiBandB hRH d := by
    unfold xiBandA xiBandB; omega
  generalize xiSharpDeltaRH hRH d 0 k = C at h hC
  generalize xiBandC hRH d = c at hC hb
  generalize xiBandA * k + xiBandB hRH d = b at hb ⊢
  generalize normSq (Xi w) = y at h hnn ⊢
  have hCe : R.Le (R.ofQ (mq C)) (R.exp (R.ofQ (mq (c + (k + k + 7))))) :=
    R.le_trans (mq_mono hC) (R.le_trans (R.le_of_eqv (R.eqv_symm (mq_mul c (k + k + 7))))
      (mq_mul_le_exp (R.ofQ_le (ofInt_nonneg _)) (mq_le_exp (k + k + 7))))
  have h' : R.Le (R.ofQ 1) (R.ofQ (mq C) * (R.exp (R.ofQ (mq (5 * k + 2))) * y)) :=
    R.le_trans h (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.mul_le_mul_nonneg (R.exp_mono (xShT_le k)) hnn))
  exact one_le_expK hnn hCe hb h'

/-- **(L-RH) `ξ` from below in the band under RH, explicit constants.** Under RH: `1 ≤ e^{7k + xiBandB}·|ξ(w)|²`
for `½ + 1/(d+1) ≤ Re 2w ≤ 2`, `|Im w| ≤ k`. A consequence of RH. -/
theorem xi_band_lowE (hRH : RiemannHypothesis) (d : Nat) {k : Nat} {w : Cx} (hw : XiBandD d w)
    (hk : R.Le (R.abs w.im) (R.ofQ (mq k))) :
    R.Le (R.ofQ 1) (R.exp (R.ofQ (mq (xiBandA * k + xiBandB hRH d))) * normSq (Xi w)) :=
  xi_band_low_orE hRH d (Or.inl hw) hk

/-- **(L-RH) `ξ` from below in the band under RH.** A consequence of RH. -/
theorem xi_band_low (hRH : RiemannHypothesis) (d : Nat) : ∃ A B : Nat, ∀ (k : Nat) (w : Cx), XiBandD d w →
    R.Le (R.abs w.im) (R.ofQ (mq k)) → R.Le (R.ofQ 1) (R.exp (R.ofQ (mq (A * k + B))) * normSq (Xi w)) :=
  ⟨xiBandA, xiBandB hRH d, fun _ _ hw hk => xi_band_lowE hRH d hw hk⟩

/-! ## (G) The band glued to the right -/

/-- The constant term of the exponent of the glued bound (computable relative to RH). -/
def xiGlueB (hRH : RiemannHypothesis) (d X : Nat) : Nat := xiBandB hRH d + xiLowB X

theorem two_re_le {w : Cx} (h : R.Le w.re (R.ofQ 1)) : R.Le (w + w).re (R.ofQ 2) :=
  R.le_trans (R.add_le_add h h) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const 1)) (e2 := .const 2)
    fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide))

/-- `¼ + 1/(2(d+1)) ≤ Re w` is the left condition of `XiBandD d w`: `½ + 1/(d+1) ≤ Re 2w`. -/
theorem band_left_of_re {d : Nat} {w : Cx} (h : R.Le (R.ofQ (invSucc 3 + invSucc (2 * d + 1))) w.re) :
    R.Le (R.ofQ (invSucc 1 + invSucc d)) (w + w).re := by
  have e : Q.Eqv (invSucc 1 + invSucc d)
      ((invSucc 3 + invSucc (2 * d + 1)) + (invSucc 3 + invSucc (2 * d + 1))) := by
    unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring
  have h2 : R.Le (R.ofQ (invSucc 3 + invSucc (2 * d + 1)) + R.ofQ (invSucc 3 + invSucc (2 * d + 1))) (w + w).re :=
    R.add_le_add h h
  exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv e) (R.eqv_symm R.ofQ_add))) h2

/-- **(G), left condition in the form of `XiBandD`.** Under RH: `1 ≤ e^{7k + xiGlueB}·|ξ(w)|²` for
`½ + 1/(d+1) ≤ Re 2w`, `Re w ≤ X`, `|Im w| ≤ k`. A consequence of RH. -/
theorem xi_low_RH_bandE (hRH : RiemannHypothesis) (d : Nat) {X k : Nat} {w : Cx}
    (hl : R.Le (R.ofQ (invSucc 1 + invSucc d)) (w + w).re) (hX : R.Le w.re (R.ofQ (mq X)))
    (hk : R.Le (R.abs w.im) (R.ofQ (mq k))) :
    R.Le (R.ofQ 1) (R.exp (R.ofQ (mq (xiBandA * k + xiGlueB hRH d X))) * normSq (Xi w)) := by
  have hnn : R.Le (R.ofQ 0) (normSq (Xi w)) := normSq_nonneg' _
  refine R.le_cases (w.re + -R.ofQ 1) (fun hneg => ?_) (fun hpos => ?_)
  · have hw : XiBandD d w := ⟨hl, two_re_le (le_of_sub_le0 hneg)⟩
    have hb : R.Le (R.ofQ 1) (R.exp (R.ofQ (mq (xiBandA * k + xiBandB hRH d))) * normSq (Xi w)) :=
      xi_band_lowE hRH d hw hk
    have hab : xiBandA * k + xiBandB hRH d ≤ xiBandA * k + xiGlueB hRH d X := by unfold xiGlueB; omega
    exact one_le_expK_mono hnn hab hb
  · have h1 : R.Le (R.ofQ 1) w.re := ge_of_sub_ge0 hpos
    have hb : R.Le (R.ofQ 1) (R.exp (R.ofQ (mq (xiLowA * k + xiLowB X))) * normSq (Xi w)) :=
      xi_strip_right_lowE h1 hX hk
    have hab : xiLowA * k + xiLowB X ≤ xiBandA * k + xiGlueB hRH d X := by unfold xiBandA xiLowA xiGlueB; omega
    exact one_le_expK_mono hnn hab hb

/-- **(G) `ξ` from below on `¼ + 1/(2(d+1)) ≤ Re w ≤ X` under RH, explicit constants.** Under RH:
`1 ≤ e^{7k + xiGlueB}·|ξ(w)|²` for `|Im w| ≤ k`. A consequence of RH. -/
theorem xi_low_RHE (hRH : RiemannHypothesis) (d : Nat) {X k : Nat} {w : Cx}
    (hl : R.Le (R.ofQ (invSucc 3 + invSucc (2 * d + 1))) w.re) (hX : R.Le w.re (R.ofQ (mq X)))
    (hk : R.Le (R.abs w.im) (R.ofQ (mq k))) :
    R.Le (R.ofQ 1) (R.exp (R.ofQ (mq (xiBandA * k + xiGlueB hRH d X))) * normSq (Xi w)) :=
  xi_low_RH_bandE hRH d (band_left_of_re hl) hX hk

/-- **(G) `ξ` from below on `¼ + 1/(2(d+1)) ≤ Re w ≤ X` under RH.** A consequence of RH. -/
theorem xi_low_RH (hRH : RiemannHypothesis) (d X : Nat) : ∃ A B : Nat, ∀ (k : Nat) (w : Cx),
    R.Le (R.ofQ (invSucc 3 + invSucc (2 * d + 1))) w.re → R.Le w.re (R.ofQ (mq X)) →
    R.Le (R.abs w.im) (R.ofQ (mq k)) → R.Le (R.ofQ 1) (R.exp (R.ofQ (mq (A * k + B))) * normSq (Xi w)) :=
  ⟨xiBandA, xiGlueB hRH d X, fun _ _ hl hX hk => xi_low_RHE hRH d hl hX hk⟩

/-- **(G), left condition in the form of `XiBandD`.** A consequence of RH. -/
theorem xi_low_RH_band (hRH : RiemannHypothesis) (d X : Nat) : ∃ A B : Nat, ∀ (k : Nat) (w : Cx),
    R.Le (R.ofQ (invSucc 1 + invSucc d)) (w + w).re → R.Le w.re (R.ofQ (mq X)) →
    R.Le (R.abs w.im) (R.ofQ (mq k)) → R.Le (R.ofQ 1) (R.exp (R.ofQ (mq (A * k + B))) * normSq (Xi w)) :=
  ⟨xiBandA, xiGlueB hRH d X, fun _ _ hl hX hk => xi_low_RH_bandE hRH d hl hX hk⟩

end Cx

end TDLean.Constructive
