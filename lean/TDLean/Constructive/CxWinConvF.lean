/-
  TDLean.Constructive.CxWinConvF -- **W1187: no zero of `ζ` right of `θ` gives `qSh u ≪ e^{(θ+ε−1/2)u}` — the converse
  of the Θ link; with W1170, an equivalence on `θ ∈ [1/2, 3/4)`** (move 18 / Θ link, converse, step 6; a
  reformulation / a consequence of a hypothesis; **RH stays open**).

  `qSh u = Re gWArith(cos(u·)ĝ)` (W1100) is π·q(u), the one-parameter Weil function at length `u = log x`.
  * **`Cx.nozero_qgrowth`**: for rational `θ ∈ [1/2, 1)` and rational `ε > 0`, if `(s−1)ζ(s)` has no exact zero with
    `Re s ≥ θ + 1/(m+1)` (every `m`; the body of `Cx.NoZeroQ θ`, here `Cx.WcNZ θ`), then
    `QGrowth (θ + ε)`: `∃ C, ∀ u ≥ 0, qSh u ≤ C·e^{(θ+ε−1/2)u}`.
    Route: the hypothesis gives `ZeroFreeHalfPlaneU θ` (`Cx.wcz_zfhpU`), and the contour of the explicit formula is
    shifted from `Re w = 3/4` to the line `Re w = a`, `2a = θ + 6/(M+1) ≤ θ + ε` (`Cx.wc_arith_bd`), where
    `|cos(uz)| ≤ 2e^{(2a−1/2)u}` and `ξ′/ξ ≪ 1 + |t|` (the choice of `M` from `den ε`, `den(1 − θ)`: `Cx.wc_choose`).
  * **`Cx.qgrowth_iff_nozero`**: for rational `θ` with `1/2 ≤ θ` and `θ + 1/(j+1) ≤ 3/4`:
    `(∀ ε > 0, QGrowth (θ + ε)) ↔ WcNZ θ` — the growth exponent of the one-parameter Weil function and the
    zero-free half-plane determine each other (`Cx.qgrowth_zerofree`, W1170, for `→`).
  * `Cx.nozero_half_qgrowth`: at `θ = 1/2`, no zero right of the critical line (i.e. RH, `Cx.rh_of_nozero`) gives
    `qSh u ≪ e^{εu}` for every `ε > 0`.

  Honest scope: the constant `C` is not explicit (it comes from the rates of the zero-free half-plane through
  `Cx.zeta_ld_log`); the range `3/4 ≤ θ < 1` has only the direction proved here. **Nothing here is progress on RH**:
  every statement is a consequence of an unproved hypothesis or an equivalence between unproved statements.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinConvE
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-! ## The choice of the line -/

theorem wc_q6 {M E : Nat} (hM : 12 * (E + 1) ≤ M + 1) : Q.Le (mq 6 * invSucc M) (invSucc E) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega

theorem wc_q3 {M F : Nat} (hM : 12 * (F + 1) ≤ M + 1) : Q.Le (mq 3 * invSucc M) (invSucc (4 * F + 3)) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega

theorem wc_q1 {M F : Nat} (hM : 12 * (F + 1) ≤ M + 1) : Q.Le (invSucc M) (invSucc F) := invSucc_anti (by omega)

theorem wc_thS (M : Nat) : Q.Le (thS M) (invSucc M) := by
  unfold thS Q.Le invSucc; simp only [mul_num, mul_den]; push_cast; omega

/-- **The line `Re w = a`**, `a = θ/2 + 3/(M+1)`, `M = 12(den ε + den(1−θ) + 1)`: every condition of `Cx.wc_arith_bd`. -/
theorem wc_choose {θ ε : Q} (hθ0 : Q.Le (invSucc 1) θ) (hθ1 : Q.Lt θ 1) (hε : Q.Lt 0 ε) :
    ∃ (M k0 : Nat) (a : Q), Q.Le (invSucc 2) (θ + invSucc M) ∧ Q.Le 0 (θ + invSucc M) ∧ Q.Le (θ + invSucc M) 1 ∧
      Q.Le (mq 4 * rho M) 1 ∧ Q.Le (sLo θ M M) (a + a) ∧ Q.Le (invSucc 3) a ∧ Q.Le (a + invSucc k0) (invSucc 1) ∧
      Q.Le (a + a + -invSucc 1) ((θ + ε) + -invSucc 1) := by
  have hεn : 0 < ε.num := by
    unfold Q.Lt at hε; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at hε; omega
  have hE := q_inv_den_le ε hεn
  have hF := q_inv_den_le _ (q_sub_pos hθ1)
  generalize ε.den = E at hE
  generalize (1 + -θ).den = F at hF
  have hME : 12 * (E + 1) ≤ 12 * (E + F + 1) + 1 := by omega
  have hMF : 12 * (F + 1) ≤ 12 * (E + F + 1) + 1 := by omega
  generalize 12 * (E + F + 1) = M at hME hMF
  have hiF := wc_q1 hMF
  have hi0 := invSucc_nonneg M
  -- `θ + 1/(M+1) ≤ 1`
  have hθM : Q.Le (θ + invSucc M) 1 :=
    Q.le_trans (Q.add_le_add (Q.le_refl θ) (Q.le_trans hiF hF)) (Q.le_of_eqv (by
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring))
  refine ⟨M, 4 * F + 3, invSucc 1 * θ + mq 3 * invSucc M, ?_, ?_, hθM, ?_, ?_, ?_, ?_, ?_⟩
  · exact Q.le_trans (Q.le_trans (by unfold Q.Le invSucc; decide) hθ0) (le_add_of_nonneg_right hi0)
  · exact Q.le_trans (Q.le_trans (by unfold Q.Le invSucc; decide) hθ0) (le_add_of_nonneg_right hi0)
  · unfold rho Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  · -- `sLo θ M M ≤ θ + 6/(M+1) = 2a`
    show Q.Le (((θ + invSucc M) + mq 4 * invSucc M) + thS M) _
    refine Q.le_trans (Q.add_le_add (Q.le_refl _) (wc_thS M)) (Q.le_of_eqv ?_)
    generalize invSucc M = i; unfold Q.Eqv mq ofInt invSucc
    simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring
  · -- `1/4 ≤ a`
    have h3 : Q.Le 0 (mq 3 * invSucc M) := Q.mul_nonneg (ofInt_nonneg _) hi0
    refine Q.le_trans ?_ (le_add_of_nonneg_right h3)
    refine Q.le_trans ?_ (Q.mul_le_mul_left' (invSucc_nonneg 1) hθ0)
    unfold Q.Le invSucc; decide
  · -- `a + 1/(4F+4) ≤ 1/2`
    have h1 : Q.Le (mq 3 * invSucc M + invSucc (4 * F + 3)) (invSucc (2 * F + 1)) :=
      Q.le_trans (Q.add_le_add (wc_q3 hMF) (Q.le_refl _)) (Q.le_of_eqv (Q.eqv_symm (by
        have := wc_half_inv (2 * F + 1); rwa [show 2 * (2 * F + 1) + 1 = 4 * F + 3 by omega] at this)))
    have h2 : Q.Eqv (invSucc (2 * F + 1)) (invSucc 1 * invSucc F) := by
      unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring
    have h3 : Q.Le (invSucc 1 * θ + invSucc 1 * invSucc F) (invSucc 1) := by
      refine Q.le_trans (Q.le_of_eqv (show Q.Eqv (invSucc 1 * θ + invSucc 1 * invSucc F) (invSucc 1 * (θ + invSucc F)) by
        generalize invSucc F = i; unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring))
        (Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg 1) (Q.add_le_add (Q.le_refl θ) hF)) (Q.le_of_eqv ?_))
      unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.le_trans h1 (Q.le_of_eqv h2))) h3)
    generalize invSucc M = i; generalize invSucc (4 * F + 3) = j
    unfold Q.Eqv; simp only [add_num, add_den]; push_cast; iring
  · -- `2a − 1/2 ≤ θ + ε − 1/2`
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.add_le_add (Q.add_le_add (Q.le_refl θ) (Q.le_trans (wc_q6 hME) hE))
      (Q.le_refl (-invSucc 1)))
    generalize invSucc M = i; unfold Q.Eqv mq ofInt invSucc
    simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; iring

/-! ## The converse -/

/-- **No zero of `ζ` right of `θ` ⇒ `QGrowth (θ + ε)`** (rational `θ ∈ [1/2, 1)`, rational `ε > 0`). The hypothesis
  is the body of `Cx.NoZeroQ θ`. A consequence of an unproved hypothesis; RH stays open. -/
theorem nozero_qgrowth {θ ε : Q} (hθ0 : Q.Le (invSucc 1) θ) (hθ1 : Q.Lt θ 1) (hε : Q.Lt 0 ε)
    (h : ∀ (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (m : Nat),
      R.Le (R.ofQ (θ + invSucc m)) s.re → Eqv (zeta1 j S s hs hS) (ofR (R.ofQ 0)) → False) :
    QGrowth (θ + ε) := by
  have hz := wcz_zfhpU h hθ0 hθ1
  obtain ⟨M, k0, a, hj, h0, h1, hm, ha, ha4, ha', hθε⟩ := wc_choose hθ0 hθ1 hε
  obtain ⟨B, hB⟩ := wc_arith_bd hz hj h0 h1 hm ha ha4 ha'
  refine ⟨R.ofQ (mq B), fun u hu => ?_⟩
  refine R.le_trans (R.le_trans (R.le_abs_self' _) (abs_re_le _)) (R.le_trans (hB u hu) ?_)
  exact R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.exp_mono (R.mul_le_mul_nonneg (R.ofQ_le hθε) hu))

/-- At `θ = 1/2`: no zero right of the critical line (equivalently RH, `Cx.rh_of_nozero`) gives
  `qSh u ≪ e^{εu}` for every rational `ε > 0`. -/
theorem nozero_half_qgrowth {ε : Q} (hε : Q.Lt 0 ε) (h : WcNZ (invSucc 1)) : QGrowth (invSucc 1 + ε) :=
  nozero_qgrowth (Q.le_refl _) (by unfold Q.Lt invSucc; decide) hε h

/-! ## The equivalence on `θ ∈ [1/2, 3/4)` -/

/-- **`(∀ ε > 0, QGrowth (θ + ε)) ↔ WcNZ θ`** for rational `θ`, `1/2 ≤ θ`, `θ + 1/(j+1) ≤ 3/4`. -/
theorem qgrowth_iff_nozero {θ : Q} (hθ0 : Q.Le (invSucc 1) θ) {j : Nat}
    (hθ : Q.Le (θ + invSucc j) (mq 3 * invSucc 3)) :
    (∀ ε : Q, Q.Lt 0 ε → QGrowth (θ + ε)) ↔ WcNZ θ := by
  have hθ1 : Q.Lt θ 1 := by
    have h1 : Q.Le θ (mq 3 * invSucc 3) := Q.le_trans (le_add_of_nonneg_right (invSucc_nonneg j)) hθ
    exact Q.lt_of_le_of_lt h1 (by unfold Q.Lt mq ofInt invSucc; decide)
  refine ⟨fun hG => ?_, fun h ε hε => nozero_qgrowth hθ0 hθ1 hε h⟩
  intro js S s hs hS m hre h0
  -- ε = 1/(2N+2) with N = m + 2j + 1, and the cheap direction at θ + ε
  have hε : Q.Lt 0 (invSucc (2 * (m + 2 * j + 1) + 1)) := by
    unfold Q.Lt invSucc; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hle : Q.Le (invSucc (2 * (m + 2 * j + 1) + 1)) (invSucc (2 * j + 1)) := invSucc_anti (by omega)
  have hle' : Q.Le (invSucc (2 * (m + 2 * j + 1) + 1)) (invSucc (2 * m + 1)) := invSucc_anti (by omega)
  have hθ0' : Q.Le (invSucc 1) (θ + invSucc (2 * (m + 2 * j + 1) + 1)) :=
    Q.le_trans hθ0 (le_add_of_nonneg_right (invSucc_nonneg _))
  have hθ' : Q.Le ((θ + invSucc (2 * (m + 2 * j + 1) + 1)) + invSucc (2 * j + 1)) (mq 3 * invSucc 3) := by
    refine Q.le_trans (Q.le_trans (Q.add_le_add (Q.add_le_add (Q.le_refl θ) hle) (Q.le_refl _)) (Q.le_of_eqv ?_)) hθ
    have e := wc_half_inv j
    refine Q.eqv_trans ?_ (Q.add_respects (Q.eqv_refl θ) (Q.eqv_symm e))
    generalize invSucc (2 * j + 1) = i; unfold Q.Eqv; simp only [add_num, add_den]; push_cast; iring
  refine qgrowth_zerofree hθ0' hθ' (hG _ hε) js S s hs hS (2 * m + 1) (R.le_trans (R.ofQ_le ?_) hre) h0
  refine Q.le_trans (Q.le_trans (Q.le_of_eqv ?_) (Q.add_le_add (Q.le_refl θ) (Q.add_le_add hle' (Q.le_refl _))))
    (Q.le_of_eqv (Q.add_respects (Q.eqv_refl θ) (Q.eqv_symm (wc_half_inv m))))
  generalize invSucc (2 * (m + 2 * j + 1) + 1) = e; generalize invSucc (2 * m + 1) = i
  unfold Q.Eqv; simp only [add_num, add_den]; push_cast; iring

end Cx

end TDLean.Constructive
