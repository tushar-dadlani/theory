/-
  TDLean.Constructive.CxMonoConvDich -- **no exact zero right of the critical line gives the Riemann hypothesis**
  (reformulation (one direction); RH stays open).

  The hypothesis is negative: `(s−1)ζ(s) = 0` is impossible for `Re s ≥ 1/2 + 1/(m+1)`. The conclusion is the
  apartness form `Cx.RiemannHypothesis`, with rates. A negative hypothesis gives no rate at a point, so the rates
  are carried in from the right:
  * `Cx.holo_local0`: `Cx.holo_alt` on a region. Given `‖F(z₀)‖ ≥ 1/(z+1)` at the centre and no exact zero of `F` on
    the region, `‖F‖ ≥ 1/A` on the square around `z₀`, with `A` computed from `z` and the bounds.
  * `Cx.nz_local`: the same for `G = (s−1)ζ` on the square of `Cx.rh_local`.
  * `Cx.nz_row`: along a row of the grid of `Cx.rh_zfhpU`, from right to left. At the right end `Re s = 5/2` and
    `‖G‖ ≥ 1/12` (`Cx.right_low`). The centre of each square lies in the square to its right (the spacing is half the
    half-width), so the rate found on one square is the centre bound of the next.
  * `Cx.nz_zfhpU`: the squares cover, as in `Cx.rh_zfhpU`: `ZeroFreeHalfPlaneU (1/2)`.
  * **`Cx.rh_of_nozero`**: no exact zero of `(s−1)ζ(s)` with `Re s ≥ 1/2 + 1/(m+1)` (every `m`) ⇒ `RiemannHypothesis`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHUniform

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The alternative on a region, zeros excluded -/

section Region0
variable {D : Cx → Prop} {F F' : Cx → Cx} {ωF ωu : Nat → Nat} {BF BF' : Nat}
  (hF : HasDerivOnD D (fun w _ => F w) (fun w _ => F' w) ωF)
  (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
  (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
  (hBF : ∀ w, D w → R.Le (norm (F w)) (R.ofQ (mq BF)))
  (hBF' : ∀ w, D w → R.Le (norm (F' w)) (R.ofQ (mq BF')))
  (hFuc : ∀ k z w, D z → D w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
    R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))

include hF hFe hF'e hBF hBF' hFuc in
/-- **A centre bound and no exact zero give a rate on the square**: if `‖F(σ + iy₀)‖ ≥ 1/(z+1)`, `F` has no exact zero
  on `D` and the Taylor disc of index `m'` around `σ + iy₀` lies in `D`, then `‖F‖ ≥ 1/A` on the square
  `|Re s − σ|, |Im s − y₀| ≤ 1/(80(m'+1))`, with `A` computed from `z`, the bound of `F` and `m'`. -/
theorem holo_local0 (hB1 : 1 ≤ BF) (hnz : ∀ w, D w → Eqv (F w) (ofR (R.ofQ 0)) → False)
    {m' : Nat} {σ y0 : Q} (hD : ∀ w, DB (ctr σ y0) m' w → D w) {z : Nat}
    (hz : R.Le (R.ofQ (invSucc z)) (norm (F (ctr σ y0)))) :
    ∀ s : Cx, R.Le (R.abs (s.re + -R.ofQ σ)) (R.ofQ (glh m')) → R.Le (R.abs (s.im + -R.ofQ y0)) (R.ofQ (glh m')) →
      R.Le (R.ofQ (invSucc (hbA (hFn (hS0 z BF) 0) z BF m' - 1))) (norm (F s)) := by
  have hF0 : HasDerivOnD (DB (ctr σ y0) m') (fun w _ => F w) (fun w _ => F' w) ωF :=
    fun k z h hz hzh hh => hF k z h (hD _ hz) (hD _ hzh) hh
  rcases holo_alt hF0 hFe hF'e (fun w hw => hBF w (hD w hw)) (fun w hw => hBF' w (hD w hw))
    (fun k a b ha hb hab => hFuc k a b (hD a (gds_db ha)) (hD b (gds_db hb)) hab) (fun w hw => hBF w (hD w (gds_db hw)))
    hB1 hz with h0 | hlow
  · exfalso
    obtain ⟨v, hv, h0⟩ := h0
    exact hnz _ (hD _ (gds_db (in_DS m' (ctr σ y0) (win_four hv)))) h0
  · intro s hs1 hs2
    have hd := hlow (ofR (R.ofQ (glc m')) * (s + -ctr σ y0)) (gresc_part hs1 (gresc_re m' (ctr σ y0) s)) (gresc_part hs2 (gresc_im m' (ctr σ y0) s))
    exact R.le_trans hd (R.le_of_eqv (norm_respects (hFe (grescale_back m' _ s))))

end Region0

/-! ## One square of the grid -/

/-- **No exact zero ⇒ a rate on a small square, from a bound at its centre.** -/
theorem nz_local
    (h : ∀ (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (m : Nat),
      R.Le (R.ofQ (invSucc 1 + invSucc m)) s.re → Eqv (zeta1 j S s hs hS) (ofR (R.ofQ 0)) → False)
    (m Sy : Nat) {σ y0 : Q} (hσ1 : Q.Le (invSucc 1 + invSucc m) σ) (hσ2 : Q.Le σ rq52)
    (hy : Q.Le (Q.abs y0) (mq Sy)) {z : Nat}
    (hz : ∀ (j' S' : Nat) (hs : ZStrip j' (ctr σ y0)) (hS : R.Le (norm (ctr σ y0)) (R.ofQ (mq S'))),
      R.Le (R.ofQ (invSucc z)) (norm (zeta1 j' S' (ctr σ y0) hs hS))) :
    ∃ k, ∀ s : Cx, R.Le (R.abs (s.re + -R.ofQ σ)) (R.ofQ (lh m)) → R.Le (R.abs (s.im + -R.ofQ y0)) (R.ofQ (lh m)) →
      ∀ (j' S' : Nat) (hs : ZStrip j' s) (hS : R.Le (norm s) (R.ofQ (mq S'))),
        R.Le (R.ofQ (invSucc k)) (norm (zeta1 j' S' s hs hS)) := by
  have hj := lσL_j m
  have h0 := lσL_0 m
  have h3 := lσL_3 m
  obtain ⟨ω, hd⟩ := zeta1_hasDerivE 2 (Sy + 4)
  have hder := Gz_der hj h0 h3 hy hd
  have lip : ∀ w w', Reg (lσL m) y0 w → Reg (lσL m) y0 w' →
      R.Le (norm (Gz hj h0 h3 hy w + -Gz hj h0 h3 hy w')) (R.ofQ (mq (gzL Sy)) * norm (w + -w')) :=
    fun w w' hw hw' => reg_lip h0 (fun h => Gz_resp hj h0 h3 hy h)
      (fun a b ha hb hab => deriv_lip (fun h ha => reg_resp h ha) hder (fun z _ => Gz'_bd hj h0 h3 hy z)
        (fun h => Gz_resp hj h0 h3 hy h) ha hb hab) hw hw'
  have hc0 : DB (ctr σ y0) (8 * m + 7) (ctr σ y0) :=
    R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))
  have hcR : Reg (lσL m) y0 (ctr σ y0) := db_reg hσ1 hσ2 hc0
  have hce := reg_edom hj h0 h3 hy hcR
  have hzG : R.Le (R.ofQ (invSucc z)) (norm (Gz hj h0 h3 hy (ctr σ y0))) :=
    R.le_trans (hz 2 (Sy + 4) hce.1 hce.2) (R.le_of_eqv (norm_respects (eqv_symm (Gz_eq hj h0 h3 hy hcR hce.1 hce.2))))
  have hnz : ∀ w, Reg (lσL m) y0 w → Eqv (Gz hj h0 h3 hy w) (ofR (R.ofQ 0)) → False := fun w hw e => by
    have he := reg_edom hj h0 h3 hy hw
    exact h 2 (Sy + 4) w he.1 he.2 (2 * m + 1) hw.1 (eqv_trans (eqv_symm (Gz_eq hj h0 h3 hy hw he.1 he.2)) e)
  have hk := holo_local0 hder (fun h => Gz_resp hj h0 h3 hy h) (fun h => Gz'_resp hj h0 h3 hy h)
    (fun w _ => Gz_bd hj h0 h3 hy w) (fun w _ => Gz'_bd hj h0 h3 hy w)
    (ωu := fun k => gzL Sy * (k + 1) + k) (fun k z w hz hw hzw => lip_uc (lip z w hz hw) hzw)
    (Nat.le_add_right _ _) hnz (m' := 8 * m + 7) (fun w hw => db_reg hσ1 hσ2 hw) hzG
  exact ⟨_, fun s hs1 hs2 j' S' hs hS => R.le_trans (hk s hs1 hs2)
    (R.le_of_eqv (norm_respects (Gz_eq hj h0 h3 hy (db_reg hσ1 hσ2 (sq_db hs1 hs2)) hs hS)))⟩

/-! ## A row of the grid, from right to left -/

theorem row_step (a g : Q) (i : Nat) : Q.Eqv ((a + mq i * g) + -(a + mq (i + 1) * g)) (-g) := by qeq

theorem row_step' (a g : Q) (i : Nat) : Q.Eqv (-((a + mq i * g) + -(a + mq (i + 1) * g))) g := by qeq

/-- The centre of a square of the grid lies in the square to its right. -/
theorem row_near (m i : Nat) (y0 : Q) :
    R.Le (R.abs ((ctr ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)) y0).re +
        -R.ofQ ((invSucc 1 + invSucc m) + mq (i + 1) * invSucc (rgH m)))) (R.ofQ (lh m)) ∧
      R.Le (R.abs ((ctr ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)) y0).im + -R.ofQ y0)) (R.ofQ (lh m)) := by
  have g0 : Q.Le 0 (invSucc (rgH m)) := invSucc_nonneg _
  have hl : Q.Le (invSucc (rgH m)) (lh m) :=
    Q.le_trans (Q.le_add_of_nonneg_right g0) (Q.le_of_eqv (two_g m))
  have l0 : Q.Le 0 (lh m) := Q.le_trans g0 hl
  have q1 : Q.Le (((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)) + -((invSucc 1 + invSucc m) + mq (i + 1) * invSucc (rgH m)))
      (lh m) :=
    Q.le_trans (Q.le_of_eqv (row_step _ _ i)) (Q.le_trans (qneg_nonpos g0) l0)
  have q2 : Q.Le (-(((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)) + -((invSucc 1 + invSucc m) + mq (i + 1) * invSucc (rgH m))))
      (lh m) :=
    Q.le_trans (Q.le_of_eqv (row_step' _ _ i)) hl
  refine ⟨R.abs_le_of_both ?_ ?_, R.abs_le_of_both ?_ ?_⟩
  · exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)))
      (.neg (.const ((invSucc 1 + invSucc m) + mq (i + 1) * invSucc (rgH m)))))
      (e2 := .const (((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)) + -((invSucc 1 + invSucc m) + mq (i + 1) * invSucc (rgH m))))
      fun _ => Q.eqv_refl _)) (R.ofQ_le q1)
  · exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.add (.const ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)))
      (.neg (.const ((invSucc 1 + invSucc m) + mq (i + 1) * invSucc (rgH m))))))
      (e2 := .const (-(((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)) + -((invSucc 1 + invSucc m) + mq (i + 1) * invSucc (rgH m)))))
      fun _ => Q.eqv_refl _)) (R.ofQ_le q2)
  · exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const y0) (.neg (.const y0))) (e2 := .const 0)
      fun _ => by simp only [RE.ev]; qeq)) (R.ofQ_le l0)
  · exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.add (.const y0) (.neg (.const y0)))) (e2 := .const 0)
      fun _ => by simp only [RE.ev]; qeq)) (R.ofQ_le l0)

/-- **A row of squares, from the right end `Re s = 5/2` leftwards**: `n` counts the steps from the right end. -/
theorem nz_row
    (h : ∀ (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (m : Nat),
      R.Le (R.ofQ (invSucc 1 + invSucc m)) s.re → Eqv (zeta1 j S s hs hS) (ofR (R.ofQ 0)) → False)
    (m Sy : Nat) {y0 : Q} (hy : Q.Le (Q.abs y0) (mq Sy)) :
    ∀ n i, i + n = 2560 * m + 1280 → ∃ k, ∀ s : Cx,
      R.Le (R.abs (s.re + -R.ofQ ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)))) (R.ofQ (lh m)) →
      R.Le (R.abs (s.im + -R.ofQ y0)) (R.ofQ (lh m)) →
      ∀ (j' S' : Nat) (hs : ZStrip j' s) (hS : R.Le (norm s) (R.ofQ (mq S'))),
        R.Le (R.ofQ (invSucc k)) (norm (zeta1 j' S' s hs hS)) := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have hi' : i ≤ 2560 * m + 1280 := Nat.le_of_eq hi
    have hσ1 : Q.Le (invSucc 1 + invSucc m) ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)) :=
      Q.le_add_of_nonneg_right (qms_nonneg _ _)
    have hσ2 : Q.Le ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)) rq52 :=
      Q.le_trans (qadd_l _ (qms_le hi')) (Q.le_of_le_of_eqv (Q.le_refl _) (sig_end m))
    have hI : i = 2560 * m + 1280 := hi
    have h2 : R.Le (R.ofQ 2) (ctr ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)) y0).re := by
      rw [hI]
      exact R.ofQ_le (Q.le_trans (by unfold rq52 Q.Le; decide) (Q.le_of_eqv (Q.eqv_symm (sig_end m))))
    exact nz_local h m Sy hσ1 hσ2 hy (z := 11) (fun j' S' hs hS => right_low hs hS h2)
  | succ n ih =>
    intro i hi
    have hi' : i ≤ 2560 * m + 1280 := by omega
    have hσ1 : Q.Le (invSucc 1 + invSucc m) ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)) :=
      Q.le_add_of_nonneg_right (qms_nonneg _ _)
    have hσ2 : Q.Le ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)) rq52 :=
      Q.le_trans (qadd_l _ (qms_le hi')) (Q.le_of_le_of_eqv (Q.le_refl _) (sig_end m))
    obtain ⟨k, hk⟩ := ih (i + 1) (by omega)
    have hc := row_near m i y0
    exact nz_local h m Sy hσ1 hσ2 hy (z := k) (fun j' S' hs hS => hk _ hc.1 hc.2 j' S' hs hS)

/-! ## The covering -/

/-- **No exact zero right of the line gives the uniform zero-free half-plane `Re s > 1/2`.** -/
theorem nz_zfhpU
    (h : ∀ (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (m : Nat),
      R.Le (R.ofQ (invSucc 1 + invSucc m)) s.re → Eqv (zeta1 j S s hs hS) (ofR (R.ofQ 0)) → False) :
    ZeroFreeHalfPlaneU (R.ofQ (invSucc 1)) := fun m S => by
  have hloc : ∀ i, i ≤ 2560 * m + 1280 → ∀ l, l ≤ 2560 * S * (m + 1) → ∃ k, ∀ s : Cx,
      (R.Le (R.abs (s.re + -R.ofQ ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)))) (R.ofQ (lh m)) ∧
        R.Le (R.abs (s.im + -R.ofQ (-(mq S) + mq l * invSucc (rgH m)))) (R.ofQ (lh m))) →
      ∀ (j' S' : Nat) (hs : ZStrip j' s) (hS : R.Le (norm s) (R.ofQ (mq S'))),
        R.Le (R.ofQ (invSucc k)) (norm (zeta1 j' S' s hs hS)) := fun i hi l hl => by
    have hy : Q.Le (Q.abs (-(mq S) + mq l * invSucc (rgH m))) (mq S) :=
      qabs_le_of (Q.le_add_of_nonneg_right (qms_nonneg _ _)) (Q.le_trans (qadd_l _ (qms_le hl))
        (Q.le_of_le_of_eqv (Q.le_refl _) (t_end m S)))
    obtain ⟨k, hk⟩ := nz_row h m S hy (2560 * m + 1280 - i) i (by omega)
    exact ⟨k, fun s hsq => hk s hsq.1 hsq.2⟩
  obtain ⟨K, hK⟩ := fin_max2 (P := fun i l k => ∀ s : Cx,
      (R.Le (R.abs (s.re + -R.ofQ ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)))) (R.ofQ (lh m)) ∧
        R.Le (R.abs (s.im + -R.ofQ (-(mq S) + mq l * invSucc (rgH m)))) (R.ofQ (lh m))) →
      ∀ (j' S' : Nat) (hs : ZStrip j' s) (hS : R.Le (norm s) (R.ofQ (mq S'))),
        R.Le (R.ofQ (invSucc k)) (norm (zeta1 j' S' s hs hS)))
    (fun i l k k' hk h => P_mono k k' hk h) _ _ hloc
  refine ⟨K + 11, fun j S' s hs hS' hSs hre => ?_⟩
  by_cases hq : Q.Le (s.re.seq 7) ⟨9, 4, by decide⟩
  · -- the grid
    have hre' : R.Le (R.ofQ (invSucc 1 + invSucc m)) s.re :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1 + invSucc m)) (e2 := .add (.const (invSucc 1)) (.const (invSucc m)))
        fun _ => Q.eqv_refl _)) hre
    have hr2 : R.Le s.re (R.ofQ ((invSucc 1 + invSucc m) + mq (2560 * m + 1280) * invSucc (rgH m))) :=
      R.le_trans (seq_hi' _ 7) (R.ofQ_le (Q.le_trans (Q.add_le_add hq (Q.le_refl _))
        (Q.le_of_le_of_eqv (by unfold rq52 Q.Le invSucc; decide) (Q.eqv_symm (sig_end m)))))
    obtain ⟨i, hi, hir⟩ := grid1 hre' hr2
    have him := R.le_trans (abs_im_le s) hSs
    have hi1 : R.Le (R.ofQ (-(mq S))) s.im :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(mq S))) (e2 := .neg (.const (mq S))) fun _ => Q.eqv_refl _))
        (R.le_trans (R.neg_le_neg him) (negabs_le _))
    have hi2 : R.Le s.im (R.ofQ (-(mq S) + mq (2560 * S * (m + 1)) * invSucc (rgH m))) :=
      R.le_trans (R.le_abs_self' _) (R.le_trans him (R.ofQ_le (Q.le_of_le_of_eqv (Q.le_refl _) (Q.eqv_symm (t_end m S)))))
    obtain ⟨l, hl, hil⟩ := grid1 hi1 hi2
    have hg := R.le_of_eqv (R.ofQ_eqv (two_g m))
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right K 11)))
      (hK i hi l hl s ⟨R.le_trans hir hg, R.le_trans hil hg⟩ j S' hs hS')
  · -- the right half
    have h2 : R.Le (R.ofQ 2) s.re := by
      have hlt := Q.le_of_lt (Q.lt_of_not_le hq)
      refine R.le_trans ?_ (seq_lo' _ 7)
      exact R.ofQ_le (Q.le_trans (by unfold Q.Le invSucc; decide) (Q.add_le_add hlt (Q.le_refl _)))
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left 11 K))) (right_low hs hS' h2)

/-- **No exact zero of `(s−1)ζ(s)` with `Re s ≥ 1/2 + 1/(m+1)` (every `m`) gives the Riemann hypothesis** in the
  apartness form. (The converse is immediate: apartness excludes exact zeros.) -/
theorem rh_of_nozero
    (h : ∀ (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (m : Nat),
      R.Le (R.ofQ (invSucc 1 + invSucc m)) s.re → Eqv (zeta1 j S s hs hS) (ofR (R.ofQ 0)) → False) :
    RiemannHypothesis :=
  rhU_rh (zfhp_rhU (nz_zfhpU h))

end Cx

end TDLean.Constructive
