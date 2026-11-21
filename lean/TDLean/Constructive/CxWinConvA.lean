/-
  TDLean.Constructive.CxWinConvA -- **W1182: no exact zero right of `θ` gives the uniform zero-free half-plane, and
  `ξ′/ξ = 1/w + 2G′/G(2w) + ψ(w) − log π`, next to the CxQShift chain** (move 18 / Θ link, converse, step 1;
  a consequence of a hypothesis; RH stays open).

  The converse of W1163–W1170 (no zero of `ζ` with `Re s > θ` ⇒ `qSh u ≪ e^{(θ+ε−1/2)u}`) needs the quantitative
  zero-free half-plane and the logarithmic derivative of `ξ` in the coordinates of the explicit formula. The modules
  that hold them (`Cx.nzQ_zfhpU` in CxQuasiNZ ⊃ CxQuasiTheta, `Cx.xi_logd_G` in CxXiLogdBox ⊃ CxZetaTileD) cannot be
  imported next to the CxQShift chain (name clashes `lamI`, `rho4_le` in their import chains), so their proofs are
  repeated here under new names (the arguments are those of W833 and W779, unchanged):
  * `Cx.WcNZ σ`: the body of `Cx.NoZeroQ σ` (no exact zero of `(s−1)ζ(s)` with `Re s ≥ σ + 1/(m+1)`; definitionally
    `NoZeroQ σ`);
  * `Cx.wcz_local`, `Cx.wcz_near`, `Cx.wcz_row` (rates carried in from the right along rows of squares) and
    **`Cx.wcz_zfhpU : WcNZ σ → ZeroFreeHalfPlaneU σ`** for rational `½ ≤ σ < 1` (= `Cx.nzQ_zfhpU`);
  * **`Cx.wc_zlogd_split`** (`ζ′/ζ = G′/G − 1/(s−1)`, = `Cx.zlogd_split`) and **`Cx.wc_xi_logd_G`**
    (`ξ′/ξ(w) = (1/w + 2G′/G(2w)) + (ψ(w) − log π)` on `FD 3 S k`, = `Cx.xi_logd_G`).

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWinThetaW
import TDLean.Constructive.CxZetaBits
import TDLean.Constructive.CxQuasiZFH
import TDLean.Constructive.CxXiQuot
import TDLean.Constructive.CxDigammaBd

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-- **The body of `Cx.NoZeroQ σ`**: no exact zero of `(s−1)ζ(s)` with `Re s ≥ σ + 1/(m+1)`. -/
abbrev WcNZ (σ : Q) : Prop :=
  ∀ (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (m : Nat),
    R.Le (R.ofQ (σ + invSucc m)) s.re → Eqv (zeta1 j S s hs hS) (ofR (R.ofQ 0)) → False

/-! ## No exact zero ⇒ the uniform zero-free half-plane (W833, repeated) -/

/-- **No exact zero ⇒ a rate on a small square, from a bound at its centre**, at level `σ`. -/
theorem wcz_local {σ : Q} (h : WcNZ σ) (hσ : Q.Le (invSucc 1) σ) (m Sy : Nat) {σc y0 : Q}
    (hσ1 : Q.Le (σ + invSucc m) σc) (hσ2 : Q.Le (σc + invSucc (2 * m + 1)) 3) (hy : Q.Le (Q.abs y0) (mq Sy)) {z : Nat}
    (hz : ∀ (j' S' : Nat) (hs : ZStrip j' (ctr σc y0)) (hS : R.Le (norm (ctr σc y0)) (R.ofQ (mq S'))),
      R.Le (R.ofQ (invSucc z)) (norm (zeta1 j' S' (ctr σc y0) hs hS))) :
    ∃ k, ∀ s : Cx, R.Le (R.abs (s.re + -R.ofQ σc)) (R.ofQ (lh m)) → R.Le (R.abs (s.im + -R.ofQ y0)) (R.ofQ (lh m)) →
      ∀ (j' S' : Nat) (hs : ZStrip j' s) (hS : R.Le (norm s) (R.ofQ (mq S'))),
        R.Le (R.ofQ (invSucc k)) (norm (zeta1 j' S' s hs hS)) := by
  have hj : Q.Le (invSucc 2) (σ + invSucc (2 * m + 1)) :=
    Q.le_trans (Q.le_trans (by unfold Q.Le invSucc; decide) hσ) (Q.le_add_of_nonneg_right (invSucc_nonneg _))
  have h0 : Q.Le 0 (σ + invSucc (2 * m + 1)) := Q.le_trans (by decide) hj
  have h3 : Q.Le (σ + invSucc (2 * m + 1)) 3 :=
    Q.le_trans (Q.add_le_add (Q.le_trans (le_add_of_nonneg_right (invSucc_nonneg m)) hσ1) (Q.le_refl _)) hσ2
  obtain ⟨ω, hd⟩ := zeta1_hasDerivE 2 (Sy + 4)
  have hder := Gz_der hj h0 h3 hy hd
  have lip : ∀ w w', Reg (σ + invSucc (2 * m + 1)) y0 w → Reg (σ + invSucc (2 * m + 1)) y0 w' →
      R.Le (norm (Gz hj h0 h3 hy w + -Gz hj h0 h3 hy w')) (R.ofQ (mq (gzL Sy)) * norm (w + -w')) :=
    fun w w' hw hw' => reg_lip h0 (fun h => Gz_resp hj h0 h3 hy h)
      (fun a b ha hb hab => deriv_lip (fun h ha => reg_resp h ha) hder (fun z _ => Gz'_bd hj h0 h3 hy z)
        (fun h => Gz_resp hj h0 h3 hy h) ha hb hab) hw hw'
  have hc0 : DB (ctr σc y0) (8 * m + 7) (ctr σc y0) :=
    R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))
  have hcR : Reg (σ + invSucc (2 * m + 1)) y0 (ctr σc y0) := db_regQ hσ1 hσ2 hc0
  have hce := reg_edom hj h0 h3 hy hcR
  have hzG : R.Le (R.ofQ (invSucc z)) (norm (Gz hj h0 h3 hy (ctr σc y0))) :=
    R.le_trans (hz 2 (Sy + 4) hce.1 hce.2) (R.le_of_eqv (norm_respects (eqv_symm (Gz_eq hj h0 h3 hy hcR hce.1 hce.2))))
  have hnz : ∀ w, Reg (σ + invSucc (2 * m + 1)) y0 w → Eqv (Gz hj h0 h3 hy w) (ofR (R.ofQ 0)) → False := fun w hw e => by
    have he := reg_edom hj h0 h3 hy hw
    exact h 2 (Sy + 4) w he.1 he.2 (2 * m + 1) hw.1 (eqv_trans (eqv_symm (Gz_eq hj h0 h3 hy hw he.1 he.2)) e)
  have hk := holo_local0 hder (fun h => Gz_resp hj h0 h3 hy h) (fun h => Gz'_resp hj h0 h3 hy h)
    (fun w _ => Gz_bd hj h0 h3 hy w) (fun w _ => Gz'_bd hj h0 h3 hy w)
    (ωu := fun k => gzL Sy * (k + 1) + k) (fun k z w hz hw hzw => lip_uc (lip z w hz hw) hzw)
    (Nat.le_add_right _ _) hnz (m' := 8 * m + 7) (fun w hw => db_regQ hσ1 hσ2 hw) hzG
  exact ⟨_, fun s hs1 hs2 j' S' hs hS => R.le_trans (hk s hs1 hs2)
    (R.le_of_eqv (norm_respects (Gz_eq hj h0 h3 hy (db_regQ hσ1 hσ2 (sq_db hs1 hs2)) hs hS)))⟩

/-- The centre of a square of the grid (base `a`) lies in the square to its right. -/
theorem wcz_near (a : Q) (m i : Nat) (y0 : Q) :
    R.Le (R.abs ((ctr (a + mq i * invSucc (rgH m)) y0).re + -R.ofQ (a + mq (i + 1) * invSucc (rgH m)))) (R.ofQ (lh m)) ∧
      R.Le (R.abs ((ctr (a + mq i * invSucc (rgH m)) y0).im + -R.ofQ y0)) (R.ofQ (lh m)) := by
  have g0 : Q.Le 0 (invSucc (rgH m)) := invSucc_nonneg _
  have hl : Q.Le (invSucc (rgH m)) (lh m) :=
    Q.le_trans (Q.le_add_of_nonneg_right g0) (Q.le_of_eqv (two_g m))
  have l0 : Q.Le 0 (lh m) := Q.le_trans g0 hl
  have q1 : Q.Le ((a + mq i * invSucc (rgH m)) + -(a + mq (i + 1) * invSucc (rgH m))) (lh m) :=
    Q.le_trans (Q.le_of_eqv (row_step _ _ i)) (Q.le_trans (qneg_nonpos g0) l0)
  have q2 : Q.Le (-((a + mq i * invSucc (rgH m)) + -(a + mq (i + 1) * invSucc (rgH m)))) (lh m) :=
    Q.le_trans (Q.le_of_eqv (row_step' _ _ i)) hl
  refine ⟨R.abs_le_of_both ?_ ?_, R.abs_le_of_both ?_ ?_⟩
  · exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (a + mq i * invSucc (rgH m)))
      (.neg (.const (a + mq (i + 1) * invSucc (rgH m)))))
      (e2 := .const ((a + mq i * invSucc (rgH m)) + -(a + mq (i + 1) * invSucc (rgH m)))) fun _ => Q.eqv_refl _)) (R.ofQ_le q1)
  · exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.add (.const (a + mq i * invSucc (rgH m)))
      (.neg (.const (a + mq (i + 1) * invSucc (rgH m))))))
      (e2 := .const (-((a + mq i * invSucc (rgH m)) + -(a + mq (i + 1) * invSucc (rgH m))))) fun _ => Q.eqv_refl _)) (R.ofQ_le q2)
  · exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const y0) (.neg (.const y0))) (e2 := .const 0)
      fun _ => by simp only [RE.ev]; qeq)) (R.ofQ_le l0)
  · exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.add (.const y0) (.neg (.const y0)))) (e2 := .const 0)
      fun _ => by simp only [RE.ev]; qeq)) (R.ofQ_le l0)

/-- **A row of squares at level `σ`, from the right end `Re s = σ + 2` leftwards.** -/
theorem wcz_row {σ : Q} (h : WcNZ σ) (hσ : Q.Le (invSucc 1) σ) (m Sy : Nat)
    (hgap : Q.Le (σ + 2 + invSucc (2 * m + 1)) 3) {y0 : Q} (hy : Q.Le (Q.abs y0) (mq Sy)) :
    ∀ n i, i + n = 2560 * m + 1280 → ∃ k, ∀ s : Cx,
      R.Le (R.abs (s.re + -R.ofQ ((σ + invSucc m) + mq i * invSucc (rgH m)))) (R.ofQ (lh m)) →
      R.Le (R.abs (s.im + -R.ofQ y0)) (R.ofQ (lh m)) →
      ∀ (j' S' : Nat) (hs : ZStrip j' s) (hS : R.Le (norm s) (R.ofQ (mq S'))),
        R.Le (R.ofQ (invSucc k)) (norm (zeta1 j' S' s hs hS)) := by
  have hb : ∀ i, i ≤ 2560 * m + 1280 → Q.Le (σ + invSucc m) ((σ + invSucc m) + mq i * invSucc (rgH m)) ∧
      Q.Le ((σ + invSucc m) + mq i * invSucc (rgH m) + invSucc (2 * m + 1)) 3 := fun i hi =>
    ⟨Q.le_add_of_nonneg_right (qms_nonneg _ _),
     Q.le_trans (Q.add_le_add (Q.le_trans (qadd_l _ (qms_le hi)) (Q.le_of_le_of_eqv (Q.le_refl _) (sig_endQ σ m))) (Q.le_refl _)) hgap⟩
  intro n
  induction n with
  | zero =>
    intro i hi
    have hi' : i ≤ 2560 * m + 1280 := Nat.le_of_eq hi
    have hI : i = 2560 * m + 1280 := hi
    have h2 : R.Le (R.ofQ 2) (ctr ((σ + invSucc m) + mq i * invSucc (rgH m)) y0).re := by
      rw [hI]
      exact R.ofQ_le (Q.le_trans (Q.le_trans (Q.le_of_eqv (by decide : Q.Eqv 2 (0 + 2)))
        (Q.add_le_add (Q.le_trans (by decide) hσ) (Q.le_refl 2))) (Q.le_of_eqv (Q.eqv_symm (sig_endQ σ m))))
    exact wcz_local h hσ m Sy (hb i hi').1 (hb i hi').2 hy (z := 11) (fun j' S' hs hS => right_low hs hS h2)
  | succ n ih =>
    intro i hi
    have hi' : i ≤ 2560 * m + 1280 := by omega
    obtain ⟨k, hk⟩ := ih (i + 1) (by omega)
    have hc := wcz_near (σ + invSucc m) m i y0
    exact wcz_local h hσ m Sy (hb i hi').1 (hb i hi').2 hy (z := k) (fun j' S' hs hS => hk _ hc.1 hc.2 j' S' hs hS)

/-- **No exact zero right of `σ` gives the uniform zero-free half-plane `Re s > σ`** (`½ ≤ σ < 1`). -/
theorem wcz_zfhpU {σ : Q} (h : WcNZ σ) (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) :
    ZeroFreeHalfPlaneU (R.ofQ σ) := fun m S => by
  have hep := q_sub_pos hσ1
  have hE := q_inv_den_le _ hep
  generalize (1 + -σ).den = E at hE
  have hgap : Q.Le (σ + 2 + invSucc (2 * (m + E) + 1)) 3 := by
    have h1 : Q.Le (invSucc (2 * (m + E) + 1)) (invSucc E) := invSucc_anti (by omega)
    have := Q.add_le_add (Q.le_refl (σ + 2)) (Q.le_trans h1 hE)
    exact Q.le_trans this (Q.le_of_eqv (by qeq))
  generalize hm' : m + E = m' at hgap
  have hmm : m ≤ m' := by omega
  have hloc : ∀ i, i ≤ 2560 * m' + 1280 → ∀ l, l ≤ 2560 * S * (m' + 1) → ∃ k, ∀ s : Cx,
      (R.Le (R.abs (s.re + -R.ofQ ((σ + invSucc m') + mq i * invSucc (rgH m')))) (R.ofQ (lh m')) ∧
        R.Le (R.abs (s.im + -R.ofQ (-(mq S) + mq l * invSucc (rgH m')))) (R.ofQ (lh m'))) →
      ∀ (j' S' : Nat) (hs : ZStrip j' s) (hS : R.Le (norm s) (R.ofQ (mq S'))),
        R.Le (R.ofQ (invSucc k)) (norm (zeta1 j' S' s hs hS)) := fun i hi l hl => by
    have hy : Q.Le (Q.abs (-(mq S) + mq l * invSucc (rgH m'))) (mq S) :=
      qabs_le_of (Q.le_add_of_nonneg_right (qms_nonneg _ _)) (Q.le_trans (qadd_l _ (qms_le hl))
        (Q.le_of_le_of_eqv (Q.le_refl _) (t_end m' S)))
    obtain ⟨k, hk⟩ := wcz_row h hσ m' S hgap hy (2560 * m' + 1280 - i) i (by omega)
    exact ⟨k, fun s hsq => hk s hsq.1 hsq.2⟩
  obtain ⟨K, hK⟩ := fin_max2 (P := fun i l k => ∀ s : Cx,
      (R.Le (R.abs (s.re + -R.ofQ ((σ + invSucc m') + mq i * invSucc (rgH m')))) (R.ofQ (lh m')) ∧
        R.Le (R.abs (s.im + -R.ofQ (-(mq S) + mq l * invSucc (rgH m')))) (R.ofQ (lh m'))) →
      ∀ (j' S' : Nat) (hs : ZStrip j' s) (hS : R.Le (norm s) (R.ofQ (mq S'))),
        R.Le (R.ofQ (invSucc k)) (norm (zeta1 j' S' s hs hS)))
    (fun i l k k' hk h => P_mono k k' hk h) _ _ hloc
  refine ⟨K + 11, fun j S' s hs hS' hSs hre => ?_⟩
  by_cases hq : Q.Le (s.re.seq 7) ⟨9, 4, by decide⟩
  · have hre' : R.Le (R.ofQ (σ + invSucc m')) s.re :=
      R.le_trans (R.le_trans (R.ofQ_le (Q.add_le_add (Q.le_refl σ) (invSucc_anti hmm))) (R.le_of_eqv (R.eqv_symm R.ofQ_add))) hre
    have hr2 : R.Le s.re (R.ofQ ((σ + invSucc m') + mq (2560 * m' + 1280) * invSucc (rgH m'))) :=
      R.le_trans (seq_hi' _ 7) (R.ofQ_le (Q.le_trans (Q.add_le_add hq (Q.le_refl _))
        (Q.le_of_le_of_eqv (Q.le_trans (by unfold Q.Le invSucc; decide : Q.Le (⟨9, 4, by decide⟩ + invSucc 7) (invSucc 1 + 2))
          (Q.add_le_add hσ (Q.le_refl _))) (Q.eqv_symm (sig_endQ σ m')))))
    obtain ⟨i, hi, hir⟩ := grid1 hre' hr2
    have him := R.le_trans (abs_im_le s) hSs
    have hi1 : R.Le (R.ofQ (-(mq S))) s.im :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(mq S))) (e2 := .neg (.const (mq S))) fun _ => Q.eqv_refl _))
        (R.le_trans (R.neg_le_neg him) (negabs_le _))
    have hi2 : R.Le s.im (R.ofQ (-(mq S) + mq (2560 * S * (m' + 1)) * invSucc (rgH m'))) :=
      R.le_trans (R.le_abs_self' _) (R.le_trans him (R.ofQ_le (Q.le_of_le_of_eqv (Q.le_refl _) (Q.eqv_symm (t_end m' S)))))
    obtain ⟨l, hl, hil⟩ := grid1 hi1 hi2
    have hg := R.le_of_eqv (R.ofQ_eqv (two_g m'))
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right K 11)))
      (hK i hi l hl s ⟨R.le_trans hir hg, R.le_trans hil hg⟩ j S' hs hS')
  · have h2 : R.Le (R.ofQ 2) s.re := by
      have hlt := Q.le_of_lt (Q.lt_of_not_le hq)
      refine R.le_trans ?_ (seq_lo' _ 7)
      exact R.ofQ_le (Q.le_trans (by unfold Q.Le invSucc; decide) (Q.add_le_add hlt (Q.le_refl _)))
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left 11 K))) (right_low hs hS' h2)


/-! ## `ζ′/ζ` from `G′/G` (W779 tools, repeated) -/

theorem wcz_inv_alg (Z w Y : Cx) : Eqv (Z * (w * Y)) (w * Z * Y) :=
  CE.eqv [Z, w, Y] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2))
    (fun v => by cering) (fun v => by cering)

theorem wcz_main_alg (w I η η' Y : Cx) :
    Eqv ((ofR (R.ofQ 0) + (ofR (R.ofQ 1) * η + w * η')) * Y + -I)
      ((-(I * I) + η') * (w * Y) + (I * ((ofR (R.ofQ 1) + w * η) * Y + -ofR (R.ofQ 1)) +
        (I * Y + -(Y * η)) * (w * I + -ofR (R.ofQ 1)))) :=
  CE.eqv [w, I, η, η', Y]
    (e1 := .add (.mul (.add (.const 0) (.add (.mul (.const 1) (.var 2)) (.mul (.var 0) (.var 3)))) (.var 4))
      (.neg (.var 1)))
    (e2 := .add (.mul (.add (.neg (.mul (.var 1) (.var 1))) (.var 3)) (.mul (.var 0) (.var 4)))
      (.add (.mul (.var 1) (.add (.mul (.add (.const 1) (.mul (.var 0) (.var 2))) (.var 4)) (.neg (.const 1))))
        (.mul (.add (.mul (.var 1) (.var 4)) (.neg (.mul (.var 4) (.var 2))))
          (.add (.mul (.var 0) (.var 1)) (.neg (.const 1))))))
    (fun v => by cering) (fun v => by cering)

theorem wcz_clean_alg (L I X : Cx) :
    Eqv (L + (I * (ofR (R.ofQ 1) + -ofR (R.ofQ 1)) + X * (ofR (R.ofQ 1) + -ofR (R.ofQ 1)))) L :=
  CE.eqv [L, I, X]
    (e1 := .add (.var 0) (.add (.mul (.var 1) (.add (.const 1) (.neg (.const 1))))
      (.mul (.var 2) (.add (.const 1) (.neg (.const 1))))))
    (e2 := .var 0) (fun v => by cering) (fun v => by cering)

/-- **`ζ′/ζ = G′/G − 1/(s − 1)`** for `G = (s − 1) ζ(s)`, wherever `ζ` and `G` are apart from `0`. -/
theorem wc_zlogd_split {j S k : Nat} {s : Cx} (h : CDom j S k s)
    (aZ : Apart0 (zetaC j S s h.1.1 h.1.2 ⟨k, h.2⟩)) (aG : Apart0 (zeta1 j S s h.1.1 h.1.2)) :
    Eqv (zetaCD j S k s h * inv _ aZ) (zeta1D j S s h.1.1 h.1.2 * inv _ aG + -pinv k s h.2) := by
  have hV : Eqv (inv _ aZ) ((s + -ofR (R.ofQ 1)) * inv _ aG) :=
    inv_unique (mul_inv _ aZ) (eqv_trans (wcz_inv_alg _ _ _) (eqv_trans
      (mul_respects (zeta1_eq h.1.1 h.1.2 ⟨k, h.2⟩) (eqv_refl _)) (mul_inv _ aG)))
  exact eqv_trans (mul_respects (eqv_refl _) hV) (eqv_symm (eqv_trans
    (wcz_main_alg (s + -ofR (R.ofQ 1)) (pinv k s h.2) (eta j S s h.1.1 h.1.2) (etaD j S s h.1.1 h.1.2) (inv _ aG))
    (eqv_trans (add_respects (eqv_refl _) (add_respects
      (mul_respects (eqv_refl _) (add_respects (mul_inv _ aG) (eqv_refl _)))
      (mul_respects (eqv_refl _) (add_respects (mul_inv _ ⟨k, h.2⟩) (eqv_refl _))))) (wcz_clean_alg _ _ _))))


/-! ## `ξ′/ξ` in terms of `G′/G` and `ψ` -/

theorem wc_half_pole_alg (w I : Cx) :
    Eqv ((w + w + -ofR (R.ofQ 1)) * (ofR (R.ofQ (invSucc 1)) * I)) ((w + -hf) * I) :=
  CE.eqv [w, I]
    (e1 := .mul (.add (.add (.var 0) (.var 0)) (.neg (.const 1))) (.mul (.const (invSucc 1)) (.var 1)))
    (e2 := .mul (.add (.var 0) (.neg (.const (invSucc 1)))) (.var 1))
    (fun v => by cering) (fun v => by cering)

/-- `1/(2w − 1) = ½ · 1/(w − ½)`. -/
theorem wc_pinv_half {k : Nat} {w : Cx} (hp : PDom k (w + w)) (a1 : Apart0 (w + -hf)) :
    Eqv (pinv k (w + w) hp) (ofR (R.ofQ (invSucc 1)) * inv (w + -hf) a1) :=
  inv_unique (mul_inv _ ⟨k, hp⟩) (eqv_trans (wc_half_pole_alg w _) (mul_inv _ a1))

theorem wc_xg5_alg (I0 I1 L P G : Cx) :
    Eqv (I0 + I1 + (-(ofR (R.ofQ 1) * L) + P + (G + -(ofR (R.ofQ (invSucc 1)) * I1)) * ofR (R.ofQ 2)))
      ((I0 + (G + G)) + (P + -L)) :=
  CE.eqv [I0, I1, L, P, G]
    (e1 := .add (.add (.var 0) (.var 1)) (.add (.add (.neg (.mul (.const 1) (.var 2))) (.var 3))
      (.mul (.add (.var 4) (.neg (.mul (.const (invSucc 1)) (.var 1)))) (.const 2))))
    (e2 := .add (.add (.var 0) (.add (.var 4) (.var 4))) (.add (.var 3) (.neg (.var 2))))
    (fun v => by cering) (fun v => by cering)

/-- `ζ(2w)` is apart from `0` where `G(2w)` is. -/
def wc_aZ_of {S k : Nat} {w : Cx} (hw : FD 3 S k w)
    (aG : Apart0 (zeta1 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2)) :
    Apart0 (zetaC 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩) :=
  apart_div (bd_add (FD_cdom hw).1.2 (bd_neg one_bd1))
    (aG.congr (eqv_symm (zeta1_eq (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨k, (FD_cdom hw).2⟩)))

/-- **`ξ′/ξ(w) = (1/w + 2G′/G(2w)) + (ψ(w) − log π)`** on `FD 3 S k`, where `G(s) = (s − 1) ζ(s)`. -/
theorem wc_xi_logd_G {S k : Nat} {w : Cx} (hw : FD 3 S k w) {M0 : Nat}
    (hsh : ∀ M, M0 ≤ M → FD 3 S k (w + ofR (R.ofQ (invSucc M)))) (aX : Apart0 (Xi w))
    (aG : Apart0 (zeta1 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2)) :
    Eqv (Xid w * inv (Xi w) aX)
      ((inv w ⟨3, FD_apart0 hw⟩ +
          (zeta1D 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 * inv _ aG +
            zeta1D 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 * inv _ aG)) +
        (GamD 3 S w (FD_gd hw).1 (FD_gd hw).2 * inv _ (gaA (FD_gd hw).1 (FD_gd hw).2) + -ofR R.lpi)) :=
  eqv_trans (xi_logd hw hsh aX ⟨3, FD_apart0 hw⟩ ⟨k, hw.2.2⟩
      (apart_exp (bd_neg (bd_mul hw.2.1 (norm_le_cxM _)))) (gaA (FD_gd hw).1 (FD_gd hw).2) (wc_aZ_of hw aG))
    (eqv_trans (add_respects (eqv_refl _) (add_respects (eqv_refl _) (mul_respects
      (eqv_trans (wc_zlogd_split (FD_cdom hw) (wc_aZ_of hw aG) aG)
        (add_respects (eqv_refl _) (neg_respects (wc_pinv_half _ ⟨k, hw.2.2⟩))))
      (eqv_refl _)))) (wc_xg5_alg _ _ _ _ _))

end Cx

end TDLean.Constructive
