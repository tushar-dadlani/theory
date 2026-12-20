/-
  TDLean.Constructive.CxQuasiZFH -- **W830: a pointwise zero-free half-plane `Re s > σ` gives the uniform one, at every
  rational `σ ∈ [½, 1)`** (move 8 of `docs/rh_status.md`, the quasi-RH ladder; generalises `Cx.rh_local` and
  `Cx.rh_zfhpU` (W441–W442) from `σ = ½`).

  * `Cx.zfh_local`: on a small square around a rational centre `σ_c ≥ σ + 1/(m+1)` (with room up to `Re ≤ 3`) the
    pointwise apartness of `(s−1)ζ(s)` on `Re s ≥ σ + 1/(2m+2)` becomes one rate (`Cx.holo_local`, the Hurwitz
    dichotomy on a disc).
  * **`Cx.zfhp_zfhpU`**: `ZeroFreeHalfPlane σ → ZeroFreeHalfPlaneU σ` for `½ ≤ σ < 1`. The grid of `Cx.rh_zfhpU`
    starts at `σ + 1/(m'+1)` with `m' = m + den(1 − σ)` (so the squares stay in `Re ≤ 3`) and ends at `σ + 2`; the rest
    of the half-plane has `Re s ≥ 2` (`Cx.right_low`). No fan theorem.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHUniform
import TDLean.Constructive.CxZFHPS

namespace TDLean.Constructive



open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qeqN" : tactic =>
  `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl, show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; iring))

/-- **The Taylor disc lies in the strip piece** `Re ≥ σ + 1/(2m+2)`. -/
theorem db_regQ {σ : Q} {m : Nat} {σc y0 : Q} (hσ1 : Q.Le (σ + invSucc m) σc) (hσ2 : Q.Le (σc + invSucc (2 * m + 1)) 3) {w : Cx}
    (hw : DB (ctr σc y0) (8 * m + 7) w) : Reg (σ + invSucc (2 * m + 1)) y0 w := by
  have hn : R.Le (norm (w + -ctr σc y0)) (R.ofQ (invSucc (2 * m + 1))) := R.le_trans hw (R.le_of_eqv (R.ofQ_eqv (q4rho m)))
  have hre : R.Le (R.abs (w.re + -R.ofQ σc)) (R.ofQ (invSucc (2 * m + 1))) := R.le_trans (abs_re_le (w + -ctr σc y0)) hn
  have him : R.Le (R.abs (w.im + -R.ofQ y0)) (R.ofQ (invSucc (2 * m + 1))) := R.le_trans (abs_im_le (w + -ctr σc y0)) hn
  refine ⟨?_, ?_, R.le_trans him (R.ofQ_le (invSucc_le_one _))⟩
  · have e : Q.Eqv ((σ + invSucc m) + -invSucc (2 * m + 1)) (σ + invSucc (2 * m + 1)) := by qeq
    have q1 : Q.Le (σ + invSucc (2 * m + 1)) (σc + -invSucc (2 * m + 1)) :=
      Q.le_of_eqv_of_le e (Q.add_le_add hσ1 (Q.le_refl _))
    have r1 : R.Eqv (R.ofQ (σc + -invSucc (2 * m + 1))) (R.ofQ σc + -R.ofQ (invSucc (2 * m + 1))) :=
      RE.eqv [] (e1 := .const (σc + -invSucc (2 * m + 1))) (e2 := .add (.const σc) (.neg (.const (invSucc (2 * m + 1))))) fun _ => Q.eqv_refl _
    exact R.le_trans (R.ofQ_le q1) (R.le_trans (R.le_of_eqv r1) (lo_absR hre))
  · refine R.le_trans (hi_absR hre) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const σc) (.const _))
      (e2 := .const (σc + invSucc (2 * m + 1))) fun _ => Q.eqv_refl _)) (R.ofQ_le hσ2))

/-- **Pointwise zero-free on `Re s > σ` ⇒ one rate on a small square.** -/
theorem zfh_local {σ : Q} (hz : ZeroFreeHalfPlane (R.ofQ σ)) (hσ : Q.Le (invSucc 1) σ) (m Sy : Nat) {σc y0 : Q}
    (hσ1 : Q.Le (σ + invSucc m) σc) (hσ2 : Q.Le (σc + invSucc (2 * m + 1)) 3) (hy : Q.Le (Q.abs y0) (mq Sy)) :
    ∃ k, ∀ s : Cx, R.Le (R.abs (s.re + -R.ofQ σc)) (R.ofQ (lh m)) → R.Le (R.abs (s.im + -R.ofQ y0)) (R.ofQ (lh m)) →
      ∀ (j' S' : Nat) (hs : ZStrip j' s) (hS : R.Le (norm s) (R.ofQ (mq S'))),
        R.Le (R.ofQ (invSucc k)) (norm (zeta1 j' S' s hs hS)) := by
  have hj : Q.Le (invSucc 2) (σ + invSucc (2 * m + 1)) :=
    Q.le_trans (Q.le_trans (by unfold Q.Le invSucc; decide) hσ) (Q.le_add_of_nonneg_right (invSucc_nonneg _))
  have h0 : Q.Le 0 (σ + invSucc (2 * m + 1)) := Q.le_trans (by decide) hj
  have h3 : Q.Le (σ + invSucc (2 * m + 1)) 3 := by
    have t := Q.le_trans (Q.le_trans (Q.add_le_add hσ1 (Q.le_refl _)) hσ2) (Q.le_refl _)
    refine Q.le_trans ?_ t
    exact Q.le_trans (Q.add_le_add (le_add_of_nonneg_right (invSucc_nonneg m)) (Q.le_refl _)) (Q.le_trans
      (Q.le_of_eqv (show Q.Eqv (σ + invSucc m + invSucc (2 * m + 1)) (σ + invSucc m + invSucc (2 * m + 1)) from Q.eqv_refl _))
      (Q.add_le_add (Q.le_refl _) (Q.le_refl _)))
  obtain ⟨ω, hd⟩ := zeta1_hasDerivE 2 (Sy + 4)
  have hder := Gz_der hj h0 h3 hy hd
  have lip : ∀ w w', Reg (σ + invSucc (2 * m + 1)) y0 w → Reg (σ + invSucc (2 * m + 1)) y0 w' →
      R.Le (norm (Gz hj h0 h3 hy w + -Gz hj h0 h3 hy w')) (R.ofQ (mq (gzL Sy)) * norm (w + -w')) :=
    fun w w' hw hw' => reg_lip h0 (fun h => Gz_resp hj h0 h3 hy h)
      (fun a b ha hb hab => deriv_lip (fun h ha => reg_resp h ha) hder (fun z _ => Gz'_bd hj h0 h3 hy z)
        (fun h => Gz_resp hj h0 h3 hy h) ha hb hab) hw hw'
  have hpt : ∀ w, Reg (σ + invSucc (2 * m + 1)) y0 w → ∃ k, R.Le (R.ofQ (invSucc k)) (norm (Gz hj h0 h3 hy w)) := fun w hw => by
    have he := reg_edom hj h0 h3 hy hw
    have hre : R.Le (R.ofQ σ + R.ofQ (invSucc (2 * m + 1))) w.re := R.le_trans (R.le_of_eqv R.ofQ_add) hw.1
    obtain ⟨k, hk⟩ := hz 2 (Sy + 4) w he.1 he.2 (2 * m + 1) hre
    exact ⟨k, R.le_trans hk (R.le_of_eqv (norm_respects (eqv_symm (Gz_eq hj h0 h3 hy hw _ _))))⟩
  obtain ⟨k, hk⟩ := holo_local hder (fun h => Gz_resp hj h0 h3 hy h) (fun h => Gz'_resp hj h0 h3 hy h)
    (fun w _ => Gz_bd hj h0 h3 hy w) (fun w _ => Gz'_bd hj h0 h3 hy w)
    (ωu := fun k => gzL Sy * (k + 1) + k) (fun k z w hz hw hzw => lip_uc (lip z w hz hw) hzw)
    (Nat.le_add_right _ _) hpt (m' := 8 * m + 7) (fun w hw => db_regQ hσ1 hσ2 hw)
  exact ⟨k, fun s hs1 hs2 j' S' hs hS => R.le_trans (hk s hs1 hs2)
    (R.le_of_eqv (norm_respects (Gz_eq hj h0 h3 hy (db_regQ hσ1 hσ2 (sq_db hs1 hs2)) hs hS)))⟩

theorem sig_endQ (σ : Q) (m : Nat) : Q.Eqv ((σ + invSucc m) + mq (2560 * m + 1280) * invSucc (rgH m)) (σ + 2) := by
  unfold rgH; qeqN

/-- **Pointwise ⇒ uniform zero-free half-plane at every `σ ∈ [½, 1)`.** -/
theorem zfhp_zfhpU {σ : Q} (hz : ZeroFreeHalfPlane (R.ofQ σ)) (hσ : Q.Le (invSucc 1) σ) (hσ1 : Q.Lt σ 1) :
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
    have hσ1' : Q.Le (σ + invSucc m') ((σ + invSucc m') + mq i * invSucc (rgH m')) :=
      Q.le_add_of_nonneg_right (qms_nonneg _ _)
    have hσ2' : Q.Le ((σ + invSucc m') + mq i * invSucc (rgH m') + invSucc (2 * m' + 1)) 3 :=
      Q.le_trans (Q.add_le_add (Q.le_trans (qadd_l _ (qms_le hi)) (Q.le_of_le_of_eqv (Q.le_refl _) (sig_endQ σ m'))) (Q.le_refl _)) hgap
    have hy : Q.Le (Q.abs (-(mq S) + mq l * invSucc (rgH m'))) (mq S) :=
      qabs_le_of (Q.le_add_of_nonneg_right (qms_nonneg _ _)) (Q.le_trans (qadd_l _ (qms_le hl))
        (Q.le_of_le_of_eqv (Q.le_refl _) (t_end m' S)))
    obtain ⟨k, hk⟩ := zfh_local hz hσ m' S hσ1' hσ2' hy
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

end Cx

end TDLean.Constructive
