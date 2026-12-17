/-
  TDLean.Constructive.CxQShiftT -- **W1106: the moments of `F = C − Q` at `σ₁ = 3`**
  (move 16, option B, step 2, end of T2 of route T).

  * `Cx.qa_loc`, `Cx.qa_dec`: continuity and decay data for `t ↦ G(t)P_k(z_t)` (from the piece sum of W1105);
  * **`Cx.qak hG k = a_k = ∫_ℝ G(t)P_k(z_t) dt`** and `Cx.qa_fub`: `∫₀^∞ Q(u)uᵏe^{−3u} du = a_k`;
  * `Cx.qtF C k u = C·uᵏe^{−3u} − Q(u)uᵏe^{−3u}` with data, and **`Cx.qt_mom`**:
    `∫₀^∞ (C − Q(u))uᵏe^{−3u} du = C·μ_k(3) − a_k`, where `3^{k+1}μ_k(3) = k!` (`Cx.qm_closed`);
  * monotonicity of half-line integrals of functions with nonnegative real part (`Cx.qt_dlim_ge`,
    **`Cx.qt_hint_ge`**: `Re ∫₀^{N+1} g ≤ Re ∫₀^∞ g`), the input of the Landau step T4.

  Nothing here is progress on RH. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxQShiftF
import TDLean.Constructive.CxUciBd
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `a_k` -/

/-- Continuity data of `t ↦ G(t)P_k(z_t)`. -/
def qa_loc {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (k : Nat) :
    (ω : Nat → Nat → Nat) ×' LocUC (fun t => gedgeF S0.adm t * qmP (qc_zim t) k) ω :=
  ⟨_, locuc_congr (qf_tsum_pt hG k) (locuc_tsum (fun m => (qff_loc hG k m).2) (qf_tpb hG k))⟩

theorem qa_dec {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (k : Nat) :
    TDecay (fun t => gedgeF S0.adm t * qmP (qc_zim t) k) (K * (2 * qfKc k) * (0 + 2)) :=
  decay_congr (qf_tsum_pt hG k) (tdecay_tsum (qf_tpb hG k))

/-- **`a_k = ∫_ℝ G(t)P_k(z_t) dt`.** -/
def qak {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (k : Nat) : Cx :=
  LInt (fun t => gedgeF S0.adm t * qmP (qc_zim t) k) (qa_loc hG k).2 (qa_dec hG k)

/-- **`∫₀^∞ Q(u)uᵏe^{−3u} du = a_k`.** -/
theorem qa_fub {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (k : Nat) :
    Eqv (HInt (qmQ k) (qmQ_locuc hG k) (qmQ_rdecay hG k)) (qak hG k) :=
  qf_fub hG k (qa_loc hG k).2 (qa_dec hG k)

/-! ## The moments of `F = C − Q` -/

/-- **`(C − Q(u))·uᵏe^{−3u}`**, written `C·uᵏe^{−3u} + (−1)·Q(u)uᵏe^{−3u}`. -/
abbrev qtF (C : R) (k : Nat) (u : R) : Cx :=
  ofR C * qmF (ofR (R.ofQ 3)) k u + ofR (R.ofQ (-1)) * qmQ k u

def qt_loc {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (C : R) (k : Nat) : (ω : Nat → Nat → Nat) ×' LocUC (qtF C k) ω :=
  ⟨_, locuc_add (locuc_cmul (ofR C) (qj_locuc (-ofR (R.ofQ 3)) (R.ofQ 0) k)) (locuc_cmul (ofR (R.ofQ (-1))) (qmQ_locuc hG k))⟩

theorem qt_dec {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (C : R) (k : Nat) :
    RDecay (qtF C k) (cxM (ofR C) * (12 * fact k) + cxM (ofR (R.ofQ (-1))) * (16 * K * (fact k * 2) * 6)) :=
  rdecay_add (rdecay_cmul' (ofR C) (qm_rdecay qm_three k)) (rdecay_cmul' (ofR (R.ofQ (-1))) (qmQ_rdecay hG k))

/-- **`m_k = ∫₀^∞ (C − Q(u))uᵏe^{−3u} du = C·μ_k(3) − a_k`.** -/
theorem qt_mom {K : Nat} (hG : TDecay (gedgeF S0.adm) K) (C : R) (k : Nat) :
    Eqv (HInt (qtF C k) (qt_loc hG C k).2 (qt_dec hG C k))
      (ofR C * qmu (ofR (R.ofQ 3)) qm_three k + ofR (R.ofQ (-1)) * qak hG k) := by
  have hU1 := locuc_cmul (ofR C) (qj_locuc (-ofR (R.ofQ 3)) (R.ofQ 0) k)
  have hD1 := rdecay_cmul' (ofR C) (qm_rdecay qm_three k)
  have hU2 := locuc_cmul (ofR (R.ofQ (-1))) (qmQ_locuc hG k)
  have hD2 := rdecay_cmul' (ofR (R.ofQ (-1))) (qmQ_rdecay hG k)
  have s := HInt_add hU1 hD1 hU2 hD2 (qt_loc hG C k).2 (qt_dec hG C k)
  have c1 := HInt_cmul (ofR C) (qj_locuc (-ofR (R.ofQ 3)) (R.ofQ 0) k) (qm_rdecay qm_three k) hU1 hD1
  have c2 := HInt_cmul (ofR (R.ofQ (-1))) (qmQ_locuc hG k) (qmQ_rdecay hG k) hU2 hD2
  exact eqv_trans s (add_respects c1 (eqv_trans c2 (mul_respects (eqv_refl _) (qa_fub hG k))))

/-! ## Monotonicity of half-line integrals -/

theorem qt_dsum_mono {f : Nat → Cx} (hpos : ∀ n, R.Le (R.ofQ 0) (f n).re) (N : Nat) :
    ∀ d, R.Le (dsum f N).re (dsum f (N + d)).re
  | 0 => R.le_refl _
  | d + 1 => R.le_trans (qt_dsum_mono hpos N d) (R.le_trans (R.le_of_eqv (RE.eqv [(dsum f (N + d)).re]
      (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc)) (R.add_le_add (R.le_refl _) (hpos _)))

/-- **A series with nonnegative real parts dominates its partial sums.** -/
theorem qt_dlim_ge {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) (hpos : ∀ n, R.Le (R.ofQ 0) (f n).re) (N : Nat) :
    R.Le (dsum f N).re (dLim f hf).re := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := dLim_spec hf k (N + dμ K j k) (Nat.le_add_left _ _)
  have m := qt_dsum_mono hpos N (dμ K j k)
  have h1 : R.Le (dsum f (N + dμ K j k)).re ((dLim f hf).re + R.abs ((dsum f (N + dμ K j k)) + -dLim f hf).re) :=
    R.le_trans (R.le_of_eqv (RE.eqv [(dsum f (N + dμ K j k)).re, (dLim f hf).re] (e1 := .var 0)
      (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qrc))
      (R.add_le_add (R.le_refl _) (R.le_abs_self' _))
  refine R.le_trans m (R.le_trans h1 (R.add_le_add (R.le_refl _) (R.le_trans (abs_re_le _) (R.le_trans e
    (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc k + invSucc k)) (e2 := .const (ofInt ((2 : Nat) : Int) * invSucc k))
      fun v => by simp only [RE.ev]; unfold Q.Eqv ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]
                  push_cast; iring))))))

theorem qt_piece_nonneg {g : R → Cx} {ω : Nat → Nat → Nat} (hU : LocUC g ω)
    (hpos : ∀ u, R.Le (R.ofQ 0) u → R.Le (R.ofQ 0) (g u).re) (n : Nat) : R.Le (R.ofQ 0) (hpiece g hU n).re :=
  intI_re_nonneg (pc_uc hU (argR_abs n)) (Nat.le_refl 1) q_abs0 q_abs1 (by unfold Q.Le; decide)
    (fun y _ _ => hpos _ (R.le_trans (R.ofQ_le (ofInt_nonneg n)) (argR_ge n y)))

/-- **`Re ∫₀^{N+1} g ≤ Re ∫₀^∞ g`** when `Re g ≥ 0` on `[0, ∞)`. -/
theorem qt_hint_ge {g : R → Cx} {ω : Nat → Nat → Nat} {K : Nat} (hU : LocUC g ω) (hD : RDecay g K)
    (hpos : ∀ u, R.Le (R.ofQ 0) u → R.Le (R.ofQ 0) (g u).re) (N : Nat) :
    R.Le (intI g (hU (N + 1)) (zero_abs_le (N + 1)) (mq_abs_le (N + 1))).re (HInt g hU hD).re :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (hpiece_dsum hU N).1))
    (qt_dlim_ge (hpiece_bound hU hD) (qt_piece_nonneg hU hpos) N)

end Cx

end TDLean.Constructive
