/-
  TDLean.Constructive.CxRHUniform -- **W442: the Riemann hypothesis, pointwise ⇒ uniform**.

  * (`Cx.fin_max2` and `Cx.grid1`, the finite covering, are in `TDLean.Constructive.CxHoloUniform`.)
  * `Cx.right_low`: `‖(s−1)ζ(s)‖ ≥ 1/12` on `Re s ≥ 2`.
  * **`Cx.rh_zfhpU`**: the pointwise Riemann hypothesis gives the uniform half-plane `Re s > 1/2`: the squares of
    `Cx.rh_local` at the grid centres `σ₀ + i·g + i(−S + l·g)` cover `{1/2 + 1/(m+1) ≤ Re s ≤ 5/2, ‖s‖ ≤ S}`, the rest of
    the half-plane has `Re s ≥ 2`, and one rate serves all.
  * **`Cx.rh_rhU`**, **`Cx.rh_iff_rhU`**: `RiemannHypothesis ⇔ RiemannHypothesisU` -- so the equivalences and
    consequences proved for the uniform form (`MertensHalf`, `ψ = x + O(x^{1/2+ε})`, Lindelöf) hold for plain RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHLocal
import TDLean.Constructive.CxOpen
import TDLean.Constructive.CxRHMertens
import TDLean.Constructive.CxPSZFH
import TDLean.Constructive.CxRHLindelof

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qeqN" : tactic =>
  `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl, show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; iring))


/-! ## The right half -/

/-- **`‖(s−1)ζ(s)‖ ≥ 1/12` on `Re s ≥ 2`.** -/
theorem right_low {j S' : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S'))) (h2 : R.Le (R.ofQ 2) s.re) :
    R.Le (R.ofQ (invSucc 11)) (norm (zeta1 j S' s hs hS)) := by
  have hz : ZHalf 0 s := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 0))) (e2 := .const 2)
    fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) h2
  have h1 : ZStrip 1 s := R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) h2
  have hk : R.Le (R.ofQ 1) (norm (s + -ofR (R.ofQ 1))) := by
    have hre : R.Le (R.ofQ 1) (R.abs (s.re + -R.ofQ 1)) :=
      R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 2) (.neg (.const 1)))
        fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)) (R.add_le_add h2 (R.le_refl _))) (R.le_abs_self' _)
    exact R.le_trans hre (abs_re_le (s + -ofR (R.ofQ 1)))
  have g : R.Le (R.ofQ (invSucc (2 * (0 + 2) + 2 - 1) * invSucc 1)) (norm (zeta1 1 S' s h1 hS)) :=
    G_right (j := 0) (S := S') hz hk h1 hS
  exact R.le_trans (R.ofQ_le q_twelve) (R.le_trans g (R.le_of_eqv (norm_respects (zeta1_resp h1 hS hs hS (eqv_refl _)))))

/-! ## Pointwise ⇒ uniform -/

/-- The grid: spacing `g = 1/(1280(m+1))`, `σ₀ = 1/2 + 1/(m+1)`. -/
abbrev rgH (m : Nat) : Nat := 1280 * m + 1279

theorem two_g (m : Nat) : Q.Eqv (invSucc (rgH m) + invSucc (rgH m)) (lh m) := by unfold lh q15; qeqN

theorem sig_end (m : Nat) : Q.Eqv ((invSucc 1 + invSucc m) + mq (2560 * m + 1280) * invSucc (rgH m)) rq52 := by unfold rq52; qeqN

theorem t_end (m S : Nat) : Q.Eqv (-(mq S) + mq (2560 * S * (m + 1)) * invSucc (rgH m)) (mq S) := by qeqN

theorem P_mono {P : Cx → Prop} (k k' : Nat) (hk : k ≤ k')
    (h : ∀ s, P s → ∀ (j' S' : Nat) (hs : ZStrip j' s) (hS : R.Le (norm s) (R.ofQ (mq S'))), R.Le (R.ofQ (invSucc k)) (norm (zeta1 j' S' s hs hS))) :
    ∀ s, P s → ∀ (j' S' : Nat) (hs : ZStrip j' s) (hS : R.Le (norm s) (R.ofQ (mq S'))), R.Le (R.ofQ (invSucc k')) (norm (zeta1 j' S' s hs hS)) :=
  fun s hP j' S' hs hS => R.le_trans (R.ofQ_le (invSucc_anti hk)) (h s hP j' S' hs hS)

/-- **The pointwise Riemann hypothesis gives the uniform zero-free half-plane `Re s > 1/2`.** -/
theorem rh_zfhpU (hRH : RiemannHypothesis) : ZeroFreeHalfPlaneU (R.ofQ (invSucc 1)) := fun m S => by
  have hloc : ∀ i, i ≤ 2560 * m + 1280 → ∀ l, l ≤ 2560 * S * (m + 1) → ∃ k, ∀ s : Cx,
      (R.Le (R.abs (s.re + -R.ofQ ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)))) (R.ofQ (lh m)) ∧
        R.Le (R.abs (s.im + -R.ofQ (-(mq S) + mq l * invSucc (rgH m)))) (R.ofQ (lh m))) →
      ∀ (j' S' : Nat) (hs : ZStrip j' s) (hS : R.Le (norm s) (R.ofQ (mq S'))),
        R.Le (R.ofQ (invSucc k)) (norm (zeta1 j' S' s hs hS)) := fun i hi l hl => by
    have hσ1 : Q.Le (invSucc 1 + invSucc m) ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)) :=
      Q.le_add_of_nonneg_right (qms_nonneg _ _)
    have hσ2 : Q.Le ((invSucc 1 + invSucc m) + mq i * invSucc (rgH m)) rq52 :=
      Q.le_trans (qadd_l _ (qms_le hi)) (Q.le_of_le_of_eqv (Q.le_refl _) (sig_end m))
    have hy : Q.Le (Q.abs (-(mq S) + mq l * invSucc (rgH m))) (mq S) :=
      qabs_le_of (Q.le_add_of_nonneg_right (qms_nonneg _ _)) (Q.le_trans (qadd_l _ (qms_le hl))
        (Q.le_of_le_of_eqv (Q.le_refl _) (t_end m S)))
    obtain ⟨k, hk⟩ := rh_local hRH m S hσ1 hσ2 hy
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

/-- **`RiemannHypothesis ⇒ RiemannHypothesisU`**, constructively (no fan theorem). -/
theorem rh_rhU (hRH : RiemannHypothesis) : RiemannHypothesisU := zfhp_rhU (rh_zfhpU hRH)

/-- **The pointwise and uniform forms of the Riemann hypothesis are equivalent.** -/
theorem rh_iff_rhU : RiemannHypothesis ↔ RiemannHypothesisU := ⟨rh_rhU, rhU_rh⟩

/-! ## Consequences for the plain Riemann hypothesis -/

/-- **RH ⇔ `M(x) = O(x^{1/2+ε})`.** -/
theorem rh_iff_mertensHalf : RiemannHypothesis ↔ MertensHalf := rh_iff_rhU.trans mertensHalf_iff.symm

/-- **RH ⇔ `ψ(x) = x + O(x^{1/2+ε})` for every `ε`.** -/
theorem rh_iff_psaving : RiemannHypothesis ↔ ∀ m : Nat, PNTPowerSaving (R.ofQ (invSucc 1 + invSucc m)) :=
  rh_iff_rhU.trans rh_iff_ps

/-- **RH ⇒ Lindelöf.** -/
theorem rh_lindelof' (h : RiemannHypothesis) : Lindelof := rh_lindelof (rh_rhU h)

end Cx

end TDLean.Constructive
