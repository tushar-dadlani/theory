/-
  TDLean.Constructive.CxThetaCut -- **the supremum of the real parts of the zeros as a lower Dedekind cut**
  (follow-up 6e (a) of `docs/rh_status.md`; a reformulation, RH stays open).

  `Θ = sup {Re ρ : ξ(ρ) = 0}` cannot be given as a real of the tower (a sequence of rationals with a rate): its
  approximations would decide RH. Its lower half can be stated with no choice and no knowledge of the zeros. In the
  coordinate `w = s/2` (so `Re w = Θ/2` at the supremum), a rational `q` is in the cut when some zero lies to the right
  of `q` with a rational margin:

  * **`Cx.ZCut q`** `:⇔ ∃ w, ξ(w) = 0 ∧ ∃ k, q + 1/(k+1) ≤ Re w`.
  * The cut is **downward closed** (`Cx.zcut_down`), **open** (`Cx.zcut_open`: every member has a larger member) and
    **inhabited below `1/4`** (`Cx.zcut_quarter`: `1/4 − 1/(k+1)` is in it, by the zero `ρ₁`, `Cx.rho15_zero`). So it
    is the lower cut of a lower real `Θ/2 ≥ 1/4`.
  * **`Cx.rh_iff_zcut`**: `RiemannHypothesis ↔ ∀ q > 1/4, ¬ ZCut q`, i.e. **RH ⇔ `Θ ≤ 1/2`** (in `s`). Through
    `Cx.rh_iff_xi_online` (W808): a member `q > 1/4` gives a zero off the line; conversely a zero with `Re w > 1/4`
    gives a member above `1/4` (`Cx.gd_gap`), and a zero with `Re w < 1/4` gives one through its mirror image
    (`Cx.sw_refl`). No comparison of reals is decided.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHXi
import TDLean.Constructive.CxRH15
import TDLean.Constructive.CxRShift
import TDLean.Constructive.CxHurBox
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.style.longLine false

namespace Cx

/-- **The lower cut of `Θ/2`** (`Θ` the supremum of the real parts of the zeros of `ξ`, in `s`; here `w = s/2`): some zero
  of `ξ` lies to the right of `q` with a rational margin. -/
def ZCut (q : Q) : Prop :=
  ∃ w : Cx, Eqv (Xi w) (ofR (R.ofQ 0)) ∧ ∃ k : Nat, R.Le (R.ofQ (q + invSucc k)) w.re

/-- The cut is downward closed. -/
theorem zcut_down {q q' : Q} (h : Q.Le q' q) : ZCut q → ZCut q'
  | ⟨w, h0, k, hk⟩ => ⟨w, h0, k, R.le_trans (R.ofQ_le (Q.add_le_add h (Q.le_refl _))) hk⟩

theorem zc_half (q : Q) (k : Nat) : Q.Eqv ((q + invSucc (2 * k + 1)) + invSucc (2 * k + 1)) (q + invSucc k) := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring_nf

theorem zc_lt (q : Q) (k : Nat) : Q.Lt q (q + invSucc k) := qlt_add_pos q _ (invSucc_pos' k)

/-- The cut is open: every member has a larger member. -/
theorem zcut_open {q : Q} : ZCut q → ∃ q', Q.Lt q q' ∧ ZCut q'
  | ⟨w, h0, k, hk⟩ => ⟨q + invSucc (2 * k + 1), zc_lt q _, w, h0, 2 * k + 1,
      R.le_trans (R.ofQ_le (Q.le_of_eqv (zc_half q k))) hk⟩

/-- **The cut is inhabited below `1/4`**: `1/4 − 1/(k+1)` is a member, by the zero `ρ₁` on the line. -/
theorem zcut_quarter (k : Nat) : ZCut (invSucc 3 + -invSucc k) :=
  ⟨rho15, rho15_zero, k, R.ofQ_le (Q.le_of_eqv (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring_nf))⟩

/-- **RH ⇔ `Θ ≤ 1/2`**: no rational above `1/4` (in `w`) is in the lower cut. A reformulation. -/
theorem rh_iff_zcut : RiemannHypothesis ↔ ∀ q, Q.Lt (invSucc 3) q → ¬ ZCut q := by
  refine ⟨fun hRH q hq ⟨w, h0, k, hk⟩ => ?_, fun h => xi_online_rh fun w h0 => ?_⟩
  · have hon := rh_xi_online hRH w h0
    have h1 : Q.Le (q + invSucc k) (invSucc 3) := R.ofQ_le_reflect (R.le_trans hk (R.le_of_eqv hon))
    exact Q.not_lt_of_le h1 (Q.lt_of_lt_of_le hq (Q.le_of_lt (zc_lt q k)))
  · refine R.le_antisymm (R.le_of_not_lt fun hl => ?_) (R.le_of_not_lt fun hl => ?_)
    · have hg := gd_gap hl
      exact h (invSucc 3 + invSucc (8 * hl.n + 7)) (zc_lt _ _) ⟨w, h0, 8 * hl.n + 7,
        R.le_trans (R.ofQ_le (Q.le_of_eqv (by
          unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring_nf))) hg⟩
    · have h2 := gd_gap2 hl
      have hre : R.Le (R.ofQ (invSucc 3 + invSucc hl.n)) (R.ofQ (invSucc 1) + -w.re) :=
        R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3 + invSucc hl.n))
          (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3 + -invSucc hl.n)))) fun v => by
            simp only [RE.ev]; qeq)) (R.add_le_add (R.le_refl _) (R.neg_le_neg h2))
      exact h (invSucc 3 + invSucc (2 * hl.n + 1)) (zc_lt _ _) ⟨⟨R.ofQ (invSucc 1) + -w.re, w.im⟩, sw_refl h0,
        2 * hl.n + 1, R.le_trans (R.ofQ_le (Q.le_of_eqv (zc_half _ _))) hre⟩

end Cx

end TDLean.Constructive
