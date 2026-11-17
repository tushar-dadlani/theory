/-
  TDLean.PureReal.CThetaCut308 -- **H347: the supremum of the real parts of the zeros of `ξ` as a lower Dedekind cut,
  with no axioms at all** (from `TDLean.Constructive.CxThetaCut`, W809, with the rational gaps of `CxRHGood` and the
  mirror image of `CxMonoRHCons`/`CxSignWindow`; a reformulation, RH stays open).

  In the coordinate `w = s/2`, a rational `q` is in the cut when some zero of `ξ` lies to the right of `q` with a
  rational margin:

  * **`C.ZCut q`** `:⇔ ∃ w, ξ(w) = 0 ∧ ∃ k, q + 1/(k+1) ≤ Re w`;
  * downward closed (`C.zcut_down`), open (`C.zcut_open`), inhabited below `1/4` (`C.zcut_quarter`, by `ρ₁`, in the leaf module `CThetaQuarter308`,
    so that this module stays free of the RH-to-15 certificates and loads next to the winding tools);
  * the rational gaps `C.gd_gap` (`a < x ⇒ a + 1/(4N+4) ≤ x`) and `C.gd_gap2` (`x < a ⇒ x ≤ a − 1/(N+1)`);
  * the mirror image in the critical line, `C.sg_refl` (`|ξ(½ − x + iy)|² = |ξ(x + iy)|²`) and `C.sw_refl`;
  * **`C.xi_online_iff_zcut`**: `XiOnLine ↔ ∀ q > 1/4, ¬ ZCut q` (every zero of `ξ` on the line ⇔ `Θ ≤ ½` in `s`).
    The link to the ζ form of RH is `CRHXi308`.

  No comparison of reals is decided.

  Guards: `TDLean/Audit/PureRealWave447.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CXi
import TDLean.PureReal.CXiChain
import TDLean.PureReal.CFE3
import TDLean.PureReal.IntegralAdd
import TDLean.PureReal.Pi
import TDLean.PureReal.ExpMono

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## Rational gaps -/

/-- A rational gap from `a < x`: `a + 1/(4N+4) ≤ x`, with `N` the witness index. -/
theorem gd_gap {a : Q} {x : R} (h : R.Lt (R.ofQ a) x) : R.Le (R.ofQ (a + invSucc (4 * h.n + 3))) x := by
  intro n
  have L1 : Q.Le (x.seq h.n) (x.seq n + (invSucc h.n + invSucc n)) := Q.le_add_of_abs_sub_le (x.reg h.n n)
  have W : Q.Le (a + (invSucc h.n + invSucc h.n)) (x.seq h.n) := Q.le_of_lt h.witness
  have c1 : Q.Le (a + (invSucc h.n + invSucc h.n)) (x.seq n + (invSucc h.n + invSucc n)) := Q.le_trans W L1
  have c2 : Q.Le ((a + invSucc h.n) + invSucc h.n) ((x.seq n + invSucc n) + invSucc h.n) :=
    Q.le_trans (Q.le_of_eqv (by pring)) (Q.le_trans c1 (Q.le_of_eqv (by pring)))
  have c3 : Q.Le (a + invSucc h.n) (x.seq n + invSucc n) := Q.le_of_add_le_add_right c2
  have q4 : Q.Le (invSucc (4 * h.n + 3)) (invSucc h.n) :=
    Q.invSucc_anti (Nat.le_trans (Nat.le_add_right h.n (3 * h.n + 3))
      (Nat.le_of_eq (by nring)))
  have c4 : Q.Le (a + invSucc (4 * h.n + 3)) (x.seq n + invSucc n) :=
    Q.le_trans (Q.add_le_add (Q.le_refl a) q4) c3
  exact Q.le_trans c4 (Q.add_le_add (Q.le_refl _) (Q.le_add_of_nonneg_right (Q.invSucc_nonneg n)))

/-- The rational gap below: from `x < a`, `x ≤ a − 1/(N+1)` with `N` the witness index. -/
theorem gd_gap2 {a : Q} {x : R} (h : R.Lt x (R.ofQ a)) : R.Le x (R.ofQ (a + -invSucc h.n)) := by
  intro n
  have L1 : Q.Le (x.seq n) (x.seq h.n + (invSucc n + invSucc h.n)) := Q.le_add_of_abs_sub_le (x.reg n h.n)
  have W : Q.Le (x.seq h.n + (invSucc h.n + invSucc h.n)) a := Q.le_of_lt h.witness
  have c1 : Q.Le (x.seq n + invSucc h.n) (a + invSucc n) :=
    Q.le_trans (Q.add_le_add L1 (Q.le_refl _)) (Q.le_trans (Q.le_of_eqv (by pring)) (Q.add_le_add W (Q.le_refl _)))
  have c2 : Q.Le (x.seq n) ((a + -invSucc h.n) + invSucc n) := by
    have t := Q.add_le_add c1 (Q.le_refl (-invSucc h.n))
    exact Q.le_trans (Q.le_of_eqv (by pring)) (Q.le_trans t (Q.le_of_eqv (by pring)))
  exact Q.le_trans c2 (Q.add_le_add (Q.le_refl _) (Q.le_add_of_nonneg_right (Q.invSucc_nonneg n)))

/-! ## The mirror image in the critical line -/

theorem normSq_conj (a : C) : R.Eqv (normSq (conj a)) (normSq a) :=
  RE.eqvQ [a.re, a.im] (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.neg (.var 1)) (.neg (.var 1))))
    (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (by decide +kernel)

/-- `|ξ((½ − x) + iy)|² = |ξ(x + iy)|²`, from `ξ(½ − w) = ξ(w)` and `ξ(w̄) = conj ξ(w)`. -/
theorem sg_refl (x y : R) : R.Eqv (normSq (Xi ⟨R.ofQ (invSucc 1) + -x, y⟩)) (normSq (Xi ⟨x, y⟩)) := by
  have eim : R.Eqv y (R.ofQ 0 + -(-y)) :=
    RE.eqvQ [y] (e1 := .var 0) (e2 := .add (.const 0) (.neg (.neg (.var 0)))) (by decide +kernel)
  have e0 : Eqv (⟨R.ofQ (invSucc 1) + -x, y⟩ : C) (hf + -conj ⟨x, y⟩) := ⟨R.eqv_refl _, eim⟩
  have e3 : Eqv (Xi ⟨R.ofQ (invSucc 1) + -x, y⟩) (conj (Xi ⟨x, y⟩)) :=
    eqv_trans (Xi_respects e0) (eqv_trans (Xi_symm (conj ⟨x, y⟩)) (eqv_symm (cj_Xi ⟨x, y⟩)))
  exact R.eqv_trans (normSq_respects e3) (normSq_conj _)

/-- **The mirror image of a zero is a zero**: `ξ(w) = 0 ⇒ ξ((½ − Re w) + i Im w) = 0`. -/
theorem sw_refl {w : C} (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) :
    Eqv (Xi ⟨R.ofQ (invSucc 1) + -w.re, w.im⟩) (ofR (R.ofQ 0)) := by
  have e0 : R.Eqv (normSq (Xi w)) (R.ofQ 0) :=
    R.eqv_trans (normSq_respects h0) (RE.eqvQ [] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.const 0)))
      (e2 := .const 0) (by decide +kernel))
  exact eqv_zero_of_normSq (R.eqv_trans (sg_refl w.re w.im) e0)

/-! ## The lower cut -/

/-- **The lower cut of `Θ/2`** (`Θ` the supremum of the real parts of the zeros of `ξ`, in `s`; here `w = s/2`): some
  zero of `ξ` lies to the right of `q` with a rational margin. -/
def ZCut (q : Q) : Prop :=
  ∃ w : C, Eqv (Xi w) (ofR (R.ofQ 0)) ∧ ∃ k : Nat, R.Le (R.ofQ (q + invSucc k)) w.re

/-- The cut is downward closed. -/
theorem zcut_down {q q' : Q} (h : Q.Le q' q) : ZCut q → ZCut q'
  | ⟨w, h0, k, hk⟩ => ⟨w, h0, k, R.le_trans (R.ofQ_le (Q.add_le_add h (Q.le_refl _))) hk⟩

theorem zc_half (q : Q) (k : Nat) : Q.Eqv ((q + invSucc (2 * k + 1)) + invSucc (2 * k + 1)) (q + invSucc k) := by
  pring

theorem zc_lt (q : Q) (k : Nat) : Q.Lt q (q + invSucc k) := Q.lt_add_of_pos (Q.invSucc_pos k)

/-- The cut is open: every member has a larger member. -/
theorem zcut_open {q : Q} : ZCut q → ∃ q', Q.Lt q q' ∧ ZCut q'
  | ⟨w, h0, k, hk⟩ => ⟨q + invSucc (2 * k + 1), zc_lt q _, w, h0, 2 * k + 1,
      R.le_trans (R.ofQ_le (Q.le_of_eqv (zc_half q k))) hk⟩

/-! ## Every zero on the line ⇔ `Θ ≤ ½` -/

/-- **Every zero of `ξ` is on the critical line** (`Re w = 1/4`; in `s`, `Re s = 1/2`). -/
def XiOnLine : Prop :=
  ∀ w : C, Eqv (Xi w) (ofR (R.ofQ 0)) → R.Eqv w.re (R.ofQ (invSucc 3))

theorem zcut_of_online (hX : XiOnLine) : ∀ q, Q.Lt (invSucc 3) q → ¬ ZCut q :=
  fun q hq ⟨w, h0, k, hk⟩ =>
    Q.not_lt_of_le (R.le_of_ofQ_le (R.le_trans hk (R.le_of_eqv (hX w h0))))
      (Q.lt_of_lt_of_le hq (Q.le_of_lt (zc_lt q k)))

theorem tc_mirror_re (N : Nat) {x : R} (h2 : R.Le x (R.ofQ (invSucc 3 + -invSucc N))) :
    R.Le (R.ofQ (invSucc 3 + invSucc N)) (R.ofQ (invSucc 1) + -x) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3 + invSucc N))
    (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3 + -invSucc N)))) fun _ => by
      dsimp only [RE.ev]; pring)) (R.add_le_add (R.le_refl _) (R.neg_le_neg h2))

theorem online_of_zcut (h : ∀ q, Q.Lt (invSucc 3) q → ¬ ZCut q) : XiOnLine := fun w h0 => by
  refine R.le_antisymm (R.le_of_not_lt fun hl => ?_) (R.le_of_not_lt fun hl => ?_)
  · exact h (invSucc 3 + invSucc (2 * (4 * hl.n + 3) + 1)) (zc_lt _ _) ⟨w, h0, 2 * (4 * hl.n + 3) + 1,
      R.le_trans (R.ofQ_le (Q.le_of_eqv (zc_half _ _))) (gd_gap hl)⟩
  · exact h (invSucc 3 + invSucc (2 * hl.n + 1)) (zc_lt _ _) ⟨⟨R.ofQ (invSucc 1) + -w.re, w.im⟩, sw_refl h0,
      2 * hl.n + 1, R.le_trans (R.ofQ_le (Q.le_of_eqv (zc_half _ _))) (tc_mirror_re hl.n (gd_gap2 hl))⟩

/-- **Every zero of `ξ` on the line ⇔ no rational above `1/4` (in `w`) is in the lower cut**, i.e. `Θ ≤ ½` in `s`.
  A reformulation. -/
theorem xi_online_iff_zcut : XiOnLine ↔ ∀ q, Q.Lt (invSucc 3) q → ¬ ZCut q :=
  ⟨zcut_of_online, online_of_zcut⟩

end C

end TDLean.PureReal
