/-
  TDLean.Constructive.CxRHStepBase -- **The unconditional base of the inductive step: RH up to height 7.**

  `Cx.loc7 : Loc 7`, with no hypothesis: on `Re s > 0`, `|Im s| ≤ 7`, `(s−1)ζ(s)` is apart from `0`, with an index.
  The proof splits on `|σ − 1|` by cotransitivity (no decision on reals):
  * `|σ − 1| < δ(7)`: Newman's zero-free rectangle (`Cx.nden_apart`);
  * `σ ≥ 1 + e`: the Möbius series (`Cx.st_caseA`, the W750 bound `Cx.pfx_caseA` for any `e = 1/(q+1)`);
  * `σ ≤ 1 − e`: the low certificate of the explicit formula (`Cx.G_low_cert`, `|Im s| ≤ 7`).
  Then `Cx.loc_le`, `Cx.loc0`, and **`Cx.rh_iff_step : RiemannHypothesis ↔ ∀ n, Loc n → Loc (n+1)`**: RH is exactly
  the inductive step.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHStep
import TDLean.Constructive.CxNewmanApart
import TDLean.Constructive.CxEFLowBox
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The Möbius-series constant for `Re s ≥ 1 + 1/(q+1)`. -/
def stKA (q : Nat) : Nat :=
  (2 * (q + 1) * (q + 1) + 1) * (2 * ((2 * (q + 2) + 2 - 1) + 1) * ((2 * (q + 2) + 2 - 1) + 1) + 1)

theorem st_one_le (q : Nat) : Q.Le (invSucc 1) (1 + invSucc q) := by
  unfold Q.Le; simp only [add_num, add_den, invSucc, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; iring_nf; omega

/-- **`Re s ≥ 1 + 1/(q+1)`**: `‖(s−1)ζ(s)‖ ≥ 1/(stKA q + 1)`. -/
theorem st_caseA {j S q : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (h65 : R.Le (R.ofQ 1 + R.ofQ (invSucc q)) s.re) :
    R.Le (R.ofQ (invSucc (stKA q))) (norm (zeta1 j S s hs hS)) := by
  have hz := zeta_lower_mu h65
  have hk : R.Le (R.ofQ (invSucc q)) (norm (s + -ofR (R.ofQ 1))) := by
    have hre : R.Le (R.ofQ (invSucc q)) (s + -ofR (R.ofQ 1)).re :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc q)) (e2 := .add (.add (.const 1) (.const (invSucc q)))
        (.neg (.const 1))) fun v => by qr2)) (R.le_trans (R.add_le_add h65 (R.le_refl _)) (R.le_of_eqv (RE.eqv [s.re]
          (e1 := .add (.var 0) (.neg (.const 1))) (e2 := .add (.var 0) (.neg (.const 1))) fun v => by qr2)))
    exact R.le_trans hre (R.le_trans (R.le_abs_self' _) (abs_re_le _))
  have h1 : ZStrip 1 s := R.le_trans (R.ofQ_le (st_one_le q))
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + invSucc q)) (e2 := .add (.const 1) (.const (invSucc q)))
      fun _ => Q.eqv_refl _)) h65)
  have z1 : Eqv (zeta q s h65) (inv (s + -ofR (R.ofQ 1)) ⟨q, hk⟩ + eta 1 S s h1 hS) :=
    zeta_eqv_zetaC h65 h1 hS ⟨q, hk⟩
  have z2 : Eqv ((s + -ofR (R.ofQ 1)) * zeta q s h65) (zeta1 1 S s h1 hS) :=
    eqv_trans (mul_respects (eqv_refl _) z1) (eqv_trans (ge_alg _ _ _) (add_respects (mul_inv _ _) (eqv_refl _)))
  have b := one_le_mul2 (one_le_nsq hk) (one_le_nsq hz)
  have b' : R.Le (R.ofQ 1) (R.ofQ (mq (stKA q)) * normSq (zeta1 j S s hs hS)) :=
    R.le_trans b (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.eqv_symm (normSq_mul _ _))
      (normSq_respects (eqv_trans z2 (zeta1_resp h1 hS hs hS (eqv_refl _)))))))
  exact pfx_inv_norm (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) b'

/-- **RH up to height 7, unconditionally.** -/
theorem loc7 : Loc 7 := by
  intro j S s hs hS m him _
  have hp : Q.Le (invSucc (nδ 7).den) (nδ 7) := inv_den_le (nδ_num 7)
  generalize (nδ 7).den = p at hp
  cases (ltQ_margin p).cotrans (R.abs (s.re + -R.ofQ 1)) with
  | inr h =>
    have hN : NRect 7 s := ⟨R.le_trans (R.le_of_lt h) (R.ofQ_le hp), him⟩
    exact ⟨nK 7, R.le_trans (nden_apart 7 s hN)
      (R.le_of_eqv (norm_respects (zeta1_resp (nrect_edom hN).1 (nrect_edom hN).2 hs hS (eqv_refl _))))⟩
  | inl h =>
    rcases re_split (R.le_of_lt h) with h1 | h2
    · refine ⟨stKA (2 * (2 * p + 1) + 1), st_caseA hs hS ?_⟩
      exact R.le_trans (R.add_le_add (R.le_refl (R.ofQ 1)) h1) (R.le_of_eqv (RE.eqv [s.re]
        (e1 := .add (.const 1) (.add (.var 0) (.neg (.const 1)))) (e2 := .var 0) fun v => by qr2))
    · refine ⟨CGX S 9, G_low_cert (E := 2 * (2 * p + 1) + 1) hs ?_ him hS hs hS⟩
      refine R.le_trans (R.le_of_eqv (RE.eqv [s.re] (e1 := .var 0)
        (e2 := .add (.add (.var 0) (.neg (.const 1))) (.const 1)) fun v => by qr2)) ?_
      refine R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (-invSucc (2 * (2 * p + 1) + 1))) (.const 1))
        (e2 := .const (1 + -invSucc (2 * (2 * p + 1) + 1))) fun v => by qr2))

/-- **RH up to a height gives RH up to any lower height.** -/
theorem loc_le {a b : Nat} (hba : b ≤ a) (h : Loc a) : Loc b := fun j S s hs hS m him hm =>
  h j S s hs hS m (R.le_trans him (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr hba)))) hm

theorem loc0 : Loc 0 := loc_le (Nat.zero_le 7) loc7

/-- **RH is exactly the inductive step.** -/
theorem rh_iff_step : RiemannHypothesis ↔ ∀ n, Loc n → Loc (n + 1) :=
  ⟨fun h n _ => loc_of_rh h (n + 1), fun h => rh_iff_step_base.2 ⟨loc0, h⟩⟩

end Cx

end TDLean.Constructive
