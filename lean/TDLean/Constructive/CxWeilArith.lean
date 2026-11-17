/-
  TDLean.Constructive.CxWeilArith -- **W868: the arithmetic side of the Weil explicit formula as one line integral**
  (move 7, stage 3, item 6, first part).

  On the right edge `w = rE t = 3/4 + it` the kernel integrand of `windh` is `tfW(rE t)·splitE t` (`Cx.wFh_split`,
  W863). This module packages its four pieces as one line function

      edgeF t = tfW·(1/w + 1/(w − 1/2)) + (−log π)·tfW + tfW·ψ(w) + (−2)·tfW·L(2w)       (`Cx.edgeF`, `Cx.edgeF_pt`)

  with continuity and decay data (`Cx.edgeF_loc`, `Cx.edgeF_dec`), and identifies its integral:

  * **`Cx.WArith`** `= wPole + wLogPi + wPsi − 2·Σ_{m ≤ 6} wPrimeT m` (all named terms of W861–W867);
  * **`Cx.edgeF_int`**: `∫_ℝ edgeF = WArith`.

  Normalisation: `∮_{∂R_T} tfW ξ′/ξ dw → 2i·WArith` (W870), so `(1/2πi)∮ → WArith/π`; with `wPole = π(h(i/2) +
  h(−i/2))`, `wLogPi = −(2π/3) log π` and `wPrimeT m = Λ(m+1)(m+1)^{−1/2}·π·g(log(m+1))`:
  `WArith/π = h(i/2) + h(−i/2) − (2/3)·log π + (1/π)·wPsi − 2·Σ_{n ≤ 7} Λ(n) g(log n)/√n`.

  Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilPole

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The kernel integrand on the right edge** (the line function of `Cx.wFh_split`). -/
abbrev edgeF (t : R) : Cx := tfW (rE t) * splitE t

/-- The four pieces. -/
abbrev edgeG (t : R) : Cx :=
  tfW (rE t) * polE t + (-(ofR R.lpi) * tfW (rE t) + (tfW (rE t) * psiRE t + -(ofR (R.ofQ 2)) * (tfW (rE t) * lamE t)))

theorem ea_alg (W p L P Z : Cx) :
    Eqv (W * (p + (-L + P + -(ofR (R.ofQ 2) * Z)))) (W * p + (-L * W + (W * P + -(ofR (R.ofQ 2)) * (W * Z)))) :=
  CE.eqv [W, p, L, P, Z] (e1 := .mul (.var 0) (.add (.var 1) (.add (.add (.neg (.var 2)) (.var 3)) (.neg (.mul (.const 2) (.var 4))))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.add (.mul (.neg (.var 2)) (.var 0)) (.add (.mul (.var 0) (.var 3))
      (.mul (.neg (.const 2)) (.mul (.var 0) (.var 4)))))) (fun v => by cering) (fun v => by cering)

theorem edgeF_pt (t : R) : Eqv (edgeF t) (edgeG t) := ea_alg _ _ _ _ _

def lam_loc : (ω : Nat → Nat → Nat) ×' LocUC (fun t => tfW (rE t) * lamE t) ω :=
  ⟨_, locuc_congr wpF_sum (locuc_tsum (fun m => (wpF_loc m).2) wpF_tpb)⟩

theorem lam_dec : TDecay (fun t => tfW (rE t) * lamE t) (CW * (2 * (8 * 1 + 8)) * (2 * 1 + 1 + 2)) :=
  decay_congr wpF_sum (tdecay_tsum wpF_tpb)

def edgeG_loc : (ω : Nat → Nat → Nat) ×' LocUC edgeG ω :=
  ⟨_, locuc_add pol_loc.2 (locuc_add (locuc_cmul _ w0_loc.2) (locuc_add psiW_loc.2 (locuc_cmul _ lam_loc.2)))⟩

def edgeG_dec : (K : Nat) ×' TDecay edgeG K :=
  ⟨_, tdecay_add' pol_dec (tdecay_add' (decay_cmul _ w0_dec) (tdecay_add' psiW_dec.2 (decay_cmul _ lam_dec)))⟩

/-- Continuity data of the right-edge line function. -/
def edgeF_loc : (ω : Nat → Nat → Nat) ×' LocUC edgeF ω :=
  ⟨_, locuc_congr (fun t => eqv_symm (edgeF_pt t)) edgeG_loc.2⟩

/-- Decay data of the right-edge line function. -/
def edgeF_dec : (K : Nat) ×' TDecay edgeF K :=
  ⟨_, decay_congr (fun t => eqv_symm (edgeF_pt t)) edgeG_dec.2⟩

/-- **The arithmetic side**: `wPole + wLogPi + wPsi − 2·Σ_{m ≤ 6} wPrimeT m`. -/
def WArith : Cx := wPole + wLogPi + wPsi + -(ofR (R.ofQ 2) * dsum (fun m => ofR (wPrimeT m)) 6)

theorem wa_alg (P L I S Z : Cx) :
    Eqv (P + (-L * I + (S + -(ofR (R.ofQ 2)) * Z))) (P + -(L * I) + S + -(ofR (R.ofQ 2) * Z)) :=
  CE.eqv [P, L, I, S, Z] (e1 := .add (.var 0) (.add (.mul (.neg (.var 1)) (.var 2)) (.add (.var 3) (.mul (.neg (.const 2)) (.var 4)))))
    (e2 := .add (.add (.add (.var 0) (.neg (.mul (.var 1) (.var 2)))) (.var 3)) (.neg (.mul (.const 2) (.var 4))))
    (fun v => by cering) (fun v => by cering)

/-- **`∫_ℝ edgeF = WArith`.** -/
theorem edgeF_int : Eqv (LInt edgeF edgeF_loc.2 edgeF_dec.2) WArith := by
  have c0 := LInt_congr edgeF_loc.2 edgeF_dec.2 edgeG_loc.2 edgeG_dec.2 edgeF_pt
  have U2 := locuc_cmul (-(ofR R.lpi)) w0_loc.2
  have D2 := decay_cmul (-(ofR R.lpi)) w0_dec
  have U4 := locuc_cmul (-(ofR (R.ofQ 2))) lam_loc.2
  have D4 := decay_cmul (-(ofR (R.ofQ 2))) lam_dec
  have U34 := locuc_add psiW_loc.2 U4
  have D34 := tdecay_add' psiW_dec.2 D4
  have U234 := locuc_add U2 U34
  have D234 := tdecay_add' D2 D34
  have a1 := LInt_add' pol_loc.2 pol_dec U234 D234 edgeG_loc.2 edgeG_dec.2
  have a2 := LInt_add' U2 D2 U34 D34 U234 D234
  have a3 := LInt_add' psiW_loc.2 psiW_dec.2 U4 D4 U34 D34
  have m2 := LInt_cmul (-(ofR R.lpi)) w0_loc.2 w0_dec U2 D2
  have m4 := LInt_cmul (-(ofR (R.ofQ 2))) lam_loc.2 lam_dec U4 D4
  have ps := prime_sum lam_loc.2 lam_dec
  refine eqv_trans c0 (eqv_trans a1 (eqv_trans (add_respects (eqv_refl _) (eqv_trans a2 (add_respects m2
    (eqv_trans a3 (add_respects (eqv_refl _) (eqv_trans m4 (mul_respects (eqv_refl _) ps))))))) ?_))
  exact wa_alg _ _ _ _ _

end Cx

end TDLean.Constructive
