/-
  TDLean.Millennium.BSDp5LOne1 -- **BSD rank 1 for `E_p : y² = x³ − p²x`, `p ≡ 5 (mod 8)`: the derivative of
  `Λ_p`** (choice-free `L'(E_p, 1)`, part 1), uniform in `p`.

  For `Λ(w) = I(w) + ε I(2 − w)` (`LamP p ε c hc`, `BSDpMellin3`), `I(v) = ∫_0^∞ e^{vu} Ψ(u) du`:
  * **`LamPD`**: `Λ'(w) = I'(w) − ε I'(2 − w)`, `I'(v) = ∫_0^∞ u e^{vu} Ψ(u) du` (`IvCP'`);
  * **`LamP_hasDerivD`**: on every disk `‖w‖ ≤ S`, `Λ` has the derivative `Λ'`, with an explicit modulus;
  * **`LamPD_one`**: for `ε = −1`, `Λ'(1) = 2 I'(1)`; and **`LamPD_one_mod8`**: for a prime `p ≡ 5 (mod 8)`
    the curve's own `Λ_p = LamP p (rootNP p) (cP p) _` has `Λ_p'(1) = 2 I'(1)` (root number `−1`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDpRoot

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

section DP

variable (p : Nat) (ε : Int) (c : Nat → Int) {B : Nat} (hc : CBd c B)

theorem IvCP'_respects {v v' : Cx} (e : Eqv v v') : Eqv (IvCP' p c hc v) (IvCP' p c hc v') :=
  dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun _ =>
    mul_respects (eqv_refl _) (HvP_congr p c hc e _ _ _)

/-- **`Λ'(w) = I'(w) − ε I'(2 − w)`**, `I'(v) = ∫_0^∞ u e^{vu} Ψ(u) du`. -/
def LamPD (w : Cx) : Cx := IvCP' p c hc w + -(ofZ ε * IvCP' p c hc (two + -w))

theorem lamPd_alg (a b e : Cx) : Eqv (a + e * (b * -(ofR (R.ofQ 1) * ofR (R.ofQ 1)))) (a + -(e * b)) :=
  CE.eqv [a, b, e] (e1 := .add (.var 0) (.mul (.var 2) (.mul (.var 1) (.neg (.mul (.const 1) (.const 1))))))
    (e2 := .add (.var 0) (.neg (.mul (.var 2) (.var 1)))) (fun v => by cering) (fun v => by cering)

/-- **`Λ` has the derivative `Λ'`** on every disk `‖w‖ ≤ S`, with an explicit modulus. -/
theorem LamP_hasDerivD (S : Nat) :
    ∃ ω : Nat → Nat, HasDerivOnD (Ball S) (fun w _ => LamP p ε c hc w) (fun w _ => LamPD p ε c hc w) ω := by
  have h := compD (D := Ball S) (E := Ball (2 + S))
    (fun e ha => R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha) (IvCP_hasDeriv p c hc (2 + S))
    (fun e => IvCP_respects p c hc e) (reflD2 S) (fun z hz => norm_twow hz) (B := IvBP' p B (2 + S) + 1)
    (fun z hz => R.le_mq_up (IvCP'_bd p c hc (norm_twow hz)) (Nat.le_succ _))
    (fun _ _ => R.le_mq_up norm_m11 (by omega))
  exact ⟨_, hasDerivOnD_congr (hasDerivOnD_congrG (addD (IvCP_hasDeriv p c hc S)
    (cmulD h (ofZ ε) (norm_le_cxM _))) fun z _ => lamPd_alg _ _ _) fun _ _ => eqv_refl _⟩

theorem lamP1_alg (a : Cx) : Eqv (a + -(ofZ (-1) * a)) (a + a) := by
  refine add_respects (eqv_refl _) ?_
  refine eqv_trans (neg_respects (mul_respects (eqv_trans (ofZ_negE 1) (neg_respects ofZ_one)) (eqv_refl _))) ?_
  exact CE.eqv [a] (e1 := .neg (.mul (.neg (.const 1)) (.var 0))) (e2 := .var 0) (fun v => by cering)
    (fun v => by cering)

/-- **`Λ'(1) = 2 I'(1)`** for the root number `ε = −1`. -/
theorem LamPD_one : Eqv (LamPD p (-1) c hc oneB) (IvCP' p c hc oneB + IvCP' p c hc oneB) :=
  eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects (eqv_refl _)
    (IvCP'_respects p c hc two_one_B)))) (lamP1_alg _)

end DP

theorem rootNP_five {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (h8 : p % 8 = 5) : rootNP p = -1 := by
  rw [rootNP_mod8 hp h3, if_neg (by omega)]

/-- **`Λ_p'(1) = 2 I'(1)`** for a prime `p ≡ 5 (mod 8)` (root number `−1`). -/
theorem LamPD_one_mod8 {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) (h8 : p % 8 = 5) :
    Eqv (LamPD p (rootNP p) (cP p) (cP_bd (by omega)) oneB)
      (IvCP' p (cP p) (cP_bd (by omega)) oneB + IvCP' p (cP p) (cP_bd (by omega)) oneB) := by
  have h := LamPD_one p (cP p) (cP_bd (p := p) (by omega))
  rw [← rootNP_five hp h3 h8] at h
  exact h

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.LamP_hasDerivD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamP_hasDerivD

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD_one

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD_one_mod8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD_one_mod8
