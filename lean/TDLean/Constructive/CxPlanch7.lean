/-
  TDLean.Constructive.CxPlanch7 -- **P2b (Selberg): the Riemann-sum bridge**.

  For `F(t, u) = k(u)e^{iut/2}` (jointly uniformly continuous, `FkP_uc2`), the integral `I(t) = ∫_{−S}^{S} k(u)e^{iut/2} du`
  is within `ε = 4S/(K+1)` of its Riemann sum uniformly in `t` (`IkP_RS`), and the Riemann sum at the nodes is the
  trigonometric sum `Σ_j a_j e^{itx_j/2}` with `a_j = k(x_j)·Δ` (`RS_TSh`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPlanch6

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem phH_comm (t x : R) : Eqv (phH t x) (phH x t) := by
  refine exp_respects ⟨?_, ?_⟩
  · exact RE.eqv [t, x] (e1 := .add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 0)) (.const 0))))
      (e2 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 1)) (.const 0)))) fun _ => by
        simp only [RE.ev]; qeq
  · exact RE.eqv [t, x] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 1)))
      (e2 := .add (.mul (.const 0) (.const 0)) (.mul (.mul (.const (invSucc 1)) (.var 1)) (.var 0))) fun _ => by
        simp only [RE.ev]; qeq

theorem uc2_swap {F : R → R → Cx} {M : Nat} {ω : Nat → Nat} (hF : UC2 F M ω) : UC2 (fun t u => F u t) M ω :=
  fun k t t' v v' ht ht' hv hv' htt hvv => hF k v v' t t' hv hv' ht ht' hvv htt

section RSB
variable (k : R → Cx) {M : Nat} {ωk : Nat → Nat} (hk : UCI k M ωk) {Bk : Nat} (hBk : ∀ u, R.Le (norm (k u)) (R.ofQ (mq Bk)))

/-- `F(t, u) = k(u)e^{iut/2}`. -/
abbrev FkP (t u : R) : Cx := k u * phH u t

/-- Its joint modulus. -/
abbrev ωFkP (M Bk : Nat) (ωk : Nat → Nat) : Nat → Nat := fun m => ωk (2 * (2 + 1) * (m + 1)) + ωph M (2 * (Bk + 1) * (m + 1))

include hk hBk in
theorem FkP_uc2 : UC2 (FkP k) M (ωFkP M Bk ωk) :=
  uc2_mul (uc2_of_s hk) (uc2_swap (uc2_phase M)) (fun _ s _ _ => hBk s) (fun t s _ _ => phH_norm s t)

/-- `I(t) = ∫_{−S}^{S} k(u)e^{iut/2} du`. -/
abbrev IkP (S : Nat) (hS : S ≤ M) (t : R) : Cx :=
  intI (fun u => FkP k (clM M t) u) (uc2_v (FkP_uc2 k hk hBk) t) (negmq_abs_le' hS) (mq_abs_le' hS)

/-- The Riemann weights `a_j = k(x_j)Δ`. -/
abbrev aRS (S Nn : Nat) (j : Nat) : Cx := k (xnode S Nn j) * ofR (R.ofQ (R.step (-mq S) (mq S) Nn))

include hk hBk in
/-- **`|I(t) − RS(t)| ≤ 4S/(K+1)`** uniformly in `t`, once the mesh is below the joint modulus. -/
theorem IkP_RS (S : Nat) (hS : S ≤ M) (Kq Nn : Nat)
    (hmesh : Q.Le (Q.abs (R.step (-mq S) (mq S) Nn)) (invSucc (ωFkP M Bk ωk (2 * Kq + 1)))) (t : R) :
    R.Le (norm (IkP k hk hBk S hS t + -RSc (fun u => FkP k (clM M t) u) (-mq S) (mq S) Nn))
      (R.ofQ (invSucc Kq * Q.abs (mq S - -mq S)) + R.ofQ (invSucc Kq * Q.abs (mq S - -mq S))) :=
  intI_RS (uc2_v (FkP_uc2 k hk hBk) t) _ _ Kq Nn hmesh

/-- **The Riemann sum is the trigonometric sum at the nodes.** -/
theorem RS_TSh (S Nn : Nat) (t : R) :
    Eqv (RSc (fun u => FkP k t u) (-mq S) (mq S) Nn) (TSh (aRS k S Nn) (xn S Nn) Nn t) := by
  refine dsum_congr_le Nn fun j hj => ?_
  show Eqv (k (R.ofQ (R.pt (-mq S) (mq S) Nn j)) * phH (R.ofQ (R.pt (-mq S) (mq S) Nn j)) t *
      ofR (R.ofQ (R.step (-mq S) (mq S) Nn)))
    (k (xnode S Nn j) * ofR (R.ofQ (R.step (-mq S) (mq S) Nn)) * phH t (xnode S Nn (min j Nn)))
  rw [Nat.min_eq_left hj]
  refine eqv_trans (swap_mul3 _ _ _) (mul_respects (eqv_refl _) (phH_comm _ _))

end RSB

end Cx

end TDLean.Constructive
