import TDLean.Millennium.BSDSTheta2
import TDLean.Millennium.BSDSMellin
import TDLean.Millennium.BSDSTable

/-!
# Sextic twists: the completed `L`-function of `y² = x³ + D` is entire, for every `D ≠ 0`,
choice-free

With `M = MS D = 18|D|`, `N = NS D = 8M = 144|D|`, the weight table `TS D` on `(ℤ/N)²`
(`BSDSTable`) has lattice coefficients `cUK 0 2 N (TS D) (4m) = thetaS D m = 2 aₘ(E_D)`
(`cUK_TS`, `thetaS_eq_aN`) and vanishes off `4ℕ`. The two-table theta transformation for
`u² + 3v²` (`PhiS_feq`, no Gauss-sum hypothesis) gives `ThetaFE3` with `p = 2M`, `q = 3M`, and the
Mellin fold (`LamS_continuation`) gives

    Λ_D(w) = I_{2a}(w) + Σ_{k,l<N} κ_{kl} I^{(3M)}_{c'_{kl}}(2 − w)

* entire (holomorphic on every disk),
* equal to `e^{−w(lB − log 2M)} Γ(w) Σ_{n≥1} 2aₙ(E_D) n^{−w}` on `Re w > 3`.

**`L_ED_cont`** packages: coefficients `thetaS D n = 2 · CF.aN (ED D) n`, `Λ_D` entire, and the
Mellin identity. No functional equation `Λ_D(2 − w) = ε Λ_D(w)` is claimed.
-/

namespace TDLean.Millennium.BSD.SXT

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Millennium.BSD.MCx TDLean.Millennium.BSD.QTh

theorem MS_pos {D : ℤ} (hD0 : D ≠ 0) : 1 ≤ SX.MS D := by
  have := Int.natAbs_pos.mpr hD0; show 1 ≤ 18 * D.natAbs; omega

/-- `2aₙ(E_D)` is `O(n)`: `|thetaS D n| ≤ 24n`. -/
theorem tS_bd {D : ℤ} (hD0 : D ≠ 0) : CBd (SX.thetaS D) 24 := fun m => by
  rw [← SX.cUK_TS hD0 (m + 1)]
  refine Nat.le_trans (cUK_lin (SX.NS_pos hD0) 0 2 (fun r _ s _ => SX.TS_bd D r s) _) ?_
  rw [show 6 * (4 * (m + 1)) = 24 * (m + 1) by ring]

/-- The dual weights `κ_{kl}` of `Λ_D`. -/
def kapE (D : ℤ) : Nat → Nat → Cx := kapS (SX.MS D) (SX.NS D - 1) (SX.TS D)

/-- **The completed `L`-function of `y² = x³ + D`** (of `2 aₙ`). -/
def LamE (D : ℤ) (hD0 : D ≠ 0) (w : Cx) : Cx :=
  LamS (2 * SX.MS D) (3 * SX.MS D) (SX.thetaS D) (tS_bd hD0) (SX.NS D) (kapE D) (csS (SX.NS D))
    (fun k l => csS_bd (SX.NS_pos hD0) k l) w

theorem fe_aux {M P N : Nat} (hM : 1 ≤ M) (hP : 8 * M = P + 1) (hNP : N = P + 1) (hN0 : 0 < N)
    {T : Nat → Nat → Int} (hT : ∀ r, r < N → ∀ s, s < N → (T r s).natAbs ≤ 1) {c : Nat → Int}
    (hcc : ∀ m, c (m + 1) = cUK 0 2 N T (4 * (m + 1)))
    (h4 : ∀ n, n % 4 ≠ 0 → cUK 0 2 N T n = 0) {B : Nat} (hc : CBd c B) :
    ThetaFE3 (2 * M) (3 * M) c hc N (kapS M P T) (csS N) (fun k l => csS_bd hN0 k l) := by
  subst hNP
  intro u
  exact PhiS_feq hM hP hT hcc h4 hc u

/-- **The theta transformation of `ψ_D`** (two-table form, scales `2M`, `3M`). -/
theorem thetaFE_E (D : ℤ) (hD0 : D ≠ 0) :
    ThetaFE3 (2 * SX.MS D) (3 * SX.MS D) (SX.thetaS D) (tS_bd hD0) (SX.NS D) (kapE D)
      (csS (SX.NS D)) (fun k l => csS_bd (SX.NS_pos hD0) k l) := by
  have hN := SX.NS_pos hD0
  have e : SX.NS D = 8 * SX.MS D := rfl
  exact fe_aux (MS_pos hD0) (show 8 * SX.MS D = SX.NS D - 1 + 1 by omega) (by omega) hN
    (fun r _ s _ => SX.TS_bd D r s) (fun m => (SX.cUK_TS hD0 (m + 1)).symm)
    (fun n hn => SX.cUK_TS_off hD0 n hn) (tS_bd hD0)

/-- **`L(y² = x³ + D, s)`: coefficients, entire continuation, Mellin identity**, for every
`D ≠ 0`, choice-free. -/
theorem L_ED_cont (D : ℤ) (hD0 : D ≠ 0) :
    (∀ m, SX.thetaS D (m + 1) = 2 * CF.aN (SX.ED D) (m + 1)) ∧
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamE D hD0 w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamE D hD0 w)
        ((exp (-(w * ofR (lB + -R.lnat (2 * SX.MS D - 1)))) * Gam 1 S w (zstripB hσ) hS) *
          LB (SX.thetaS D) (tS_bd hD0) hσ) :=
  ⟨fun m => SX.thetaS_eq_aN D hD0 (m + 1) (Nat.succ_pos m),
    LamS_continuation _ _ _ _ _ _ _ _ (thetaFE_E D hD0)⟩

theorem LamE_respects (D : ℤ) (hD0 : D ≠ 0) {z w : Cx} (e : Eqv z w) :
    Eqv (LamE D hD0 z) (LamE D hD0 w) :=
  LamS_respects _ _ _ _ _ _ _ _ e

end TDLean.Millennium.BSD.SXT

/-- info: 'TDLean.Millennium.BSD.SXT.thetaFE_E' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SXT.thetaFE_E

/-- info: 'TDLean.Millennium.BSD.SXT.L_ED_cont' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SXT.L_ED_cont

/-- info: 'TDLean.Millennium.BSD.SXT.LamE_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SXT.LamE_respects
