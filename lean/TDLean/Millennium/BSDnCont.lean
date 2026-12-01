import TDLean.Millennium.BSDnCoeff

/-!
# BSD family `E_{pq} : y² = x³ − (pq)²x`: the completed `L`-function, conditional on the theta
transformation, choice-free

The Mellin machinery of `BSDpMellin1–3` is generic in its scale parameter (`p` there only enters
through `log p`) and in the coefficient sequence. At scale `pq` and coefficients
`cPQ p q n = χ_p(n) χ_q(n) aₙ(32a2) = aₙ(W_{pq})` (`BSDnCoeff`):

* `cPQ_bd`: `|cPQ p q (m+1)| ≤ 6(m+1)`;
* `LamPQ p q h3 = Λ_{pq}(w) = I(w) + I(2 − w)` (root number `+1`, `rootNPQ_eq_one`);
* `ThetaFEPQ p q h3`: the theta transformation `Ψ(−u) = e^{2u} Ψ(u)` for
  `Ψ(u) = Σ aₙ(W_{pq}) e^{−2πn eᵘ/√(32p²q²)}`, the one analytic input not yet proved for composite
  modulus (for a prime it is `PhiP_feq` from the lattice Poisson identity `LatP_transform`);
* **`L_Wpq_cf_of_theta`**: given `ThetaFEPQ`, `Λ_{pq}` is entire, `Λ_{pq}(2 − w) = Λ_{pq}(w)`, and
  `Λ_{pq}(w) = (√(32p²q²)/2π)^w Γ(w) Σ aₙ(W_{pq}) n^{−w}` on `Re w ≥ 3 + 1/(j+1)`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

theorem cPQ_split (p q n : Nat) : CF.cPQ p q n = chiP q (n % q) * cP p n := by
  unfold CF.cPQ cP; ring

/-- `|cPQ p q (m+1)| ≤ 6(m+1)`. -/
theorem cPQ_bd {p q : Nat} (hp0 : 0 < p) : CBd (CF.cPQ p q) 6 := fun m => by
  rw [cPQ_split, Int.natAbs_mul]
  have h1 := chiP_bd q ((m + 1) % q)
  have h2 := cP_bd (p := p) hp0 m
  have := Nat.mul_le_mul h1 h2
  rw [Nat.one_mul] at this
  exact this

/-- **`Λ_{pq}`**, the tower's completed `L`-function of `y² = x³ − (pq)²x` (root number `+1`). -/
abbrev LamPQ (p q : Nat) (h3 : 3 ≤ p) : Cx → Cx :=
  LamP (p * q) 1 (CF.cPQ p q) (cPQ_bd (by omega))

/-- **The theta transformation of `E_{pq}`** (root number `+1`), as a hypothesis. -/
abbrev ThetaFEPQ (p q : Nat) (h3 : 3 ≤ p) : Prop :=
  ThetaFEP (p * q) 1 (CF.cPQ p q) (cPQ_bd (by omega))

/-- **`L(y² = x³ − (pq)²x, s)`: coefficients, entire continuation and functional equation, given the
theta transformation**, for distinct odd primes `p, q`. -/
theorem L_Wpq_cf_of_theta {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h3 : 3 ≤ p) (hq3 : 3 ≤ q)
    (hΘ : ThetaFEPQ p q h3) :
    (∀ m, CF.cPQ p q (m + 1) = CF.aN (CF.Wp (p * q)) (m + 1)) ∧
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamPQ p q h3 w)) ∧
    (∀ w : Cx, Eqv (LamPQ p q h3 (two + -w)) (ofZ 1 * LamPQ p q h3 w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamPQ p q h3 w)
        ((exp (-(w * ofR (lB + -R.lnat (p * q - 1)))) * Gam 1 S w (zstripB hσ) hS) *
          LB (CF.cPQ p q) (cPQ_bd (by omega)) hσ) :=
  ⟨CF.cPQ_eq_aN hp hq h3 hq3,
    LamP_continuation (p * q) 1 (CF.cPQ p q) (cPQ_bd (by omega)) rfl hΘ⟩

end TDLean.Millennium.BSD.MCx
