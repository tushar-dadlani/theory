/-
  TDLean.Spectral.CEisensteinReciprocity

  ORACLE: spectral-theory/CEisensteinReciprocity.v

  WHAT IS PROVED. All 4 Rocq results. **Cubic reciprocity for primary primes of degree one**:
  for distinct primes `p, q ≥ 7` with `p ≡ q ≡ 1 (mod 3)` and primary `π, θ ∈ ℤ[ω]` with
  `N π = p`, `N θ = q`, `π ∣ t₀ − ω`, `θ ∣ t₁ − ω`, the cubic residue symbols agree:
  `χ_θ(π) = χ_π(θ)` (`cubic_reciprocity`, with `χ_π = chiv p π`). Route, as in Rocq:
  * `ndvd_of_norms`: elements of distinct prime norms do not divide one another;
  * `Jsum_primary_eq`: for primary `π`, the Jacobi sum `J(χ_π, χ_π)` is `π` itself
    (`CEisensteinPiDivJ.jacobi_eq_primary` + `CEisensteinPrimary.primary_unique`);
  * `relation_A` (`CEisensteinRelA`) gives `χ_θ(p J) = conj χ_π(q)`; with `J = π`,
    `p = π π̄`, `q = θ θ̄` and multiplicativity this is `X² Y = C̄ D̄` in `μ₃`, with
    `X = χ_θ(π)`, `Y = χ_θ(π̄)`, `C = χ_π(θ)`, `D = χ_π(θ̄)`; the mirror gives `C² D = X̄ Ȳ`;
  * `mu3_solve`: those two `μ₃` identities force `X = C` (81 closed cases, `decide`).

  MATHLIB IDENTIFICATIONS (beyond Rocq). `cubic_reciprocity_toQA`: the statement in mathlib's
  `ℤ[ω] = QuadraticAlgebra ℤ (-1) (-1)` (via `toQA`); `Jsum_primary_eq_jacobiSum`: mathlib's
  `jacobiSum χ χ` of the cubic `MulChar` `chnMC` is `π` for primary `π`.

  FINDINGS. All true as stated, nothing vacuous: the hypotheses hold for `p = 7`, `π = 2 + 3ω`,
  `t₀ = 4`, `q = 13`, `θ = −1 + 3ω`, `t₁ = 9` (`hyps_example`), where both symbols are `ω²`
  (`reciprocity_example`, kernel-checked by `decide`). The Rocq header's remark that the
  statement is false without `primary` is confirmed: `ωπ` satisfies every other hypothesis
  but `χ_θ(ωπ) = 1 ≠ ω² = χ_{ωπ}(θ)` (`not_reciprocity_without_primary`). The statement covers
  only primes of degree one (`N π` a rational prime `≡ 1 mod 3`), not inert primes `q ≡ 2`.
  `7 ≤ p` is implied by `p` prime and `3 ∣ p − 1` (`CEisensteinSplit.seven_le`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZmodPStar
import TDLean.Spectral.CEisenstein
import TDLean.Spectral.CEisensteinUnits
import TDLean.Spectral.CEisensteinDiv
import TDLean.Spectral.CEisensteinGcd
import TDLean.Spectral.CEisensteinSplit
import TDLean.Spectral.CEisensteinUFD
import TDLean.Spectral.CEisensteinResidue
import TDLean.Spectral.CEisensteinFermat
import TDLean.Spectral.CEisensteinCubicMul
import TDLean.Spectral.CEisensteinCubicSupp
import TDLean.Spectral.CEisensteinCubicFun
import TDLean.Spectral.CEisensteinPrimary
import TDLean.Spectral.CEisensteinSum
import TDLean.Spectral.CEisensteinJacobi
import TDLean.Spectral.CEisensteinNormJ
import TDLean.Spectral.CEisensteinJPrimary
import TDLean.Spectral.CEisensteinPiDivJ
import TDLean.Spectral.CEisensteinRelA

namespace TDLean.Spectral.CEisensteinReciprocity

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv
  TDLean.Spectral.CEisensteinResidue TDLean.Spectral.CEisensteinCubicMul
  TDLean.Spectral.CEisensteinCubicFun TDLean.Spectral.CEisensteinJacobi
open TDLean.Spectral.CEisensteinUnits (edvd econj emul_econj enorm_econj edvd_norm eunit
  norm_eunit toQA_econj)
open TDLean.Spectral.CEisensteinNormJ (econj_mul Jsum_eq_jacobiSum)
open TDLean.Spectral.CEisensteinPrimary (primary primary_unique)
open TDLean.Spectral.CEisensteinRelA (SJ relation_A)

/-! ## A. distinct prime norms cannot divide one another -/

/-- ORACLE: spectral-theory/CEisensteinReciprocity.v : ndvd_of_norms. -/
theorem ndvd_of_norms (r s : ℕ) (a b : Eis) (Hr : r.Prime) (Hs : s.Prime) (Hrs : r ≠ s)
    (Ha : enorm a = r) (Hb : enorm b = s) : ¬ edvd a b := by
  intro Hd
  have h := edvd_norm a b Hd
  rw [Ha, Hb] at h
  exact Hrs ((Nat.prime_dvd_prime_iff_eq Hr Hs).1 (Int.natCast_dvd_natCast.1 h))

/-! ## B. for a primary prime the Jacobi sum IS the prime -/

/-- ORACLE: spectral-theory/CEisensteinReciprocity.v : Jsum_primary_eq. -/
theorem Jsum_primary_eq (p : ℕ) (π : Eis) (t0 : ℤ) (Hp : p.Prime) (Hp7 : 7 ≤ p)
    (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p) (Ht : edvd π (esub (eZ t0) eom))
    (Hpr : primary π) : Jsum p π = π := by
  obtain ⟨u, Hu, Hpru, HJ⟩ := CEisensteinPiDivJ.jacobi_eq_primary Hp Hp7 Hdiv Hn Ht
  have Hone : emul π eone = π := by ext <;> simp [emul, eone]
  have E : emul π u = emul π eone :=
    primary_unique π u eone Hu (norm_eunit eone rfl) Hpru (by rw [Hone]; exact Hpr)
  rw [HJ, E, Hone]

/-- `Jsum_primary_eq` for mathlib's `jacobiSum χ χ` of the cubic character `chnMC`. -/
theorem Jsum_primary_eq_jacobiSum {p : ℕ} [NeZero p] (π : Eis) (t0 : ℤ) (Hp : p.Prime) (Hp7 : 7 ≤ p)
    (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p) (Ht : edvd π (esub (eZ t0) eom))
    (Hpr : primary π) :
    jacobiSum (chnMC Hp Hp7 Hdiv Hn Ht) (chnMC Hp Hp7 Hdiv Hn Ht) = toQA π := by
  rw [← Jsum_eq_jacobiSum Hp Hp7 Hdiv Hn Ht, Jsum_primary_eq p π t0 Hp Hp7 Hdiv Hn Ht Hpr]

/-! ## C. the `μ₃` identity: two relations, one subtraction -/

/-- ORACLE: spectral-theory/CEisensteinReciprocity.v : mu3_solve.
`X² Y = C̄ D̄` and `C² D = X̄ Ȳ` in `μ₃` force `X = C` (81 closed cases). -/
theorem mu3_solve (X Y C D : Eis) (HX : cuberoot X) (HY : cuberoot Y) (HC : cuberoot C)
    (HD : cuberoot D) (H1 : emul (emul X Y) X = emul (econj C) (econj D))
    (H2 : emul (emul C D) C = emul (econj X) (econj Y)) : X = C := by
  revert H1 H2
  rcases HX with rfl | rfl | rfl <;> rcases HY with rfl | rfl | rfl <;>
    rcases HC with rfl | rfl | rfl <;> rcases HD with rfl | rfl | rfl <;> decide

/-! ## D. cubic reciprocity -/

/-- ORACLE: spectral-theory/CEisensteinReciprocity.v : cubic_reciprocity.
**`χ_θ(π) = χ_π(θ)`** for primary `π, θ` of distinct prime norms `p, q ≡ 1 (mod 3)`. -/
theorem cubic_reciprocity (p q : ℕ) (π θ : Eis) (t0 t1 : ℤ)
    (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdivp : 3 ∣ p - 1) (Hnp : enorm π = p)
    (Htp : edvd π (esub (eZ t0) eom)) (Hprp : primary π)
    (Hq : q.Prime) (Hq7 : 7 ≤ q) (Hdivq : 3 ∣ q - 1) (Hnq : enorm θ = q)
    (Htq : edvd θ (esub (eZ t1) eom)) (Hprq : primary θ) (Hpq : p ≠ q) :
    chiv q θ π = chiv p π θ := by
  have Hpp : eZ (p : ℤ) = emul π (econj π) := by rw [emul_econj, Hnp]; rfl
  have Hqq : eZ (q : ℤ) = emul θ (econj θ) := by rw [emul_econj, Hnq]; rfl
  have Hcp : enorm (econj π) = p := by rw [enorm_econj]; exact Hnp
  have Hcq : enorm (econj θ) = q := by rw [enorm_econj]; exact Hnq
  have Nt_p : ¬ edvd θ π := ndvd_of_norms q p θ π Hq Hp (Ne.symm Hpq) Hnq Hnp
  have Nt_cp : ¬ edvd θ (econj π) := ndvd_of_norms q p θ _ Hq Hp (Ne.symm Hpq) Hnq Hcp
  have Np_t : ¬ edvd π θ := ndvd_of_norms p q π θ Hp Hq Hpq Hnp Hnq
  have Np_ct : ¬ edvd π (econj θ) := ndvd_of_norms p q π _ Hp Hq Hpq Hnp Hcq
  have HX := chiv_cuberoot Hq Hnq π Nt_p
  have HY := chiv_cuberoot Hq Hnq _ Nt_cp
  have HC := chiv_cuberoot Hp Hnp θ Np_t
  have HD := chiv_cuberoot Hp Hnp _ Np_ct
  have HA1 := relation_A Hp Hp7 Hdivp Hnp Htp Hq Hq7 Hdivq Hnq Htq Hpq
  have HA2 := relation_A Hq Hq7 Hdivq Hnq Htq Hp Hp7 Hdivp Hnp Htp (Ne.symm Hpq)
  unfold SJ chn at HA1 HA2
  rw [Jsum_primary_eq p π t0 Hp Hp7 Hdivp Hnp Htp Hprp, Hpp, Hqq,
    chiv_mul Hq Hq7 Hdivq Hnq Htq, chiv_mul Hq Hq7 Hdivq Hnq Htq,
    chiv_mul Hp Hp7 Hdivp Hnp Htp, econj_mul] at HA1
  rw [Jsum_primary_eq q θ t1 Hq Hq7 Hdivq Hnq Htq Hprq, Hqq, Hpp,
    chiv_mul Hp Hp7 Hdivp Hnp Htp, chiv_mul Hp Hp7 Hdivp Hnp Htp,
    chiv_mul Hq Hq7 Hdivq Hnq Htq, econj_mul] at HA2
  exact mu3_solve _ _ _ _ HX HY HC HD HA1 HA2

/-- `cubic_reciprocity` in mathlib's `ℤ[ω] = QuadraticAlgebra ℤ (-1) (-1)`. -/
theorem cubic_reciprocity_toQA (p q : ℕ) (π θ : Eis) (t0 t1 : ℤ)
    (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdivp : 3 ∣ p - 1) (Hnp : enorm π = p)
    (Htp : edvd π (esub (eZ t0) eom)) (Hprp : primary π)
    (Hq : q.Prime) (Hq7 : 7 ≤ q) (Hdivq : 3 ∣ q - 1) (Hnq : enorm θ = q)
    (Htq : edvd θ (esub (eZ t1) eom)) (Hprq : primary θ) (Hpq : p ≠ q) :
    toQA (chiv q θ π) = toQA (chiv p π θ) := by
  rw [cubic_reciprocity p q π θ t0 t1 Hp Hp7 Hdivp Hnp Htp Hprp Hq Hq7 Hdivq Hnq Htq Hprq Hpq]

/-! ## Non-vacuity, and `primary` is necessary -/

/-- The hypotheses of `cubic_reciprocity` hold at `p = 7`, `π = 2 + 3ω`, `t₀ = 4`, `q = 13`,
`θ = −1 + 3ω`, `t₁ = 9`. -/
theorem hyps_example :
    Nat.Prime 7 ∧ 3 ∣ 7 - 1 ∧ CEisenstein.enorm ⟨2, 3⟩ = ((7 : ℕ) : ℤ) ∧
      edvd ⟨2, 3⟩ (esub (eZ 4) eom) ∧ primary ⟨2, 3⟩ ∧ Nat.Prime 13 ∧ 3 ∣ 13 - 1 ∧
      CEisenstein.enorm ⟨-1, 3⟩ = ((13 : ℕ) : ℤ) ∧ edvd ⟨-1, 3⟩ (esub (eZ 9) eom) ∧
      primary ⟨-1, 3⟩ := by
  refine ⟨by decide, by decide, by decide, ⟨⟨-1, -2⟩, by decide⟩, by unfold primary; decide,
    by decide, by decide, by decide, ⟨⟨-3, -2⟩, by decide⟩, by unfold primary; decide⟩

/-- At that example both symbols are `ω²` (kernel-checked). -/
theorem reciprocity_example :
    chiv 13 ⟨-1, 3⟩ ⟨2, 3⟩ = emul eom eom ∧ chiv 7 ⟨2, 3⟩ ⟨-1, 3⟩ = emul eom eom := by
  decide

/-- Without `primary`, reciprocity fails: `ωπ` (`π = 2 + 3ω`, not primary) has norm `7` and
divides `4 − ω`, but `χ_θ(ωπ) = 1 ≠ ω² = χ_{ωπ}(θ)` for `θ = −1 + 3ω`. -/
theorem not_reciprocity_without_primary :
    CEisenstein.enorm (emul eom ⟨2, 3⟩) = ((7 : ℕ) : ℤ) ∧
      edvd (emul eom ⟨2, 3⟩) (esub (eZ 4) eom) ∧
      ¬ primary (emul eom ⟨2, 3⟩) ∧
      chiv 13 ⟨-1, 3⟩ (emul eom ⟨2, 3⟩) ≠ chiv 7 (emul eom ⟨2, 3⟩) ⟨-1, 3⟩ := by
  refine ⟨by decide, ⟨⟨-1, 1⟩, by decide⟩, by unfold primary; decide, by decide⟩

end TDLean.Spectral.CEisensteinReciprocity
