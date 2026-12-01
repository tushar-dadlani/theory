/-
  TDLean.Millennium.BSDnBirch2 -- **Birch's formula for `L(E_{pq}, 1)`, `E_{pq} : y² = x³ − (pq)²x`**, `p ≠ q` odd
  primes, given the theta transformation `ThetaFEPQ`; choice-free.

  With `τ_{pq} = Σ_{a<pq} χ_{pq}(a) e(a/pq)` (`τ_{pq}² = χ_p(−1)χ_q(−1) pq`, `tauN_sq`), `β/pq = e^{lB − log pq}`
  and Birch's Gaussian-integer sum `S_{pq} = Σ_{a<pq} (a/pq) κ(4a/pq)` (`KN.SN p q`, computable):

    **`birchPQ`**: `τ_{pq} · (β/pq) · Λ_{pq}(1) = S_{pq} · Φ̂`,

  where `Λ_{pq} = LamPQ p q h3` (`BSDnCont`) and `Φ̂ = e^{lB} Λ_{32}(1)` with `Re Φ̂ ≥ 1/4` (`PhZ41_re`).
  Proof: `birchG` with `χ = χ_{pq}` (`chiN`), the twist identity `gaussN` (CRT), `cPQ = χ_{pq} · a(32a2)`,
  `S_{pq} = Σ χ_{pq}(a) κ(4a/pq)` in the tower (`SN_esum`), and the fold `P(−u) + P(u) = 2P(0)` from `ThetaFEPQ`.

  **The theta transformation is a genuine hypothesis**: the `p`-version (`BSDpBirch.birchQ`) also uses the fold,
  obtained there from the unconditional `thetaFE_Ep` (the lattice Poisson identity mod `4p`); for `pq` that
  identity is `ThetaFEPQ`, not yet proved here.

  Consequences:
  * **`LamPQ_one_apart`**: `S_{pq} ≠ 0 → Λ_{pq}(1)` apart from `0`, with `‖Λ_{pq}(1)‖ ≥ 1/(4M + 1)`;
  * **`LamPQ_one_zero_iff`**: `Λ_{pq}(1) = 0 ↔ S_{pq} = 0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDnBirch1
import TDLean.Millennium.BSDnCont
import TDLean.Millennium.BSDnBirchSum

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Millennium.BSD.CF (not_dvd_of_lt)
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSimpArgs false

/-! ## The character `χ_{pq}` -/

theorem chiN_bd (p q a : Nat) : -1 ≤ chiN p q a ∧ chiN p q a ≤ 1 := by
  unfold chiN
  rcases chiP_valsP p (a % p) with h | h | h <;> rcases chiP_valsP q (a % q) with h' | h' | h' <;>
    rw [h, h'] <;> exact ⟨by decide, by decide⟩

theorem chiN_zero (p q : Nat) : chiN p q 0 = 0 := by
  unfold chiN; rw [Nat.zero_mod, chiP_zeroP, Int.zero_mul]

theorem pq_posN {p q : Nat} (h3 : 3 ≤ p) (hq3 : 3 ≤ q) : p * q - 1 + 1 = p * q := by
  have : 0 < p * q := Nat.mul_pos (by omega) (by omega)
  omega

/-! ## Birch's sum `S_{pq}` in the tower -/

theorem legK_chiN (a p : Nat) : K41.leg a p = chiP p (a % p) := by
  unfold K41.leg chiP
  rw [Nat.mod_mod, ← Nat.pow_mod]

theorem jacPQ_chiN (p q a : Nat) : KN.jacPQ p q a = chiN p q a := by
  unfold KN.jacPQ chiN; rw [legK_chiN, legK_chiN]

theorem SNsum_esum (p q : Nat) : ∀ m,
    Eqv (gZ41 (KN.SNsum p q m)) (esum (fun a => ofZ (chiN p q a) * gZ41 (K41.kappa a (p * q))) (m + 1))
  | 0 => by
    show Eqv (gZ41 (0, 0)) (ofR (R.ofQ 0) + ofZ (chiN p q 0) * gZ41 (K41.kappa 0 (p * q)))
    rw [chiN_zero]
    exact ⟨RE.eqv [(gZ41 (K41.kappa 0 (p * q))).re, (gZ41 (K41.kappa 0 (p * q))).im] (e1 := .const (ofInt 0))
        (e2 := .add (.const 0) (.add (.mul (.const (ofInt 0)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
        fun v => by qrc,
      RE.eqv [(gZ41 (K41.kappa 0 (p * q))).re, (gZ41 (K41.kappa 0 (p * q))).im] (e1 := .const (ofInt 0))
        (e2 := .add (.const 0) (.add (.mul (.const (ofInt 0)) (.var 1)) (.mul (.const 0) (.var 0))))
        fun v => by qrc⟩
  | m + 1 => by
    have ih := SNsum_esum p q m
    show Eqv (gZ41 ((KN.SNsum p q m).1 + KN.jacPQ p q (m + 1) * (K41.kappa (m + 1) (p * q)).1,
      (KN.SNsum p q m).2 + KN.jacPQ p q (m + 1) * (K41.kappa (m + 1) (p * q)).2))
      (esum (fun a => ofZ (chiN p q a) * gZ41 (K41.kappa a (p * q))) (m + 1) +
        ofZ (chiN p q (m + 1)) * gZ41 (K41.kappa (m + 1) (p * q)))
    rw [jacPQ_chiN]
    exact eqv_trans (gZ41_step _ _ _) (add_respects ih (eqv_refl _))

/-- **`S_{pq} = Σ_{a<pq} χ_{pq}(a) κ(4a/pq)`** in the tower. -/
theorem SN_esum {p q : Nat} (h3 : 3 ≤ p) (hq3 : 3 ≤ q) :
    Eqv (gZ41 (KN.SN p q))
      (esum (fun a => ofZ (chiN p q a) * gZ41 (K41.kappa a (p * q - 1 + 1))) (p * q - 1 + 1)) := by
  have h := SNsum_esum p q (p * q - 1)
  rw [pq_posN h3 hq3] at h ⊢
  exact h

/-! ## Birch's formula -/

/-- `Λ_{pq}(1) = 2P(0)`. -/
theorem LamPQ_one_PZ (p q : Nat) (h3 : 3 ≤ p) :
    Eqv (LamPQ p q h3 oneB)
      (PZ41 (CF.cPQ p q) (cPQ_bd (by omega)) (R.lnat (p * q - 1)) (R.ofQ 0) +
        PZ41 (CF.cPQ p q) (cPQ_bd (by omega)) (R.lnat (p * q - 1)) (R.ofQ 0)) :=
  have h := IvCP_one_PZ (p * q) (CF.cPQ p q) (cPQ_bd (q := q) (by omega))
  eqv_trans (LamP_one_twoP _ _ _) (add_respects h h)

/-- **Birch's formula for `L(E_{pq}, 1)`**, given the theta transformation of `E_{pq}`:
  `τ_{pq} · (β/pq) · Λ_{pq}(1) = S_{pq} · Φ̂`, with `τ_{pq} = Σ_{a<pq} χ_{pq}(a) e(a/pq)`, `β/pq = e^{lB − log pq}`,
  `S_{pq} = Σ_{a<pq} (a/pq) κ(4a/pq) ∈ ℤ[i]` and `Φ̂ = e^{lB} Λ_{32}(1)`. -/
theorem birchPQ {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpq : p ≠ q)
    (hΘ : ThetaFEPQ p q h3) :
    Eqv (tauGc (p * q - 1) (chiN p q) * (ofR (R.exp (lB + -R.lnat (p * q - 1))) * LamPQ p q h3 oneB))
      (gZ41 (KN.SN p q) * PhZ41) := by
  have hn := pq_posN h3 hq3
  have hfold : ∀ u, Eqv (PZ41 (CF.cPQ p q) (cPQ_bd (by omega)) (R.lnat (p * q - 1)) (-u) +
      PZ41 (CF.cPQ p q) (cPQ_bd (by omega)) (R.lnat (p * q - 1)) u)
      (PZ41 (CF.cPQ p q) (cPQ_bd (by omega)) (R.lnat (p * q - 1)) (R.ofQ 0) +
        PZ41 (CF.cPQ p q) (cPQ_bd (by omega)) (R.lnat (p * q - 1)) (R.ofQ 0)) :=
    PZ41_fold (cPQ_bd (by omega)) (R.lnat (p * q - 1)) (fun u => eqv_trans (hΘ u) (oneMulP _))
  have hB := birchG (n := p * q - 1) (chiN p q) (chiN_bd p q) (chiN_zero p q) _
    (gaussN hp hq h3 hq3 (not_dvd_primeN hp hq hpq) (not_dvd_primeN hq hp (Ne.symm hpq)) hn)
    (CF.cPQ p q) (cPQ_bd (by omega)) (fun m => cPQ_chiN p q (m + 1)) (KN.SN p q) (SN_esum h3 hq3) hfold
  exact eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (LamPQ_one_PZ p q h3))) hB

/-! ## Vanishing and non-vanishing -/

/-- **`S_{pq} ≠ 0` ⇒ `Λ_{pq}(1)` is apart from `0`** (given the theta transformation), with the explicit rate
  `‖Λ_{pq}(1)‖ ≥ 1/(4M + 1)`, `M ≥ ‖τ_{pq} (β/pq)‖`. -/
def LamPQ_one_apart {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpq : p ≠ q)
    (hΘ : ThetaFEPQ p q h3) (hS : KN.SN p q ≠ (0, 0)) : Apart0 (LamPQ p q h3 oneB) := by
  have h := lower_of_birchP (norm_le_cxM (tauGc (p * q - 1) (chiN p q) * ofR (R.exp (lB + -R.lnat (p * q - 1)))))
    (birchPQ hp hq h3 hq3 hpq hΘ) (normSPh_geP _ hS)
  generalize 4 * cxM (tauGc (p * q - 1) (chiN p q) * ofR (R.exp (lB + -R.lnat (p * q - 1)))) = k at h
  exact ⟨k, h⟩

/-- `(χ_{pq}(−1)/pq) · τ_{pq}² = 1`. -/
theorem tau_invN {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpq : p ≠ q) :
    Eqv ((ofZ (chiP p (p - 1) * chiP q (q - 1)) * ofR (R.ofQ (invSucc (p * q - 1)))) *
      (tauGc (p * q - 1) (chiN p q) * tauGc (p * q - 1) (chiN p q))) (ofR (R.ofQ 1)) := by
  have hn := pq_posN h3 hq3
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (tauN_sq hp hq h3 hq3 (not_dvd_primeN hp hq hpq)
    (not_dvd_primeN hq hp (Ne.symm hpq)) hn) (ofZ_mul _ _))) ?_
  have hc : chiP p (p - 1) * chiP q (q - 1) * (chiP p (p - 1) * chiP q (q - 1)) = 1 := by
    have h1 := chiP_sqN (p := p) (q := p - 1) (not_dvd_of_lt (by omega) (by omega))
    have h2 := chiP_sqN (p := q) (q := q - 1) (not_dvd_of_lt (by omega) (by omega))
    calc chiP p (p - 1) * chiP q (q - 1) * (chiP p (p - 1) * chiP q (q - 1)) =
        (chiP p (p - 1) * chiP p (p - 1)) * (chiP q (q - 1) * chiP q (q - 1)) := by ring
      _ = 1 := by rw [h1, h2]; rfl
  generalize chiP p (p - 1) * chiP q (q - 1) = s at hc ⊢
  have e1 : Eqv (ofZ s * ofZ s) (ofR (R.ofQ 1)) := by
    refine eqv_trans (eqv_symm (ofZ_mul _ _)) ?_
    rw [hc]; exact ofZ_one
  have e2 : Eqv (ofR (R.ofQ (invSucc (p * q - 1))) * ofZ ((p * q : Nat) : Int)) (ofR (R.ofQ 1)) := by
    rw [← hn]
    exact eqv_trans (ofR_mulZ41 _ _) (ofR_respects' (RE.eqv []
      (e1 := .mul (.const (invSucc (p * q - 1))) (.const (ofInt ((p * q - 1 + 1 : Nat) : Int))))
      (e2 := .const 1) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc ofInt; simp only [mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; ring))
  refine eqv_trans (CE.eqv [ofZ s, ofR (R.ofQ (invSucc (p * q - 1))), ofZ ((p * q : Nat) : Int)]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering)) ?_
  refine eqv_trans (mul_respects e1 e2) ?_
  exact CE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) (fun v => by cering') (fun v => by cering')

/-- **`S_{pq} = 0` ⇒ `Λ_{pq}(1) = 0`** (given the theta transformation). -/
theorem LamPQ_one_zero_of_S {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpq : p ≠ q)
    (hΘ : ThetaFEPQ p q h3) (hS : KN.SN p q = (0, 0)) :
    Eqv (LamPQ p q h3 oneB) (ofR (R.ofQ 0)) := by
  have hB := birchPQ hp hq h3 hq3 hpq hΘ
  rw [hS] at hB
  have hY : Eqv (gZ41 (0, 0) * PhZ41) (ofR (R.ofQ 0)) :=
    eqv_trans (mul_respects ⟨R.eqv_refl _, R.eqv_refl _⟩ (eqv_refl _)) (zero_mul_eqv _)
  exact eqv_trans (div_tcP (tau_invN hp hq h3 hq3 hpq) (cB_invP (p * q - 1)) (eqv_trans hB hY)) (mul_zero_eqv _)

/-- **`Λ_{pq}(1) = 0 ↔ S_{pq} = 0`** (given the theta transformation): the central value of
  `L(y² = x³ − (pq)²x, s)` vanishes exactly when Birch's sum `S_{pq} = Σ_{a<pq} (a/pq) κ(4a/pq)` does. -/
theorem LamPQ_one_zero_iff {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpq : p ≠ q)
    (hΘ : ThetaFEPQ p q h3) :
    Eqv (LamPQ p q h3 oneB) (ofR (R.ofQ 0)) ↔ KN.SN p q = (0, 0) := by
  refine ⟨fun h => ?_, LamPQ_one_zero_of_S hp hq h3 hq3 hpq hΘ⟩
  by_cases hS : KN.SN p q = (0, 0)
  · exact hS
  · exact absurd h fun h' => (LamPQ_one_apart hp hq h3 hq3 hpq hΘ hS).not_eqv h'

end TDLean.Millennium.BSD.MCx
