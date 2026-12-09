import TDLean.Millennium.BSDRVZQ2
import TDLean.Millennium.BSDRVZJ2

/-!
# Route T, M1, piece (b5), part 4: the real classes row by row, and their truncated integrals, choice-free

For a real class `g = a + 0·ω mod Q` (`b = 0`, `0 < a < Q`), `N = 2Q`, `P = N − 1`, the row decomposition of
`BSDRVZJ2.jrows` acquires the extra row `v = 0` (the real axis), carrying the `u`-class `2a mod 2Q`:

* **`jrows0`**: for `|t| ≤ M`,
  `eᵗ LatS (2Q) 0 2 T (t) = (1/N) (R₀_M(t) + G⁺_M(t) + G⁻_M(t))`, with `R₀ = rz0 P (2a)` the real row of
  `BSDRVZQ2` (`eᵗ Ocl(2a, t) = (1/N) R₀(t)`, `rz_row`) and `G^±` the rows `v ≥ 1` (`v ≡ 0 mod Q`) of
  `BSDRVZJ2` (`jsign`, unchanged). The `s = 0` part of `Ecl` (the constant `1` of `Σ_{n ≡ 0} e^{−πn²x}`) is what
  produces the row `v = 0` (`jEcl_split0`, `BSDRVZJ1.jcomb` at `v = 0`).
* **`jG_lim0`**: `∫_{−M}^{M} (1/N)(R₀ + G⁺ + G⁻) → jV0 = (1/N)(V₀ + Σ_j Σ_m φ⁺ e^{−2πα_jβ_m} + Σ_j Σ_m φ⁻ e^{−2πα_jβ_m})`,
  `V₀ = rrV0` (`π V₀ = π cot(2πa/N) = π cot(πa/Q)`; `BSDRVZQ2.rz_lim`, `BSDRVZP4.rs_lim` twice).

Numerically (`scripts/explore/rvz/rvz_real.py`) the real row is `(2/(cQ)) π cot(πā/Q)` of the class value.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx MCx
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-- The constant part of `Ecl` (`[s = 0]`). -/
abbrev jE0 (s : ℕ) : Cx := if s = 0 then ofR (R.ofQ 1) else ofR (R.ofQ 0)

/-- **`Ecl` = its constant part + its two signs**, for every class `s`. -/
theorem jEcl_split0 (Q : ℕ) (z : ℤ) (O : Cx) (s : ℕ) (t' : R) :
    Eqv (ofZ z * (O * Ecl41 (jP Q) s t'))
      (ofZ z * (O * jE0 s) + (ofZ z * (O * Psw41 (jW Q true s) (jW_bd Q true s) t') +
        ofZ z * (O * Psw41 (jW Q false s) (jW_bd Q false s) t'))) := by
  unfold Ecl41
  exact CE.eqv [ofZ z, O, jE0 s, Psw41 (jW Q true s) (jW_bd Q true s) t', Psw41 (jW Q false s) (jW_bd Q false s) t']
    (e1 := .mul (.var 0) (.mul (.var 1) (.add (.var 2) (.add (.var 3) (.var 4)))))
    (e2 := .add (.mul (.var 0) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0) (.mul (.var 1) (.var 3))) (.mul (.var 0) (.mul (.var 1) (.var 4)))))
    (fun _ => by cering) (fun _ => by cering)

theorem jS_true_zero (Q : ℕ) : jS Q true 0 = 0 := Nat.zero_mod _

theorem jR0_zero (Q a : ℕ) : jR0 Q a 0 = 2 * a := by
  unfold jR0; rw [if_pos (Nat.zero_le _)]; exact Nat.sub_zero _

theorem jInd_zero (Q : ℕ) : jInd Q 0 0 = 1 := by
  unfold jInd; rw [if_pos (by rw [Int.sub_self]; exact Int.zero_emod _)]

theorem j0_hc {Q a : ℕ} (ha : a < Q) : 2 * a < jP Q + 1 := by show 2 * a < Q * 2 * 1 - 1 + 1; omega

theorem j0_hc0 {a : ℕ} (ha0 : 0 < a) : 0 < 2 * a := by omega

/-- `eᵗ = rpE(0, t)`. -/
theorem j_rpE0 (t : R) : Eqv (ofR (R.exp t)) (ofR (rpE (R.ofQ 0) t)) := by
  refine ofR_respects' (R.eqv_symm ?_)
  unfold rpE
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (rz_e0 _)) (RE.eqv [R.exp t] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun _ => by rkq)

/-- **The row `v = 0`**: `eᵗ Σ_{r,s} T(r,s) Ocl_r(t) [s = 0] = eᵗ Ocl(2a, t) = (1/N) R₀_M(t)`, `|t| ≤ M`. -/
theorem jrow0 {Q a : ℕ} (hQ : 0 < Q) (ha : a < Q) (M : ℕ) {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq M))) :
    Eqv (ofR (R.exp t) * esum (fun r => esum (fun s => ofZ (AD.TL (lamI Q a 0) r s) *
        (Ocl41 (jP Q) r (t + R.lnat 0) * jE0 s)) (Q * 2 * 1)) (Q * 2 * 1))
      (jc Q * rz0 (jP Q) (2 * a) M t) := by
  have hE : ∀ s, s < Q * 2 * 1 → Eqv (jE0 s) (ofZ (jW Q true s 0) * ofR (R.ofQ 1)) := fun s hs => by
    rw [jW_eq hQ true hs 0, jS_true_zero Q]
    by_cases h : s = 0
    · rw [if_pos h]; unfold jE0; rw [if_pos h]; exact eqv_symm (ofZ_one_mul41 _)
    · rw [if_neg h]; unfold jE0; rw [if_neg h]; exact eqv_symm (CF.ofZ_zero_mul _)
  have c := jcomb (b := 0) hQ ha true 0 (fun r => Ocl41 (jP Q) r (t + R.lnat 0)) (ofR (R.ofQ 1))
  rw [jS_true_zero Q, jR0_zero Q a, jInd_zero Q] at c
  have e1 : Eqv (esum (fun r => esum (fun s => ofZ (AD.TL (lamI Q a 0) r s) * (Ocl41 (jP Q) r (t + R.lnat 0) * jE0 s)) (Q * 2 * 1)) (Q * 2 * 1))
      (Ocl41 (jP Q) (2 * a) t) := by
    refine eqv_trans (esum_respects' fun r _ => esum_respects' fun s hs => mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (hE s hs))) ?_
    refine eqv_trans c (eqv_trans (ofZ_one_mul41 _) ?_)
    refine eqv_trans (mul_respects (rp_Ocl41_resp _ _ (R.eqv_trans (R.add_respects (R.eqv_refl _) R.lnat_zero)
      (RE.eqv [t] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun _ => by hkq))) (eqv_refl _)) ?_
    exact CE.eqv [Ocl41 (jP Q) (2 * a) t] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) (fun _ => by cering) (fun _ => by cering)
  exact eqv_trans (mul_respects (j_rpE0 t) e1) (rz_row (jP Q) (2 * a) (j0_hc ha) M ht)

theorem j_dist (e x y z : Cx) : Eqv (e * (x + (y + z))) (e * x + (e * y + e * z)) :=
  CE.eqv [e, x, y, z] (e1 := .mul (.var 0) (.add (.var 1) (.add (.var 2) (.var 3))))
    (e2 := .add (.mul (.var 0) (.var 1)) (.add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 3)))) (fun _ => by cering) (fun _ => by cering)

/-- **The real class integrand, row by row** (`b = 0`): for `|t| ≤ M`,
`eᵗ LatS (2Q) 0 2 T (t) = (1/N) (R₀_M(t) + (G⁺_M(t) + G⁻_M(t)))`. -/
theorem jrows0 {Q a : ℕ} (hQ : 0 < Q) (ha : a < Q) (M : ℕ) {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq M))) :
    Eqv (ofR (R.exp t) * SXT.LatS (Q * 2 * 1) 0 2 (AD.TL (lamI Q a 0)) t)
      (jc Q * (rz0 (jP Q) (2 * a) M t + (rsG (jP Q) jα0 (jφ_bd Q a 0 true) M t + rsG (jP Q) jα0 (jφ_bd Q a 0 false) M t))) := by
  unfold SXT.LatS
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (esum_respects' fun r _ => eqv_trans
    (esum_respects' fun s _ => jEcl_split0 Q _ _ s _) (eqv_trans (esum_plus _ _ _) (add_respects (eqv_refl _) (esum_plus _ _ _))))
    (eqv_trans (esum_plus _ _ _) (add_respects (eqv_refl _) (esum_plus _ _ _))))) ?_
  refine eqv_trans (j_dist _ _ _ _) (eqv_trans (add_respects (jrow0 hQ ha M ht) (add_respects (jsign hQ ha true M ht)
    (jsign hQ ha false M ht))) (eqv_symm (j_dist _ _ _ _)))

/-! ## The truncated integrals of a real class -/

/-- **The real class integrand in the Mellin variable** on the box `[−M, M]`: `(1/N)(R₀_M + (G⁺_M + G⁻_M))`. -/
abbrev jG0 (Q a M : ℕ) (t : R) : Cx :=
  jc Q * (rz0 (jP Q) (2 * a) M t + (rsG (jP Q) jα0 (jφ_bd Q a 0 true) M t + rsG (jP Q) jα0 (jφ_bd Q a 0 false) M t))

/-- **The value** `(1/N)(V₀ + (Σ_j Σ_m φ⁺_{jm} e^{−2πα_jβ_m} + Σ_j Σ_m φ⁻_{jm} e^{−2πα_jβ_m}))`, `V₀ = cot(πa/Q)`. -/
abbrev jV0 {Q a : ℕ} (ha0 : 0 < a) (ha : a < Q) : Cx :=
  jc Q * (rrV0 (j0_hc0 ha0) (j0_hc ha) + (rsVal (jP Q) jα0 (jφ_bd Q a 0 true) + rsVal (jP Q) jα0 (jφ_bd Q a 0 false)))

/-- The modulus of the real class integrand on `[−M, M]`. -/
abbrev jω0 (Q M : ℕ) : ℕ → ℕ := fun k =>
  rzω (jP Q) M (2 * (cxM (jc Q) * (k + 1)) + 1) + (jωR Q M (2 * (2 * (cxM (jc Q) * (k + 1)) + 1) + 1) + jωR Q M (2 * (2 * (cxM (jc Q) * (k + 1)) + 1) + 1))

theorem jG0_uci (Q a M : ℕ) : UCI (jG0 Q a M) M (jω0 Q M) := by
  have h := uci_cmul (jc Q) (uci_add (rz0_uci (jP Q) (2 * a) M)
    (uci_add (rsG_uci (jP Q) jα0 jα1 (jφ_bd Q a 0 true) M) (rsG_uci (jP Q) jα0 jα1 (jφ_bd Q a 0 false) M)))
  exact h

theorem jG0_alg (c I0 I1 I2 V0 V1 V2 : Cx) :
    Eqv (c * (I0 + (I1 + I2)) + -(c * (V0 + (V1 + V2)))) (c * ((I0 + -V0) + ((I1 + -V1) + (I2 + -V2)))) :=
  CE.eqv [c, I0, I1, I2, V0, V1, V2]
    (e1 := .add (.mul (.var 0) (.add (.var 1) (.add (.var 2) (.var 3)))) (.neg (.mul (.var 0) (.add (.var 4) (.add (.var 5) (.var 6))))))
    (e2 := .mul (.var 0) (.add (.add (.var 1) (.neg (.var 4))) (.add (.add (.var 2) (.neg (.var 5))) (.add (.var 3) (.neg (.var 6))))))
    (fun _ => by cering) (fun _ => by cering)

/-- **The truncated real class integrals converge**: `∫_{−M}^{M} (1/N)(R₀ + G⁺ + G⁻) → jV0`. -/
theorem jG_lim0 {Q a : ℕ} (ha0 : 0 < a) (ha : a < Q) (k : ℕ) : ∃ N0, ∀ N, N0 ≤ N →
    R.Le (norm (intI (jG0 Q a N) (jG0_uci Q a N) (negmq_abs_le N) (mq_abs_le N) + -jV0 ha0 ha)) (R.ofQ (TDLean.Constructive.Q.invSucc k)) := by
  obtain ⟨N0, h0⟩ := rz_lim (jP Q) (2 * a) (j0_hc0 ha0) (j0_hc ha) (3 * k + 2)
  obtain ⟨N1, h1⟩ := rs_lim (jP Q) jα0 jα1 (jφ_bd Q a 0 true) (3 * k + 2)
  obtain ⟨N2, h2⟩ := rs_lim (jP Q) jα0 jα1 (jφ_bd Q a 0 false) (3 * k + 2)
  refine ⟨N0 + N1 + N2, fun N hN => ?_⟩
  have U0 := rz0_uci (jP Q) (2 * a) N
  have U1 := rsG_uci (jP Q) jα0 jα1 (jφ_bd Q a 0 true) N
  have U2 := rsG_uci (jP Q) jα0 jα1 (jφ_bd Q a 0 false) N
  have e1 := intI_cmul (jc Q) (uci_add U0 (uci_add U1 U2)) (jG0_uci Q a N) (negmq_abs_le N) (mq_abs_le N)
  have e2 := intI_add U0 (uci_add U1 U2) (uci_add U0 (uci_add U1 U2)) (negmq_abs_le N) (mq_abs_le N)
  have e3 := intI_add U1 U2 (uci_add U1 U2) (negmq_abs_le N) (mq_abs_le N)
  have b0 := h0 N (by omega)
  have b1 := h1 N (by omega)
  have b2 := h2 N (by omega)
  generalize intI _ U0 (negmq_abs_le N) (mq_abs_le N) = I0 at e2 b0
  generalize intI _ U1 (negmq_abs_le N) (mq_abs_le N) = I1 at e3 b1
  generalize intI _ U2 (negmq_abs_le N) (mq_abs_le N) = I2 at e3 b2
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_trans e1 (mul_respects (eqv_refl _)
    (eqv_trans e2 (add_respects (eqv_refl _) e3)))) (eqv_refl _)) (jG0_alg _ _ _ _ _ _ _))) (R.le_trans (norm_mul_le_of (jc_norm Q))
      (R.le_trans (R.mul_le_mul_ofQ jq01 (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (norm_add_le _ _))))
        (R.le_trans (R.mul_le_mul_ofQ jq01 (rz_three k _ _ _ b0 b1 b2)) (R.le_of_eqv ?_))))
  exact RE.eqv [] (e1 := .mul (.const 1) (.const (TDLean.Constructive.Q.invSucc k))) (e2 := .const (TDLean.Constructive.Q.invSucc k)) fun _ => by hkq

end TDLean.Millennium.BSD.RVZ

-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jEcl_split0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jEcl_split0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jS_true_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms jS_true_zero

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jR0_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms jR0_zero

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jInd_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms jInd_zero

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.j0_hc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms j0_hc

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.j0_hc0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms j0_hc0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.j_rpE0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms j_rpE0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jrow0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jrow0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.j_dist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms j_dist

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jrows0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jrows0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jG0_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jG0_uci

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jG0_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jG0_alg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jG_lim0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jG_lim0
