/-
  TDLean.Spectral.Cyclotomic

  ORACLE: spectral-theory/Cyclotomic.v

  WHAT IS PROVED. Rocq defines the cyclotomic polynomials as integer coefficient lists by
  the recursion `Φ₁ = X − 1`, `Φₙ = (Xⁿ − 1) / ∏_{d ∣ n, d < n} Φ_d` (`n ≥ 2`), the quotient
  being the computable long division `PolyDivComp.pdivmod` (`Phi_f`, `Phi`, with fuel), and
  proves `cyclotomic_monic`: `Φₙ` is monic of degree `φ(n)` for `n ≥ 1`. Supporting lemmas:
  `monic_one`, `monic_Xn1` (`Xⁿ − 1` monic of degree `n`), `phi_ge_1`, `phi_lt`
  (`1 ≤ φ n < n` for `n ≥ 2`), the divisor-sum plumbing `divisors_perm`,
  `sum_properdivs_phi` (`∑_{d ∣ n, d < n} φ d = n − φ n`), and fuel independence
  `Phi_f_indep`; sanity values `Φ₁, Φ₂, Φ₃, Φ₄, Φ₆`. All 21 Rocq results are ported.

  MATHLIB IDENTIFICATIONS.
  * `toPoly_Phi`: `toPoly (Phi n) = Polynomial.cyclotomic n ℤ` for EVERY `n` (Rocq's
    `Phi 0 = [1]` matches mathlib's `cyclotomic 0 = 1`). Proof: the Rocq quotient is
    `divByMonic` (`PolyDivComp.pdivmod_eq_divByMonic`), and mathlib's
    `cyclotomic_eq_X_pow_sub_one_div` is the same recursion.
  * `properdivs n` lists `Nat.properDivisors n` (`properdivs_toFinset`).
  * `cyclotomic_monic` is then `Polynomial.cyclotomic.monic` and `natDegree_cyclotomic`
    (`cyclotomic_monic_mathlib`), and `Totient.phi = Nat.totient`.
  * Beyond Rocq — the "next brick" the Rocq file names: `prod_Phi_divisors`,
    `∏_{d ∣ n} Φ_d = Xⁿ − 1` (`n ≥ 1`, mathlib's `prod_cyclotomic_eq_X_pow_sub_one`), and the
    division in the recursion is exact: `Phi_rem_zero` (the remainder list denotes `0`).

  FINDINGS. All true as stated; nothing vacuous. The sanity values are checked by kernel
  evaluation (`decide +kernel`), as Rocq's `vm_compute`. Rocq "closed under the global
  context"; Lean results report a subset of `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PolyDivQuot
import TDLean.Spectral.Totient
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

namespace TDLean.Spectral.Cyclotomic

open scoped Polynomial
open TDLean.Spectral.IntPoly TDLean.Spectral.PolyDiv TDLean.Spectral.PolyMonic
open TDLean.Spectral.PolyDivComp TDLean.Spectral.PolyDivQuot TDLean.Spectral.Totient

/-- ORACLE (definition): spectral-theory/Cyclotomic.v : properdivs. Divisors below `n`. -/
def properdivs (n : ℕ) : List ℕ := (divisors n).filter fun d => d < n

/-- ORACLE: spectral-theory/Cyclotomic.v : monic_one. -/
theorem monic_one : monic [1] 0 :=
  ⟨rfl, fun i hi => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp [coeff]⟩

/-- ORACLE: spectral-theory/Cyclotomic.v : coeff_pconst_hi. -/
theorem coeff_pconst_hi (c : ℤ) (i : ℕ) (hi : 1 ≤ i) : coeff (pconst c) i = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp [coeff, pconst]

/-- ORACLE: spectral-theory/Cyclotomic.v : monic_Xn1. `Xⁿ − 1` is monic of degree `n`. -/
theorem monic_Xn1 (n : ℕ) (hn : 1 ≤ n) : monic (Xn1 n) n := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [Xn1, coeff_padd, coeff_pmonom_eq, coeff_pconst_hi _ _ hn, add_zero]
  · rw [Xn1, coeff_padd, coeff_pmonom_hi _ _ hi, coeff_pconst_hi _ _ (by omega), add_zero]

/-- ORACLE: spectral-theory/Cyclotomic.v : phi_ge_1. -/
theorem phi_ge_1 (n : ℕ) (hn : 1 ≤ n) : 1 ≤ phi n := by
  rw [phi_eq_totient]; exact Nat.totient_pos.mpr hn

/-- ORACLE: spectral-theory/Cyclotomic.v : phi_lt. -/
theorem phi_lt (n : ℕ) (hn : 2 ≤ n) : phi n < n := by
  rw [phi_eq_totient]; exact Nat.totient_lt n (by omega)

/-- ORACLE: spectral-theory/Cyclotomic.v : fold_add_perm. -/
theorem fold_add_perm (l l' : List ℕ) (h : l.Perm l') :
    (l.map phi).sum = (l'.map phi).sum :=
  (h.map phi).sum_eq

theorem mem_properdivs {n d : ℕ} : d ∈ properdivs n ↔ d ∣ n ∧ n ≠ 0 ∧ d < n := by
  simp [properdivs, mem_divisors, and_assoc]

/-- `properdivs n` lists mathlib's `Nat.properDivisors n`. -/
theorem properdivs_toFinset (n : ℕ) : (properdivs n).toFinset = Nat.properDivisors n := by
  ext d
  simp only [List.mem_toFinset, mem_properdivs, Nat.mem_properDivisors]
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, by omega, h3⟩

theorem properdivs_nodup (n : ℕ) : (properdivs n).Nodup := (divisors_nodup n).filter _

/-- ORACLE: spectral-theory/Cyclotomic.v : divisors_perm. -/
theorem divisors_perm (n : ℕ) (hn : 1 ≤ n) : (divisors n).Perm (n :: properdivs n) := by
  refine (List.perm_ext_iff_of_nodup (divisors_nodup n) ?_).2 fun x => ?_
  · refine List.nodup_cons.2 ⟨fun h => ?_, properdivs_nodup n⟩
    exact lt_irrefl _ (mem_properdivs.1 h).2.2
  · simp only [List.mem_cons, mem_properdivs, mem_divisors]
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_ne x n with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, lt_of_le_of_ne (Nat.le_of_dvd (by omega) h1) h⟩
    · rintro (rfl | ⟨h1, h2, -⟩)
      · exact ⟨dvd_rfl, by omega⟩
      · exact ⟨h1, h2⟩

/-- ORACLE: spectral-theory/Cyclotomic.v : sum_properdivs_phi.
`∑_{d ∣ n, d < n} φ d = n − φ n`. -/
theorem sum_properdivs_phi (n : ℕ) (hn : 1 ≤ n) :
    ((properdivs n).map phi).sum = n - phi n := by
  have hs := totient_divisor_sum n hn
  rw [fold_add_perm _ _ (divisors_perm n hn)] at hs
  simp only [List.map_cons, List.sum_cons] at hs
  omega

/-- ORACLE (definition): spectral-theory/Cyclotomic.v : Phi_f. The cyclotomic recursion,
with fuel. -/
def Phi_f : ℕ → ℕ → poly
  | 0, _ => [1]
  | _ + 1, 0 => [1]
  | _ + 1, 1 => Xn1 1
  | fl + 1, n + 2 =>
    let D := (properdivs (n + 2)).foldr (fun d acc => pmul (Phi_f fl d) acc) [1]
    (pdivmod (n + 2) (Xn1 (n + 2)) D (n + 2 - phi (n + 2))).1

/-- ORACLE (definition): spectral-theory/Cyclotomic.v : Phi. `Φₙ`. -/
def Phi (n : ℕ) : poly := Phi_f n n

/-- ORACLE: spectral-theory/Cyclotomic.v : Phi_f_SS. -/
theorem Phi_f_SS (fl m : ℕ) :
    Phi_f (fl + 1) (m + 2) =
      (pdivmod (m + 2) (Xn1 (m + 2))
        ((properdivs (m + 2)).foldr (fun d acc => pmul (Phi_f fl d) acc) [1])
        (m + 2 - phi (m + 2))).1 := rfl

/-- ORACLE: spectral-theory/Cyclotomic.v : fold_pmul_ext. -/
theorem fold_pmul_ext (F G : ℕ → poly) (l : List ℕ) (h : ∀ d ∈ l, F d = G d) :
    l.foldr (fun d acc => pmul (F d) acc) [1] = l.foldr (fun d acc => pmul (G d) acc) [1] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldr_cons]
    rw [h a List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem _ hd)]

/-- ORACLE: spectral-theory/Cyclotomic.v : properdivs_lt. -/
theorem properdivs_lt (n d : ℕ) (hd : d ∈ properdivs n) : d < n := (mem_properdivs.1 hd).2.2

/-- ORACLE: spectral-theory/Cyclotomic.v : properdivs_ge1. -/
theorem properdivs_ge1 (n d : ℕ) (hd : d ∈ properdivs n) : 1 ≤ d := by
  obtain ⟨h1, h2, -⟩ := mem_properdivs.1 hd
  exact Nat.pos_of_dvd_of_pos h1 (by omega)

/-- ORACLE: spectral-theory/Cyclotomic.v : Phi_f_indep. Fuel independence. -/
theorem Phi_f_indep (n fuel : ℕ) (hf : n ≤ fuel) : Phi_f fuel n = Phi_f n n := by
  induction n using Nat.strong_induction_on generalizing fuel with
  | _ n IH =>
    match n, fuel, hf with
    | 0, 0, _ => rfl
    | 0, _ + 1, _ => rfl
    | 1, fl + 1, _ => rfl
    | m + 2, fl + 1, hf =>
      rw [Phi_f_SS fl m, Phi_f_SS (m + 1) m]
      congr 2
      apply fold_pmul_ext
      intro d hd
      have hdlt := properdivs_lt _ _ hd
      rw [IH d hdlt fl (by omega), IH d hdlt (m + 1) (by omega)]

/-- ORACLE: spectral-theory/Cyclotomic.v : monic_fold_pmul. -/
theorem monic_fold_pmul (l : List ℕ) (h : ∀ d ∈ l, monic (Phi d) (phi d)) :
    monic (l.foldr (fun d acc => pmul (Phi d) acc) [1])
      (l.foldr (fun d acc => phi d + acc) 0) := by
  induction l with
  | nil => exact monic_one
  | cons a l ih =>
    exact monic_pmul _ _ _ _ (h a List.mem_cons_self)
      (ih fun d hd => h d (List.mem_cons_of_mem _ hd))

/-- ORACLE: spectral-theory/Cyclotomic.v : fold_phi_sum. -/
theorem fold_phi_sum (l : List ℕ) :
    l.foldr (fun d acc => phi d + acc) 0 = (l.map phi).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- The unfolding of `Phi (m+2)` with `Phi` (not `Phi_f`) on the proper divisors. -/
theorem Phi_SS (m : ℕ) :
    Phi (m + 2) = (pdivmod (m + 2) (Xn1 (m + 2))
      ((properdivs (m + 2)).foldr (fun d acc => pmul (Phi d) acc) [1])
      (m + 2 - phi (m + 2))).1 := by
  rw [Phi, Phi_f_SS]
  congr 2
  apply fold_pmul_ext
  intro d hd
  rw [Phi, Phi_f_indep d (m + 1) (by have := properdivs_lt _ _ hd; omega)]

theorem monic_Dprod (m : ℕ) (IH : ∀ d < m + 2, 1 ≤ d → monic (Phi d) (phi d)) :
    monic ((properdivs (m + 2)).foldr (fun d acc => pmul (Phi d) acc) [1])
      (m + 2 - phi (m + 2)) := by
  rw [← sum_properdivs_phi _ (by omega), ← fold_phi_sum]
  exact monic_fold_pmul _ fun d hd => IH d (properdivs_lt _ _ hd) (properdivs_ge1 _ _ hd)

theorem phi_bound (m : ℕ) : 1 ≤ m + 2 - phi (m + 2) ∧ m + 2 - phi (m + 2) ≤ m + 2 := by
  have := phi_lt (m + 2) (by omega); omega

/-- ORACLE: spectral-theory/Cyclotomic.v : cyclotomic_monic.
`Φₙ` is monic of degree `φ(n)` for `n ≥ 1`. -/
theorem cyclotomic_monic (n : ℕ) (hn : 1 ≤ n) : monic (Phi n) (phi n) := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    match n, hn with
    | 1, _ => exact monic_Xn1 1 le_rfl
    | m + 2, _ =>
      rw [Phi_SS]
      have Hm := monic_div_monic (Xn1 (m + 2)) (m + 2) _ _ (phi_bound m)
        (monic_Xn1 _ (by omega)) (monic_Dprod m IH)
      rwa [show m + 2 - (m + 2 - phi (m + 2)) = phi (m + 2) by
        have := phi_lt (m + 2) (by omega); omega] at Hm

/-! ## Identification with `Polynomial.cyclotomic` -/

theorem toPoly_one : toPoly [1] = 1 := by simp [toPoly]

theorem toPoly_fold (F : ℕ → poly) (l : List ℕ) :
    toPoly (l.foldr (fun d acc => pmul (F d) acc) [1]) = (l.map (toPoly ∘ F)).prod := by
  induction l with
  | nil => exact toPoly_one
  | cons a l ih => simp [toPoly_pmul, ih]

/-- **Rocq's `Phi n` is mathlib's `cyclotomic n ℤ`**, for every `n`. -/
theorem toPoly_Phi (n : ℕ) : toPoly (Phi n) = Polynomial.cyclotomic n ℤ := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    match n with
    | 0 => simp [Phi, Phi_f, toPoly]
    | 1 => simp [Phi, Phi_f, toPoly_Xn1]
    | m + 2 =>
      have hIH : ∀ d < m + 2, 1 ≤ d → monic (Phi d) (phi d) :=
        fun d _ hd => cyclotomic_monic d hd
      rw [Phi_SS, (pdivmod_eq_divByMonic _ _ (phi_bound m).1 (monic_Dprod m hIH) _ _
        (monic_Xn1 _ (by omega)).2).1, toPoly_Xn1, toPoly_fold,
        Polynomial.cyclotomic_eq_X_pow_sub_one_div (by omega),
        ← properdivs_toFinset, List.prod_toFinset _ (properdivs_nodup _)]
      congr 2
      refine List.map_congr_left fun d hd => ?_
      exact IH d (properdivs_lt _ _ hd)

/-- `cyclotomic_monic` in `ℤ[X]`: mathlib's `cyclotomic.monic`, `natDegree_cyclotomic`. -/
theorem cyclotomic_monic_mathlib (n : ℕ) :
    (toPoly (Phi n)).Monic ∧ (toPoly (Phi n)).natDegree = phi n := by
  rw [toPoly_Phi, phi_eq_totient]
  exact ⟨Polynomial.cyclotomic.monic n ℤ, Polynomial.natDegree_cyclotomic n ℤ⟩

/-- Beyond Rocq (the "next brick"): `∏_{d ∣ n} Φ_d = Xⁿ − 1` for `n ≥ 1`
(mathlib's `prod_cyclotomic_eq_X_pow_sub_one`). -/
theorem prod_Phi_divisors (n : ℕ) (hn : 1 ≤ n) :
    ((divisors n).map (toPoly ∘ Phi)).prod = toPoly (Xn1 n) := by
  rw [← List.prod_toFinset _ (divisors_nodup n), divisors_toFinset, toPoly_Xn1,
    ← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega)]
  exact Finset.prod_congr rfl fun d _ => toPoly_Phi d

/-- Beyond Rocq: the division defining `Φₙ` (`n ≥ 2`) is exact — the remainder denotes `0`. -/
theorem Phi_rem_zero (m : ℕ) :
    toPoly (pdivmod (m + 2) (Xn1 (m + 2))
      ((properdivs (m + 2)).foldr (fun d acc => pmul (Phi d) acc) [1])
      (m + 2 - phi (m + 2))).2 = 0 := by
  have hD := monic_Dprod m fun d _ hd => cyclotomic_monic d hd
  rw [(pdivmod_eq_divByMonic _ _ (phi_bound m).1 hD _ _ (monic_Xn1 _ (by omega)).2).2,
    Polynomial.modByMonic_eq_zero_iff_dvd ((monic_iff _ _).1 hD).1, toPoly_Xn1, toPoly_fold,
    ← List.prod_toFinset _ (properdivs_nodup _), properdivs_toFinset,
    ← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < m + 2) ℤ,
    ← Nat.cons_self_properDivisors (by omega), Finset.prod_cons]
  have hp : (m + 2).properDivisors.prod (toPoly ∘ Phi) =
      ∏ x ∈ (m + 2).properDivisors, Polynomial.cyclotomic x ℤ :=
    Finset.prod_congr rfl fun d _ => toPoly_Phi d
  rw [hp]
  exact dvd_mul_left _ _

/-! ## Sanity values -/

/-- ORACLE: spectral-theory/Cyclotomic.v : Phi_1_val. `Φ₁ = X − 1`. -/
theorem Phi_1_val : Phi 1 = [-1, 1] := by decide +kernel

/-- ORACLE: spectral-theory/Cyclotomic.v : Phi_2_val. `Φ₂ = X + 1`. -/
theorem Phi_2_val : Phi 2 = [1, 1] := by decide +kernel

/-- ORACLE: spectral-theory/Cyclotomic.v : Phi_3_val. `Φ₃ = X² + X + 1`. -/
theorem Phi_3_val : Phi 3 = [1, 1, 1] := by decide +kernel

/-- ORACLE: spectral-theory/Cyclotomic.v : Phi_4_val. `Φ₄ = X² + 1`. -/
theorem Phi_4_val : Phi 4 = [1, 0, 1] := by decide +kernel

/-- ORACLE: spectral-theory/Cyclotomic.v : Phi_6_val. `Φ₆ = X² − X + 1`. -/
theorem Phi_6_val : Phi 6 = [1, -1, 1] := by decide +kernel

end TDLean.Spectral.Cyclotomic
