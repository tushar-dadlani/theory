/-
  TDLean.Spectral.CEisensteinSum

  ORACLE: spectral-theory/CEisensteinSum.v

  What the Rocq file proves. Sums over `𝔽_p` with values in `ℤ[ω]`, and the orthogonality of
  the cubic character:
  * `Esum f l` (a right fold of `eadd` over `map f l`) with its fold algebra: `Esum_nil`,
    `Esum_cons`, `Esum_ext`, `Esum_scale_l`, permutation invariance (`fold_eadd_perm`,
    `Esum_perm`), and reindexing `{1, …, p−1}` by multiplication by a unit
    (`Esum_reindex_mul`, from `ZmodPStar.units_perm`); `esub_eq_zero`.
  * For `N(π) = p` prime, `3 ∣ p − 1`, `π ∣ t − ω` (section hypotheses; `7 ≤ p` is implied,
    `CEisensteinSplit.seven_le`): `chiv` depends only on the class mod `π` (`chiv_cong_eq`), so
    integers congruent mod `p` have the same character (`econg_eZ_of_dvd`, `chiv_mod`);
    `π ∤ a` for `1 ≤ a ≤ p − 1` (`pi_ndvd_small`); a primitive root is not a cube, so the
    character is nontrivial (`econg_eone_pw`, `chiv_nontrivial`); and
    `Σ_{t=1}^{p−1} χ(t) = 0` (`char_sum_zero`), also over `0, …, p − 1`
    (`char_sum_zero_full`). Helpers `Hpi0`, `Hpip`.

  How far toward cubic reciprocity. Only this orthogonality. No Gauss sum, no Jacobi sum, no
  `J(χ, χ)` evaluation and no reciprocity law is defined or proved in the Rocq file (or here):
  the header calls this the layer "the whole sum layer rests on", but the layer itself is
  not in the file. With waves 9–12 (`CEisensteinFermat.cubicSymbol`, `CEisensteinCubicFun.chiv`,
  `CEisensteinCubicConv`: the kernel is the cubes) the state is: the cubic residue character
  exists as a hom, its kernel is the cubes, and it sums to zero.

  mathlib identifications (`toQA : Eis ≃+* QuadraticAlgebra ℤ (-1) (-1)`).
  * `Esum f l` is the list sum `(l.map (toQA ∘ f)).sum` (`toQA_Esum`), and over
    `{1, …, p−1}` the Finset sum `∑ n ∈ Ico 1 p` (`toQA_Esum_range'`); `fold_eadd_perm` is
    `List.Perm.sum_eq`.
  * `char_sum_zero` is mathlib's `sum_hom_units_eq_zero` (a nontrivial hom from a finite
    group into a domain sums to zero) for the cubic residue symbol pulled back to `(ZMod p)ˣ`
    through the residue field `ZMod p ≃+* ℤ[ω] ⧸ (π)`: `cubicSymbol_sum_eq_zero`
    (nontriviality: `cubicSymbol_units_ne_one`, by a generator of the cyclic `(ZMod p)ˣ`).

  Findings. All true as stated, not vacuous. `Hp7 : 7 ≤ p` is implied by the other section
  hypotheses; `Ht` is needed only through `chiv_cong`/`chiv_mul`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEisensteinCubicFun
import TDLean.Spectral.CEisensteinCubicConv
import TDLean.Spectral.ZmodPStar
import TDLean.Spectral.Totient
import Mathlib.RingTheory.IntegralDomain

namespace TDLean.Spectral.CEisensteinSum

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv TDLean.Spectral.CEisensteinGcd
  TDLean.Spectral.CEisensteinResidue TDLean.Spectral.CEisensteinFermat
  TDLean.Spectral.CEisensteinCubicMul TDLean.Spectral.CEisensteinCubicFun
  TDLean.Spectral.ZmodOrder TDLean.Spectral.PrimitiveRoot
open TDLean.Spectral.CEisensteinUnits (edvd edvd_iff_dvd)

/-! ## A. the sum, and its fold algebra -/

/-- ORACLE: spectral-theory/CEisensteinSum.v : Esum. -/
def Esum (f : ℕ → Eis) (l : List ℕ) : Eis := (l.map f).foldr eadd ezero

/-- ORACLE: spectral-theory/CEisensteinSum.v : Esum_nil. -/
theorem Esum_nil (f : ℕ → Eis) : Esum f [] = ezero := rfl

/-- ORACLE: spectral-theory/CEisensteinSum.v : Esum_cons. -/
theorem Esum_cons (f : ℕ → Eis) (x : ℕ) (l : List ℕ) : Esum f (x :: l) = eadd (f x) (Esum f l) :=
  rfl

/-- A right fold of `eadd` is the list sum in `ℤ[ω]`. -/
theorem toQA_foldr (l : List Eis) : toQA (l.foldr eadd ezero) = (l.map toQA).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.foldr_cons, toQA_eadd, ih]

/-- Bridge: `Esum f l` is the list sum of `toQA ∘ f`. -/
theorem toQA_Esum (f : ℕ → Eis) (l : List ℕ) :
    toQA (Esum f l) = (l.map fun x => toQA (f x)).sum := by
  rw [Esum, toQA_foldr, List.map_map]; rfl

/-- Bridge: over `{1, …, p−1}`, `Esum` is the Finset sum over `Ico 1 p`. -/
theorem toQA_Esum_range' (f : ℕ → Eis) (p : ℕ) (hp : 1 ≤ p) :
    toQA (Esum f (List.range' 1 (p - 1))) = ∑ n ∈ Finset.Ico 1 p, toQA (f n) := by
  rw [toQA_Esum, ← List.sum_toFinset _ List.nodup_range', Totient.range'_toFinset,
    Nat.sub_add_cancel hp]

/-- ORACLE: spectral-theory/CEisensteinSum.v : Esum_ext. -/
theorem Esum_ext (f h : ℕ → Eis) (l : List ℕ) (He : ∀ x ∈ l, f x = h x) :
    Esum f l = Esum h l := by
  unfold Esum; rw [List.map_congr_left He]

/-- ORACLE: spectral-theory/CEisensteinSum.v : Esum_scale_l. -/
theorem Esum_scale_l (c : Eis) (f : ℕ → Eis) (l : List ℕ) :
    Esum (fun x => emul c (f x)) l = emul c (Esum f l) := by
  apply toQA_injective
  simp only [toQA_Esum, toQA_emul, List.sum_map_mul_left]

/-- ORACLE: spectral-theory/CEisensteinSum.v : fold_eadd_perm. (`List.Perm.sum_eq`.) -/
theorem fold_eadd_perm (l1 l2 : List Eis) (H : l1.Perm l2) :
    l1.foldr eadd ezero = l2.foldr eadd ezero := by
  apply toQA_injective; rw [toQA_foldr, toQA_foldr]; exact (H.map _).sum_eq

/-- ORACLE: spectral-theory/CEisensteinSum.v : Esum_perm. -/
theorem Esum_perm (f : ℕ → Eis) (l1 l2 : List ℕ) (H : l1.Perm l2) : Esum f l1 = Esum f l2 :=
  fold_eadd_perm _ _ (H.map f)

/-- ORACLE: spectral-theory/CEisensteinSum.v : Esum_reindex_mul. -/
theorem Esum_reindex_mul (f : ℕ → Eis) (b p : ℕ) (Hp : p.Prime) (Hb : ¬ p ∣ b) :
    Esum f (List.range' 1 (p - 1)) =
      Esum (fun x => f ((b * x) % p)) (List.range' 1 (p - 1)) := by
  unfold Esum
  rw [show (fun x => f ((b * x) % p)) = f ∘ (fun x => (b * x) % p) from rfl, ← List.map_map]
  exact fold_eadd_perm _ _ ((ZmodPStar.units_perm p b Hp Hb).symm.map f)

/-- ORACLE: spectral-theory/CEisensteinSum.v : esub_eq_zero. -/
theorem esub_eq_zero (x y : Eis) (H : esub x y = ezero) : x = y := by
  apply toQA_injective
  have := congrArg toQA H
  rw [toQA_esub, toQA_ezero] at this
  exact sub_eq_zero.1 this

/-! ## B. the character depends only on the residue class -/

section Sums

variable {p : ℕ} {π : Eis} {t : ℤ}

/-- ORACLE: spectral-theory/CEisensteinSum.v : Hpi0. -/
theorem Hpi0 (Hp : p.Prime) (Hn : enorm π = p) : π ≠ ezero := pi_ne0 Hp Hn

/-- ORACLE: spectral-theory/CEisensteinSum.v : Hpip. -/
theorem Hpip (Hn : enorm π = p) : edvd π (eZ p) := pi_dvd_p π p Hn

/-- ORACLE: spectral-theory/CEisensteinSum.v : chiv_cong_eq. -/
theorem chiv_cong_eq (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t) eom)) (a b : Eis) (Hab : econg π a b) :
    chiv p π a = chiv p π b := by
  by_cases Ha : edvd π a
  · have Hb : edvd π b := by
      have E : b = esub a (esub a b) := by
        apply toQA_injective; simp only [toQA_esub]; ring
      rw [E]; exact edvd_sub _ _ _ Ha Hab
    rw [chiv_zero Hp Hn a Ha, chiv_zero Hp Hn b Hb]
  have Hb : ¬ edvd π b := by
    intro Hc; apply Ha
    have E : a = eadd (esub a b) b := by
      apply toQA_injective; simp only [toQA_esub, toQA_eadd]; ring
    rw [E]; exact edvd_add _ _ _ Hab Hc
  exact cuberoot_unique π p (epow a ((p - 1) / 3)) _ _ Hn (by exact_mod_cast Hp7)
    (chiv_cuberoot Hp Hn a Ha) (chiv_cuberoot Hp Hn b Hb) (chiv_cong Hp Hp7 Hdiv Hn Ht a Ha)
    (econg_trans π _ (epow b ((p - 1) / 3)) _ (econg_pow π a b _ Hab)
      (chiv_cong Hp Hp7 Hdiv Hn Ht b Hb))

/-- ORACLE: spectral-theory/CEisensteinSum.v : econg_eZ_of_dvd. -/
theorem econg_eZ_of_dvd (Hp : p.Prime) (Hn : enorm π = p) (m n : ℤ) (H : (p : ℤ) ∣ m - n) :
    econg π (eZ m) (eZ n) := by
  unfold econg; rw [← eZ_sub]
  exact (int_cong_iff π p (m - n) ((EuclidPrimes.zprime_natCast_iff p).2 Hp) Hn
    (Hpip Hn)).2 H

/-- ORACLE: spectral-theory/CEisensteinSum.v : chiv_mod. -/
theorem chiv_mod (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t) eom)) (n : ℕ) :
    chiv p π (eZ ((n % p : ℕ) : ℤ)) = chiv p π (eZ (n : ℤ)) := by
  apply chiv_cong_eq Hp Hp7 Hdiv Hn Ht
  apply econg_eZ_of_dvd Hp Hn
  push_cast
  exact (Int.emod_emod_of_dvd n dvd_rfl ▸ (Int.mod_modEq (n : ℤ) p).symm.dvd)

/-! ## C. nontriviality: a primitive root is not a cube -/

/-- ORACLE: spectral-theory/CEisensteinSum.v : pi_ndvd_small. -/
theorem pi_ndvd_small (Hp : p.Prime) (Hn : enorm π = p) (a : ℕ) (Ha : 1 ≤ a ∧ a ≤ p - 1) :
    ¬ edvd π (eZ a) := by
  intro Hc
  have h := (int_cong_iff π p a ((EuclidPrimes.zprime_natCast_iff p).2 Hp) Hn (Hpip Hn)).1 Hc
  have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 h)
  have := Hp.two_le
  omega

/-- ORACLE: spectral-theory/CEisensteinSum.v : econg_eone_pw. -/
theorem econg_eone_pw (Hp : p.Prime) (Hn : enorm π = p) (a k : ℕ)
    (H : econg π (epow (eZ a) k) eone) : pw p a k = 1 := by
  rw [epow_eZ, ← eZ_one] at H
  unfold econg at H; rw [← eZ_sub] at H
  have hd := (int_cong_iff π p _ ((EuclidPrimes.zprime_natCast_iff p).2 Hp) Hn (Hpip Hn)).1 H
  rw [pw_eq_one_iff p a k Hp.two_le]
  have : (((a : ℤ) ^ k - 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
  push_cast at this
  exact sub_eq_zero.1 this

/-- ORACLE: spectral-theory/CEisensteinSum.v : chiv_nontrivial. -/
theorem chiv_nontrivial (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t) eom)) :
    ∃ c : ℕ, (1 ≤ c ∧ c ≤ p - 1) ∧ chiv p π (eZ c) ≠ eone := by
  obtain ⟨g, Hg, Hgord⟩ := units_cyclic p Hp
  refine ⟨g, Hg, fun Hc => ?_⟩
  have Hcong : econg π (epow (eZ g) ((p - 1) / 3)) eone := by
    rw [← Hc]; exact chiv_cong Hp Hp7 Hdiv Hn Ht _ (pi_ndvd_small Hp Hn g Hg)
  have Hpw := econg_eone_pw Hp Hn g _ Hcong
  obtain ⟨q, hq⟩ := Hdiv
  have Hq3 : (p - 1) / 3 = q := by omega
  rw [Hq3] at Hpw
  have Hle := ord_least p g q Hp Hg (by omega) Hpw
  omega

/-! ## D. orthogonality -/

/-- ORACLE: spectral-theory/CEisensteinSum.v : char_sum_zero.
`Σ_{t=1}^{p−1} χ_π(t) = 0`. -/
theorem char_sum_zero (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t) eom)) :
    Esum (fun n => chiv p π (eZ n)) (List.range' 1 (p - 1)) = ezero := by
  set S := Esum (fun n => chiv p π (eZ n)) (List.range' 1 (p - 1)) with hS
  obtain ⟨c, Hc, Hc1⟩ := chiv_nontrivial Hp Hp7 Hdiv Hn Ht
  have Hcd : ¬ p ∣ c := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have Hre := Esum_reindex_mul (fun n => chiv p π (eZ n)) c p Hp Hcd
  have Hpull : Esum (fun x => chiv p π (eZ (((c * x) % p : ℕ) : ℤ))) (List.range' 1 (p - 1))
      = emul (chiv p π (eZ c)) S := by
    rw [hS, ← Esum_scale_l]
    apply Esum_ext; intro x _
    rw [chiv_mod Hp Hp7 Hdiv Hn Ht, Nat.cast_mul, eZ_mul, chiv_mul Hp Hp7 Hdiv Hn Ht]
  rw [← hS, Hpull] at Hre
  have Hz : emul (esub eone (chiv p π (eZ c))) S = ezero := by
    apply toQA_injective
    have := congrArg toQA Hre
    rw [toQA_emul] at this
    rw [toQA_emul, toQA_esub, toQA_eone, toQA_ezero, sub_mul, one_mul, ← this, sub_self]
  rcases CEisensteinUFD.emul_eq_zero _ _ Hz with E | E
  · exact absurd (esub_eq_zero _ _ E).symm Hc1
  · exact E

/-- ORACLE: spectral-theory/CEisensteinSum.v : char_sum_zero_full. -/
theorem char_sum_zero_full (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t) eom)) :
    Esum (fun n => chiv p π (eZ n)) (List.range' 0 p) = ezero := by
  have Hs : List.range' 0 p = 0 :: List.range' 1 (p - 1) := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := Hp.two_le; omega⟩
    rfl
  rw [Hs, Esum_cons, char_sum_zero Hp Hp7 Hdiv Hn Ht,
    chiv_zero Hp Hn _ ((edvd_iff_dvd _ _).2 (by simp [toQA_eZ]))]
  rfl

/-! ## mathlib form: `sum_hom_units_eq_zero` for the cubic residue symbol -/

/-- The cubic residue symbol pulled back to `(ZMod p)ˣ` through the residue field
`ZMod p ≃+* ℤ[ω] ⧸ (π)`, as a hom into the residue field. -/
noncomputable def cubicSymbolZMod (Hp : p.Prime) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t) eom)) (Hdiv : 3 ∣ p - 1) : (ZMod p)ˣ →* Res π :=
  (Units.coeHom (Res π)).comp ((rootsOfUnity 3 (Res π)).subtype.comp
    ((cubicSymbol π p t Hp Hn Ht Hdiv).comp
      (Units.map (residueEquiv π p t Hp Hn Ht).toRingHom.toMonoidHom)))

theorem cubicSymbolZMod_apply (Hp : p.Prime) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t) eom)) (Hdiv : 3 ∣ p - 1) (u : (ZMod p)ˣ) :
    cubicSymbolZMod Hp Hn Ht Hdiv u = residueEquiv π p t Hp Hn Ht (u : ZMod p) ^ ((p - 1) / 3) :=
  cubicSymbol_coe π p t Hp Hn Ht Hdiv _

/-- The cubic residue symbol is a nontrivial character (a generator of `(ZMod p)ˣ` is not a
cube). -/
theorem cubicSymbol_units_ne_one (Hp : p.Prime) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t) eom)) (Hdiv : 3 ∣ p - 1) : cubicSymbolZMod Hp Hn Ht Hdiv ≠ 1 := by
  haveI := Fact.mk Hp
  have hp7 := CEisensteinSplit.seven_le p Hp Hdiv
  intro h
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have h1 := DFunLike.congr_fun h g
  rw [cubicSymbolZMod_apply, MonoidHom.one_apply, ← map_pow,
    (residueEquiv π p t Hp Hn Ht).map_eq_one_iff] at h1
  have : g ^ ((p - 1) / 3) = 1 := Units.ext (by simpa using h1)
  have hdvd := orderOf_dvd_of_pow_eq_one this
  rw [hord] at hdvd
  have := Nat.le_of_dvd (by omega) hdvd
  omega

/-- mathlib form of `char_sum_zero`: the cubic residue symbol, as a character of `(ZMod p)ˣ`
with values in the residue field, sums to zero (`sum_hom_units_eq_zero`). -/
theorem cubicSymbol_sum_eq_zero [NeZero p] (Hp : p.Prime) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t) eom)) (Hdiv : 3 ∣ p - 1) :
    ∑ u : (ZMod p)ˣ, cubicSymbolZMod Hp Hn Ht Hdiv u = 0 := by
  haveI := Fact.mk Hp
  haveI : IsDomain (Res π) :=
    MulEquiv.isDomain (ZMod p) (residueEquiv π p t Hp Hn Ht).symm.toMulEquiv
  exact sum_hom_units_eq_zero _ (cubicSymbol_units_ne_one Hp Hn Ht Hdiv)

end Sums

end TDLean.Spectral.CEisensteinSum
