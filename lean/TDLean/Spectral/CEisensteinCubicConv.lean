/-
  TDLean.Spectral.CEisensteinCubicConv

  ORACLE: spectral-theory/CEisensteinCubicConv.v

  What the Rocq file proves. Euler's criterion for cubes in `ℤ[ω]`, both directions:
  * `cube_root_of_unity_is_cube`: in `(ℤ/p)^×` with `3 ∣ p − 1`, `r^{(p−1)/3} = 1` implies
    `r = s³` (a primitive root `g`, `r = gⁱ`, and `(p−1) ∣ i(p−1)/3` forces `3 ∣ i`);
  * `cubic_residue_converse`: for `N(π) = p` prime, `π ∣ t − ω`, `π ∤ α`:
    `α^{(p−1)/3} ≡ 1 (mod π)` implies `α ≡ β³ (mod π)` for some `π ∤ β` (transport through
    the integer representative of `α` mod `π`);
  * `euler_criterion_cubic`: `α^{(p−1)/3} ≡ 1 (mod π) ↔ α` is a cube mod `π` (`π ∤ α`).

  How far this goes toward cubic reciprocity: no further than this. The file proves that the
  cubic residue symbol detects cubic residues (its kernel is exactly the cubes). There are no
  Gauss or Jacobi sums, no primary-prime normalisation used, and no reciprocity law
  `χ_π(λ) = χ_λ(π)` in the Rocq file or here.

  mathlib identifications. `pw p r k = 1` is `(r : ZMod p)^k = 1` (`ZmodOrder.pw_eq_one_iff`);
  the residue field `ℤ[ω] ⧸ (π)` is `ZMod p` (`CEisensteinResidue.residueEquiv`). In the language
  of the wave-9 monoid hom `cubicSymbol : (ℤ[ω] ⧸ (π))ˣ →* rootsOfUnity 3`, the criterion is
  `χ_π(u) = 1 ↔ ∃ v, v³ = u` (`cubicSymbol_eq_one_iff`), i.e. `ker χ_π` is the subgroup of
  cubes; in `(ZMod p)ˣ` it is `units_cube_iff`.

  Findings. All true as stated. `7 ≤ p` is implied by `p` prime and `3 ∣ p − 1`
  (`CEisensteinSplit.seven_le`). As in the Rocq file, the witness `t` (`π ∣ t − ω`) is what
  identifies the residue field with `ZMod p`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEisensteinCubicSupp

namespace TDLean.Spectral.CEisensteinCubicConv

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv TDLean.Spectral.CEisensteinGcd
  TDLean.Spectral.CEisensteinResidue TDLean.Spectral.CEisensteinFermat
  TDLean.Spectral.CEisensteinCubicMul TDLean.Spectral.CEisensteinCubicSupp
  TDLean.Spectral.ZmodOrder TDLean.Spectral.PrimitiveRoot
open TDLean.Spectral.CEisensteinUnits (edvd edvd_iff_dvd)

/-! ## A. the group-theoretic core, inside `ℤ/p` -/

/-- ORACLE: spectral-theory/CEisensteinCubicConv.v : cube_root_of_unity_is_cube. -/
theorem cube_root_of_unity_is_cube (p r : ℕ) (Hp : p.Prime) (_Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1)
    (Hr : 1 ≤ r ∧ r ≤ p - 1) (Hroot : pw p r ((p - 1) / 3) = 1) :
    ∃ s, (1 ≤ s ∧ s ≤ p - 1) ∧ pw p s 3 = r := by
  have hp2 := Hp.two_le
  obtain ⟨q, hq⟩ := Hdiv
  have hq3 : (p - 1) / 3 = q := by omega
  rw [hq3] at Hroot
  have Hfer : pw p r (p - 1) = 1 := by
    rw [hq, show 3 * q = q * 3 by ring, pw_mul_exp, Hroot]; exact pw_1 p 3 hp2
  obtain ⟨g, hg, hgord⟩ := units_cyclic p Hp
  obtain ⟨i, -, hgi⟩ := root_is_power p g (p - 1) r Hp hg hgord Hr Hfer
  have H3i : 3 ∣ i := by
    have hgq : pw p g (i * q) = 1 := by rw [pw_mul_exp, hgi]; exact Hroot
    have hd := ord_divides p g (i * q) Hp hg hgq
    rw [hgord, hq] at hd
    have hq0 : 0 < q := by omega
    obtain ⟨c, hc⟩ := hd
    exact ⟨c, by nlinarith⟩
  obtain ⟨c, rfl⟩ := H3i
  exact ⟨pw p g c, pw_unit p g c Hp hg, by rw [← pw_mul_exp, mul_comm]; exact hgi⟩

/-! ## B. transport to `ℤ[ω]` -/

/-- ORACLE: spectral-theory/CEisensteinCubicConv.v : cubic_residue_converse. -/
theorem cubic_residue_converse (p : ℕ) (π : Eis) (t : ℤ) (α : Eis) (Hp : p.Prime)
    (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p) (Ht : edvd π (esub (eZ t) eom))
    (Hna : ¬ edvd π α) (Hsym : econg π (epow α ((p - 1) / 3)) eone) :
    ∃ β, ¬ edvd π β ∧ econg π α (epow β 3) := by
  haveI := Fact.mk Hp
  have hp2 := Hp.two_le
  set e := residueEquiv π p t Hp Hn Ht
  set x : ZMod p := e.symm (Ideal.Quotient.mk (piIdeal π) (toQA α)) with hx
  have hmk : ∀ z : Eis, edvd π z ↔ Ideal.Quotient.mk (piIdeal π) (toQA z) = 0 := fun z => by
    rw [edvd_iff_dvd, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hx0 : x ≠ 0 := by
    intro h; apply Hna; rw [hmk]
    have := congrArg e h; simpa [hx] using this
  have hex : e x = Ideal.Quotient.mk (piIdeal π) (toQA α) := by simp [hx]
  -- the symbol hypothesis in `ZMod p`
  have hxk : x ^ ((p - 1) / 3) = 1 := by
    rw [econg_iff_mk, toQA_epow, map_pow, toQA_eone, map_one, ← hex, ← map_pow] at Hsym
    exact e.injective (by rw [Hsym, map_one])
  set r := x.val with hr
  have hrx : (r : ZMod p) = x := ZMod.natCast_zmod_val x
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.2 fun h => hx0 ((ZMod.val_eq_zero x).1 h)
  have hrp : r ≤ p - 1 := by have := ZMod.val_lt x; omega
  have hpw : pw p r ((p - 1) / 3) = 1 := by
    rw [pw_eq_one_iff p r _ hp2, hrx]; exact hxk
  obtain ⟨s, hs, hs3⟩ := cube_root_of_unity_is_cube p r Hp Hp7 Hdiv ⟨hr1, hrp⟩ hpw
  have hs3' : (s : ZMod p) ^ 3 = x := by
    rw [← hrx, ← hs3, pw, ZMod.natCast_mod, Nat.cast_pow]
  refine ⟨eZ s, fun hd => ?_, ?_⟩
  · rw [hmk, toQA_eZ, show ((s : ℤ) : EisQA) = ((s : ℕ) : EisQA) by push_cast; rfl,
      ← residueEquiv_natCast π p t Hp Hn Ht s, map_eq_zero_iff _ e.injective,
      ZMod.natCast_eq_zero_iff] at hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  · rw [econg_iff_mk, toQA_epow, map_pow, toQA_eZ,
      show ((s : ℤ) : EisQA) = ((s : ℕ) : EisQA) by push_cast; rfl,
      ← residueEquiv_natCast π p t Hp Hn Ht s, ← map_pow, hs3', hex]

/-! ## C. Euler's criterion for cubes, both ways -/

/-- ORACLE: spectral-theory/CEisensteinCubicConv.v : euler_criterion_cubic. -/
theorem euler_criterion_cubic (p : ℕ) (π : Eis) (t : ℤ) (α : Eis) (Hp : p.Prime)
    (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p) (Ht : edvd π (esub (eZ t) eom))
    (Hna : ¬ edvd π α) :
    econg π (epow α ((p - 1) / 3)) eone ↔ ∃ β, ¬ edvd π β ∧ econg π α (epow β 3) := by
  refine ⟨cubic_residue_converse p π t α Hp Hp7 Hdiv Hn Ht Hna, fun ⟨β, hnb, hc⟩ => ?_⟩
  exact econg_trans π _ (epow (epow β 3) ((p - 1) / 3)) _ (econg_pow π _ _ _ hc)
    (cubic_symbol_cube p π t β Hp Hp7 Hdiv Hn Ht hnb)

/-! ## mathlib form: the kernel of the cubic residue symbol is the cubes -/

/-- `χ_π(u) = 1 ↔ u` is a cube in `(ℤ[ω] ⧸ (π))ˣ`. -/
theorem cubicSymbol_eq_one_iff (π : Eis) (p : ℕ) (t : ℤ) (hp : p.Prime) (hn : enorm π = p)
    (ht : edvd π (esub (eZ t) eom)) (hd : 3 ∣ p - 1) (u : (Res π)ˣ) :
    cubicSymbol π p t hp hn ht hd u = 1 ↔ ∃ v : (Res π)ˣ, v ^ 3 = u := by
  haveI := Fact.mk hp
  haveI : Nontrivial (Res π) := (residueEquiv π p t hp hn ht).symm.toEquiv.nontrivial
  constructor
  · intro h1
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (u : Res π)
    set α := toQA.symm q
    have hαq : toQA α = q := RingEquiv.apply_symm_apply _ _
    have hα : ¬ edvd π α := by
      rw [edvd_iff_dvd, hαq, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, hq]
      exact u.ne_zero
    have hsym : econg π (epow α ((p - 1) / 3)) eone := by
      rw [econg_iff_cubicSymbol π p t hp hn ht hd α eone u (by rw [hαq, hq]), h1]; rfl
    obtain ⟨β, hβ, hc⟩ := cubic_residue_converse p π t α hp (CEisensteinSplit.seven_le p hp hd)
      hd hn ht hα hsym
    obtain ⟨v, hv⟩ := isUnit_mk_of_not_edvd π p t hp hn ht β hβ
    refine ⟨v, Units.ext ?_⟩
    rw [econg_iff_mk, toQA_epow, map_pow, ← hv, hαq, hq] at hc
    simpa using hc.symm
  · rintro ⟨v, rfl⟩; exact cubicSymbol_cube π p t hp hn ht hd v

/-- The same in `(ZMod p)ˣ` (via the residue field `ℤ[ω] ⧸ (π) ≃ ZMod p`): for `3 ∣ p − 1`,
`u^{(p−1)/3} = 1 ↔ u` is a cube. -/
theorem units_cube_iff (p : ℕ) (hp : p.Prime) (hd : 3 ∣ p - 1) (u : (ZMod p)ˣ) :
    u ^ ((p - 1) / 3) = 1 ↔ ∃ v : (ZMod p)ˣ, v ^ 3 = u := by
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  constructor
  · intro h
    set r := (u : ZMod p).val
    have hrx : (r : ZMod p) = u := ZMod.natCast_zmod_val _
    have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.2 fun h0 => u.ne_zero ((ZMod.val_eq_zero _).1 h0)
    have hrp : r ≤ p - 1 := by have := ZMod.val_lt (u : ZMod p); omega
    have hpw : pw p r ((p - 1) / 3) = 1 := by
      rw [pw_eq_one_iff p r _ hp2, hrx, ← Units.val_pow_eq_pow_val, h, Units.val_one]
    obtain ⟨s, hs, hs3⟩ := cube_root_of_unity_is_cube p r hp (CEisensteinSplit.seven_le p hp hd)
      hd ⟨hr1, hrp⟩ hpw
    have hs0 : (s : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h0 => absurd (Nat.le_of_dvd (by omega) h0)
        (by omega)
    refine ⟨Units.mk0 _ hs0, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← hrx, ← hs3, pw, ZMod.natCast_mod,
      Nat.cast_pow]
  · rintro ⟨v, rfl⟩
    obtain ⟨k, hk⟩ := hd
    rw [← pow_mul, show 3 * ((p - 1) / 3) = p - 1 by omega]
    exact ZMod.units_pow_card_sub_one_eq_one p v

end TDLean.Spectral.CEisensteinCubicConv
