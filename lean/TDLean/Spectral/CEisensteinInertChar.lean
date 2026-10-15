/-
  TDLean.Spectral.CEisensteinInertChar

  ORACLE: spectral-theory/CEisensteinInertChar.v

  WHAT IS PROVED. All 14 Rocq results and the definition `chiq`. For a rational prime
  `q ≡ 2 (mod 3)` (inert in `ℤ[ω]`), `chiq q a := chiv (q·q) q a` is the cubic residue symbol
  modulo `q`, reusing `CEisensteinCubicFun.chiv` with the norm `q²`:
  * `a^{(q²−1)/3}` is congruent mod `q` to exactly one of `1, ω, ω²` (`inert_trichotomy`);
  * `chiq` is `0` on multiples of `q` (`chiq_zero`), a cube root of unity otherwise
    (`chiq_cuberoot`), congruent to `a^{(q²−1)/3}` (`chiq_cong`), completely multiplicative
    (`chiq_mul`), and commutes with conjugation on `q ∤ a` (`chiq_conj`);
  * the helpers `econj_sub'`, `cuberoot_conj2`, `qq_norm`, `qq_ge7`, `q_irr`, `q_ne0`, `k3`,
    `econg_conj`.

  MATHLIB IDENTIFICATIONS (beyond Rocq). `inertSymbol : (ℤ[ω] ⧸ (q))ˣ →* rootsOfUnity 3`,
  `u ↦ u^{(q²−1)/3}` (well defined by `CEisensteinInertFermat.inert_fermat_mk`); the class of
  `chiq q α` is `inertSymbol` of the class of `α` (`chiq_eq_inertSymbol`). Also beyond Rocq:
  the consequence the Rocq header announces, `χ_q(m) = 1` for every rational integer `m` with
  `q ∤ m` (`chiq_int`), from `chiq_conj` and `conj m = m`.

  FINDINGS. All true as stated, none vacuous. The header's claim "q ≥ 5 IS REQUIRED" is false
  for the mathematics: it is only an artifact of reusing `cubic_symbol_unique`/`cuberoot_unique`
  (stated for norm `≥ 7`). The three cube roots are distinct modulo every rational prime `q`
  (`q² ∤ 3`, `cube_roots_distinct_q`), so every result here except `qq_ge7` holds for all
  primes `q ≡ 2 (mod 3)`, including `q = 2` (where `chiq 2 a` is the class of `a` in
  `𝔽₄ = ℤ[ω]/(2)`); the Lean statements drop `5 ≤ q`. `econg_conj` holds for every integer
  modulus, and `econj_sub'`, `cuberoot_conj2` need no hypothesis.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEisensteinInertFermat
import TDLean.Spectral.CEisensteinCubicFun

namespace TDLean.Spectral.CEisensteinInertChar

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv TDLean.Spectral.CEisensteinGcd
  TDLean.Spectral.CEisensteinResidue TDLean.Spectral.CEisensteinFermat
  TDLean.Spectral.CEisensteinCubicMul TDLean.Spectral.CEisensteinCubicFun
open TDLean.Spectral.CEisensteinUnits (edvd edvd_iff_dvd econj toQA_econj edvd_norm)

/-- ORACLE: spectral-theory/CEisensteinInertChar.v : econj_sub'. -/
theorem econj_sub' (x y : Eis) : econj (esub x y) = esub (econj x) (econj y) :=
  CEisensteinCycQuot.econj_sub x y

/-- ORACLE: spectral-theory/CEisensteinInertChar.v : cuberoot_conj2. -/
theorem cuberoot_conj2 (z : Eis) (h : cuberoot z) : cuberoot (econj z) := by
  rcases h with rfl | rfl | rfl <;> unfold cuberoot <;> decide

section InertChar

variable {q : ℕ}

/-- ORACLE: spectral-theory/CEisensteinInertChar.v : chiq.
The cubic residue symbol modulo the inert prime `q`: `chiv` with the norm `q²`. -/
def chiq (q : ℕ) (a : Eis) : Eis := chiv (q * q) (eZ (q : ℤ)) a

/-- ORACLE: spectral-theory/CEisensteinInertChar.v : qq_norm. -/
theorem qq_norm : enorm (eZ (q : ℤ)) = ((q * q : ℕ) : ℤ) := by
  simp [CEisenstein.enorm, eZ]

/-- ORACLE: spectral-theory/CEisensteinInertChar.v : qq_ge7. -/
theorem qq_ge7 (hq5 : 5 ≤ q) : 7 ≤ q * q := by nlinarith

/-- ORACLE: spectral-theory/CEisensteinInertChar.v : q_irr. -/
theorem q_irr (hq : q.Prime) (hq2 : q % 3 = 2) : eirred (eZ (q : ℤ)) :=
  CEisensteinInertFermat.q_irred hq hq2

/-- ORACLE: spectral-theory/CEisensteinInertChar.v : q_ne0. -/
theorem q_ne0 (hq : q.Prime) (hq2 : q % 3 = 2) : eZ (q : ℤ) ≠ ezero := (q_irr hq hq2).2.1

/-- ORACLE: spectral-theory/CEisensteinInertChar.v : k3. `3 ∣ q² − 1` (only `q ≡ 2 mod 3`). -/
theorem k3 (hq2 : q % 3 = 2) : (q * q - 1) / 3 * 3 = q * q - 1 := by
  have h : 3 ∣ q * q - 1 := by
    obtain ⟨r, rfl⟩ : ∃ r, q = 3 * r + 2 := ⟨q / 3, by omega⟩
    refine ⟨3 * r * r + 4 * r + 1, Nat.sub_eq_of_eq_add ?_⟩
    ring
  exact Nat.div_mul_cancel h

/-- ORACLE: spectral-theory/CEisensteinInertChar.v : econg_conj. (Every integer modulus.) -/
theorem econg_conj (Q : ℤ) (x y : Eis) (h : econg (eZ Q) x y) :
    econg (eZ Q) (econj x) (econj y) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨econj w, ?_⟩
  rw [← econj_sub', hw, CEisensteinNormJ.econj_mul]
  congr 1; ext <;> simp [econj, eZ]

/-! ## the three cube roots are distinct modulo every rational prime -/

/-- `q ∤ d` whenever `N(d) = 3` (since `N(q) = q² ∤ 3`). -/
theorem not_dvd_of_norm3 (hq : q.Prime) (d : Eis) (hd : enorm d = 3) : ¬ edvd (eZ (q : ℤ)) d := by
  intro h
  have h1 := edvd_norm _ _ h
  rw [qq_norm, hd] at h1
  have h2 := Int.le_of_dvd (by norm_num) h1
  have h3 := hq.two_le
  have : 4 ≤ q * q := by nlinarith
  omega

/-- The cube roots `1, ω, ω²` are pairwise incongruent modulo any rational prime `q`. -/
theorem cube_roots_distinct_q (hq : q.Prime) :
    ¬ econg (eZ (q : ℤ)) eom eone ∧ ¬ econg (eZ (q : ℤ)) (emul eom eom) eone ∧
      ¬ econg (eZ (q : ℤ)) (emul eom eom) eom :=
  ⟨not_dvd_of_norm3 hq _ norm_om_minus_one, not_dvd_of_norm3 hq _ norm_omsq_minus_one,
    not_dvd_of_norm3 hq _ norm_omsq_minus_om⟩

/-- `cuberoot_unique` modulo a rational prime `q` (no bound on the norm). -/
theorem cuberoot_unique_q (hq : q.Prime) (x u u' : Eis) (hu : cuberoot u) (hu' : cuberoot u')
    (hxu : econg (eZ (q : ℤ)) x u) (hxu' : econg (eZ (q : ℤ)) x u') : u = u' := by
  obtain ⟨D1, D2, D3⟩ := cube_roots_distinct_q hq
  have huu' := econg_trans _ u x u' (econg_sym _ x u hxu) hxu'
  rcases hu with rfl | rfl | rfl <;> rcases hu' with rfl | rfl | rfl
  all_goals first
    | rfl
    | exact absurd (econg_sym _ _ _ huu') ‹_›
    | exact absurd huu' ‹_›

/-! ## A. the trichotomy -/

/-- ORACLE: spectral-theory/CEisensteinInertChar.v : inert_trichotomy.
(Rocq assumes `5 ≤ q`; not needed.) -/
theorem inert_trichotomy (hq : q.Prime) (hq2 : q % 3 = 2) (a : Eis)
    (ha : ¬ edvd (eZ (q : ℤ)) a) :
    let x := epow a ((q * q - 1) / 3)
    (econg (eZ (q : ℤ)) x eone ∧ ¬ econg (eZ (q : ℤ)) x eom ∧
        ¬ econg (eZ (q : ℤ)) x (emul eom eom)) ∨
      (econg (eZ (q : ℤ)) x eom ∧ ¬ econg (eZ (q : ℤ)) x eone ∧
        ¬ econg (eZ (q : ℤ)) x (emul eom eom)) ∨
      (econg (eZ (q : ℤ)) x (emul eom eom) ∧ ¬ econg (eZ (q : ℤ)) x eone ∧
        ¬ econg (eZ (q : ℤ)) x eom) := by
  intro x
  have hc : econg (eZ (q : ℤ)) (epow x 3) eone := by
    simp only [x]
    rw [← epow_mul, k3 hq2]
    exact CEisensteinInertFermat.inert_fermat hq hq2 a ha
  obtain ⟨D1, D2, D3⟩ := cube_roots_distinct_q hq
  rcases cube_root_trichotomy _ x (q_irr hq hq2) hc with H | H | H
  · exact Or.inl ⟨H, fun h => D1 (econg_trans _ _ _ _ (econg_sym _ _ _ h) H),
      fun h => D2 (econg_trans _ _ _ _ (econg_sym _ _ _ h) H)⟩
  · exact Or.inr (Or.inl ⟨H, fun h => D1 (econg_trans _ _ _ _ (econg_sym _ _ _ H) h),
      fun h => D3 (econg_trans _ _ _ _ (econg_sym _ _ _ h) H)⟩)
  · exact Or.inr (Or.inr ⟨H, fun h => D2 (econg_trans _ _ _ _ (econg_sym _ _ _ H) h),
      fun h => D3 (econg_trans _ _ _ _ (econg_sym _ _ _ H) h)⟩)

/-! ## B. the defining property -/

/-- ORACLE: spectral-theory/CEisensteinInertChar.v : chiq_cong. (No `5 ≤ q` needed.) -/
theorem chiq_cong (hq : q.Prime) (hq2 : q % 3 = 2) (a : Eis) (ha : ¬ edvd (eZ (q : ℤ)) a) :
    econg (eZ (q : ℤ)) (epow a ((q * q - 1) / 3)) (chiq q a) := by
  have hne := q_ne0 hq hq2
  have Hsym := inert_trichotomy hq hq2 a ha
  simp only at Hsym
  unfold chiq chiv; rw [edvdb_of_ndvd _ a hne ha]
  simp only [Bool.false_eq_true, if_false]
  split_ifs with E1 E2
  · exact edvdb_true _ _ hne E1
  · exact edvdb_true _ _ hne E2
  · have N1 := edvdb_false _ _ hne (by simpa using E1)
    have N2 := edvdb_false _ _ hne (by simpa using E2)
    rcases Hsym with ⟨H, -⟩ | ⟨H, -⟩ | ⟨H, -⟩
    · exact absurd H N1
    · exact absurd H N2
    · exact H

/-- ORACLE: spectral-theory/CEisensteinInertChar.v : chiq_zero. -/
theorem chiq_zero (hq : q.Prime) (hq2 : q % 3 = 2) (a : Eis) (ha : edvd (eZ (q : ℤ)) a) :
    chiq q a = ezero := by
  unfold chiq chiv; rw [edvdb_of_edvd _ a (q_ne0 hq hq2) ha]; rfl

/-- ORACLE: spectral-theory/CEisensteinInertChar.v : chiq_cuberoot. -/
theorem chiq_cuberoot (hq : q.Prime) (hq2 : q % 3 = 2) (a : Eis)
    (ha : ¬ edvd (eZ (q : ℤ)) a) : cuberoot (chiq q a) := by
  unfold chiq chiv cuberoot; rw [edvdb_of_ndvd _ a (q_ne0 hq hq2) ha]
  simp only [Bool.false_eq_true, if_false]
  split_ifs <;> simp

/-! ## C. multiplicativity -/

/-- ORACLE: spectral-theory/CEisensteinInertChar.v : chiq_mul. No hypothesis on `a, b`. -/
theorem chiq_mul (hq : q.Prime) (hq2 : q % 3 = 2) (a b : Eis) :
    chiq q (emul a b) = emul (chiq q a) (chiq q b) := by
  by_cases Ha : edvd (eZ (q : ℤ)) a
  · obtain ⟨w, hw⟩ := Ha
    rw [chiq_zero hq hq2 a ⟨w, hw⟩, chiq_zero hq hq2 (emul a b) ⟨emul w b, by
      rw [hw, emul_assoc]⟩]
    ext <;> simp [emul, ezero]
  by_cases Hb : edvd (eZ (q : ℤ)) b
  · obtain ⟨w, hw⟩ := Hb
    rw [chiq_zero hq hq2 b ⟨w, hw⟩, chiq_zero hq hq2 (emul a b) ⟨emul w a, by
      rw [hw, emul_comm a, emul_assoc]⟩]
    ext <;> simp [emul, ezero]
  have Hab := pi_ndvd_mul _ a b (q_irr hq hq2) Ha Hb
  have Hprod : econg (eZ (q : ℤ)) (epow (emul a b) ((q * q - 1) / 3))
      (emul (chiq q a) (chiq q b)) := by
    rw [epow_mul_dist]
    exact econg_mul _ _ _ _ _ (chiq_cong hq hq2 a Ha) (chiq_cong hq hq2 b Hb)
  exact cuberoot_unique_q hq _ _ _ (chiq_cuberoot hq hq2 _ Hab)
    (cuberoot_mul _ _ (chiq_cuberoot hq hq2 a Ha) (chiq_cuberoot hq hq2 b Hb))
    (chiq_cong hq hq2 _ Hab) Hprod

/-! ## D. the character commutes with conjugation -/

/-- ORACLE: spectral-theory/CEisensteinInertChar.v : chiq_conj.
`χ(ā) = conj χ(a)`: the Frobenius `a ↦ a^q` is conjugation mod `q`. -/
theorem chiq_conj (hq : q.Prime) (hq2 : q % 3 = 2) (a : Eis) (ha : ¬ edvd (eZ (q : ℤ)) a) :
    chiq q (econj a) = econj (chiq q a) := by
  have Hca : ¬ edvd (eZ (q : ℤ)) (econj a) :=
    fun h => ha (CEisensteinInertFermat.econj_dvd _ a h)
  refine cuberoot_unique_q hq (epow (econj a) ((q * q - 1) / 3)) _ _
    (chiq_cuberoot hq hq2 _ Hca) (cuberoot_conj2 _ (chiq_cuberoot hq hq2 a ha))
    (chiq_cong hq hq2 _ Hca) ?_
  have hfrob := CEisensteinInertFermat.epow_q_conj hq hq2
  refine econg_trans _ _ (epow (epow a q) ((q * q - 1) / 3)) _
    (econg_pow _ _ _ _ (econg_sym _ _ _ (hfrob a))) ?_
  rw [← epow_mul]
  refine econg_trans _ _ (econj (epow a ((q * q - 1) / 3))) _ ?_
    (econg_conj _ _ _ (chiq_cong hq hq2 a ha))
  rw [show q * ((q * q - 1) / 3) = ((q * q - 1) / 3) * q from Nat.mul_comm _ _, epow_mul]
  exact hfrob _

/-! ## beyond Rocq: rational integers, and the monoid hom -/

/-- **`χ_q(m) = 1` for every rational integer `m` with `q ∤ m`.** -/
theorem chiq_int (hq : q.Prime) (hq2 : q % 3 = 2) (m : ℤ) (hm : ¬ (q : ℤ) ∣ m) :
    chiq q (eZ m) = eone := by
  have hnd : ¬ edvd (eZ (q : ℤ)) (eZ m) := by
    rwa [CEisensteinInertFermat.eZ_dvd_iff]
  have hc := chiq_conj hq hq2 (eZ m) hnd
  have e : econj (eZ m) = eZ m := by ext <;> simp [econj, eZ]
  rw [e] at hc
  rcases chiq_cuberoot hq hq2 _ hnd with h | h | h <;> rw [h] at hc ⊢
  all_goals first | rfl | exact absurd hc (by decide)

/-- The residue ring `ℤ[ω] ⧸ (q)`. -/
abbrev ResQ (q : ℕ) := EisQA ⧸ Ideal.span {(q : EisQA)}

/-- **The cubic residue symbol mod an inert prime as a monoid hom**
`(ℤ[ω] ⧸ (q))ˣ →* μ₃`, `u ↦ u^{(q²−1)/3}`. -/
noncomputable def inertSymbol (hq : q.Prime) (hq2 : q % 3 = 2) :
    (ResQ q)ˣ →* rootsOfUnity 3 (ResQ q) :=
  (powMonoidHom ((q * q - 1) / 3)).codRestrict (rootsOfUnity 3 (ResQ q)) fun u => by
    rw [mem_rootsOfUnity, powMonoidHom_apply, ← pow_mul, k3 hq2]
    ext
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (u : ResQ q)
    rw [Units.val_pow_eq_pow_val, ← hx, Units.val_one]
    by_cases hx0 : x ∈ Ideal.span {(q : EisQA)}
    · have h0 : (u : ResQ q) = 0 := by rw [← hx]; exact Ideal.Quotient.eq_zero_iff_mem.2 hx0
      have h1 : (0 : ResQ q) = 1 := by
        have := u.mul_inv; rw [h0] at this; exact (zero_mul _).symm.trans this
      exact (subsingleton_of_zero_eq_one h1).elim _ _
    · exact CEisensteinInertFermat.inert_fermat_mk hq hq2 x hx0

theorem inertSymbol_coe (hq : q.Prime) (hq2 : q % 3 = 2) (u : (ResQ q)ˣ) :
    ((inertSymbol hq hq2 u : (ResQ q)ˣ) : ResQ q) = (u : ResQ q) ^ ((q * q - 1) / 3) := by
  simp [inertSymbol]

/-- **`chiq` is the hom `inertSymbol`**: the class of `chiq q α` is `χ_q` of the class of `α`. -/
theorem chiq_eq_inertSymbol (hq : q.Prime) (hq2 : q % 3 = 2) (α : Eis)
    (hα : ¬ edvd (eZ (q : ℤ)) α) (u : (ResQ q)ˣ)
    (hu : (u : ResQ q) = Ideal.Quotient.mk _ (toQA α)) :
    ((inertSymbol hq hq2 u : (ResQ q)ˣ) : ResQ q) =
      Ideal.Quotient.mk (Ideal.span {(q : EisQA)}) (toQA (chiq q α)) := by
  have h := (econg_iff_mk _ _ _).1 (chiq_cong hq hq2 α hα)
  rw [toQA_epow, map_pow, piIdeal, toQA_eZ, Int.cast_natCast] at h
  rw [inertSymbol_coe, hu, h]

end InertChar

end TDLean.Spectral.CEisensteinInertChar
