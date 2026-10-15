/-
  TDLean.Spectral.CEisensteinRelA

  ORACLE: spectral-theory/CEisensteinRelA.v

  WHAT IS PROVED. All 19 Rocq lemmas/theorems, the two `Definition … := ltac:(lia)` facts
  (`Hp1`, `Hp2`), the four section instances (`cyc_equiv4`, `cadd_Proper4`, `cmul_Proper4`,
  `copp_Proper4`) and the definitions `SJ = p·J`, `mm = (q − 1)/3`, `qb = q mod p`. For two
  distinct primes `p, q ≥ 7`, `p ≡ q ≡ 1 (mod 3)`, with primary-normalised `π, θ ∈ ℤ[ω]`
  (`N π = p`, `π ∣ t₀ − ω`; `N θ = q`, `θ ∣ t₁ − ω`) and the cubic Gauss sum `g = gs p π` in the
  group ring `ℤ[ω][x]/(xᵖ − 1)`:
  * powers of cube roots of unity (`epow_ezero`, `cuberoot_cube`, `cuberoot_conj'`,
    `epow_cube_mod3`, `cuberoot_pow_1mod3`);
  * `θ ∤ p`, `θ ∤ J`, `θ ∤ pJ` (`theta_ndvd_p`, `theta_ndvd_J`, `theta_ndvd_SJ`);
  * `t q ≡ v (mod p)` iff `t = v q⁻¹ mod p` (`tq_iff`);
  * the Frobenius image of `g`: `Σ_t χ(t)^q x^{tq} = conj χ(q) · g` exactly (`frob_target`);
  * **`relation_A`: `χ_θ(p J) = conj χ_π(q)`**, where `χ_θ = chiv q θ`, `χ_π = chn p π`.

  ROUTE. Rocq chains `ceq`/`ccong`/`qceq` lemmas in the setoid `Cyc`. Here the chain is run in the
  quotient ring `R ⧸ (N, θ)`, `R = AddMonoidAlgebra ℤ[ω] (ZMod p)` (through
  `CEisensteinQuotCong.qceq_iff_mk`): with `G` the class of `g`, `φ : ℤ[ω] → R ⧸ (N, θ)` the
  scalars, `G³ = φ(pJ)` (`gauss_cube_toAMA`), `G · Ḡ = φ(p)` (`gauss_norm`),
  `G^q = φ(conj χ(q)) G` (`frob_pow`, `frob_target`); one `linear_combination` gives
  `φ(p)(φ(pJ)^m − φ(conj χ(q))) = 0`, which is `qceq_cemb`'s input. The rest is Rocq's
  (cancel `p` by `irred_prime`, then `chiv_cong` and `cuberoot_unique`).

  MATHLIB IDENTIFICATIONS. `relation_A_toQA`: the same identity in `QuadraticAlgebra ℤ (-1) (-1)`
  (`star` is the conjugation); `tq_iff_zmod`: `tq_iff` is `t · q = v ↔ t = v · q⁻¹` in `ZMod p`.

  FINDINGS. All true as stated; nothing vacuous (the hypotheses are satisfiable, e.g. `p = 7`,
  `π = 3 + ω`, `t₀ = 4`; `q = 13`). Several Rocq hypotheses are not needed by individual lemmas
  and are dropped there: `qb_range` and `tq_iff` need only `p, q` prime and distinct (no `7 ≤ p`,
  no `3 ∣ p − 1`); `theta_ndvd_p` needs only `q` prime, `N θ = q`, `p ≠ q`; `q_mod3` only
  `3 ∣ q − 1` (and `1 ≤ q`). `epow_ezero` holds for every `k ≥ 1`. Rocq's `Add Ring CycR4` is
  a tactic registration (no counterpart; the ring is mathlib's `AddMonoidAlgebra`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEisensteinGaussSum
import TDLean.Spectral.CEisensteinFrobenius
import TDLean.Spectral.CEisensteinQuotCong
import TDLean.Spectral.CEisensteinJPrimary
import TDLean.Spectral.CEisensteinPiDivJ

namespace TDLean.Spectral.CEisensteinRelA

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv TDLean.Spectral.CEisensteinGcd
  TDLean.Spectral.CEisensteinResidue TDLean.Spectral.CEisensteinFermat
  TDLean.Spectral.CEisensteinCubicMul TDLean.Spectral.CEisensteinCubicFun
  TDLean.Spectral.CEisensteinSum TDLean.Spectral.CEisensteinJacobi TDLean.Spectral.CycIndex
  TDLean.Spectral.CEisensteinCyc TDLean.Spectral.CEisensteinCycQuot
  TDLean.Spectral.CEisensteinFrobenius TDLean.Spectral.CEisensteinQuotCong
  TDLean.Spectral.CEisensteinGaussSum TDLean.Spectral.FpField
open TDLean.Spectral.CEisensteinUnits (edvd edvd_iff_dvd econj toQA_econj edvd_norm)
open TDLean.Spectral.CEisensteinNormJ (Esum_del Esum_zero_ext In_del toQA_eopp norm_Jsum)

/-- `ring` on `Eis`, through `toQA`. -/
local macro "eis_ring" : tactic =>
  `(tactic| (apply toQA_injective; simp only [toQA_emul, toQA_eadd, toQA_esub, toQA_eopp,
    toQA_econj, toQA_ezero, toQA_eone, toQA_eZ, toQA_epow, star_zero]; push_cast; ring))

/-! ## A. powers of a cube root -/

/-- ORACLE: spectral-theory/CEisensteinRelA.v : epow_ezero. -/
theorem epow_ezero (k : ℕ) (hk : 1 ≤ k) : epow ezero k = ezero := by
  apply toQA_injective
  rw [toQA_epow, toQA_ezero, zero_pow (by omega)]

/-- ORACLE: spectral-theory/CEisensteinRelA.v : cuberoot_cube. -/
theorem cuberoot_cube (z : Eis) (h : cuberoot z) : epow z 3 = eone :=
  (cuberoot_iff_epow z).1 h

/-- ORACLE: spectral-theory/CEisensteinRelA.v : cuberoot_conj'. -/
theorem cuberoot_conj' (z : Eis) (h : cuberoot z) : cuberoot (econj z) :=
  CEisensteinJPrimary.cuberoot_conj z h

/-- ORACLE: spectral-theory/CEisensteinRelA.v : epow_cube_mod3. -/
theorem epow_cube_mod3 (z : Eis) (hz : epow z 3 = eone) (n : ℕ) : epow z n = epow z (n % 3) := by
  have h3 : toQA z ^ 3 = 1 := by rw [← toQA_epow, hz, toQA_eone]
  apply toQA_injective
  rw [toQA_epow, toQA_epow]
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, h3, one_pow, one_mul]

/-- ORACLE: spectral-theory/CEisensteinRelA.v : cuberoot_pow_1mod3. -/
theorem cuberoot_pow_1mod3 (z : Eis) (k : ℕ) (hz : cuberoot z) (hk : k % 3 = 1) :
    epow z k = z := by
  rw [epow_cube_mod3 z (cuberoot_cube z hz) k, hk]
  eis_ring

/-! ## The section: definitions -/

/-- ORACLE: spectral-theory/CEisensteinRelA.v : SJ. `p · J(χ, χ)`. -/
def SJ (p : ℕ) (π : Eis) : Eis := emul (eZ (p : ℤ)) (Jsum p π)

/-- ORACLE: spectral-theory/CEisensteinRelA.v : mm. `(q − 1)/3`. -/
def mm (q : ℕ) : ℕ := (q - 1) / 3

/-- ORACLE: spectral-theory/CEisensteinRelA.v : qb. `q mod p`. -/
def qb (p q : ℕ) : ℕ := q % p

section RelA

variable {p q : ℕ} {π θ : Eis} {t0 t1 : ℤ}

/-- ORACLE: spectral-theory/CEisensteinRelA.v : Hp1. -/
theorem Hp1 (Hp7 : 7 ≤ p) : 1 ≤ p := by omega

/-- ORACLE: spectral-theory/CEisensteinRelA.v : Hp2. -/
theorem Hp2 (Hp7 : 7 ≤ p) : 2 ≤ p := by omega

/-- ORACLE: spectral-theory/CEisensteinRelA.v : cyc_equiv4. -/
theorem cyc_equiv4 : Equivalence (beq p) := cyc_equiv3

/-- ORACLE: spectral-theory/CEisensteinRelA.v : cadd_Proper4. -/
theorem cadd_Proper4 (f f' g g' : Cyc) (h1 : beq p f f') (h2 : beq p g g') :
    beq p (cadd f g) (cadd f' g') := cadd_Proper3 f f' g g' h1 h2

/-- ORACLE: spectral-theory/CEisensteinRelA.v : cmul_Proper4. -/
theorem cmul_Proper4 (f f' g g' : Cyc) (h1 : beq p f f') (h2 : beq p g g') :
    beq p (cmul p f g) (cmul p f' g') := cmul_Proper3 f f' g g' h1 h2

/-- ORACLE: spectral-theory/CEisensteinRelA.v : copp_Proper4. -/
theorem copp_Proper4 (f f' : Cyc) (h : beq p f f') : beq p (copp f) (copp f') :=
  copp_Proper3 f f' h

/-- ORACLE: spectral-theory/CEisensteinRelA.v : mm_spec. -/
theorem mm_spec (Hdivq : 3 ∣ q - 1) : 3 * mm q = q - 1 := by
  unfold mm; omega

/-- ORACLE: spectral-theory/CEisensteinRelA.v : theta_irred. -/
theorem theta_irred (Hq : q.Prime) (Hnq : enorm θ = q) : eirred θ := pi_irred Hq Hnq

/-- ORACLE: spectral-theory/CEisensteinRelA.v : theta_dvd_q. -/
theorem theta_dvd_q (Hnq : enorm θ = q) : edvd θ (eZ (q : ℤ)) := pi_dvd_p θ q Hnq

/-- ORACLE: spectral-theory/CEisensteinRelA.v : theta_ndvd_of_norm_p.
`θ` divides nothing of norm `p`. -/
theorem theta_ndvd_of_norm_p (Hp : p.Prime) (Hq : q.Prime) (Hnq : enorm θ = q) (Hpq : p ≠ q)
    (z : Eis) (hz : enorm z = p) : ¬ edvd θ z := by
  intro hd
  have h := edvd_norm θ z hd
  rw [Hnq, hz] at h
  exact Hpq ((Nat.prime_dvd_prime_iff_eq Hq Hp).1 (Int.natCast_dvd_natCast.1 h)).symm

/-- ORACLE: spectral-theory/CEisensteinRelA.v : theta_ndvd_p. -/
theorem theta_ndvd_p (Hp : p.Prime) (Hq : q.Prime) (Hnq : enorm θ = q) (Hpq : p ≠ q) :
    ¬ edvd θ (eZ (p : ℤ)) := by
  intro hd
  have h := edvd_norm θ _ hd
  have e : enorm (eZ (p : ℤ)) = ((p * p : ℕ) : ℤ) := by
    simp only [CEisenstein.enorm, eZ]; push_cast; ring
  rw [Hnq, e] at h
  have hqp : q ∣ p := by
    rcases (Nat.Prime.dvd_mul Hq).1 (Int.natCast_dvd_natCast.1 h) with h' | h' <;> exact h'
  exact Hpq ((Nat.prime_dvd_prime_iff_eq Hq Hp).1 hqp).symm

/-- ORACLE: spectral-theory/CEisensteinRelA.v : theta_ndvd_J. -/
theorem theta_ndvd_J (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdivp : 3 ∣ p - 1) (Hnp : enorm π = p)
    (Htp : edvd π (esub (eZ t0) eom)) (Hq : q.Prime) (Hnq : enorm θ = q) (Hpq : p ≠ q) :
    ¬ edvd θ (Jsum p π) :=
  theta_ndvd_of_norm_p Hp Hq Hnq Hpq _ (norm_Jsum Hp Hp7 Hdivp Hnp Htp)

/-- ORACLE: spectral-theory/CEisensteinRelA.v : theta_ndvd_SJ. -/
theorem theta_ndvd_SJ (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdivp : 3 ∣ p - 1) (Hnp : enorm π = p)
    (Htp : edvd π (esub (eZ t0) eom)) (Hq : q.Prime) (Hnq : enorm θ = q) (Hpq : p ≠ q) :
    ¬ edvd θ (SJ p π) := by
  intro hd
  rcases irred_prime θ _ _ (theta_irred Hq Hnq) hd with h | h
  · exact theta_ndvd_p Hp Hq Hnq Hpq h
  · exact theta_ndvd_J Hp Hp7 Hdivp Hnp Htp Hq Hnq Hpq h

/-! ## B. `q` is invertible mod `p`, and the reindexing that follows -/

/-- ORACLE: spectral-theory/CEisensteinRelA.v : qb_range. -/
theorem qb_range (Hp : p.Prime) (Hq : q.Prime) (Hpq : p ≠ q) : 1 ≤ qb p q ∧ qb p q ≤ p - 1 := by
  have hlt : q % p < p := Nat.mod_lt _ Hp.pos
  have hne : q % p ≠ 0 := fun h =>
    Hpq ((Nat.prime_dvd_prime_iff_eq Hp Hq).1 (Nat.dvd_of_mod_eq_zero h))
  unfold qb; omega

/-- ORACLE: spectral-theory/CEisensteinRelA.v : cg_q_qb. (Every `p`, `q`.) -/
theorem cg_q_qb : (p : ℤ) ∣ (q : ℤ) - (qb p q : ℤ) := dvd_sub_comm.1 (cgp_mod p q)

/-- `q · q⁻¹ = 1` in `ZMod p`, with `q⁻¹ = finv p (q mod p)`. -/
theorem q_mul_finv (Hp : p.Prime) (Hq : q.Prime) (Hpq : p ≠ q) :
    (q : ZMod p) * (finv p (qb p q) : ZMod p) = 1 := by
  have h := congrArg (fun n : ℕ => (n : ZMod p)) (inv_correct p (qb p q) Hp (qb_range Hp Hq Hpq))
  simpa [qb, ZMod.natCast_mod] using h

/-- ORACLE: spectral-theory/CEisensteinRelA.v : tq_iff.
`t q ≡ v (mod p)` has the unique solution `t = v q⁻¹ mod p`. -/
theorem tq_iff (Hp : p.Prime) (Hq : q.Prime) (Hpq : p ≠ q) (t v : ℕ) (ht : t < p) (hv : v < p) :
    (t * q) % p = v ↔ t = (v * finv p (qb p q)) % p := by
  have hinv := q_mul_finv Hp Hq Hpq
  have hp0 := Hp.pos
  constructor
  · intro h; subst h
    apply eq_of_cast_eq ht (Nat.mod_lt _ hp0)
    simp only [ZMod.natCast_mod, Nat.cast_mul]
    rw [mul_assoc, hinv, mul_one]
  · intro h; subst h
    apply eq_of_cast_eq (Nat.mod_lt _ hp0) hv
    simp only [ZMod.natCast_mod, Nat.cast_mul]
    rw [mul_assoc, mul_comm (finv p (qb p q) : ZMod p), hinv, mul_one]

/-- `tq_iff` in `ZMod p`: multiplication by the unit `q`. -/
theorem tq_iff_zmod (Hp : p.Prime) (Hq : q.Prime) (Hpq : p ≠ q) (t v : ZMod p) :
    t * q = v ↔ t = v * (q : ZMod p)⁻¹ := by
  haveI := Fact.mk Hp
  have hq0 : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => Hpq ((Nat.prime_dvd_prime_iff_eq Hp Hq).1 h)
  constructor
  · rintro rfl; field_simp
  · rintro rfl; field_simp

/-! ## C. the Frobenius image of the Gauss sum -/

/-- ORACLE: spectral-theory/CEisensteinRelA.v : q_mod3. -/
theorem q_mod3 (Hq1 : 1 ≤ q) (Hdivq : 3 ∣ q - 1) : q % 3 = 1 := by omega

/-- ORACLE: spectral-theory/CEisensteinRelA.v : chn_pow_q. `χ(t)^q = χ(t)`. -/
theorem chn_pow_q (Hp : p.Prime) (Hnp : enorm π = p) (Hq7 : 7 ≤ q) (Hdivq : 3 ∣ q - 1)
    (t : ℕ) (ht : t < p) : epow (chn p π t) q = chn p π t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · rw [CEisensteinJacobi.chn_zero Hp Hnp]; exact epow_ezero q (by omega)
  · exact cuberoot_pow_1mod3 _ _ (chn_cuberoot Hp Hnp t ⟨ht0, by omega⟩)
      (q_mod3 (by omega) Hdivq)

/-- ORACLE: spectral-theory/CEisensteinRelA.v : frob_target.
`Σ_t χ(t)^q x^{tq mod p} = conj χ(q) · g`, exactly. -/
theorem frob_target (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdivp : 3 ∣ p - 1) (Hnp : enorm π = p)
    (Htp : edvd π (esub (eZ t0) eom)) (Hq : q.Prime) (Hq7 : 7 ≤ q) (Hdivq : 3 ∣ q - 1)
    (Hpq : p ≠ q) :
    beq p (Csum (fun t => cmono p (epow (gs p π t) q) ((t * q) % p)) (List.range' 0 p))
      (cscale (econj (chn p π (qb p q))) (gs p π)) := by
  intro v hv
  change Esum (fun t => emul (epow (chn p π t) q) (cdelta p ((t * q) % p) v)) (List.range' 0 p) =
    emul (econj (chn p π (qb p q))) (chn p π v)
  rw [Esum_ext _ (fun t => emul (chn p π t) (cdelta p ((t * q) % p) v)) _ (fun t ht => by
    rw [List.mem_range'_1] at ht; rw [chn_pow_q Hp Hnp Hq7 Hdivq t (by omega)])]
  set a := (v * finv p (qb p q)) % p with ha_def
  have ha : a < p := Nat.mod_lt _ Hp.pos
  rw [Esum_del _ a _ List.nodup_range' (List.mem_range'_1.2 ⟨by omega, by omega⟩)]
  have hhit : (a * q) % p = v := (tq_iff Hp Hq Hpq a v ha hv).2 rfl
  rw [hhit, cdelta_hit, Esum_zero_ext _ _ (fun t ht => by
    rw [In_del, List.mem_range'_1] at ht
    have hne : v ≠ (t * q) % p := fun hc =>
      ht.2 ((tq_iff Hp Hq Hpq t v (by omega) hv).1 hc.symm)
    rw [cdelta_miss _ v (Nat.mod_lt _ Hp.pos) hv hne]; eis_ring)]
  rw [ha_def, chn_mul Hp Hp7 Hdivp Hnp Htp,
    ← chn_conj Hp Hp7 Hdivp Hnp Htp _ (qb_range Hp Hq Hpq)]
  eis_ring

/-! ## D. the chain -/

/-- The scalars `ℤ[ω] → R ⧸ (N, θ)`, `R = ℤ[ω][ZMod p]`. -/
noncomputable def φ (p : ℕ) [NeZero p] (θ : Eis) :
    EisQA →+* AddMonoidAlgebra EisQA (ZMod p) ⧸ qIdeal p θ :=
  (Ideal.Quotient.mk _).comp AddMonoidAlgebra.singleZeroRingHom

theorem mk_toAMA_cemb [NeZero p] (c : Eis) :
    Ideal.Quotient.mk (qIdeal p θ) (toAMA p (cemb p c)) = φ p θ (toQA c) := by
  rw [toAMA_cemb]; rfl

/-- ORACLE: spectral-theory/CEisensteinRelA.v : relation_A.
**`χ_θ(p J) = conj χ_π(q)`**: the cubic residue symbol mod `θ` of `p J(χ_π, χ_π)` is the
conjugate of the cubic residue symbol mod `π` of `q`. -/
theorem relation_A (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdivp : 3 ∣ p - 1) (Hnp : enorm π = p)
    (Htp : edvd π (esub (eZ t0) eom)) (Hq : q.Prime) (Hq7 : 7 ≤ q) (Hdivq : 3 ∣ q - 1)
    (Hnq : enorm θ = q) (Htq : edvd θ (esub (eZ t1) eom)) (Hpq : p ≠ q) :
    chiv q θ (SJ p π) = econj (chn p π q) := by
  haveI : NeZero p := ⟨by omega⟩
  set c := econj (chn p π (qb p q)) with hc
  set mk := Ideal.Quotient.mk (qIdeal p θ)
  have hN : mk (toAMA p cN) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_insert _ _))
  -- `G³ = φ(pJ)`
  have h1 : mk (toAMA p (gs p π)) ^ 3 = φ p θ (toQA (SJ p π)) := by
    have hle : Ideal.span {toAMA p cN} ≤ qIdeal p θ :=
      Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
    rw [← map_pow, SJ, ← mk_toAMA_cemb]
    exact Ideal.Quotient.eq.2 (hle (gauss_cube_toAMA Hp Hp7 Hdivp Hnp Htp))
  -- `G · Ḡ = φ(p)`
  have h2 : mk (toAMA p (gs p π)) * mk (toAMA p (gsb p π)) = φ p θ (toQA (eZ (p : ℤ))) := by
    have h := (beq_iff_toAMA _ _).1 (gauss_norm Hp Hp7 Hdivp Hnp Htp)
    rw [toAMA_cmul, toAMA_csub, toAMA_cscale, toAMA_cone, mul_one] at h
    rw [← map_mul, h, map_sub, hN]; exact sub_zero _
  -- `G^q = φ(conj χ(q)) · G`, by the Frobenius modulo `q`, hence modulo `θ`
  have h3 : mk (toAMA p (gs p π)) ^ q = φ p θ (toQA c) * mk (toAMA p (gs p π)) := by
    have HC : ccong p (eZ (q : ℤ)) (cpow p (gs p π) q) (cscale c (gs p π)) :=
      ccong_trans _ _ _ _ (frob_pow (by omega) Hq (gs p π))
        (ccong_of_beq _ _ _ (frob_target Hp Hp7 Hdivp Hnp Htp Hq Hq7 Hdivq Hpq))
    have HD := qceq_of_ccong _ _ _ (ccong_weaken _ θ _ _ (theta_dvd_q Hnq) HC)
    rw [qceq_iff_mk, toAMA_cpow, toAMA_cscale] at HD
    rw [← map_pow, HD, map_mul]; rfl
  -- `G^q = φ(pJ)^m · G`
  have hq : mk (toAMA p (gs p π)) ^ q =
      φ p θ (toQA (SJ p π)) ^ mm q * mk (toAMA p (gs p π)) := by
    have e : q = 3 * mm q + 1 := by have := mm_spec Hdivq; omega
    conv_lhs => rw [e, pow_succ, pow_mul, h1]
  -- cancel `G` against `Ḡ`
  have key : φ p θ (toQA (emul (eZ (p : ℤ)) (epow (SJ p π) (mm q)))) =
      φ p θ (toQA (emul c (eZ (p : ℤ)))) := by
    simp only [toQA_emul, toQA_epow, map_mul, map_pow]
    linear_combination (φ p θ (toQA c) - φ p θ (toQA (SJ p π)) ^ mm q) * h2 +
      mk (toAMA p (gsb p π)) * h3 - mk (toAMA p (gsb p π)) * hq
  have HE : qceq p θ (cemb p (emul (eZ (p : ℤ)) (epow (SJ p π) (mm q))))
      (cemb p (emul c (eZ (p : ℤ)))) := by
    rw [qceq_iff_mk, mk_toAMA_cemb, mk_toAMA_cemb]; exact key
  have HF := qceq_cemb (by omega) _ _ _ HE
  -- cancel `p`
  have HG : econg θ (epow (SJ p π) (mm q)) c := by
    have e : esub (emul (eZ (p : ℤ)) (epow (SJ p π) (mm q))) (emul c (eZ (p : ℤ))) =
        emul (eZ (p : ℤ)) (esub (epow (SJ p π) (mm q)) c) := by eis_ring
    rw [e] at HF
    rcases irred_prime θ _ _ (theta_irred Hq Hnq) HF with h | h
    · exact absurd h (theta_ndvd_p Hp Hq Hnq Hpq)
    · exact h
  -- Euler's criterion mod `θ`, then uniqueness of the cube root
  have hndvd := theta_ndvd_SJ Hp Hp7 Hdivp Hnp Htp Hq Hnq Hpq
  have HEu := chiv_cong Hq Hq7 Hdivq Hnq Htq (SJ p π) hndvd
  have Hchq : chn p π q = chn p π (qb p q) := (chiv_mod Hp Hp7 Hdivp Hnp Htp q).symm
  rw [Hchq]
  exact cuberoot_unique θ q (epow (SJ p π) (mm q)) _ _ Hnq (by omega)
    (chiv_cuberoot Hq Hnq _ hndvd)
    (cuberoot_conj' _ (chn_cuberoot Hp Hnp _ (qb_range Hp Hq Hpq))) HEu HG

/-- `relation_A` in mathlib's `ℤ[ω] = QuadraticAlgebra ℤ (-1) (-1)` (`star` = conjugation). -/
theorem relation_A_toQA (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdivp : 3 ∣ p - 1) (Hnp : enorm π = p)
    (Htp : edvd π (esub (eZ t0) eom)) (Hq : q.Prime) (Hq7 : 7 ≤ q) (Hdivq : 3 ∣ q - 1)
    (Hnq : enorm θ = q) (Htq : edvd θ (esub (eZ t1) eom)) (Hpq : p ≠ q) :
    toQA (chiv q θ (SJ p π)) = star (toQA (chn p π q)) := by
  rw [relation_A Hp Hp7 Hdivp Hnp Htp Hq Hq7 Hdivq Hnq Htq Hpq, toQA_econj]

end RelA

end TDLean.Spectral.CEisensteinRelA
