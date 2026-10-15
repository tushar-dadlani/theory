/-
  TDLean.Spectral.CEisensteinRecInert

  ORACLE: spectral-theory/CEisensteinRecInert.v

  WHAT IS PROVED. All 28 Rocq lemmas/theorems, the two `Definition … := ltac:(lia)` facts
  (`Hp1'`, `Hp2'`), the four section instances (`cyc_equiv5`, `cadd_Proper5`, `cmul_Proper5`,
  `copp_Proper5`) and the definitions `SJ' = p·J`, `mmi = (q² − 1)/3`, `qbi = q mod p`.
  **Cubic reciprocity, inert case**: for a prime `p ≡ 1 (mod 3)`, a primary `π ∈ ℤ[ω]` with
  `N π = p`, `π ∣ t₀ − ω`, and a rational prime `q ≡ 2 (mod 3)` (inert in `ℤ[ω]`),
  `χ_q(π) = χ_π(q)` (`cubic_reciprocity_inert`; `χ_q = chiq q`, `χ_π = chn p π`). Route, as in
  Rocq, with `g = gs p π`, `ḡ = gsb p π`, `c = χ_π(q)`:
  * powers of cube roots for `k ≡ 2 (mod 3)` (`cuberoot_pow_2mod3`: `z^k = z̄`), and
    `ccong` is a congruence for products, powers and scalars (`ccong_cmul`, `ccong_cpow`,
    `ccong_cscale`, `cscale_cpow`);
  * `q ∤ π`, `q ∤ p`, `q ∤ J`, `q ∤ pJ` (`theta_ndvd_*`, `qq_ndvd_prime`); `tqi_iff`;
  * one Frobenius sends `g` to the conjugate Gauss sum: `Σ_t χ(t)^q x^{tq} = c · ḡ` (`frob_g`)
    and `ḡ` back: `= c̄ · g` (`frob_gb`), exactly; hence `g^{q²} ≡ c · g (mod q)`
    (`frob_twice`);
  * `relation_A_inert : χ_q(p J) = χ_π(q)`; with `J = π` (primary) and `p = π π̄`,
    `χ_q(π)·χ_q(π̄)·χ_q(π) = χ_q(π)`, so `χ_q(π) = χ_π(q)`.

  ROUTE OF `relation_A_inert`. As in `CEisensteinRelA`: the Rocq `ceq`/`qceq` chain is run in
  the quotient ring `ℤ[ω][ZMod p] ⧸ (N, q)` (`CEisensteinQuotCong.qceq_iff_mk`), with
  `G³ = φ(pJ)`, `G Ḡ = φ(p)`, `G^{q²} = φ(c) G` (`frob_twice`), one `linear_combination`,
  then `qceq_cemb`, `irred_prime`, `chiq_cong` and `cuberoot_unique_q`.

  MATHLIB IDENTIFICATIONS. `cubic_reciprocity_inert_toQA` (in `QuadraticAlgebra ℤ (-1) (-1)`)
  and `cubic_reciprocity_inert_chnMC`: `χ_q(π)` is the value at `q` of mathlib's
  `MulChar (ZMod p) ℤ[ω]` `chnMC`; `ccong_iff_dvd`: `ccong p d f g` is divisibility by
  `single 0 d` in `AddMonoidAlgebra ℤ[ω] (ZMod p)`.

  FINDINGS. All true as stated, nothing vacuous (`hyps_example`: `p = 7`, `π = 2 + 3ω`,
  `t₀ = 4`, `q = 5`; `reciprocity_example_5`, kernel-checked: both sides are `ω`).
  * **`5 ≤ q` is not needed anywhere.** The Rocq header says `tq_iff` had to be re-proved with
    `5 ≤ q` "since the inert primes start at 5", but `q = 2` is also an inert prime
    (`2 ≡ 2 mod 3`), and the Rocq theorem silently excludes it. Every statement here drops
    `Hq5` (`qq_ndvd_prime` only needs `q` prime; `chiq_cong`, `cuberoot_unique_q` hold for all
    primes `q`, see `CEisensteinInertChar`), so `cubic_reciprocity_inert` covers `q = 2`:
    `χ_2(π) = χ_π(2)` (`reciprocity_example_2`: both are `ω` at `π = 2 + 3ω`).
  * `7 ≤ p` follows from `p` prime and `3 ∣ p − 1` (`CEisensteinSplit.seven_le`); it is kept
    for the imported API. `Hpq` (`p ≠ q`) needs only the residues mod 3. `tqi_iff`,
    `reindex_mono`, `qbi_range` need only `p, q` prime and distinct; `cg_q_qbi` nothing.
  * As in the split case, `primary` is necessary: `ωπ` meets every other hypothesis but
    `χ_5(ωπ) ≠ χ_{ωπ}(5)` (`not_reciprocity_inert_without_primary`).
  * `Add Ring CycR5` is a tactic registration (no counterpart).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEisensteinReciprocity
import TDLean.Spectral.CEisensteinRelA
import TDLean.Spectral.CEisensteinInertChar
import TDLean.Spectral.CEisensteinInert

namespace TDLean.Spectral.CEisensteinRecInert

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv TDLean.Spectral.CEisensteinGcd
  TDLean.Spectral.CEisensteinResidue TDLean.Spectral.CEisensteinFermat
  TDLean.Spectral.CEisensteinCubicMul TDLean.Spectral.CEisensteinCubicFun
  TDLean.Spectral.CEisensteinSum TDLean.Spectral.CEisensteinJacobi TDLean.Spectral.CycIndex
  TDLean.Spectral.CEisensteinCyc TDLean.Spectral.CEisensteinCycQuot
  TDLean.Spectral.CEisensteinFrobenius TDLean.Spectral.CEisensteinQuotCong
  TDLean.Spectral.CEisensteinGaussSum TDLean.Spectral.FpField
  TDLean.Spectral.CEisensteinInertChar
open TDLean.Spectral.CEisensteinUnits (edvd edvd_iff_dvd econj toQA_econj edvd_norm emul_econj)
open TDLean.Spectral.CEisensteinNormJ (Esum_del Esum_zero_ext In_del toQA_eopp norm_Jsum
  econj_mul)
open TDLean.Spectral.CEisensteinRelA (SJ qb qb_range tq_iff epow_ezero cuberoot_cube
  epow_cube_mod3 φ mk_toAMA_cemb)
open TDLean.Spectral.CEisensteinPrimary (primary)

/-- `ring` on `Eis`, through `toQA`. -/
local macro "eis_ring" : tactic =>
  `(tactic| (apply toQA_injective; simp only [toQA_emul, toQA_eadd, toQA_esub, toQA_eopp,
    toQA_econj, toQA_ezero, toQA_eone, toQA_eZ, toQA_epow, star_zero,
    star_star, star_mul']; push_cast; ring))

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : Csum_ext_pt. -/
theorem Csum_ext_pt (F G : ℕ → Cyc) (v : ℕ) (l : List ℕ) (H : ∀ k ∈ l, F k v = G k v) :
    Csum F l v = Csum G l v :=
  Esum_ext _ _ _ H

/-! ## A. cube roots raised to the `q`-th power, `q ≡ 2 (mod 3)` -/

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : cuberoot_pow_2mod3. `z^k = z̄`. -/
theorem cuberoot_pow_2mod3 (z : Eis) (k : ℕ) (hz : cuberoot z) (hk : k % 3 = 2) :
    epow z k = econj z := by
  rw [epow_cube_mod3 z (cuberoot_cube z hz) k, hk]
  rcases hz with rfl | rfl | rfl <;> decide

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : cuberoot_collapse. -/
theorem cuberoot_collapse (z : Eis) (hz : cuberoot z) : emul (emul z z) (econj z) = z := by
  rcases hz with rfl | rfl | rfl <;> decide

/-! ## B. congruence of group-ring elements under products and powers -/

/-- `ccong p d f g` is divisibility by the scalar `single 0 d` in the group ring. -/
theorem ccong_iff_dvd {p : ℕ} [NeZero p] (d : Eis) (f g : Cyc) :
    ccong p d f g ↔ AddMonoidAlgebra.single (0 : ZMod p) (toQA d) ∣ toAMA p f - toAMA p g := by
  rw [ccong_iff]
  constructor
  · intro h
    choose c hc using h
    refine ⟨∑ x : ZMod p, AddMonoidAlgebra.single x (c x), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [← Finsupp.univ_sum_single (toAMA p f - toAMA p g)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [AddMonoidAlgebra.single_mul_single, zero_add, hc x]
  · rintro ⟨k, hk⟩ x
    rw [hk, AddMonoidAlgebra.single_zero_mul_apply]
    exact dvd_mul_right _ _

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : ccong_cmul. -/
theorem ccong_cmul {p : ℕ} (hp1 : 1 ≤ p) (d : Eis) (f f' g g' : Cyc) (h1 : ccong p d f f')
    (h2 : ccong p d g g') : ccong p d (cmul p f g) (cmul p f' g') := by
  haveI : NeZero p := ⟨by omega⟩
  rw [ccong_iff_dvd] at *
  rw [toAMA_cmul, toAMA_cmul]
  have e : toAMA p f * toAMA p g - toAMA p f' * toAMA p g' =
      (toAMA p f - toAMA p f') * toAMA p g + toAMA p f' * (toAMA p g - toAMA p g') := by ring
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _)

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : ccong_cpow. -/
theorem ccong_cpow {p : ℕ} (hp1 : 1 ≤ p) (d : Eis) (f f' : Cyc) (k : ℕ) (h : ccong p d f f') :
    ccong p d (cpow p f k) (cpow p f' k) := by
  induction k with
  | zero => exact ccong_refl d _
  | succ k ih => exact ccong_cmul hp1 d _ _ _ _ h ih

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : cscale_cpow. `(c f)^k = c^k f^k`. -/
theorem cscale_cpow {p : ℕ} (hp1 : 1 ≤ p) (c : Eis) (f : Cyc) (k : ℕ) :
    beq p (cpow p (cscale c f) k) (cscale (epow c k) (cpow p f k)) := by
  haveI : NeZero p := ⟨by omega⟩
  rw [beq_iff_toAMA, toAMA_cpow, toAMA_cscale, toAMA_cscale, toAMA_cpow, mul_pow,
    AddMonoidAlgebra.single_pow, smul_zero, toQA_epow]

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : ccong_cscale. (No hypothesis on `p`.) -/
theorem ccong_cscale {p : ℕ} (d c : Eis) (f f' : Cyc) (h : ccong p d f f') :
    ccong p d (cscale c f) (cscale c f') := by
  rw [ccong_pt] at *
  intro u hu
  simp only [cscale, toQA_emul]
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (h u hu) _

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : cuberoot_conj_sq. `z̄² = z`. -/
theorem cuberoot_conj_sq (z : Eis) (hz : cuberoot z) : emul (econj z) (econj z) = z := by
  rcases hz with rfl | rfl | rfl <;> decide

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : cuberoot_collapse2. `(z z̄) z = z`. -/
theorem cuberoot_collapse2 (z : Eis) (hz : cuberoot z) : emul (emul z (econj z)) z = z := by
  rcases hz with rfl | rfl | rfl <;> decide

/-! ## The section: definitions -/

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : SJ'. `p · J(χ, χ)`. -/
def SJ' (p : ℕ) (π : Eis) : Eis := emul (eZ (p : ℤ)) (Jsum p π)

theorem SJ'_eq (p : ℕ) (π : Eis) : SJ' p π = SJ p π := rfl

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : mmi. `(q² − 1)/3`. -/
def mmi (q : ℕ) : ℕ := (q * q - 1) / 3

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : qbi. `q mod p`. -/
def qbi (p q : ℕ) : ℕ := q % p

theorem qbi_eq (p q : ℕ) : qbi p q = qb p q := rfl

section RecInert

variable {p q : ℕ} {π : Eis} {t0 : ℤ}

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : Hp1'. -/
theorem Hp1' (Hp7 : 7 ≤ p) : 1 ≤ p := by omega

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : Hp2'. -/
theorem Hp2' (Hp7 : 7 ≤ p) : 2 ≤ p := by omega

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : cyc_equiv5. -/
theorem cyc_equiv5 : Equivalence (beq p) := cyc_equiv3

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : cadd_Proper5. -/
theorem cadd_Proper5 (f f' g g' : Cyc) (h1 : beq p f f') (h2 : beq p g g') :
    beq p (cadd f g) (cadd f' g') := cadd_Proper3 f f' g g' h1 h2

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : cmul_Proper5. -/
theorem cmul_Proper5 (f f' g g' : Cyc) (h1 : beq p f f') (h2 : beq p g g') :
    beq p (cmul p f g) (cmul p f' g') := cmul_Proper3 f f' g g' h1 h2

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : copp_Proper5. -/
theorem copp_Proper5 (f f' : Cyc) (h : beq p f f') : beq p (copp f) (copp f') :=
  copp_Proper3 f f' h

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : Hpq. (Only the residues mod 3 are used.) -/
theorem Hpq (Hdivp : 3 ∣ p - 1) (Hq2 : q % 3 = 2) : p ≠ q := by
  rintro rfl; omega

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : qq_norm'. -/
theorem qq_norm' : enorm (eZ (q : ℤ)) = ((q * q : ℕ) : ℤ) := qq_norm

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : mmi_spec. -/
theorem mmi_spec (Hq2 : q % 3 = 2) : 3 * mmi q = q * q - 1 := by
  rw [mmi, mul_comm]; exact k3 Hq2

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : qq_ndvd_prime.
`q ∤ z` when `N z` is a prime (only `q` prime is used; no `5 ≤ q`). -/
theorem qq_ndvd_prime (Hq : q.Prime) (r : ℕ) (z : Eis) (Hr : r.Prime) (Hz : enorm z = r) :
    ¬ edvd (eZ (q : ℤ)) z := by
  intro hd
  have h := edvd_norm _ _ hd
  rw [qq_norm, Hz] at h
  have h' : q * q ∣ r := Int.natCast_dvd_natCast.1 h
  rcases (Nat.dvd_prime Hr).1 h' with h1 | h1
  · exact Hq.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right h1)
  · rw [← h1] at Hr; exact Nat.not_prime_mul Hq.one_lt.ne' Hq.one_lt.ne' Hr

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : theta_ndvd_p_i. `q ∤ p` in `ℤ[ω]`. -/
theorem theta_ndvd_p_i (Hp : p.Prime) (Hq : q.Prime) (Hdivp : 3 ∣ p - 1) (Hq2 : q % 3 = 2) :
    ¬ edvd (eZ (q : ℤ)) (eZ (p : ℤ)) := by
  rw [CEisensteinInertFermat.eZ_dvd_iff]
  intro h
  exact Hpq Hdivp Hq2 ((Nat.prime_dvd_prime_iff_eq Hq Hp).1 (Int.natCast_dvd_natCast.1 h)).symm

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : theta_ndvd_pi. -/
theorem theta_ndvd_pi (Hp : p.Prime) (Hnp : enorm π = p) (Hq : q.Prime) :
    ¬ edvd (eZ (q : ℤ)) π :=
  qq_ndvd_prime Hq p π Hp Hnp

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : theta_ndvd_J_i. -/
theorem theta_ndvd_J_i (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdivp : 3 ∣ p - 1) (Hnp : enorm π = p)
    (Htp : edvd π (esub (eZ t0) eom)) (Hq : q.Prime) : ¬ edvd (eZ (q : ℤ)) (Jsum p π) :=
  qq_ndvd_prime Hq p _ Hp (norm_Jsum Hp Hp7 Hdivp Hnp Htp)

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : theta_ndvd_SJ_i. -/
theorem theta_ndvd_SJ_i (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdivp : 3 ∣ p - 1) (Hnp : enorm π = p)
    (Htp : edvd π (esub (eZ t0) eom)) (Hq : q.Prime) (Hq2 : q % 3 = 2) :
    ¬ edvd (eZ (q : ℤ)) (SJ' p π) := by
  intro hd
  rcases irred_prime _ _ _ (CEisensteinInertFermat.q_irred Hq Hq2) hd with h | h
  · exact theta_ndvd_p_i Hp Hq Hdivp Hq2 h
  · exact theta_ndvd_J_i Hp Hp7 Hdivp Hnp Htp Hq h

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : qbi_range. (`p, q` prime, distinct.) -/
theorem qbi_range (Hp : p.Prime) (Hq : q.Prime) (Hpq : p ≠ q) :
    1 ≤ qbi p q ∧ qbi p q ≤ p - 1 :=
  qb_range Hp Hq Hpq

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : cg_q_qbi. (Every `p`, `q`.) -/
theorem cg_q_qbi : (p : ℤ) ∣ (q : ℤ) - (qbi p q : ℤ) := CEisensteinRelA.cg_q_qb

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : tqi_iff.
`t q ≡ v (mod p)` iff `t = v q⁻¹ mod p` (only `p, q` prime and distinct; no bound on `q`). -/
theorem tqi_iff (Hp : p.Prime) (Hq : q.Prime) (Hpq : p ≠ q) (t v : ℕ) (ht : t < p)
    (hv : v < p) : (t * q) % p = v ↔ t = (v * finv p (qbi p q)) % p :=
  tq_iff Hp Hq Hpq t v ht hv

/-! ## C. the Frobenius image, twice -/

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : reindex_mono.
`Σ_t h(t) x^{tq} = Σ_v h(v q⁻¹) x^v`, coefficientwise. -/
theorem reindex_mono (Hp : p.Prime) (Hq : q.Prime) (Hpq : p ≠ q) (h : ℕ → Eis) (v : ℕ)
    (hv : v < p) :
    Csum (fun t => cmono p (h t) ((t * q) % p)) (List.range' 0 p) v =
      h ((v * finv p (qbi p q)) % p) := by
  change Esum (fun t => emul (h t) (cdelta p ((t * q) % p) v)) (List.range' 0 p) = _
  set a := (v * finv p (qbi p q)) % p with ha_def
  have ha : a < p := Nat.mod_lt _ Hp.pos
  rw [Esum_del _ a _ List.nodup_range' (List.mem_range'_1.2 ⟨by omega, by omega⟩)]
  have hhit : (a * q) % p = v := (tqi_iff Hp Hq Hpq a v ha hv).2 rfl
  rw [hhit, cdelta_hit, Esum_zero_ext _ _ (fun t ht => by
    rw [In_del, List.mem_range'_1] at ht
    have hne : v ≠ (t * q) % p := fun hc =>
      ht.2 ((tqi_iff Hp Hq Hpq t v (by omega) hv).1 hc.symm)
    rw [cdelta_miss _ v (Nat.mod_lt _ Hp.pos) hv hne]; eis_ring)]
  eis_ring

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : chn_pow_q_inert. `χ(t)^q = conj χ(t)`. -/
theorem chn_pow_q_inert (Hp : p.Prime) (Hnp : enorm π = p) (Hq2 : q % 3 = 2) (t : ℕ)
    (ht : t < p) : epow (chn p π t) q = econj (chn p π t) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · rw [CEisensteinJacobi.chn_zero Hp Hnp, epow_ezero q (by omega)]; rfl
  · exact cuberoot_pow_2mod3 _ _ (chn_cuberoot Hp Hnp t ⟨ht0, by omega⟩) Hq2

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : gb_pow_q_inert. `χ̄(t)^q = χ(t)`. -/
theorem gb_pow_q_inert (Hp : p.Prime) (Hnp : enorm π = p) (Hq2 : q % 3 = 2) (t : ℕ)
    (ht : t < p) : epow (gsb p π t) q = chn p π t := by
  change epow (econj (chn p π t)) q = chn p π t
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · rw [CEisensteinJacobi.chn_zero Hp Hnp]; exact epow_ezero q (by omega)
  · rw [cuberoot_pow_2mod3 _ _ (cuberoot_conj2 _ (chn_cuberoot Hp Hnp t ⟨ht0, by omega⟩)) Hq2,
      CEisensteinCyc.econj_invol]

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : frob_g.
One Frobenius sends `g` to `χ(q) · ḡ`: `Σ_t χ(t)^q x^{tq} = χ(q) · g(χ̄)`, exactly. -/
theorem frob_g (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdivp : 3 ∣ p - 1) (Hnp : enorm π = p)
    (Htp : edvd π (esub (eZ t0) eom)) (Hq : q.Prime) (Hq2 : q % 3 = 2) :
    beq p (Csum (fun t => cmono p (epow (gs p π t) q) ((t * q) % p)) (List.range' 0 p))
      (cscale (chn p π (qbi p q)) (gsb p π)) := by
  have Hpq' := Hpq Hdivp Hq2
  intro v hv
  rw [Csum_ext_pt _ (fun t => cmono p (gsb p π t) ((t * q) % p)) v _ (fun t ht => by
    rw [List.mem_range'_1] at ht
    change cmono p (epow (chn p π t) q) _ v = cmono p (econj (chn p π t)) _ v
    rw [chn_pow_q_inert Hp Hnp Hq2 t (by omega)])]
  rw [reindex_mono Hp Hq Hpq' (gsb p π) v hv]
  change econj (chn p π ((v * finv p (qbi p q)) % p)) = emul (chn p π (qbi p q)) (econj (chn p π v))
  rw [chn_mul Hp Hp7 Hdivp Hnp Htp,
    ← chn_conj Hp Hp7 Hdivp Hnp Htp _ (qbi_range Hp Hq Hpq')]
  eis_ring

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : frob_gb.
The Frobenius sends `ḡ` back: `Σ_t χ̄(t)^q x^{tq} = conj χ(q) · g`, exactly. -/
theorem frob_gb (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdivp : 3 ∣ p - 1) (Hnp : enorm π = p)
    (Htp : edvd π (esub (eZ t0) eom)) (Hq : q.Prime) (Hq2 : q % 3 = 2) :
    beq p (Csum (fun t => cmono p (epow (gsb p π t) q) ((t * q) % p)) (List.range' 0 p))
      (cscale (econj (chn p π (qbi p q))) (gs p π)) := by
  have Hpq' := Hpq Hdivp Hq2
  intro v hv
  rw [Csum_ext_pt _ (fun t => cmono p (chn p π t) ((t * q) % p)) v _ (fun t ht => by
    rw [List.mem_range'_1] at ht
    rw [gb_pow_q_inert Hp Hnp Hq2 t (by omega)])]
  rw [reindex_mono Hp Hq Hpq' (chn p π) v hv]
  change chn p π ((v * finv p (qbi p q)) % p) = emul (econj (chn p π (qbi p q))) (chn p π v)
  rw [chn_mul Hp Hp7 Hdivp Hnp Htp,
    ← chn_conj Hp Hp7 Hdivp Hnp Htp _ (qbi_range Hp Hq Hpq')]
  eis_ring

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : frob_twice.
**`g^{q²} ≡ χ(q) · g (mod q)`**: the Frobenius applied twice fixes `g` up to `χ(q)`. -/
theorem frob_twice (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdivp : 3 ∣ p - 1) (Hnp : enorm π = p)
    (Htp : edvd π (esub (eZ t0) eom)) (Hq : q.Prime) (Hq2 : q % 3 = 2) :
    ccong p (eZ (q : ℤ)) (cpow p (gs p π) (q * q)) (cscale (chn p π (qbi p q)) (gs p π)) := by
  have hp1 : 1 ≤ p := by omega
  have hc3 : cuberoot (chn p π (qbi p q)) :=
    chn_cuberoot Hp Hnp _ (qbi_range Hp Hq (Hpq Hdivp Hq2))
  set c := chn p π (qbi p q) with hc
  have Hg : ccong p (eZ (q : ℤ)) (cpow p (gs p π) q) (cscale c (gsb p π)) :=
    ccong_trans _ _ _ _ (frob_pow hp1 Hq _)
      (ccong_of_beq _ _ _ (frob_g Hp Hp7 Hdivp Hnp Htp Hq Hq2))
  have Hgb : ccong p (eZ (q : ℤ)) (cpow p (gsb p π) q) (cscale (econj c) (gs p π)) :=
    ccong_trans _ _ _ _ (frob_pow hp1 Hq _)
      (ccong_of_beq _ _ _ (frob_gb Hp Hp7 Hdivp Hnp Htp Hq Hq2))
  refine ccong_trans _ _ _ _ (ccong_of_beq _ _ _ (cpow_mul _ q q)) ?_
  refine ccong_trans _ _ _ _ (ccong_cpow hp1 _ _ _ q Hg) ?_
  refine ccong_trans _ _ _ _ (ccong_of_beq _ _ _ (cscale_cpow hp1 c _ q)) ?_
  rw [cuberoot_pow_2mod3 c q hc3 Hq2]
  refine ccong_trans _ _ _ _ (ccong_cscale _ (econj c) _ _ Hgb) ?_
  apply ccong_of_beq
  intro u _
  change emul (econj c) (emul (econj c) (gs p π u)) = emul c (gs p π u)
  have e : emul (econj c) (emul (econj c) (gs p π u)) =
      emul (emul (econj c) (econj c)) (gs p π u) := by eis_ring
  rw [e, cuberoot_conj_sq c hc3]

/-! ## E. relation (A) for the inert case -/

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : relation_A_inert.
**`χ_q(p J) = χ_π(q)`** (`χ_q = chiq q`, `χ_π = chn p π`, `J = J(χ_π, χ_π)`). -/
theorem relation_A_inert (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdivp : 3 ∣ p - 1)
    (Hnp : enorm π = p) (Htp : edvd π (esub (eZ t0) eom)) (Hq : q.Prime) (Hq2 : q % 3 = 2) :
    chiq q (SJ' p π) = chn p π (qbi p q) := by
  haveI : NeZero p := ⟨by omega⟩
  set θ := eZ (q : ℤ) with hθ
  set c := chn p π (qbi p q) with hc
  set mk := Ideal.Quotient.mk (qIdeal p θ)
  have hN : mk (toAMA p cN) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_insert _ _))
  -- `G³ = φ(pJ)`
  have h1 : mk (toAMA p (gs p π)) ^ 3 = φ p θ (toQA (SJ' p π)) := by
    have hle : Ideal.span {toAMA p cN} ≤ qIdeal p θ :=
      Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
    rw [← map_pow, SJ', ← mk_toAMA_cemb]
    exact Ideal.Quotient.eq.2 (hle (gauss_cube_toAMA Hp Hp7 Hdivp Hnp Htp))
  -- `G · Ḡ = φ(p)`
  have h2 : mk (toAMA p (gs p π)) * mk (toAMA p (gsb p π)) = φ p θ (toQA (eZ (p : ℤ))) := by
    have h := (beq_iff_toAMA _ _).1 (gauss_norm Hp Hp7 Hdivp Hnp Htp)
    rw [toAMA_cmul, toAMA_csub, toAMA_cscale, toAMA_cone, mul_one] at h
    rw [← map_mul, h, map_sub, hN]; exact sub_zero _
  -- `G^{q²} = φ(c) · G` (the Frobenius twice)
  have h3 : mk (toAMA p (gs p π)) ^ (q * q) = φ p θ (toQA c) * mk (toAMA p (gs p π)) := by
    have HD := qceq_of_ccong _ _ _ (frob_twice Hp Hp7 Hdivp Hnp Htp Hq Hq2)
    rw [qceq_iff_mk, toAMA_cpow, toAMA_cscale] at HD
    rw [← map_pow, HD, map_mul]; rfl
  -- `G^{q²} = φ(pJ)^m · G`
  have hq : mk (toAMA p (gs p π)) ^ (q * q) =
      φ p θ (toQA (SJ' p π)) ^ mmi q * mk (toAMA p (gs p π)) := by
    have hqq : 1 ≤ q * q := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero Hq.ne_zero Hq.ne_zero)
    have e : q * q = 3 * mmi q + 1 := by have := mmi_spec Hq2; omega
    conv_lhs => rw [e, pow_succ, pow_mul, h1]
  -- cancel `G` against `Ḡ`
  have key : φ p θ (toQA (emul (eZ (p : ℤ)) (epow (SJ' p π) (mmi q)))) =
      φ p θ (toQA (emul c (eZ (p : ℤ)))) := by
    simp only [toQA_emul, toQA_epow, map_mul, map_pow]
    linear_combination (φ p θ (toQA c) - φ p θ (toQA (SJ' p π)) ^ mmi q) * h2 +
      mk (toAMA p (gsb p π)) * h3 - mk (toAMA p (gsb p π)) * hq
  have HE : qceq p θ (cemb p (emul (eZ (p : ℤ)) (epow (SJ' p π) (mmi q))))
      (cemb p (emul c (eZ (p : ℤ)))) := by
    rw [qceq_iff_mk, mk_toAMA_cemb, mk_toAMA_cemb]; exact key
  have HF := qceq_cemb (by omega) _ _ _ HE
  -- cancel `p`
  have HG : econg θ (epow (SJ' p π) (mmi q)) c := by
    have e : esub (emul (eZ (p : ℤ)) (epow (SJ' p π) (mmi q))) (emul c (eZ (p : ℤ))) =
        emul (eZ (p : ℤ)) (esub (epow (SJ' p π) (mmi q)) c) := by eis_ring
    rw [e] at HF
    rcases irred_prime θ _ _ (CEisensteinInertFermat.q_irred Hq Hq2) HF with h | h
    · exact absurd h (theta_ndvd_p_i Hp Hq Hdivp Hq2)
    · exact h
  -- Euler's criterion mod `q`, then uniqueness of the cube root
  have hndvd := theta_ndvd_SJ_i Hp Hp7 Hdivp Hnp Htp Hq Hq2
  have HEu := chiq_cong Hq Hq2 (SJ' p π) hndvd
  exact cuberoot_unique_q Hq (epow (SJ' p π) (mmi q)) _ _ (chiq_cuberoot Hq Hq2 _ hndvd)
    (chn_cuberoot Hp Hnp _ (qbi_range Hp Hq (Hpq Hdivp Hq2))) HEu HG

/-! ## F. cubic reciprocity, inert case -/

/-- ORACLE: spectral-theory/CEisensteinRecInert.v : cubic_reciprocity_inert.
**`χ_q(π) = χ_π(q)`** for primary `π` of prime norm `p ≡ 1 (mod 3)` and a rational prime
`q ≡ 2 (mod 3)` (including `q = 2`; Rocq assumes `5 ≤ q`). -/
theorem cubic_reciprocity_inert (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdivp : 3 ∣ p - 1)
    (Hnp : enorm π = p) (Htp : edvd π (esub (eZ t0) eom)) (Hprp : primary π) (Hq : q.Prime)
    (Hq2 : q % 3 = 2) : chiq q π = chn p π q := by
  have HJ := CEisensteinReciprocity.Jsum_primary_eq p π t0 Hp Hp7 Hdivp Hnp Htp Hprp
  have Hpp : eZ (p : ℤ) = emul π (econj π) := by rw [emul_econj, Hnp]; rfl
  have hn := theta_ndvd_pi Hp Hnp Hq
  have HA := relation_A_inert Hp Hp7 Hdivp Hnp Htp Hq Hq2
  rw [SJ', HJ, Hpp, chiq_mul Hq Hq2, chiq_mul Hq Hq2, chiq_conj Hq Hq2 π hn,
    cuberoot_collapse2 _ (chiq_cuberoot Hq Hq2 π hn)] at HA
  rw [HA]
  exact chiv_mod Hp Hp7 Hdivp Hnp Htp q

/-- `cubic_reciprocity_inert` in mathlib's `ℤ[ω] = QuadraticAlgebra ℤ (-1) (-1)`. -/
theorem cubic_reciprocity_inert_toQA (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdivp : 3 ∣ p - 1)
    (Hnp : enorm π = p) (Htp : edvd π (esub (eZ t0) eom)) (Hprp : primary π) (Hq : q.Prime)
    (Hq2 : q % 3 = 2) : toQA (chiq q π) = toQA (chn p π q) := by
  rw [cubic_reciprocity_inert Hp Hp7 Hdivp Hnp Htp Hprp Hq Hq2]

/-- `χ_q(π)` is the value at `q` of mathlib's cubic `MulChar (ZMod p) ℤ[ω]` `chnMC`. -/
theorem cubic_reciprocity_inert_chnMC (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdivp : 3 ∣ p - 1)
    (Hnp : enorm π = p) (Htp : edvd π (esub (eZ t0) eom)) (Hprp : primary π) (Hq : q.Prime)
    (Hq2 : q % 3 = 2) :
    haveI : NeZero p := ⟨Hp.ne_zero⟩
    toQA (chiq q π) = chnMC Hp Hp7 Hdivp Hnp Htp (q : ZMod p) := by
  haveI : NeZero p := ⟨Hp.ne_zero⟩
  change toQA (chiq q π) = toQA (chn p π (q : ZMod p).val)
  rw [ZMod.val_natCast, cubic_reciprocity_inert Hp Hp7 Hdivp Hnp Htp Hprp Hq Hq2]
  exact congrArg toQA (chiv_mod Hp Hp7 Hdivp Hnp Htp q).symm

end RecInert

/-! ## Non-vacuity, `q = 2`, and `primary` is necessary -/

/-- The hypotheses hold at `p = 7`, `π = 2 + 3ω`, `t₀ = 4`, `q = 5` (and `q = 2`). -/
theorem hyps_example :
    Nat.Prime 7 ∧ 3 ∣ 7 - 1 ∧ CEisenstein.enorm ⟨2, 3⟩ = ((7 : ℕ) : ℤ) ∧
      edvd ⟨2, 3⟩ (esub (eZ 4) eom) ∧ primary ⟨2, 3⟩ ∧ Nat.Prime 5 ∧ 5 % 3 = 2 ∧
      Nat.Prime 2 ∧ 2 % 3 = 2 := by
  refine ⟨by decide, by decide, by decide, ⟨⟨-1, -2⟩, by decide⟩, by unfold primary; decide,
    by decide, by decide, by decide, by decide⟩

/-- At that example, `χ_5(π) = χ_π(5) = ω` (kernel-checked). -/
theorem reciprocity_example_5 : chiq 5 ⟨2, 3⟩ = eom ∧ chn 7 ⟨2, 3⟩ 5 = eom := by
  decide

/-- The case `q = 2` (excluded by Rocq's `5 ≤ q`): `χ_2(π) = χ_π(2) = ω` (kernel-checked). -/
theorem reciprocity_example_2 : chiq 2 ⟨2, 3⟩ = eom ∧ chn 7 ⟨2, 3⟩ 2 = eom := by
  decide

/-- Without `primary`, inert reciprocity fails: `ωπ` (`π = 2 + 3ω`) has norm `7`, divides
`4 − ω`, is not primary, and `χ_5(ωπ) ≠ χ_{ωπ}(5)`. -/
theorem not_reciprocity_inert_without_primary :
    CEisenstein.enorm (emul eom ⟨2, 3⟩) = ((7 : ℕ) : ℤ) ∧
      edvd (emul eom ⟨2, 3⟩) (esub (eZ 4) eom) ∧
      ¬ primary (emul eom ⟨2, 3⟩) ∧
      chiq 5 (emul eom ⟨2, 3⟩) ≠ chn 7 (emul eom ⟨2, 3⟩) 5 := by
  refine ⟨by decide, ⟨⟨-1, 1⟩, by decide⟩, by unfold primary; decide, by decide⟩

end TDLean.Spectral.CEisensteinRecInert
