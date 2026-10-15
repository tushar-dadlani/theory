/-
  TDLean.Spectral.CEisensteinGaussSum

  ORACLE: spectral-theory/CEisensteinGaussSum.v

  WHAT IS PROVED. In the group ring `Cyc` of `CEisensteinCyc` (`ℤ[ω][x]/(xᵖ − 1)`, read on
  `[0, p)`), the cubic Gauss sum `gs = Σ_t χ(t) xᵗ` is the coefficient function `chn p π`
  itself, and `gsb = cbar gs` is `g(χ̄)`. For `N(π) = p` prime, `3 ∣ p − 1`, `π ∣ t₀ − ω`:
  * `gauss_norm`: `g · g(χ̄) = p · δ₀ − N` exactly (`beq`), `N = 1 + x + ⋯ + x^{p−1}`;
  * `gauss_square`: `g · g = J · g(χ̄)` exactly, `J = Jsum p π = J(χ, χ)`;
  * `gauss_cube`: `g³ ≡ p J` modulo `N` (`ceq`).
  Helpers as in Rocq: `cscale_cmul_r`, `p_ge1`, `chn_norm1` (`χ(a) conj χ(a) = 1`), `chn_sq`
  (`χ(a)² = conj χ(a)`), `chn_neg` (`χ(−i) = χ(i)`), `msub_mulmod`
  (`n − n v ≡ n (1 − v)`), `seq0p2`, `msub1_1`, `msub1_small`, and the three full sums over
  `F_p`: `jacobi_full` (`Σ_v χ(v) conj χ(1 − v) = −1`), `chisq_full`, `Jsum_full`. All 15
  Rocq results and the 2 definitions are ported, by Rocq's route (reindex by `i = n v`).

  TRANSCRIPTION. Section variables/hypotheses become arguments (`Hp : p.Prime` for
  `prime (Z.of_nat p)`, `Hn : enorm π = p`, `Ht : edvd π (esub (eZ t0) eom)`); `seq a n` is
  `List.range' a n`; `ring` on `Eis` is `ring` in `QuadraticAlgebra ℤ (-1) (-1)` via `toQA`.

  MATHLIB IDENTIFICATIONS (beyond Rocq). Through `CEisensteinCyc.toAMA` into mathlib's group
  ring `R = AddMonoidAlgebra ℤ[ω] (ZMod p)`:
  * `toAMA gs = gaussSum χ' ψ` (`toAMA_gs_eq_gaussSum`), mathlib's Gauss sum of the cubic
    `MulChar` `χ' = chnMC` pushed into `R` (`MulChar.ringHomComp`) against the universal additive
    character `ψ t = single t 1` (`psiU`); likewise `toAMA gsb = gaussSum χ̄' ψ`;
  * `gauss_cube_mathlib`: `gaussSum χ' ψ ^ 3 − p · J(χ, χ) ∈ Ideal.span {N}` with mathlib's
    `jacobiSum` (`CEisensteinNormJ.Jsum_eq_jacobiSum`), derived in the commutative ring `R`
    from `gauss_norm` and `gauss_square` by `linear_combination`.
  mathlib's own `gaussSum_mul_gaussSum_eq_card` / `jacobiSum_mul_nontrivial` need the target to
  be a domain, which `R` is not (`R ⧸ (N) ≅ ℤ[ω][ζ_p]` is not formalised, as in Rocq).

  FINDINGS. All true as stated, nothing vacuous. `chn_sq` holds for every `a`, not only
  `a < p` (`CEisensteinJacobi.econj_chn_eq_sq`); `chn_norm1`, `chn_sq` need neither `Ht` nor
  `3 ∣ p − 1`. `Jsum_full` is `CEisensteinNormJ.JsumF` (Rocq's `msub p 1` is `sb p`).
  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEisensteinCycQuot
import TDLean.Spectral.CEisensteinNormJ
import TDLean.Spectral.ZmodPStar
import Mathlib.NumberTheory.GaussSum

namespace TDLean.Spectral.CEisensteinGaussSum

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv
  TDLean.Spectral.CEisensteinResidue TDLean.Spectral.CEisensteinFermat
  TDLean.Spectral.CEisensteinCubicMul TDLean.Spectral.CEisensteinSum
  TDLean.Spectral.CEisensteinJacobi TDLean.Spectral.CycIndex
  TDLean.Spectral.CEisensteinCyc TDLean.Spectral.CEisensteinCycQuot
open TDLean.Spectral.CEisensteinUnits (edvd econj emul_econj toQA_econj)
open TDLean.Spectral.CEisensteinNormJ (econj_mul cuberoot_sq Esum_const_one toQA_eopp JsumF
  seq0p)

/-- `ring` on `Eis`, through `toQA`. -/
local macro "eis_ring" : tactic =>
  `(tactic| (apply toQA_injective; simp only [toQA_emul, toQA_eadd, toQA_esub, toQA_eopp,
    toQA_econj, toQA_ezero, toQA_eone, toQA_eZ, star_zero]; push_cast; ring))

/-- ORACLE: spectral-theory/CEisensteinGaussSum.v : cscale_cmul_r. -/
theorem cscale_cmul_r (p : ℕ) (_Hp1 : 1 ≤ p) (c : Eis) (f g : Cyc) :
    beq p (cmul p f (cscale c g)) (cscale c (cmul p f g)) := by
  intro n _
  simp only [cmul, cscale]
  rw [← Esum_scale_l]
  exact Esum_ext _ _ _ fun i _ => by eis_ring

section GaussSum

variable {p : ℕ} {π : Eis} {t0 : ℤ}

/-- ORACLE: spectral-theory/CEisensteinGaussSum.v : p_ge1. -/
theorem p_ge1 (Hp7 : 7 ≤ p) : 1 ≤ p := by omega

/-- ORACLE (definition): spectral-theory/CEisensteinGaussSum.v : gs.
The Gauss sum `Σ_t χ(t) xᵗ`: its coefficient function is the character. -/
def gs (p : ℕ) (π : Eis) : Cyc := chn p π

/-- ORACLE (definition): spectral-theory/CEisensteinGaussSum.v : gsb. `g(χ̄)`. -/
def gsb (p : ℕ) (π : Eis) : Cyc := cbar (gs p π)

/-! ## A. small facts about the character -/

/-- ORACLE: spectral-theory/CEisensteinGaussSum.v : chn_norm1. `χ(a) conj χ(a) = 1`. -/
theorem chn_norm1 (Hp : p.Prime) (Hn : enorm π = p) (a : ℕ) (Ha : 1 ≤ a ∧ a ≤ p - 1) :
    emul (chn p π a) (econj (chn p π a)) = eone := by
  rw [emul_econj]
  rcases chn_cuberoot Hp Hn a Ha with E | E | E <;> rw [E] <;> decide

/-- ORACLE: spectral-theory/CEisensteinGaussSum.v : chn_sq. `χ(a)² = conj χ(a)` (every `a`). -/
theorem chn_sq (Hp : p.Prime) (Hn : enorm π = p) (a : ℕ) (_Ha : a < p) :
    emul (chn p π a) (chn p π a) = econj (chn p π a) :=
  (econj_chn_eq_sq Hp Hn a).symm

/-- `msub p a b` is `a − b` in `ZMod p` (for `b ≤ p`). -/
theorem cast_msub (a b : ℕ) (hb : b ≤ p) : ((msub p a b : ℕ) : ZMod p) = a - b := by
  rw [msub, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
    add_zero]

/-- Two naturals with equal images in `ZMod p` are congruent mod `p` (as integers). -/
theorem dvd_of_cast_eq (a b : ℕ) (h : (a : ZMod p) = (b : ZMod p)) :
    (p : ℤ) ∣ (a : ℤ) - b := by
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast; exact h.symm

/-- ORACLE: spectral-theory/CEisensteinGaussSum.v : chn_neg. `χ(−i) = χ(i)`, as `χ(−1) = 1`. -/
theorem chn_neg (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) (i : ℕ) (Hi : i < p) :
    chn p π (msub p 0 i) = chn p π i := by
  have hc : ((msub p 0 i : ℕ) : ZMod p) = ((((p - 1) * i) % p : ℕ) : ZMod p) := by
    rw [cast_msub _ _ Hi.le, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub (by omega),
      ZMod.natCast_self]
    push_cast; ring
  rw [CEisensteinNormJ.cg_chn Hp Hp7 Hdiv Hn Ht _ _ (dvd_of_cast_eq _ _ hc),
    chn_mul Hp Hp7 Hdiv Hn Ht, chn_minus_one Hp Hp7 Hdiv Hn Ht]
  exact emul_1 _

/-! ## B. the index identity behind the reindexing -/

/-- ORACLE: spectral-theory/CEisensteinGaussSum.v : msub_mulmod. `n − n v ≡ n (1 − v)`. -/
theorem msub_mulmod (Hp7 : 7 ≤ p) (n v : ℕ) (_Hn' : n < p) (Hv : v < p) :
    msub p n ((n * v) % p) = (n * msub p 1 v) % p := by
  have hp0 : 0 < p := by omega
  apply cgp_eq p _ _ (msub_lt p (by omega) _ _) (Nat.mod_lt _ hp0)
  apply dvd_of_cast_eq
  rw [cast_msub _ _ (Nat.mod_lt _ hp0).le, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul,
    Nat.cast_mul, cast_msub _ _ Hv.le]
  push_cast; ring

/-! ## C. the two Jacobi sums, over all of `F_p` -/

/-- ORACLE: spectral-theory/CEisensteinGaussSum.v : seq0p2. -/
theorem seq0p2 (Hp7 : 7 ≤ p) : List.range' 0 p = 0 :: 1 :: List.range' 2 (p - 2) := seq0p Hp7

/-- ORACLE: spectral-theory/CEisensteinGaussSum.v : msub1_1. -/
theorem msub1_1 (_Hp7 : 7 ≤ p) : msub p 1 1 = 0 := by
  rw [msub, Nat.add_sub_cancel_left, Nat.mod_self]

/-- ORACLE: spectral-theory/CEisensteinGaussSum.v : msub1_small. -/
theorem msub1_small (v : ℕ) (Hv : 2 ≤ v ∧ v ≤ p - 1) : msub p 1 v = 1 + p - v := by
  rw [msub]; exact Nat.mod_eq_of_lt (by omega)

/-- ORACLE: spectral-theory/CEisensteinGaussSum.v : jacobi_full.
`Σ_{v ∈ F_p} χ(v) conj χ(1 − v) = −1` (the degenerate Jacobi sum `J(χ, χ̄)`). -/
theorem jacobi_full (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) :
    Esum (fun v => emul (chn p π v) (econj (chn p π (msub p 1 v)))) (List.range' 0 p)
      = eopp eone := by
  rw [seq0p2 Hp7, Esum_cons, Esum_cons, msub1_1 Hp7, chn_zero Hp Hn,
    Esum_ext _ (fun x => emul (chn p π x) (econj (chn p π (1 + p - x)))) _
      (fun x hx => by rw [List.mem_range'_1] at hx; rw [msub1_small x (by omega)]),
    jacobi_degenerate Hp Hp7 Hdiv Hn Ht]
  eis_ring

/-- ORACLE: spectral-theory/CEisensteinGaussSum.v : chisq_full. `Σ_{i ∈ F_p} conj χ(i) = 0`. -/
theorem chisq_full (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) :
    Esum (fun i => econj (chn p π i)) (List.range' 0 p) = ezero := by
  have H : Esum (chn p π) (List.range' 0 p) = ezero := char_sum_zero_full Hp Hp7 Hdiv Hn Ht
  rw [← econj_Esum, H]; rfl

/-- ORACLE: spectral-theory/CEisensteinGaussSum.v : Jsum_full.
`Σ_{v ∈ F_p} χ(v) χ(1 − v) = J(χ, χ)` (`CEisensteinNormJ.JsumF`). -/
theorem Jsum_full (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hn : enorm π = p) :
    Esum (fun v => emul (chn p π v) (chn p π (msub p 1 v))) (List.range' 0 p) = Jsum p π :=
  JsumF Hp Hp7 Hn

/-! ## D. the two exact identities -/

/-- ORACLE: spectral-theory/CEisensteinGaussSum.v : gauss_norm.
`g · g(χ̄) = p · δ₀ − N`, exactly. -/
theorem gauss_norm (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) :
    beq p (cmul p (gs p π) (gsb p π)) (csub (cscale (eZ p) (cone p)) cN) := by
  intro n Hn'
  simp only [cmul, gsb, cbar, gs, csub, cscale, cN, cone]
  rcases Nat.eq_zero_or_pos n with rfl | Hn0
  · -- the diagonal coefficient is `p − 1`
    rw [Esum_ext _ (fun i => emul (chn p π i) (econj (chn p π i))) _
      (fun i hi => by
        rw [List.mem_range'_1] at hi; rw [chn_neg Hp Hp7 Hdiv Hn Ht i (by omega)])]
    have Hs : List.range' 0 p = 0 :: List.range' 1 (p - 1) := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [Nat.add_sub_cancel]; rfl
    rw [Hs, Esum_cons, chn_zero Hp Hn,
      Esum_ext _ (fun _ => eone) _ (fun i hi => by
        rw [List.mem_range'_1] at hi; exact chn_norm1 Hp Hn i ⟨by omega, by omega⟩),
      Esum_const_one, List.length_range', cdelta_hit]
    have e : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    rw [e]
    eis_ring
  · -- off the diagonal it is the degenerate Jacobi sum, `−1`
    have Hnd : ¬ p ∣ n := ZmodPStar.unit_not_div p n Hn0 (by omega)
    refine ((Esum_mulperm (p_ge1 Hp7) Hp
      (fun i => emul (chn p π i) (econj (chn p π (msub p n i)))) n Hnd).symm.trans
      (Esum_ext _ (fun v => emul (chn p π v) (econj (chn p π (msub p 1 v)))) _
        fun v hv => ?_)).trans ?_
    · rw [List.mem_range'_1] at hv
      show emul (chn p π ((n * v) % p)) (econj (chn p π (msub p n ((n * v) % p)))) = _
      rw [msub_mulmod Hp7 n v Hn' (by omega), chn_mul Hp Hp7 Hdiv Hn Ht,
        chn_mul Hp Hp7 Hdiv Hn Ht, econj_mul]
      have h := congrArg toQA (chn_norm1 Hp Hn n ⟨Hn0, by omega⟩)
      apply toQA_injective
      simp only [toQA_emul, toQA_econj, toQA_eone] at h ⊢
      linear_combination (toQA (chn p π v) * star (toQA (chn p π (msub p 1 v)))) * h
    · rw [jacobi_full Hp Hp7 Hdiv Hn Ht, cdelta_miss 0 n (by omega) Hn' (by omega)]
      eis_ring

/-- ORACLE: spectral-theory/CEisensteinGaussSum.v : gauss_square.
`g · g = J · g(χ̄)`, exactly. -/
theorem gauss_square (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) :
    beq p (cmul p (gs p π) (gs p π)) (cscale (Jsum p π) (gsb p π)) := by
  intro n Hn'
  simp only [cmul, gsb, cbar, gs, cscale]
  rcases Nat.eq_zero_or_pos n with rfl | Hn0
  · -- the diagonal coefficient is `Σ_v χ(v)² = conj (Σ_v χ(v)) = 0`
    rw [Esum_ext _ (fun i => econj (chn p π i)) _
      (fun i hi => by
        rw [List.mem_range'_1] at hi
        rw [chn_neg Hp Hp7 Hdiv Hn Ht i (by omega)]; exact chn_sq Hp Hn i (by omega)),
      chisq_full Hp Hp7 Hdiv Hn Ht, chn_zero Hp Hn]
    eis_ring
  · -- off the diagonal it is `χ(n)² J = conj χ(n) · J`
    have Hnd : ¬ p ∣ n := ZmodPStar.unit_not_div p n Hn0 (by omega)
    refine ((Esum_mulperm (p_ge1 Hp7) Hp
      (fun i => emul (chn p π i) (chn p π (msub p n i))) n Hnd).symm.trans
      (Esum_ext _ (fun v => emul (econj (chn p π n))
        (emul (chn p π v) (chn p π (msub p 1 v)))) _ fun v hv => ?_)).trans ?_
    · rw [List.mem_range'_1] at hv
      show emul (chn p π ((n * v) % p)) (chn p π (msub p n ((n * v) % p))) = _
      rw [msub_mulmod Hp7 n v Hn' (by omega), chn_mul Hp Hp7 Hdiv Hn Ht,
        chn_mul Hp Hp7 Hdiv Hn Ht, ← chn_sq Hp Hn n Hn']
      eis_ring
    · rw [Esum_scale_l, Jsum_full Hp Hp7 Hn]
      eis_ring

/-! ## E. the cube -/

/-- `g³ − p J ∈ (N)` in the group ring, from the two exact identities. -/
theorem gauss_cube_toAMA [NeZero p] (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1)
    (Hn : enorm π = p) (Ht : edvd π (esub (eZ t0) eom)) :
    toAMA p (gs p π) ^ 3 - toAMA p (cemb p (emul (eZ p) (Jsum p π)))
      ∈ Ideal.span {toAMA p cN} := by
  have h1 := (beq_iff_toAMA _ _).1 (gauss_norm Hp Hp7 Hdiv Hn Ht)
  have h2 := (beq_iff_toAMA _ _).1 (gauss_square Hp Hp7 Hdiv Hn Ht)
  rw [toAMA_cmul, toAMA_csub, toAMA_cscale, toAMA_cone] at h1
  rw [toAMA_cmul, toAMA_cscale] at h2
  have hs : AddMonoidAlgebra.single (0 : ZMod p) (toQA (eZ p) * toQA (Jsum p π))
      = AddMonoidAlgebra.single 0 (toQA (eZ p)) * AddMonoidAlgebra.single 0 (toQA (Jsum p π)) := by
    rw [AddMonoidAlgebra.single_mul_single, add_zero]
  rw [toAMA_cemb, toQA_emul, hs]
  rw [Ideal.mem_span_singleton']
  refine ⟨-AddMonoidAlgebra.single 0 (toQA (Jsum p π)), ?_⟩
  linear_combination (-1 : AddMonoidAlgebra EisQA (ZMod p)) *
    (toAMA p (gs p π) * h2 + AddMonoidAlgebra.single 0 (toQA (Jsum p π)) * h1)

/-- ORACLE: spectral-theory/CEisensteinGaussSum.v : gauss_cube.
`g³ ≡ p J` modulo `N` (i.e. in `ℤ[ω][x]/(1 + x + ⋯ + x^{p−1})`). -/
theorem gauss_cube (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) :
    ceq p (cpow p (gs p π) 3) (cemb p (emul (eZ p) (Jsum p π))) := by
  haveI : NeZero p := ⟨by omega⟩
  rw [ceq_iff_mem_span, toAMA_cpow]
  exact gauss_cube_toAMA Hp Hp7 Hdiv Hn Ht

end GaussSum

/-! ## mathlib: `gs` is `gaussSum`, and `g³ ≡ p J(χ, χ)` mod `(N)` -/

/-- The universal additive character `t ↦ xᵗ = single t 1` of `ZMod p` in its group ring. -/
noncomputable def psiU (p : ℕ) : AddChar (ZMod p) (AddMonoidAlgebra EisQA (ZMod p)) where
  toFun t := AddMonoidAlgebra.single t 1
  map_zero_eq_one' := rfl
  map_add_eq_mul' a b := by rw [AddMonoidAlgebra.single_mul_single, mul_one]

/-- `toAMA f = Σ_t f(t) xᵗ`: the group-ring element with coefficient function `f`. -/
theorem toAMA_eq_sum {p : ℕ} [NeZero p] (f : Cyc) :
    toAMA p f = ∑ t : ZMod p, AddMonoidAlgebra.single t (toQA (f t.val)) := by
  refine AddMonoidAlgebra.ext fun y => ?_
  change _ = (∑ t : ZMod p, Finsupp.single t (toQA (f t.val))) y
  rw [toAMA_apply, Finsupp.finset_sum_apply]
  simp [Finsupp.single_apply]

section Mathlib

variable {p : ℕ} [NeZero p] {π : Eis} {t0 : ℤ}

/-- **The Rocq Gauss sum is mathlib's `gaussSum`** of the cubic character (pushed into the
group ring `ℤ[ω][ZMod p]`) against the universal additive character `psiU`. -/
theorem toAMA_gs_eq_gaussSum (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1)
    (Hn : enorm π = p) (Ht : edvd π (esub (eZ t0) eom)) :
    toAMA p (gs p π) = gaussSum ((chnMC Hp Hp7 Hdiv Hn Ht).ringHomComp
      AddMonoidAlgebra.singleZeroRingHom) (psiU p) := by
  rw [toAMA_eq_sum, gaussSum]
  refine Finset.sum_congr rfl fun t _ => ?_
  change _ = AddMonoidAlgebra.single 0 (toQA (chn p π t.val)) * AddMonoidAlgebra.single t 1
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]; rfl

/-- `gsb = g(χ̄)`: mathlib's `gaussSum` of the inverse (= conjugate) character. -/
theorem toAMA_gsb_eq_gaussSum (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1)
    (Hn : enorm π = p) (Ht : edvd π (esub (eZ t0) eom)) :
    toAMA p (gsb p π) = gaussSum ((chnMC Hp Hp7 Hdiv Hn Ht)⁻¹.ringHomComp
      AddMonoidAlgebra.singleZeroRingHom) (psiU p) := by
  rw [toAMA_eq_sum, gaussSum]
  refine Finset.sum_congr rfl fun t _ => ?_
  change _ = AddMonoidAlgebra.single 0 ((chnMC Hp Hp7 Hdiv Hn Ht)⁻¹ t)
    * AddMonoidAlgebra.single t 1
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  have ht : ((t.val : ℕ) : ZMod p) = t := ZMod.natCast_zmod_val t
  rw [← ht, chnMC_inv_natCast Hp Hp7 Hdiv Hn Ht, ht]; rfl

/-- **`g(χ)³ ≡ p · J(χ, χ)` modulo `(N)`** in `ℤ[ω][ZMod p]`, with mathlib's `gaussSum` and
`jacobiSum` (`N = Σ_t xᵗ`). -/
theorem gauss_cube_mathlib (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1)
    (Hn : enorm π = p) (Ht : edvd π (esub (eZ t0) eom)) :
    gaussSum ((chnMC Hp Hp7 Hdiv Hn Ht).ringHomComp AddMonoidAlgebra.singleZeroRingHom)
        (psiU p) ^ 3
      - AddMonoidAlgebra.single 0
          ((p : EisQA) * jacobiSum (chnMC Hp Hp7 Hdiv Hn Ht) (chnMC Hp Hp7 Hdiv Hn Ht))
      ∈ Ideal.span {∑ t : ZMod p, AddMonoidAlgebra.single t (1 : EisQA)} := by
  have h := gauss_cube_toAMA Hp Hp7 Hdiv Hn Ht
  rw [toAMA_gs_eq_gaussSum Hp Hp7 Hdiv Hn Ht, toAMA_cemb, toQA_emul, toQA_eZ,
    CEisensteinNormJ.Jsum_eq_jacobiSum Hp Hp7 Hdiv Hn Ht, toAMA_cN] at h
  exact_mod_cast h

end Mathlib

end TDLean.Spectral.CEisensteinGaussSum
