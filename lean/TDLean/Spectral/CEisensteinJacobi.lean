/-
  TDLean.Spectral.CEisensteinJacobi

  ORACLE: spectral-theory/CEisensteinJacobi.v

  WHAT IS PROVED. All seventeen Rocq results and the three definitions.
  * `Esum_bij2`: reindexing `Esum` along a map `φ` that is injective on a duplicate-free `l1`
    and lands in a list `l2` no longer than `l1` (surjectivity by counting).
  * `econj_add`, `econj_zero`, `econj_Esum`: conjugation is additive and commutes with `Esum`.
  * For the cubic residue character `chn p π n = chiv p π n` (`N(π) = p` prime, `3 ∣ p − 1`,
    `π ∣ t₀ − ω`): multiplicativity mod `p` (`chn_mul`), `χ(1) = 1`, nonvanishing and
    cube-root values on `1 ≤ a ≤ p − 1`, `conj χ(s) = χ(s⁻¹)` (`chn_conj`), the sum of the
    conjugate character vanishes (`chisq_sum_zero`), `χ(−1) = 1` (`chn_minus_one`), and the
    **degenerate Jacobi sum** `Σ_{t=2}^{p−1} χ(t) conj χ(1 − t) = −1` (`jacobi_degenerate`),
    by the substitution `t ↦ t/(1 − t)` (`tmap`, a bijection `{2..p−1} → {1..p−2}`:
    `tmap_range`, `tmap_inj`, `jacobi_term`). `Jsum` (the non-degenerate `J(χ, χ)`) is only
    defined, in Rocq as here.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `chnMC : MulChar (ZMod p) (QuadraticAlgebra ℤ (-1) (-1))`, `chnMC n = toQA (chn p π n)`
    (`chnMC_natCast`); it is nontrivial (`chnMC_ne_one`), `chnMC (−1) = 1`, its inverse is
    the conjugate (`chnMC_inv_natCast`), and it sums to zero (`sum_chnMC_eq_zero`,
    `MulChar.sum_eq_zero_of_ne_one`).
  * Rocq's degenerate sum is mathlib's Jacobi sum `J(χ, χ⁻¹)`
    (`jacobi_degenerate_eq_jacobiSum`), and `jacobi_degenerate` is
    `jacobiSum_nontrivial_inv` (`J(χ, χ⁻¹) = −χ(−1)`) with `χ(−1) = 1`
    (`jacobiSum_chnMC_inv`, `jacobi_degenerate_mathlib`).
  * The `tmap` arithmetic is done in the field `ZMod p` (`cast_tmap`: `tmap x = x/(1 − x)`).

  FINDINGS. All true as stated; nothing vacuous. `chisq_sum_zero` is misnamed: it sums
  `conj χ(n)`, not `χ(n)²`. The two agree pointwise for a cubic character (`conj z = z²` on
  `{0, 1, ω, ω²}`: `econj_chn_eq_sq`), so the name is right up to that identity; the literal
  `Σ χ(n)² = 0` is `chisq_sum_zero_sq`. `Hp2` is a consequence of `7 ≤ p` alone; `Hp7` is
  itself implied by the other hypotheses (`CEisensteinSplit.seven_le`). The hypotheses of
  `Esum_bij2` do not require `l2` duplicate-free (as in Rocq). Axioms: the standard three.
-/
import TDLean.Spectral.CEisensteinSum
import TDLean.Spectral.FpField
import Mathlib.NumberTheory.JacobiSum.Basic

namespace TDLean.Spectral.CEisensteinJacobi

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv
  TDLean.Spectral.CEisensteinResidue TDLean.Spectral.CEisensteinFermat
  TDLean.Spectral.CEisensteinCubicMul TDLean.Spectral.CEisensteinCubicFun
  TDLean.Spectral.CEisensteinSum TDLean.Spectral.FpField
open TDLean.Spectral.CEisensteinUnits (edvd edvd_iff_dvd econj emul_econj toQA_econj)

/-! ## A. reindexing along a bijection between two lists -/

/-- ORACLE: spectral-theory/CEisensteinJacobi.v : Esum_bij2. -/
theorem Esum_bij2 (f : ℕ → Eis) (l1 l2 : List ℕ) (phi : ℕ → ℕ) (Hnd : l1.Nodup)
    (Hlen : l2.length ≤ l1.length) (Hin : ∀ x ∈ l1, phi x ∈ l2)
    (Hinj : ∀ x ∈ l1, ∀ y ∈ l1, phi x = phi y → x = y) :
    Esum (fun x => f (phi x)) l1 = Esum f l2 := by
  have hnd : (l1.map phi).Nodup := Hnd.map_on fun x hx y hy h => Hinj x hx y hy h
  have hsub : l1.map phi ⊆ l2 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    exact Hin x hx
  have hperm : (l1.map phi).Perm l2 :=
    (hnd.subperm hsub).perm_of_length_le (by simpa using Hlen)
  have e : Esum (fun x => f (phi x)) l1 = Esum f (l1.map phi) := by
    unfold Esum; rw [List.map_map]; rfl
  rw [e]
  exact Esum_perm f _ _ hperm

/-- ORACLE: spectral-theory/CEisensteinJacobi.v : econj_add. -/
theorem econj_add (x y : Eis) : econj (eadd x y) = eadd (econj x) (econj y) := by
  ext <;> simp [econj, eadd] <;> ring

/-- ORACLE: spectral-theory/CEisensteinJacobi.v : econj_zero. -/
theorem econj_zero : econj ezero = ezero := rfl

/-- ORACLE: spectral-theory/CEisensteinJacobi.v : econj_Esum. -/
theorem econj_Esum (f : ℕ → Eis) (l : List ℕ) :
    econj (Esum f l) = Esum (fun x => econj (f x)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [Esum_cons, Esum_cons, econj_add, ih]

/-- ORACLE: spectral-theory/CEisensteinJacobi.v : chn.
The character as a function of a natural number. -/
def chn (p : ℕ) (π : Eis) (n : ℕ) : Eis := chiv p π (eZ (n : ℤ))

/-- ORACLE: spectral-theory/CEisensteinJacobi.v : Jsum.
The Jacobi sum `J(χ, χ) = Σ_{t=2}^{p−1} χ(t) χ(1 − t)` (defined only, as in Rocq). -/
def Jsum (p : ℕ) (π : Eis) : Eis :=
  Esum (fun t => emul (chn p π t) (chn p π (1 + p - t))) (List.range' 2 (p - 2))

/-- ORACLE: spectral-theory/CEisensteinJacobi.v : tmap. `t ↦ t/(1 − t) mod p`. -/
def tmap (p x : ℕ) : ℕ := (x * finv p (1 + p - x)) % p

section Jacobi

variable {p : ℕ} {π : Eis} {t0 : ℤ}

/-- ORACLE: spectral-theory/CEisensteinJacobi.v : Hp2. -/
theorem Hp2 (Hp7 : 7 ≤ p) : 2 ≤ p := by omega

/-- `chn` depends only on `n mod p`. -/
theorem chn_mod (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) (n : ℕ) : chn p π (n % p) = chn p π n :=
  chiv_mod Hp Hp7 Hdiv Hn Ht n

/-- `χ(0) = 0`. -/
theorem chn_zero (Hp : p.Prime) (Hn : enorm π = p) : chn p π 0 = ezero :=
  chiv_zero Hp Hn _ ((edvd_iff_dvd _ _).2 (by simp [toQA_eZ]))

/-- ORACLE: spectral-theory/CEisensteinJacobi.v : chn_mul. -/
theorem chn_mul (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) (a b : ℕ) :
    chn p π ((a * b) % p) = emul (chn p π a) (chn p π b) := by
  rw [chn_mod Hp Hp7 Hdiv Hn Ht, chn, Nat.cast_mul, eZ_mul]
  exact chiv_mul Hp Hp7 Hdiv Hn Ht _ _

/-- ORACLE: spectral-theory/CEisensteinJacobi.v : chn_one. -/
theorem chn_one (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) : chn p π 1 = eone := by
  rw [chn, Nat.cast_one, eZ_one]; exact chiv_one Hp Hp7 Hdiv Hn Ht

/-- ORACLE: spectral-theory/CEisensteinJacobi.v : chn_ndvd. -/
theorem chn_ndvd (Hp : p.Prime) (Hn : enorm π = p) (a : ℕ) (Ha : 1 ≤ a ∧ a ≤ p - 1) :
    ¬ edvd π (eZ (a : ℤ)) :=
  pi_ndvd_small Hp Hn a Ha

/-- ORACLE: spectral-theory/CEisensteinJacobi.v : chn_cuberoot. -/
theorem chn_cuberoot (Hp : p.Prime) (Hn : enorm π = p) (a : ℕ) (Ha : 1 ≤ a ∧ a ≤ p - 1) :
    cuberoot (chn p π a) :=
  chiv_cuberoot Hp Hn _ (chn_ndvd Hp Hn a Ha)

/-- ORACLE: spectral-theory/CEisensteinJacobi.v : chn_ne0. -/
theorem chn_ne0 (Hp : p.Prime) (Hn : enorm π = p) (a : ℕ) (Ha : 1 ≤ a ∧ a ≤ p - 1) :
    chn p π a ≠ ezero := by
  rcases chn_cuberoot Hp Hn a Ha with E | E | E <;> rw [E] <;> decide

/-- ORACLE: spectral-theory/CEisensteinJacobi.v : chn_conj. `conj χ(s) = χ(s⁻¹)`. -/
theorem chn_conj (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) (s : ℕ) (Hs : 1 ≤ s ∧ s ≤ p - 1) :
    econj (chn p π s) = chn p π (finv p s) := by
  have H1 : emul (chn p π s) (econj (chn p π s)) = eone := by
    rw [emul_econj]
    rcases chn_cuberoot Hp Hn s Hs with E | E | E <;> rw [E] <;> decide
  have H2 : emul (chn p π s) (chn p π (finv p s)) = eone := by
    rw [← chn_mul Hp Hp7 Hdiv Hn Ht, inv_correct p s Hp Hs]
    exact chn_one Hp Hp7 Hdiv Hn Ht
  exact CEisensteinUFD.emul_cancel _ _ _ (chn_ne0 Hp Hn s Hs) (H1.trans H2.symm)

/-! ## B. the conjugate (= squared) character also sums to zero -/

/-- ORACLE: spectral-theory/CEisensteinJacobi.v : chisq_sum_zero.
`Σ_{n=1}^{p−1} conj χ(n) = 0` (the Rocq name says `χ²`; see `chisq_sum_zero_sq`). -/
theorem chisq_sum_zero (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) :
    Esum (fun n => econj (chn p π n)) (List.range' 1 (p - 1)) = ezero := by
  rw [← econj_Esum]
  have h : Esum (chn p π) (List.range' 1 (p - 1)) = ezero := char_sum_zero Hp Hp7 Hdiv Hn Ht
  rw [h]; rfl

/-- For the cubic character, `conj χ(n) = χ(n)²` for every `n`. -/
theorem econj_chn_eq_sq (Hp : p.Prime) (Hn : enorm π = p) (n : ℕ) :
    econj (chn p π n) = emul (chn p π n) (chn p π n) := by
  by_cases h : edvd π (eZ (n : ℤ))
  · rw [chn, chiv_zero Hp Hn _ h]; decide
  · rcases chiv_cuberoot Hp Hn _ h with E | E | E <;> rw [chn, E] <;> decide

/-- The literal reading of the Rocq name: `Σ_{n=1}^{p−1} χ(n)² = 0`. -/
theorem chisq_sum_zero_sq (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) :
    Esum (fun n => emul (chn p π n) (chn p π n)) (List.range' 1 (p - 1)) = ezero := by
  rw [← chisq_sum_zero Hp Hp7 Hdiv Hn Ht]
  exact Esum_ext _ _ _ fun n _ => (econj_chn_eq_sq Hp Hn n).symm

/-! ## C. `χ(−1) = 1` -/

/-- ORACLE: spectral-theory/CEisensteinJacobi.v : chn_minus_one. `−1 = (−1)³` is a cube. -/
theorem chn_minus_one (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) : chn p π (p - 1) = eone := by
  have Hnd := chn_ndvd Hp Hn (p - 1) ⟨by omega, le_rfl⟩
  have Hc := chiv_cube Hp Hp7 Hdiv Hn Ht _ Hnd
  rw [epow_eZ] at Hc
  have hd : (p : ℤ) ∣ ((p - 1 : ℕ) : ℤ) ^ 3 - ((p - 1 : ℕ) : ℤ) := by
    have e : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    rw [e]
    exact ⟨((p : ℤ) - 1) * ((p : ℤ) - 2), by ring⟩
  have Hcong := chiv_cong_eq Hp Hp7 Hdiv Hn Ht _ _ (econg_eZ_of_dvd Hp Hn _ _ hd)
  rw [chn, ← Hcong]
  exact Hc

/-! ## D. the degenerate Jacobi sum -/

/-- `((1 + p − x : ℕ) : ZMod p) = 1 − x`. -/
theorem cast_one_add_sub (x : ℕ) (hx : x ≤ p) : ((1 + p - x : ℕ) : ZMod p) = 1 - x := by
  rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, Nat.cast_one, add_zero]

/-- In `ZMod p`, `tmap x = x/(1 − x)`. -/
theorem cast_tmap (Hp : p.Prime) (x : ℕ) (hx : 2 ≤ x ∧ x ≤ p - 1) :
    ((tmap p x : ℕ) : ZMod p) = (x : ZMod p) * (1 - (x : ZMod p))⁻¹ := by
  haveI := Fact.mk Hp
  rw [tmap, ZMod.natCast_mod, Nat.cast_mul, finv_eq_inv p _ Hp ⟨by omega, by omega⟩,
    cast_one_add_sub x (by omega)]

theorem natCast_ne_zero_of (x : ℕ) (hx : 1 ≤ x ∧ x ≤ p - 1) : (x : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => by have := Nat.le_of_dvd (by omega) h; omega

theorem one_sub_ne_zero (x : ℕ) (hx : 2 ≤ x ∧ x ≤ p - 1) : (1 - x : ZMod p) ≠ 0 := by
  intro h
  have e : ((x : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast; linear_combination -h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at e
  omega

/-- ORACLE: spectral-theory/CEisensteinJacobi.v : tmap_range.
`t ↦ t/(1 − t)` maps `{2..p−1}` into `{1..p−2}`. -/
theorem tmap_range (Hp : p.Prime) (x : ℕ) (Hx : x ∈ List.range' 2 (p - 2)) :
    tmap p x ∈ List.range' 1 (p - 2) := by
  haveI := Fact.mk Hp
  have hp2 := Hp.two_le
  rw [List.mem_range'_1] at Hx ⊢
  have hlt : tmap p x < p := Nat.mod_lt _ (by omega)
  have hc := cast_tmap Hp x ⟨by omega, by omega⟩
  have hx0 := natCast_ne_zero_of (p := p) x ⟨by omega, by omega⟩
  have h1x := one_sub_ne_zero (p := p) x ⟨by omega, by omega⟩
  refine ⟨?_, ?_⟩
  · by_contra h0
    rw [show tmap p x = 0 by omega, Nat.cast_zero] at hc
    exact mul_ne_zero hx0 (inv_ne_zero h1x) hc.symm
  · by_contra h
    rw [show tmap p x = p - 1 by omega, Nat.cast_sub (by omega), ZMod.natCast_self,
      Nat.cast_one, zero_sub] at hc
    have h2 := congrArg (· * (1 - (x : ZMod p))) hc
    simp only [inv_mul_cancel_right₀ h1x] at h2
    have : (1 : ZMod p) = 0 := by linear_combination (-1 : ZMod p) * h2
    exact one_ne_zero this

/-- ORACLE: spectral-theory/CEisensteinJacobi.v : tmap_inj. -/
theorem tmap_inj (Hp : p.Prime) (x y : ℕ) (Hx : x ∈ List.range' 2 (p - 2))
    (Hy : y ∈ List.range' 2 (p - 2)) (He : tmap p x = tmap p y) : x = y := by
  haveI := Fact.mk Hp
  rw [List.mem_range'_1] at Hx Hy
  have h1x := one_sub_ne_zero (p := p) x ⟨by omega, by omega⟩
  have h1y := one_sub_ne_zero (p := p) y ⟨by omega, by omega⟩
  have hc := congrArg (fun n : ℕ => (n : ZMod p)) He
  simp only [cast_tmap Hp x ⟨by omega, by omega⟩, cast_tmap Hp y ⟨by omega, by omega⟩,
    ← div_eq_mul_inv] at hc
  rw [div_eq_div_iff h1x h1y] at hc
  have e : (x : ZMod p) = y := by linear_combination hc
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at e
  exact e

/-- ORACLE: spectral-theory/CEisensteinJacobi.v : jacobi_term.
`χ(t) conj χ(1 − t) = χ(t/(1 − t))`. -/
theorem jacobi_term (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) (x : ℕ) (Hx : x ∈ List.range' 2 (p - 2)) :
    emul (chn p π x) (econj (chn p π (1 + p - x))) = chn p π (tmap p x) := by
  rw [List.mem_range'_1] at Hx
  rw [chn_conj Hp Hp7 Hdiv Hn Ht (1 + p - x) ⟨by omega, by omega⟩, tmap,
    chn_mul Hp Hp7 Hdiv Hn Ht]

theorem toQA_eopp_eone : toQA (eopp eone) = -1 := by
  rw [show eopp eone = esub ezero eone by decide, toQA_esub, toQA_ezero, toQA_eone, zero_sub]

/-- ORACLE: spectral-theory/CEisensteinJacobi.v : jacobi_degenerate.
`Σ_{t=2}^{p−1} χ(t) conj χ(1 − t) = −1`. -/
theorem jacobi_degenerate (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) :
    Esum (fun x => emul (chn p π x) (econj (chn p π (1 + p - x)))) (List.range' 2 (p - 2))
      = eopp eone := by
  rw [Esum_ext _ (fun x => chn p π (tmap p x)) _
      (fun x hx => jacobi_term Hp Hp7 Hdiv Hn Ht x hx),
    Esum_bij2 (chn p π) _ _ (tmap p) List.nodup_range' (by simp)
      (fun x hx => tmap_range Hp x hx) (fun x hx y hy h => tmap_inj Hp x y hx hy h)]
  have Hzero : Esum (chn p π) (List.range' 1 (p - 1)) = ezero :=
    char_sum_zero Hp Hp7 Hdiv Hn Ht
  have hsplit : List.range' 1 (p - 1) = List.range' 1 (p - 2) ++ [p - 1] := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    rw [show q + 2 - 1 = q + 1 by omega, show q + 2 - 2 = q by omega, List.range'_concat]
    simp; omega
  apply toQA_injective
  have h := congrArg toQA Hzero
  rw [hsplit, toQA_Esum, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton, chn_minus_one Hp Hp7 Hdiv Hn Ht, toQA_eone, toQA_ezero] at h
  rw [toQA_Esum, toQA_eopp_eone]
  linear_combination h

/-! ## mathlib: the character as a `MulChar`, and the Jacobi sum `J(χ, χ⁻¹)` -/

/-- The cubic character as a mathlib multiplicative character `ZMod p → ℤ[ω]`. -/
noncomputable def chnMC (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) : MulChar (ZMod p) EisQA where
  toFun x := toQA (chn p π x.val)
  map_one' := by
    change toQA (chn p π (1 : ZMod p).val) = 1
    rw [ZMod.val_one_eq_one_mod, chn_mod Hp Hp7 Hdiv Hn Ht, chn_one Hp Hp7 Hdiv Hn Ht, toQA_eone]
  map_mul' x y := by
    change toQA (chn p π (x * y).val) = toQA (chn p π x.val) * toQA (chn p π y.val)
    rw [ZMod.val_mul, chn_mul Hp Hp7 Hdiv Hn Ht, toQA_emul]
  map_nonunit' x hx := by
    haveI := Fact.mk Hp
    have : x = 0 := by
      by_contra h; exact hx (Ne.isUnit h)
    subst this
    change toQA (chn p π (0 : ZMod p).val) = 0
    rw [ZMod.val_zero, chn_zero Hp Hn, toQA_ezero]

theorem chnMC_natCast (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) (n : ℕ) :
    chnMC Hp Hp7 Hdiv Hn Ht (n : ZMod p) = toQA (chn p π n) := by
  change toQA (chn p π (n : ZMod p).val) = _
  rw [ZMod.val_natCast, chn_mod Hp Hp7 Hdiv Hn Ht]

theorem chnMC_ne_one (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) : chnMC Hp Hp7 Hdiv Hn Ht ≠ 1 := by
  haveI := Fact.mk Hp
  obtain ⟨c, hc, hne⟩ := chiv_nontrivial Hp Hp7 Hdiv Hn Ht
  intro h
  apply hne
  have h1 := DFunLike.congr_fun h (c : ZMod p)
  rw [chnMC_natCast, MulChar.one_apply (Ne.isUnit (natCast_ne_zero_of c hc))] at h1
  exact toQA_injective (h1.trans toQA_eone.symm)

theorem chnMC_neg_one (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) : chnMC Hp Hp7 Hdiv Hn Ht (-1) = 1 := by
  have e : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [e, chnMC_natCast, chn_minus_one Hp Hp7 Hdiv Hn Ht, toQA_eone]

/-- `χ⁻¹ = conj χ`. -/
theorem chnMC_inv_natCast (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) (m : ℕ) :
    (chnMC Hp Hp7 Hdiv Hn Ht)⁻¹ (m : ZMod p) = toQA (econj (chn p π m)) := by
  haveI := Fact.mk Hp
  rw [MulChar.inv_apply', ← chn_mod Hp Hp7 Hdiv Hn Ht m, ← ZMod.natCast_mod m p]
  have hlt := Nat.mod_lt m (show 0 < p by omega)
  by_cases hs : m % p = 0
  · rw [hs, Nat.cast_zero, inv_zero, MulChar.map_zero, chn_zero Hp Hn, econj_zero, toQA_ezero]
  · rw [← finv_eq_inv p _ Hp ⟨by omega, by omega⟩, chnMC_natCast,
      chn_conj Hp Hp7 Hdiv Hn Ht _ ⟨by omega, by omega⟩]

/-- mathlib's orthogonality for the cubic character (`MulChar.sum_eq_zero_of_ne_one`). -/
theorem sum_chnMC_eq_zero [NeZero p] (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1)
    (Hn : enorm π = p) (Ht : edvd π (esub (eZ t0) eom)) :
    ∑ x : ZMod p, chnMC Hp Hp7 Hdiv Hn Ht x = 0 :=
  MulChar.sum_eq_zero_of_ne_one (chnMC_ne_one Hp Hp7 Hdiv Hn Ht)

/-- **Rocq's degenerate sum is mathlib's Jacobi sum `J(χ, χ⁻¹)`.** -/
theorem jacobi_degenerate_eq_jacobiSum [NeZero p] (Hp : p.Prime) (Hp7 : 7 ≤ p)
    (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p) (Ht : edvd π (esub (eZ t0) eom)) :
    toQA (Esum (fun x => emul (chn p π x) (econj (chn p π (1 + p - x))))
        (List.range' 2 (p - 2)))
      = jacobiSum (chnMC Hp Hp7 Hdiv Hn Ht) (chnMC Hp Hp7 Hdiv Hn Ht)⁻¹ := by
  haveI := Fact.mk Hp
  set χ := chnMC Hp Hp7 Hdiv Hn Ht
  have key : ∀ g : ZMod p → EisQA, ∑ n ∈ Finset.range p, g n = ∑ x : ZMod p, g x := by
    intro g
    refine Finset.sum_nbij' (fun n : ℕ => (n : ZMod p)) ZMod.val (by simp)
      (fun x _ => Finset.mem_range.2 (ZMod.val_lt x)) (fun n hn => ?_)
      (fun x _ => ZMod.natCast_zmod_val x) (fun _ _ => rfl)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hn)]
  rw [toQA_Esum, jacobiSum, ← key, ← List.sum_toFinset _ List.nodup_range']
  have hfs : (List.range' 2 (p - 2)).toFinset = Finset.Ico 2 p := by
    ext k; simp [List.mem_range'_1]; omega
  rw [hfs]
  have hsub : Finset.Ico 2 p ⊆ Finset.range p := fun k hk => by
    rw [Finset.mem_Ico] at hk; exact Finset.mem_range.2 hk.2
  rw [← Finset.sum_subset hsub fun k hk hk' => ?_]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ico] at hn
    rw [toQA_emul, ← chnMC_inv_natCast Hp Hp7 Hdiv Hn Ht, ← chnMC_natCast Hp Hp7 Hdiv Hn Ht,
      cast_one_add_sub n (by omega)]
  · rw [Finset.mem_range] at hk
    rw [Finset.mem_Ico, not_and_or] at hk'
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rw [Nat.cast_zero, MulChar.map_zero, zero_mul]
    · rw [Nat.cast_one, sub_self, MulChar.map_zero, mul_zero]

/-- `J(χ, χ⁻¹) = −χ(−1) = −1` (mathlib's `jacobiSum_nontrivial_inv`). -/
theorem jacobiSum_chnMC_inv [NeZero p] (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1)
    (Hn : enorm π = p) (Ht : edvd π (esub (eZ t0) eom)) :
    jacobiSum (chnMC Hp Hp7 Hdiv Hn Ht) (chnMC Hp Hp7 Hdiv Hn Ht)⁻¹ = -1 := by
  haveI := Fact.mk Hp
  rw [jacobiSum_nontrivial_inv (chnMC_ne_one Hp Hp7 Hdiv Hn Ht),
    chnMC_neg_one Hp Hp7 Hdiv Hn Ht]

/-- `jacobi_degenerate`, re-derived from mathlib through `jacobi_degenerate_eq_jacobiSum`. -/
theorem jacobi_degenerate_mathlib [NeZero p] (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1)
    (Hn : enorm π = p) (Ht : edvd π (esub (eZ t0) eom)) :
    Esum (fun x => emul (chn p π x) (econj (chn p π (1 + p - x)))) (List.range' 2 (p - 2))
      = eopp eone := by
  apply toQA_injective
  rw [jacobi_degenerate_eq_jacobiSum Hp Hp7 Hdiv Hn Ht, jacobiSum_chnMC_inv Hp Hp7 Hdiv Hn Ht,
    toQA_eopp_eone]

end Jacobi

end TDLean.Spectral.CEisensteinJacobi
