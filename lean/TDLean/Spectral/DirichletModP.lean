/-
  TDLean.Spectral.DirichletModP

  ORACLE: spectral-theory/DirichletModP.v

  WHAT IS PROVED. All ten Rocq results and the two definitions. This file is about Dirichlet
  CHARACTERS modulo a prime `p` and their orthogonality. It contains no statement about primes
  in arithmetic progressions: no residue class mod `p` is shown to contain infinitely many
  primes (Dirichlet's theorem is not proved here, in Rocq or Lean; wave 14 `DirichletAP` has
  the class 1 mod n only, and mathlib's general theorem is in the banned
  `Mathlib.NumberTheory.LSeries.PrimesInAP`).
  * `dlog p g m`: the least `j < p − 1` with `g^j ≡ m (mod p)` (`ZmodOrder.firstsat`);
    for a primitive root `g` (`ord p g = p − 1`): `dlog_pow` (`dlog (g^k mod p) = k` for
    `k < p − 1`), `powers_units_perm` (`k ↦ g^k mod p` permutes `{0..p−2}` onto `{1..p−1}`),
    `dlog_inv` (`g^{dlog m} ≡ m`).
  * `Cpow_w_mod`: `w_N^a = w_N^{a mod N}`.
  * `dchar p g a n = 0` if `p ∣ n`, else `w_{p−1}^{a · dlog (n mod p)}`, `w_N = e^{2πi/N}`:
    `dchar_on_power` (on `g^k` it is the additive character `CharactersModN.chi (p−1) a k`),
    `dchar_zero`, `dchar_1`, `dchar_periodic`, and the orthogonality
    `Σ_{n=1}^{p−1} χ_a(n) conj χ_b(n) = (p−1)·[a = b]` for `a, b < p − 1`
    (`dirichlet_orthogonality`, transported from `CharactersModN.char_orthogonality_row`
    along `powers_units_perm`). `dirichlet_characters_mod_p` bundles them with the existence
    of a primitive root (`PrimitiveRoot.units_cyclic`).

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `dcharMC p g a : DirichletCharacter ℂ p` (= `MulChar (ZMod p) ℂ`) is built from the
    additive character `CharactersModN.chiChar (p−1) a` of `ZMod (p−1)` composed with the
    discrete log `(ZmodUnitsCyclic.expgEquiv p g).symm : (ZMod p)ˣ ≃* Multiplicative (ZMod (p−1))`,
    and `dchar p g a n = dcharMC p g a n` for every `n` (`dchar_eq_dcharMC`). Hence `dchar` is
    completely multiplicative (`dchar_mul`; the Rocq header lists "complete multiplicativity"
    but the Rocq file proves no such lemma).
  * The `p − 1` characters `dcharMC p g a`, `a < p − 1`, are pairwise distinct
    (`dcharMC_injective`, from the orthogonality) and exhaust `DirichletCharacter ℂ p`
    (`exists_dcharMC_eq`, with mathlib's count `card_eq_totient_of_hasEnoughRootsOfUnity`),
    so `dirichlet_characters_mod_p` is about all Dirichlet characters mod `p`.

  FINDINGS. All true as stated, none vacuous. `dchar_zero` and `dchar_periodic` need no
  hypothesis on `p`; `Nat.eqb`/`=?` tests are decidable equalities here. Rocq's `seq 1 (p−1)`
  is `List.range' 1 (p − 1)`, `fold_right Cadd C0` is `List.sum`, `RtoC (INR (p−1))` is
  `((p − 1 : ℕ) : ℂ)`. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.PrimitiveRoot
import TDLean.Spectral.ZmodUnitsCyclic
import TDLean.Spectral.CharactersModN
import TDLean.Spectral.DFTConvolution

namespace TDLean.Spectral.DirichletModP

open Complex Finset
open TDLean.Spectral.ZmodOrder (pw pw_0 firstsat firstsat_sat ord pow_inj_below)
open TDLean.Spectral.PrimitiveRoot (pw_unit units_cyclic cast_pw)
open TDLean.Spectral.RootsOfUnity (w w_pow_N)
open TDLean.Spectral.CharactersModN (chi chiChar chi_eq_mulShift char_orthogonality_row)

/-! ## Discrete logarithm -/

/-- ORACLE: spectral-theory/DirichletModP.v : dlog.
The least `j < p − 1` with `pw p g j = m`. -/
def dlog (p g m : ℕ) : ℕ := firstsat (fun j => pw p g j == m) (List.range (p - 1))

/-- ORACLE: spectral-theory/DirichletModP.v : dlog_pow. -/
theorem dlog_pow (p g k : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1)
    (hk : k < p - 1) : dlog p g (pw p g k) = k := by
  have hex : (List.range (p - 1)).any (fun j => pw p g j == pw p g k) = true := by
    rw [List.any_eq_true]; exact ⟨k, List.mem_range.2 hk, by simp⟩
  obtain ⟨hs, hin⟩ := firstsat_sat _ _ hex
  rw [beq_iff_eq] at hs
  exact pow_inj_below p g _ k hp hg (by rw [hord]; exact List.mem_range.1 hin)
    (by rw [hord]; exact hk) hs

/-- ORACLE: spectral-theory/DirichletModP.v : powers_units_perm.
Every unit is a power of the primitive root: `k ↦ g^k mod p` permutes. -/
theorem powers_units_perm (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) :
    ((List.range (p - 1)).map (pw p g)).Perm (List.range' 1 (p - 1)) := by
  have hnd : ((List.range (p - 1)).map (pw p g)).Nodup :=
    List.nodup_range.map_on fun x hx y hy hxy =>
      pow_inj_below p g x y hp hg (by rw [hord]; exact List.mem_range.1 hx)
        (by rw [hord]; exact List.mem_range.1 hy) hxy
  have hsub : ((List.range (p - 1)).map (pw p g)) ⊆ List.range' 1 (p - 1) := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx
    have := pw_unit p g k hp hg
    rw [List.mem_range'_1]; omega
  exact (hnd.subperm hsub).perm_of_length_le (by simp)

/-- ORACLE: spectral-theory/DirichletModP.v : dlog_inv. `g^{dlog m} ≡ m`. -/
theorem dlog_inv (p g m : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1)
    (hm : 1 ≤ m ∧ m ≤ p - 1) : pw p g (dlog p g m) = m := by
  have hin : m ∈ (List.range (p - 1)).map (pw p g) :=
    (powers_units_perm p g hp hg hord).symm.subset (by rw [List.mem_range'_1]; omega)
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hin
  rw [dlog_pow p g k hp hg hord (List.mem_range.1 hk)]

/-! ## Root periodicity of `w` -/

/-- ORACLE: spectral-theory/DirichletModP.v : Cpow_w_mod. -/
theorem Cpow_w_mod (N a : ℕ) (hN : 0 < N) : w N ^ a = w N ^ (a % N) :=
  DFTConvolution.pow_mod_of_pow_eq_one (w_pow_N N hN) a

/-! ## The Dirichlet character -/

/-- ORACLE: spectral-theory/DirichletModP.v : dchar.
`χ_a(n) = 0` if `p ∣ n`, else `w_{p−1}^{a · dlog (n mod p)}`. -/
noncomputable def dchar (p g a n : ℕ) : ℂ :=
  if n % p = 0 then 0 else w (p - 1) ^ (a * dlog p g (n % p))

/-- ORACLE: spectral-theory/DirichletModP.v : dchar_on_power. -/
theorem dchar_on_power (p g a k : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (hk : k < p - 1) : dchar p g a (pw p g k) = chi (p - 1) a k := by
  have hu := pw_unit p g k hp hg
  have hp2 := hp.two_le
  rw [dchar, Nat.mod_eq_of_lt (by omega), if_neg (by omega), dlog_pow p g k hp hg hord hk, chi]

/-- ORACLE: spectral-theory/DirichletModP.v : dchar_zero. -/
theorem dchar_zero (p g a n : ℕ) (h : p ∣ n) : dchar p g a n = 0 := by
  rw [dchar, if_pos (Nat.mod_eq_zero_of_dvd h)]

/-- ORACLE: spectral-theory/DirichletModP.v : dchar_1. -/
theorem dchar_1 (p g a : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1) :
    dchar p g a 1 = 1 := by
  have hp2 := hp.two_le
  rw [← pw_0 p g hp2, dchar_on_power p g a 0 hp hg hord (by omega), chi, mul_zero, pow_zero]

/-- ORACLE: spectral-theory/DirichletModP.v : dchar_periodic. -/
theorem dchar_periodic (p g a n : ℕ) : dchar p g a (n + p) = dchar p g a n := by
  rw [dchar, dchar, Nat.add_mod_right]

/-! ## Orthogonality -/

/-- ORACLE: spectral-theory/DirichletModP.v : dirichlet_orthogonality.
`Σ_{n=1}^{p−1} χ_a(n) conj χ_b(n) = (p−1)·[a = b]` for `a, b < p − 1`. -/
theorem dirichlet_orthogonality (p g a b : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (ha : a < p - 1) (hb : b < p - 1) :
    ((List.range' 1 (p - 1)).map fun n => dchar p g a n * starRingEnd ℂ (dchar p g b n)).sum
      = if a = b then ((p - 1 : ℕ) : ℂ) else 0 := by
  have hp2 := hp.two_le
  rw [← char_orthogonality_row (p - 1) a b (by omega) ha hb, DFTConvolution.Csum_fold,
    ← ((powers_units_perm p g hp hg hord).map _).sum_eq, List.map_map]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  have hk' := List.mem_range.1 hk
  simp only [Function.comp, dchar_on_power p g _ k hp hg hord hk']

/-- ORACLE: spectral-theory/DirichletModP.v : dirichlet_characters_mod_p.
A primitive root `g` exists, and `dchar p g a` is a character mod `p` with orthogonality. -/
theorem dirichlet_characters_mod_p (p : ℕ) (hp : p.Prime) :
    ∃ g, (1 ≤ g ∧ g ≤ p - 1) ∧ ord p g = p - 1 ∧
      (∀ a, dchar p g a 1 = 1) ∧
      (∀ a n, p ∣ n → dchar p g a n = 0) ∧
      (∀ a n, dchar p g a (n + p) = dchar p g a n) ∧
      (∀ a b, a < p - 1 → b < p - 1 →
        ((List.range' 1 (p - 1)).map fun n => dchar p g a n * starRingEnd ℂ (dchar p g b n)).sum
          = if a = b then ((p - 1 : ℕ) : ℂ) else 0) := by
  obtain ⟨g, hg, hord⟩ := units_cyclic p hp
  exact ⟨g, hg, hord, fun a => dchar_1 p g a hp hg hord, fun a n h => dchar_zero p g a n h,
    fun a n => dchar_periodic p g a n,
    fun a b ha hb => dirichlet_orthogonality p g a b hp hg hord ha hb⟩

/-! ## mathlib: `dchar` is a `DirichletCharacter ℂ p`, and these are all of them -/

section Mathlib

/-- `p − 1 ≠ 0` for a prime `p`. -/
theorem neZero_pred (p : ℕ) (hp : p.Prime) : NeZero (p - 1) := ⟨by have := hp.two_le; omega⟩

/-- `dchar p g a` as a mathlib Dirichlet character mod `p`: the additive character
`chiChar (p−1) a` of `ZMod (p−1)` composed with the discrete logarithm base `g`. -/
noncomputable def dcharMC (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (a : ℕ) : DirichletCharacter ℂ p :=
  haveI := neZero_pred p hp
  MulChar.ofUnitHom ((((chiChar (p - 1) (a : ZMod (p - 1))).toMonoidHom).comp
    (ZmodUnitsCyclic.expgEquiv p g hp hg hord).symm.toMonoidHom).toHomUnits)

/-- The discrete log base `g` in `ZmodUnitsCyclic.expgEquiv` is Rocq's `dlog`. -/
theorem expgEquiv_symm_eq (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (m : ℕ) (hm : 1 ≤ m ∧ m ≤ p - 1) (u : (ZMod p)ˣ)
    (hu : (u : ZMod p) = m) :
    (ZmodUnitsCyclic.expgEquiv p g hp hg hord).symm u
      = Multiplicative.ofAdd ((dlog p g m : ℕ) : ZMod (p - 1)) := by
  rw [MulEquiv.symm_apply_eq]
  ext
  change _ = ((ZmodUnitsCyclic.expgHom p g hp hg hord
    (Multiplicative.ofAdd ((dlog p g m : ℕ) : ZMod (p - 1))) : ZMod p))
  rw [ZmodUnitsCyclic.expgHom_natCast, Units.val_pow_eq_pow_val, ZmodUnitsCyclic.gUnit_val,
    ← cast_pw, dlog_inv p g m hp hg hord hm, hu]

/-- **`dchar` is the mathlib Dirichlet character `dcharMC`**, for every `n`. -/
theorem dchar_eq_dcharMC (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (a n : ℕ) : dchar p g a n = dcharMC p g hp hg hord a (n : ZMod p) := by
  haveI := Fact.mk hp
  haveI := neZero_pred p hp
  have hp2 := hp.two_le
  by_cases hn : n % p = 0
  · have h0 : (n : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero hn
    rw [dchar, if_pos hn, h0, MulChar.map_zero]
  · have hlt := Nat.mod_lt n (show 0 < p by omega)
    have hne : (n : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => hn (Nat.mod_eq_zero_of_dvd h)
    set u := Units.mk0 (n : ZMod p) hne
    have hu : (u : ZMod p) = ((n % p : ℕ) : ZMod p) := by simp [u]
    rw [dchar, if_neg hn, show (n : ZMod p) = (u : ZMod p) from rfl, dcharMC,
      MulChar.ofUnitHom_coe]
    simp only [MonoidHom.coe_toHomUnits, MonoidHom.coe_comp, Function.comp_apply,
      MulEquiv.coe_toMonoidHom]
    rw [expgEquiv_symm_eq p g hp hg hord (n % p) ⟨by omega, by omega⟩ u hu]
    simp only [AddChar.toMonoidHom_apply, toAdd_ofAdd]
    rw [← chi_eq_mulShift, chi]

/-- `dchar` is completely multiplicative (claimed in the Rocq header; not a Rocq lemma). -/
theorem dchar_mul (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (a m n : ℕ) : dchar p g a (m * n) = dchar p g a m * dchar p g a n := by
  rw [dchar_eq_dcharMC p g hp hg hord, dchar_eq_dcharMC p g hp hg hord,
    dchar_eq_dcharMC p g hp hg hord, Nat.cast_mul, map_mul]

/-- The characters `dcharMC p g a`, `a < p − 1`, are pairwise distinct. -/
theorem dcharMC_injective (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (a b : ℕ) (ha : a < p - 1) (hb : b < p - 1)
    (h : dcharMC p g hp hg hord a = dcharMC p g hp hg hord b) : a = b := by
  have hp2 := hp.two_le
  have e : ∀ n, dchar p g a n = dchar p g b n := fun n => by
    rw [dchar_eq_dcharMC p g hp hg hord, dchar_eq_dcharMC p g hp hg hord, h]
  have h1 := dirichlet_orthogonality p g a b hp hg hord ha hb
  have h2 := dirichlet_orthogonality p g b b hp hg hord hb hb
  simp only [e] at h1
  rw [h1, if_pos rfl] at h2
  by_contra hab
  rw [if_neg hab] at h2
  exact (Nat.cast_ne_zero.2 (by omega : p - 1 ≠ 0)) h2.symm

/-- **Every Dirichlet character mod `p` (over `ℂ`) is some `dchar p g a`**, `a < p − 1`. -/
theorem exists_dcharMC_eq (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (χ : DirichletCharacter ℂ p) :
    ∃ a < p - 1, dcharMC p g hp hg hord a = χ := by
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  let F : Fin (p - 1) → DirichletCharacter ℂ p := fun a => dcharMC p g hp hg hord a
  have hinj : Function.Injective F := fun a b h =>
    Fin.ext (dcharMC_injective p g hp hg hord a b a.2 b.2 h)
  have hcard : Nat.card (DirichletCharacter ℂ p) = p - 1 := by
    rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, Nat.totient_prime hp]
  haveI : Finite (DirichletCharacter ℂ p) := Nat.finite_of_card_ne_zero (by omega)
  have hbij : Function.Bijective F :=
    hinj.bijective_of_nat_card_le (by rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin])
  obtain ⟨a, ha⟩ := hbij.2 χ
  exact ⟨a, a.2, ha⟩

/-- Every complex Dirichlet character mod `p` takes the values of some `dchar p g a`. -/
theorem exists_dchar_eq (p g : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (χ : DirichletCharacter ℂ p) :
    ∃ a < p - 1, ∀ n : ℕ, χ n = dchar p g a n := by
  obtain ⟨a, ha, h⟩ := exists_dcharMC_eq p g hp hg hord χ
  exact ⟨a, ha, fun n => by rw [dchar_eq_dcharMC p g hp hg hord, h]⟩

end Mathlib

end TDLean.Spectral.DirichletModP
