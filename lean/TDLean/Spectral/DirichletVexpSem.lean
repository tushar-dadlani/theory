/-
  TDLean.Spectral.DirichletVexpSem

  ORACLE: spectral-theory/DirichletVexpSem.v

  WHAT IS PROVED. For DirichletVonMangoldt's computable `vexp` (base prime of a prime power,
  else `1`) and `vmprod n = ∏_{d ∈ divisors n} vexp d`: on prime powers `vexp (pᵛ) = p`
  (`vexp_ppow`, `v ≥ 1`) and `vmprod (pᵛ) = pᵛ` (`vmprod_ppow`). Helpers on the computable
  primitives: `v ≤ pᵛ` (`le_pow`), `strip` divides `pᵛ` down to `1` given fuel `≥ v`
  (`strip_pow`), `find?` returns the first hit (`find_first`), the split of `[2, n]` at `p`
  (`seq_split_at`), `least_factor n = p` when `p` is the least divisor `≥ 2`
  (`least_factor_least`, `least_factor_ppow`), `vexp 1 = 1`, and the product toolkit
  `prodf_cons/_perm/_map/_ext/_const`. All 14 Rocq results are ported.

  TRANSCRIPTION. Rocq `prime (Z.of_nat p)` ↦ `PrimeFactorizationN.ZPrime (p : ℤ)`, which is
  `Nat.Prime p` (`DirichletPeel.zprime_natCast_iff`); `seq a len` ↦ `List.range' a len`;
  `find g l` ↦ `l.find? g`; `Permutation` ↦ `List.Perm`.

  MATHLIB IDENTIFICATIONS. `vexp = exp ∘ Λ` (wave 2's
  `DirichletVonMangoldt.vexp_eq_exp_vonMangoldt`), so `vexp_ppow` is
  `ArithmeticFunction.vonMangoldt_apply_pow` + `vonMangoldt_apply_prime`: `Λ(pᵛ) = log p`
  (`vonMangoldt_ppow`). `least_factor_least` and `least_factor_ppow` are
  `Nat.minFac` facts (`Nat.minFac_le_of_dvd`, `Nat.Prime.pow_minFac`) through
  `DirichletVonMangoldt.least_factor_eq_minFac`. `le_pow` is `Nat.lt_pow_self`;
  `prodf_perm` is `List.Perm.prod_eq`; `prodf_const` is `List.prod_replicate`.

  FINDINGS. All true as stated. The file's upgrade ("the von Mangoldt identity on prime
  powers, now fully proven") was already superseded in wave 2: `DirichletVonMangoldt.vmprod_eq`
  proves `vmprod n = n` for every `n ≥ 1`; `vmprod_ppow` is its prime-power instance, and its
  hypothesis `1 ≤ v` is unnecessary (`vmprod_ppow'`, `v = 0` gives `vmprod 1 = 1`). Rocq
  "axiom-free"; Lean `[propext, Classical.choice, Quot.sound]` at most.
-/
import TDLean.Spectral.DirichletVonMangoldt
import TDLean.Spectral.DirichletPeel
import TDLean.Spectral.JacobiRHS
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace TDLean.Spectral.DirichletVexpSem

open TDLean.Spectral.DirichletVonMangoldt (strip least_factor vexp prodf vmprod
  least_factor_eq_minFac vexp_eq vmprod_eq vexp_eq_exp_vonMangoldt)
open TDLean.Spectral.PrimeFactorizationN (ZPrime)
open TDLean.Spectral.DirichletPeel (zprime_natCast_iff)

/-! ## Helpers on the computable primitives -/

/-- ORACLE: spectral-theory/DirichletVexpSem.v : le_pow. (mathlib `Nat.lt_pow_self`.) -/
theorem le_pow (p v : ℕ) (hp : 2 ≤ p) : v ≤ p ^ v := (Nat.lt_pow_self (by omega)).le

/-- ORACLE: spectral-theory/DirichletVexpSem.v : strip_pow. -/
theorem strip_pow (v fuel p : ℕ) (hp : 2 ≤ p) (hvf : v ≤ fuel) : strip fuel (p ^ v) p = 1 := by
  induction v generalizing fuel with
  | zero =>
    rcases fuel with _ | f
    · rfl
    · simp [strip, Nat.mod_eq_of_lt (show 1 < p by omega)]
  | succ v ih =>
    rcases fuel with _ | f
    · omega
    · have hmod : p ^ (v + 1) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by omega))
      simp only [strip, hmod, if_true]
      rw [pow_succ, Nat.mul_div_cancel _ (by omega)]
      exact ih f (by omega)

/-- ORACLE: spectral-theory/DirichletVexpSem.v : find_first. -/
theorem find_first (g : ℕ → Bool) (l1 : List ℕ) (x : ℕ) (l2 : List ℕ)
    (hl1 : ∀ y ∈ l1, g y = false) (hx : g x = true) : (l1 ++ x :: l2).find? g = some x := by
  induction l1 with
  | nil => simp [hx]
  | cons a l1 ih =>
    rw [List.cons_append, List.find?_cons_of_neg (by simp [hl1 a List.mem_cons_self])]
    exact ih fun y hy => hl1 y (List.mem_cons_of_mem a hy)

/-- ORACLE: spectral-theory/DirichletVexpSem.v : seq_split_at. -/
theorem seq_split_at (p n : ℕ) (h : 2 ≤ p ∧ p ≤ n) :
    List.range' 2 (n - 1) = List.range' 2 (p - 2) ++ p :: List.range' (p + 1) (n - p) := by
  have e := @List.range'_append_1 2 (p - 2) (n - p + 1)
  rw [show 2 + (p - 2) = p by omega, show p - 2 + (n - p + 1) = n - 1 by omega] at e
  rw [← e, List.range'_succ]

/-- ORACLE: spectral-theory/DirichletVexpSem.v : least_factor_least.
The least divisor `≥ 2` is what `least_factor` returns (mathlib: it is `Nat.minFac`). -/
theorem least_factor_least (n p : ℕ) (hpn : 2 ≤ p ∧ p ≤ n) (hdvd : p ∣ n)
    (hless : ∀ d, 2 ≤ d ∧ d < p → ¬ d ∣ n) : least_factor n = p := by
  rw [least_factor_eq_minFac n (by omega)]
  have hle : n.minFac ≤ p := Nat.minFac_le_of_dvd hpn.1 hdvd
  have h2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  by_contra hne
  exact hless _ ⟨h2, by omega⟩ (Nat.minFac_dvd n)

/-! ## `vexp` on prime powers -/

/-- ORACLE: spectral-theory/DirichletVexpSem.v : least_factor_ppow. -/
theorem least_factor_ppow (p v : ℕ) (hp : ZPrime (p : ℤ)) (hv : 1 ≤ v) :
    least_factor (p ^ v) = p := by
  have hp' := (zprime_natCast_iff p).1 hp
  rw [least_factor_eq_minFac _ (le_trans hp'.two_le (Nat.le_self_pow (by omega) p)),
    hp'.pow_minFac (by omega)]

/-- ORACLE: spectral-theory/DirichletVexpSem.v : vexp_1. -/
theorem vexp_1 : vexp 1 = 1 := by decide

/-- ORACLE: spectral-theory/DirichletVexpSem.v : vexp_ppow. `vexp (pᵛ) = p` for `v ≥ 1`. -/
theorem vexp_ppow (p v : ℕ) (hp : ZPrime (p : ℤ)) (hv : 1 ≤ v) : vexp (p ^ v) = p := by
  have hp' := (zprime_natCast_iff p).1 hp
  rw [vexp_eq, if_pos ((Nat.prime_iff.1 hp').isPrimePow.pow (by omega)),
    hp'.pow_minFac (by omega)]

/-- `vexp_ppow` through `vexp = exp ∘ Λ`: mathlib's `Λ(pᵛ) = log p`. -/
theorem vonMangoldt_ppow (p v : ℕ) (hp : p.Prime) (hv : 1 ≤ v) :
    ArithmeticFunction.vonMangoldt (p ^ v) = Real.log p := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_prime hp]

/-! ## The product toolkit and the prime-power identity -/

/-- ORACLE: spectral-theory/DirichletVexpSem.v : prodf_cons. -/
theorem prodf_cons (a : ℕ) (l : List ℕ) (f : ℕ → ℕ) : prodf (a :: l) f = f a * prodf l f := by
  simp [prodf]

/-- ORACLE: spectral-theory/DirichletVexpSem.v : prodf_perm. -/
theorem prodf_perm (l l' : List ℕ) (f : ℕ → ℕ) (h : l.Perm l') : prodf l f = prodf l' f :=
  (h.map f).prod_eq

/-- ORACLE: spectral-theory/DirichletVexpSem.v : prodf_map. -/
theorem prodf_map (l : List ℕ) (g : ℕ → ℕ) (f : ℕ → ℕ) :
    prodf (l.map g) f = prodf l (fun x => f (g x)) := by
  simp [prodf, Function.comp_def]

/-- ORACLE: spectral-theory/DirichletVexpSem.v : prodf_ext. -/
theorem prodf_ext (l : List ℕ) (f g : ℕ → ℕ) (h : ∀ k ∈ l, f k = g k) :
    prodf l f = prodf l g := by
  rw [prodf, prodf, List.map_congr_left h]

/-- ORACLE: spectral-theory/DirichletVexpSem.v : prodf_const. -/
theorem prodf_const (l : List ℕ) (c : ℕ) : prodf l (fun _ => c) = c ^ l.length := by
  simp [prodf]

/-- ORACLE: spectral-theory/DirichletVexpSem.v : vmprod_ppow.
`∏_{d ∣ pᵛ} vexp d = pᵛ` (the prime-power instance of wave 2's `vmprod_eq`; here by the
Rocq route through `JacobiRHS.divisors_prime_pow`). -/
theorem vmprod_ppow (p v : ℕ) (hp : ZPrime (p : ℤ)) (_hv : 1 ≤ v) : vmprod (p ^ v) = p ^ v := by
  have hp' := (zprime_natCast_iff p).1 hp
  rw [vmprod, prodf_perm _ _ vexp (JacobiRHS.divisors_prime_pow p v hp'), prodf_map,
    List.range_succ_eq_map, prodf_cons, pow_zero, vexp_1, one_mul,
    prodf_map, prodf_ext _ _ (fun _ => p) fun j _ => vexp_ppow p (j + 1) hp (by omega),
    prodf_const, List.length_range]

/-- `vmprod_ppow` as the instance of the general identity `DirichletVonMangoldt.vmprod_eq`. -/
theorem vmprod_ppow' (p v : ℕ) (hp : p.Prime) : vmprod (p ^ v) = p ^ v :=
  vmprod_eq _ (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hp.ne_zero))

end TDLean.Spectral.DirichletVexpSem
