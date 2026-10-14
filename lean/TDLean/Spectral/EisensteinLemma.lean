/-
  TDLean.Spectral.EisensteinLemma

  ORACLE: spectral-theory/EisensteinLemma.v

  WHAT IS PROVED. Eisenstein's lemma (the refinement of Gauss's lemma): for an odd prime `p`
  and an odd `a` with `p ∤ a`,
    `legendre p a = (−1)^{Σ_{k=1}^{(p−1)/2} ⌊k a / p⌋}`   (`legendre_eisenstein`).
  Rocq's route, ported step by step: `a · Σk = p · Σ⌊ka/p⌋ + Σ (ka mod p)` (`eis_div`); the
  least absolute residues permute `1, …, (p−1)/2`, so their sum is `Σk` (`eis_perm`);
  `Σ res + 2U = Σ fres + p μ` (`eis_res`); hence `μ ≡ Σ⌊ka/p⌋ (mod 2)` (`eis_parity`), and
  Gauss's lemma (`GaussLemma.legendre_gauss`) finishes. Plus the integer-list helpers of §1
  (`Zsum_*`, `neg1_pow_even`, `neg1_pow_same`) and `EHp3`. All 14 Rocq results are ported
  (and the definitions `Zsum`, `floork`, `Tsum`).

  TRANSCRIPTION. Rocq `prime (Z.of_nat p)` is `p.Prime`; `seq 1 n` is `List.range' 1 n`;
  `Zsum l = fold_right Z.add 0 l` is `l.sum` (`Zsum_eq_sum`); `fold_right Nat.add 0` is
  `List.sum`; `Permutation` is `List.Perm`; `(-1) ^ Z.of_nat n` is `(-1 : ℤ) ^ n`; Rocq's
  boolean `Nat.even m = Nat.even n` is `Even m ↔ Even n`; `res`,
  `fres`, `mu`, `hlf` are wave 6/7's `GaussLemma.res/fres/mu`, `LegendreSymbol.hlf`.

  MATHLIB IDENTIFICATIONS.
  * `legendre_eisenstein` is mathlib's `ZMod.eisenstein_lemma` for the Rocq `legendre`
    (`= legendreSym`, `LegendreSymbol.legendre_eq_legendreSym`):
    `legendre_eisenstein_mathlib` re-derives it from there, and `Tsum_eq_sum_Ico` is the
    exponent in mathlib's indexing `Σ_{x ∈ Ico 1 (p/2+1)} x a / p`.
  * `Tsum p a` is wave 7's `ReciprocityCount.fsum p a` (`Tsum_eq_fsum`, by `rfl`), so
    `ReciprocityCount.legendre_eq_neg_one_pow_fsum` (stated there for prime `a ≠ p`) is the
    special case; here `a` need not be prime.
  * `eis_parity` is the content of mathlib's `ZMod.eisenstein_lemma_aux`
    (`μ ≡ Σ⌊xa/p⌋ [MOD 2]`); `eis_parity_modEq` states it in that form. Helpers:
    `Zsum_perm` is `List.Perm.sum_eq`, `Zsum_map_add` is `List.sum_map_add`, `Zsum_scale` is
    `List.sum_map_mul_left`, `neg1_pow_even` is `Even.neg_one_pow`/`Odd.neg_one_pow`.

  FINDINGS. True as stated; not vacuous. The hypothesis that `a` is odd is necessary:
  `legendre 3 2 = −1` while `Σ_{k=1}^{1} ⌊2k/3⌋ = 0` (`legendre_eisenstein_fails_even`).
  Rocq "AXIOM-FREE"; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZmodPStar
import TDLean.Spectral.ZmodOrder
import TDLean.Spectral.LegendreSymbol
import TDLean.Spectral.GaussLemma
import TDLean.Spectral.ReciprocityCount

namespace TDLean.Spectral.EisensteinLemma

open TDLean.Spectral.LegendreSymbol TDLean.Spectral.GaussLemma

/-! ## §1 Sums of integer lists -/

/-- Rocq `Zsum l = fold_right Z.add 0 l`. -/
def Zsum (l : List ℤ) : ℤ := l.foldr (· + ·) 0

theorem Zsum_eq_sum (l : List ℤ) : Zsum l = l.sum := by
  rw [Zsum, List.sum_eq_foldr]

/-- ORACLE: spectral-theory/EisensteinLemma.v : Zsum_cons. -/
theorem Zsum_cons (x : ℤ) (l : List ℤ) : Zsum (x :: l) = x + Zsum l := rfl

/-- ORACLE: spectral-theory/EisensteinLemma.v : Zsum_perm. -/
theorem Zsum_perm {l l' : List ℤ} (h : l.Perm l') : Zsum l = Zsum l' := by
  rw [Zsum_eq_sum, Zsum_eq_sum, h.sum_eq]

/-- ORACLE: spectral-theory/EisensteinLemma.v : Zsum_map_add. -/
theorem Zsum_map_add {A : Type*} (f g : A → ℤ) (l : List A) :
    Zsum (l.map fun x => f x + g x) = Zsum (l.map f) + Zsum (l.map g) := by
  rw [Zsum_eq_sum, Zsum_eq_sum, Zsum_eq_sum, List.sum_map_add]

/-- ORACLE: spectral-theory/EisensteinLemma.v : Zsum_scale. -/
theorem Zsum_scale {A : Type*} (c : ℤ) (f : A → ℤ) (l : List A) :
    Zsum (l.map fun x => c * f x) = c * Zsum (l.map f) := by
  rw [Zsum_eq_sum, Zsum_eq_sum, List.sum_map_mul_left]

/-- ORACLE: spectral-theory/EisensteinLemma.v : Zsum_const_filter. -/
theorem Zsum_const_filter {A : Type*} (b : A → Bool) (c : ℤ) (l : List A) :
    Zsum (l.map fun x => if b x then c else 0) = c * ((l.filter b).length : ℤ) := by
  induction l with
  | nil => simp [Zsum]
  | cons x l ih =>
    rw [List.map_cons, Zsum_cons, ih, List.filter_cons]
    cases b x <;> simp; ring

/-- ORACLE: spectral-theory/EisensteinLemma.v : Zsum_of_nat. -/
theorem Zsum_of_nat (l : List ℕ) : Zsum (l.map (fun n : ℕ => (n : ℤ))) = ((l.sum : ℕ) : ℤ) := by
  rw [Zsum_eq_sum]; push_cast; rfl

/-- ORACLE: spectral-theory/EisensteinLemma.v : neg1_pow_even.
The parity sign depends only on the parity (Rocq's boolean `Nat.even m` is `Even m`). -/
theorem neg1_pow_even (m : ℕ) : (-1 : ℤ) ^ m = if Even m then 1 else -1 := by
  rcases Nat.even_or_odd m with h | h
  · rw [h.neg_one_pow, if_pos h]
  · rw [h.neg_one_pow, if_neg (Nat.not_even_iff_odd.2 h)]

/-- ORACLE: spectral-theory/EisensteinLemma.v : neg1_pow_same. -/
theorem neg1_pow_same (m n : ℕ) (h : Even m ↔ Even n) :
    (-1 : ℤ) ^ m = (-1 : ℤ) ^ n := by
  rw [neg1_pow_even, neg1_pow_even]; simp only [h]

/-! ## §2 Eisenstein's refinement -/

section EisSec

variable (p a : ℕ)

/-- Rocq `floork k = ⌊k a / p⌋`. -/
def floork (k : ℕ) : ℕ := k * a / p

/-- Rocq `Tsum = Σ_{k=1}^{(p−1)/2} ⌊k a / p⌋`. -/
def Tsum : ℕ := ((List.range' 1 (hlf p)).map (floork p a)).sum

/-- `Tsum` is wave 7's `ReciprocityCount.fsum`. -/
theorem Tsum_eq_fsum : Tsum p a = ReciprocityCount.fsum p a := rfl

/-- `Tsum` in mathlib's indexing (`ZMod.eisenstein_lemma`), for odd `p`. -/
theorem Tsum_eq_sum_Ico (hodd : p % 2 = 1) :
    Tsum p a = ∑ x ∈ Finset.Ico 1 (p / 2).succ, x * a / p :=
  ReciprocityCount.fsum_eq_sum_Ico p a hodd

/-- `Σ k` over `1, …, (p−1)/2`. -/
abbrev SK : ℤ := Zsum ((List.range' 1 (hlf p)).map fun k : ℕ => (k : ℤ))
/-- `Σ ⌊k a/p⌋`. -/
abbrev SFL : ℤ := Zsum ((List.range' 1 (hlf p)).map fun k => ((floork p a k : ℕ) : ℤ))
/-- `Σ (k a mod p)`. -/
abbrev SR : ℤ := Zsum ((List.range' 1 (hlf p)).map fun k => ((res p a k : ℕ) : ℤ))
/-- `Σ fres k`. -/
abbrev SF : ℤ := Zsum ((List.range' 1 (hlf p)).map fun k => ((fres p a k : ℕ) : ℤ))
/-- The correction term `U = Σ_{res k > (p−1)/2} fres k`. -/
abbrev UU : ℤ := Zsum ((List.range' 1 (hlf p)).map fun k =>
  if !decide (res p a k ≤ hlf p) then ((fres p a k : ℕ) : ℤ) else 0)

variable {p a}

/-- ORACLE: spectral-theory/EisensteinLemma.v : EHp3. -/
theorem EHp3 (hp : p.Prime) (hodd : p % 2 = 1) : 3 ≤ p := GHp3 hp hodd

/-- ORACLE: spectral-theory/EisensteinLemma.v : eis_div.
`a · Σ k = p · Σ ⌊k a/p⌋ + Σ (k a mod p)` (no hypotheses needed). -/
theorem eis_div : (a : ℤ) * SK p = (p : ℤ) * SFL p a + SR p a := by
  rw [← Zsum_scale, ← Zsum_scale, ← Zsum_map_add]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [floork, res, mul_comm (a : ℤ)]
  exact_mod_cast (Nat.div_add_mod (k * a) p).symm

/-- ORACLE: spectral-theory/EisensteinLemma.v : eis_perm. `Σ fres k = Σ k`. -/
theorem eis_perm (hp : p.Prime) (hodd : p % 2 = 1) (hna : ¬ p ∣ a) : SF p a = SK p := by
  have h : ((List.range' 1 (hlf p)).map fun k => ((fres p a k : ℕ) : ℤ)) =
      ((List.range' 1 (hlf p)).map (fres p a)).map fun n : ℕ => (n : ℤ) := by
    rw [List.map_map]; rfl
  rw [SF, h]
  exact Zsum_perm ((fres_perm hp hodd hna).map _)

/-- ORACLE: spectral-theory/EisensteinLemma.v : eis_res.
`Σ res + 2 U = Σ fres + p μ`. -/
theorem eis_res (hp : p.Prime) (hodd : p % 2 = 1) (hna : ¬ p ∣ a) :
    SR p a + 2 * UU p a = SF p a + (p : ℤ) * (mu p a : ℤ) := by
  rw [mu, ← Zsum_const_filter, ← Zsum_scale, ← Zsum_map_add, ← Zsum_map_add]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range'_1] at hk
  have hb := res_bound hp hodd hna k ⟨hk.1, by omega⟩
  unfold fres
  by_cases h : res p a k ≤ hlf p
  · simp [h]
  · simp only [h, decide_false, Bool.not_false, if_true, if_false]
    push_cast [show res p a k ≤ p by omega]
    ring

/-- ORACLE: spectral-theory/EisensteinLemma.v : eis_parity.
`μ` and `Σ ⌊k a/p⌋` have the same parity. -/
theorem eis_parity (hp : p.Prime) (hodd : p % 2 = 1) (hna : ¬ p ∣ a) (haodd : a % 2 = 1) :
    (Even (mu p a) ↔ Even (Tsum p a)) := by
  have hlin : ((a : ℤ) - 1) * SK p + 2 * UU p a = (p : ℤ) * (SFL p a + (mu p a : ℤ)) := by
    have h1 := eis_div (p := p) (a := a)
    have h2 := eis_perm hp hodd hna
    have h3 := eis_res hp hodd hna
    linear_combination h1 + h3 + h2
  have hSFL : SFL p a = (Tsum p a : ℤ) := by
    rw [Tsum, ← Zsum_of_nat, List.map_map]; rfl
  have hev : Even ((p : ℤ) * (SFL p a + (mu p a : ℤ))) := by
    rw [← hlin]
    have ha : Even ((a : ℤ) - 1) := by
      rw [Int.even_sub_one, Int.not_even_iff_odd]
      exact_mod_cast Nat.odd_iff.2 haodd
    exact (ha.mul_right _).add (even_two_mul _)
  have hpo : Odd (p : ℤ) := by exact_mod_cast Nat.odd_iff.2 hodd
  have hX : Even (SFL p a + (mu p a : ℤ)) :=
    (Int.even_mul.1 hev).resolve_left (Int.not_even_iff_odd.2 hpo)
  rw [hSFL] at hX
  have hN : Even (Tsum p a + mu p a) := by exact_mod_cast hX
  rw [Nat.even_add] at hN
  exact hN.symm

/-- `eis_parity` as mathlib's `ZMod.eisenstein_lemma_aux` states it:
`μ ≡ Σ ⌊k a/p⌋ [MOD 2]`. -/
theorem eis_parity_modEq (hp : p.Prime) (hodd : p % 2 = 1) (hna : ¬ p ∣ a)
    (haodd : a % 2 = 1) : mu p a ≡ Tsum p a [MOD 2] := by
  have h := eis_parity hp hodd hna haodd
  simp only [Nat.even_iff, Nat.ModEq] at h ⊢
  omega

/-- ORACLE: spectral-theory/EisensteinLemma.v : legendre_eisenstein.
**Eisenstein's lemma**: `(a/p) = (−1)^{Σ_{k=1}^{(p−1)/2} ⌊k a/p⌋}` for an odd prime `p` and an
odd `a` with `p ∤ a`. -/
theorem legendre_eisenstein (hp : p.Prime) (hodd : p % 2 = 1) (hna : ¬ p ∣ a)
    (haodd : a % 2 = 1) : legendre p a = (-1) ^ Tsum p a := by
  rw [legendre_gauss hp hodd hna]
  exact neg1_pow_same _ _ (eis_parity hp hodd hna haodd)

/-- `legendre_eisenstein` re-derived from mathlib's `ZMod.eisenstein_lemma`, over
mathlib's `legendreSym`. -/
theorem legendre_eisenstein_mathlib [Fact p.Prime] (hodd : p % 2 = 1) (hna : ¬ p ∣ a)
    (haodd : a % 2 = 1) : legendreSym p a = (-1) ^ Tsum p a := by
  have hp2 : p ≠ 2 := by omega
  have ha0 : (a : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.natCast_eq_zero_iff]
  rw [Tsum_eq_sum_Ico p a hodd]
  exact_mod_cast ZMod.eisenstein_lemma hp2 haodd ha0

end EisSec

/-- The oddness of `a` is necessary: `legendre 3 2 = −1` but `Tsum 3 2 = ⌊2/3⌋ = 0`. -/
theorem legendre_eisenstein_fails_even : legendre 3 2 = -1 ∧ (-1 : ℤ) ^ Tsum 3 2 = 1 := by
  decide

/-- Non-vacuity: `p = 7`, `a = 3` (a non-residue): `Tsum 7 3 = 0 + 0 + 1 = 1`. -/
theorem legendre_eisenstein_example : legendre 7 3 = -1 ∧ Tsum 7 3 = 1 := by
  decide

end TDLean.Spectral.EisensteinLemma
