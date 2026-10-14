/-
  TDLean.Spectral.DirichletVonMangoldtGen

  ORACLE: spectral-theory/DirichletVonMangoldtGen.v

  WHAT IS PROVED. The multiplicative von Mangoldt identity `∏_{d ∣ n} vexp(d) = n` for every
  `n ≥ 1` (`vonmangoldt`), where `vexp` is wave 2's computable `DirichletVonMangoldt.vexp`
  (`= exp ∘ Λ`). Rocq route, kept here: `mult_ind` (DirichletPeel); for `n = p^v·m`, `p ∤ m`,
  the coprime divisor bijection splits the product (`vmprod_step`), and
  `∏_{b ∣ m} vexp(p^j b) = p` for `1 ≤ j ≤ v` (`inner_prod`, from `vexp_ppow` and
  `vexp_coprime`). Helpers: the pair product `prodp` (`prodp_cons`, `prodp_app`,
  `prodf_map_pair`, `prodp_map_from_nat`, `prodp_list_prod`), `prodf_single_nz`,
  `gcd_ppow_coprime`. All 10 Rocq results (and the definition `prodp`) are ported.

  TRANSCRIPTION. Rocq `prime (Z.of_nat p)` ↦ `PrimeFactorizationN.ZPrime (p : ℤ)` (`Nat.Prime p`
  by `DirichletPeel.zprime_natCast_iff`); `list_prod` ↦ `×ˢ`; `seq` ↦ `List.range'`;
  `Nat.divide` ↦ `∣`.

  MATHLIB IDENTIFICATIONS. `vonmangoldt` is wave 2's `DirichletVonMangoldt.vmprod_eq`, i.e.
  `exp` of mathlib's `ArithmeticFunction.vonMangoldt_sum` (`Σ_{d ∣ n} Λ(d) = log n`); in real
  form `∏_{d ∈ n.divisors} exp Λ(d) = n` (`prod_exp_vonMangoldt`). `prodp l f` is
  `(l.map f).prod` (`prodp_eq`); `prodp_list_prod` is `List.prod` over `×ˢ`;
  `gcd_ppow_coprime` is `Nat.Coprime.pow_left`.

  FINDINGS. All true as stated; nothing vacuous. The identity was already proved for every
  `n ≥ 1` in wave 2 (`DirichletVonMangoldt.vmprod_eq`, where the Rocq file of that name only
  checks `n ≤ 100`); this file is the Rocq proof of the same statement, and both are recorded
  (`vonmangoldt_eq_vmprod_eq`). In `vmprod_step` the hypotheses `vmprod m = m`, `1 ≤ v` are
  not needed (the conclusion holds outright). Rocq "axiom-free"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DirichletVexpSem
import TDLean.Spectral.DirichletVexpCoprime
import TDLean.Spectral.DirichletPeel
import TDLean.Spectral.DirichletMult
import TDLean.Spectral.JacobiRHS

namespace TDLean.Spectral.DirichletVonMangoldtGen

open TDLean.Spectral.DirichletVonMangoldt (vexp prodf vmprod vmprod_eq vexp_eq_exp_vonMangoldt)
open TDLean.Spectral.DirichletVexpSem (vexp_ppow prodf_cons prodf_perm prodf_map prodf_ext
  prodf_const)
open TDLean.Spectral.DirichletVexpCoprime (vexp_coprime)
open TDLean.Spectral.PrimeFactorizationN (ZPrime)
open TDLean.Spectral.DirichletPeel (zprime_natCast_iff mult_ind)
open TDLean.Spectral.Totient (divisors divisors_nodup mem_divisors)
open TDLean.Spectral.JacobiRHS (divisors_mul_perm divisors_prime_pow div_prime_pow)

/-! ## Product toolkit -/

/-- ORACLE (definition): spectral-theory/DirichletVonMangoldtGen.v : prodp.
The product over a list of pairs. -/
def prodp (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) : ℕ := l.foldr (fun k acc => f k * acc) 1

theorem prodp_eq (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) : prodp l f = (l.map f).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [prodp, ← ih]

/-- ORACLE: spectral-theory/DirichletVonMangoldtGen.v : prodp_cons. -/
theorem prodp_cons (a : ℕ × ℕ) (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) :
    prodp (a :: l) f = f a * prodp l f := rfl

/-- ORACLE: spectral-theory/DirichletVonMangoldtGen.v : prodp_app. -/
theorem prodp_app (l1 l2 : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) :
    prodp (l1 ++ l2) f = prodp l1 f * prodp l2 f := by
  simp [prodp_eq]

/-- ORACLE: spectral-theory/DirichletVonMangoldtGen.v : prodf_map_pair. -/
theorem prodf_map_pair (L : List (ℕ × ℕ)) (g : ℕ × ℕ → ℕ) (f : ℕ → ℕ) :
    prodf (L.map g) f = prodp L (fun ab => f (g ab)) := by
  simp [prodf, prodp_eq, Function.comp_def]

/-- ORACLE: spectral-theory/DirichletVonMangoldtGen.v : prodp_map_from_nat. -/
theorem prodp_map_from_nat (l : List ℕ) (k : ℕ → ℕ × ℕ) (h : ℕ × ℕ → ℕ) :
    prodp (l.map k) h = prodf l (fun x => h (k x)) := by
  simp [prodf, prodp_eq, Function.comp_def]

/-- ORACLE: spectral-theory/DirichletVonMangoldtGen.v : prodp_list_prod. -/
theorem prodp_list_prod (l1 l2 : List ℕ) (h : ℕ × ℕ → ℕ) :
    prodp (l1 ×ˢ l2) h = prodf l1 (fun a => prodf l2 (fun b => h (a, b))) := by
  induction l1 with
  | nil => rfl
  | cons a l1 ih =>
    rw [List.product_cons, prodp_app, prodp_map_from_nat, prodf_cons, ih]

/-- ORACLE: spectral-theory/DirichletVonMangoldtGen.v : prodf_single_nz.
A product over a duplicate-free list whose factors are `1` off `m ∈ l` is the factor at `m`. -/
theorem prodf_single_nz (l : List ℕ) (m : ℕ) (h : ℕ → ℕ) (hnd : l.Nodup) (hin : m ∈ l)
    (hz : ∀ b ∈ l, b ≠ m → h b = 1) : prodf l h = h m := by
  induction l with
  | nil => simp at hin
  | cons a l ih =>
    rw [prodf_cons]
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    by_cases ham : a = m
    · subst ham
      rw [prodf_ext l h (fun _ => 1) fun b hb => hz b (List.mem_cons_of_mem _ hb)
        (fun e => hna (e ▸ hb)), prodf_const, one_pow, mul_one]
    · have hin' : m ∈ l := by
        rcases List.mem_cons.1 hin with e | e
        · exact absurd e.symm ham
        · exact e
      rw [hz a List.mem_cons_self ham, ih hnd' hin' fun b hb => hz b (List.mem_cons_of_mem _ hb),
        one_mul]

/-! ## Coprimality of a prime power -/

/-- ORACLE: spectral-theory/DirichletVonMangoldtGen.v : gcd_ppow_coprime.
(mathlib `Nat.Coprime.pow_left`.) -/
theorem gcd_ppow_coprime (p v m : ℕ) (hp : ZPrime (p : ℤ)) (hpm : ¬ p ∣ m) :
    Nat.gcd (p ^ v) m = 1 :=
  Nat.Coprime.pow_left v (((zprime_natCast_iff p).1 hp).coprime_iff_not_dvd.2 hpm)

/-! ## The inner product and the step -/

/-- ORACLE: spectral-theory/DirichletVonMangoldtGen.v : inner_prod.
`∏_{b ∣ m} vexp(p^j · b) = p` for `1 ≤ j ≤ v`, `p ∤ m`. -/
theorem inner_prod (p j v m : ℕ) (hp : ZPrime (p : ℤ)) (hpm : ¬ p ∣ m) (hj : 1 ≤ j)
    (hjv : j ≤ v) (hm : 1 ≤ m) : prodf (divisors m) (fun b => vexp (p ^ j * b)) = p := by
  have hp' := (zprime_natCast_iff p).1 hp
  have hgc : Nat.gcd (p ^ v) m = 1 := gcd_ppow_coprime p v m hp hpm
  rw [prodf_single_nz (divisors m) 1 (fun b => vexp (p ^ j * b)) (divisors_nodup m)
    (mem_divisors.2 ⟨one_dvd m, by omega⟩)]
  · rw [mul_one]; exact vexp_ppow p j hp hj
  · intro b hb hb1
    have hbm := (mem_divisors.1 hb).1
    have hb0 : b ≠ 0 := by rintro rfl; simp at hbm; omega
    refine vexp_coprime _ _ ?_ ?_ (by omega)
    · exact DirichletMult.gcd_of_div (p ^ v) m _ _ hgc (Nat.pow_dvd_pow p hjv) hbm
    · exact le_trans hp'.two_le (by simpa using Nat.pow_le_pow_right hp'.pos hj)

/-- ORACLE: spectral-theory/DirichletVonMangoldtGen.v : vmprod_step.
The multiplicative step `vmprod m = m → vmprod (p^v m) = p^v m`, by the Rocq route (coprime
divisor bijection and `inner_prod`). -/
theorem vmprod_step (p v m : ℕ) (hp : ZPrime (p : ℤ)) (hpm : ¬ p ∣ m) (_hv : 1 ≤ v)
    (hm : 1 ≤ m) (hIH : vmprod m = m) : vmprod (p ^ v * m) = p ^ v * m := by
  have hp' := (zprime_natCast_iff p).1 hp
  have hgc : Nat.gcd (p ^ v) m = 1 := gcd_ppow_coprime p v m hp hpm
  have hpv1 : 1 ≤ p ^ v := Nat.one_le_pow _ _ hp'.pos
  rw [vmprod, prodf_perm _ _ vexp (divisors_mul_perm (p ^ v) m hgc hpv1 hm),
    prodf_map_pair, prodp_list_prod,
    prodf_perm _ _ _ (divisors_prime_pow p v hp'), prodf_map,
    List.range_succ_eq_map, prodf_cons]
  have h0 : prodf (divisors m) (fun b => vexp ((p ^ 0, b).1 * (p ^ 0, b).2)) = m := by
    conv_rhs => rw [← hIH, vmprod]
    exact prodf_ext _ _ _ fun b _ => by simp
  rw [h0, prodf_map, prodf_ext _ _ (fun _ => p) fun j hj => ?_, prodf_const, List.length_range,
    mul_comm]
  have hj' := List.mem_range.1 hj
  exact inner_prod p (j + 1) v m hp hpm (by omega) (by omega) hm

/-- ORACLE: spectral-theory/DirichletVonMangoldtGen.v : vonmangoldt.
**The von Mangoldt identity** `∏_{d ∣ n} vexp(d) = n` for every `n ≥ 1`. -/
theorem vonmangoldt (n : ℕ) (hn : 1 ≤ n) : vmprod n = n :=
  mult_ind (fun n => vmprod n = n) (by decide)
    (fun p v m hp hpm hv hm ih => vmprod_step p v m hp hpm hv hm ih) n hn

/-- The Rocq proof and wave 2's proof (through mathlib's `vonMangoldt_sum`) give the same
statement. -/
theorem vonmangoldt_eq_vmprod_eq : @vonmangoldt = @vmprod_eq := rfl

/-- Real form: `∏_{d ∣ n} exp Λ(d) = n` (mathlib `ArithmeticFunction.vonMangoldt`). -/
theorem prod_exp_vonMangoldt (n : ℕ) (hn : 1 ≤ n) :
    ∏ d ∈ n.divisors, Real.exp (ArithmeticFunction.vonMangoldt d) = n := by
  have h := congrArg (fun k : ℕ => (k : ℝ)) (vonmangoldt n hn)
  simp only [DirichletVonMangoldt.vmprod_eq_prod_divisors, Nat.cast_prod,
    vexp_eq_exp_vonMangoldt] at h
  exact h

end TDLean.Spectral.DirichletVonMangoldtGen
