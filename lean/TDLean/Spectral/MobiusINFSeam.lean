/-
  TDLean.Spectral.MobiusINFSeam

  ORACLE: spectral-theory/MobiusINFSeam.v

  WHAT IS PROVED. For a list `pks = [(p₁, k₁), …, (pₙ, kₙ)]` of distinct primes with exponents,
  the "smooth number" `smooth pks = ∏ pᵢ^{kᵢ}` satisfies
  `mu (smooth pks) = ∏ mu_pp kᵢ = val_n (map sym_of [k₁, …, kₙ])` (`mu_smooth_eq`,
  `mu_smooth_val_n`), where `mu` is the Rocq Möbius function (`DirichletConv.mu`) and `val_n`
  is the `{I, N, F}`-word sign of `INFProduct`. Supporting lemmas: `μ(p^k) = mu_pp k`
  (`mu_ppow_eq_mu_pp`), a prime dividing `q^e` divides `q` (`prime_div_ppow`), a prime outside
  the base list does not divide `smooth pks` (`not_div_smooth`), `1 ≤ smooth pks`
  (`smooth_pos`). All 6 Rocq results ported (Rocq `prime (Z.of_nat p)` is `p.Prime`,
  `Nat.prime_iff_prime_int`).

  MATHLIB IDENTIFICATIONS. `smooth pks = (pks.map fun pk => pk.1 ^ pk.2).prod`
  (`smooth_eq_prod`) and `= (zipWith (·^·) (map fst pks) (map snd pks)).prod`
  (`smooth_eq_zipWith`), so `mu_smooth_val_n` is wave 4's `INFProduct.val_n_moebius` read
  through `DirichletConv.mu_eq_moebius` (`mu_smooth_val_n_moebius`: with mathlib's
  `ArithmeticFunction.moebius`). Through `Sym3.mulEquiv : Sym3 ≃* SignType` the word sign is a
  product in mathlib's `SignType` (a `CommMonoidWithZero`) pushed to `ℤ` by
  `SignType.castHom`: `μ (smooth pks) = castHom (∏ mulEquiv (sym_of kᵢ))`
  (`moebius_smooth_signType`) — the `F` "veto" is the absorbing `0` of `SignType`.

  FINDINGS. True and correctly stated; nothing vacuous. The "seam" is the multiplicativity of
  `μ` on coprime factors together with its prime-power values — exactly what
  `ArithmeticFunction.isMultiplicative_moebius` provides. Rocq "axiom-free"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.INFProduct
import TDLean.Spectral.DirichletMult
import TDLean.Spectral.DirichletPPow
import TDLean.Spectral.ZmodPStar

namespace TDLean.Spectral.MobiusINFSeam

open TDLean.NumberTheory TDLean.MonoidAlgebra TDLean.Spectral.INFMonoid
open TDLean.Spectral.INFProduct (val_n val_n_mu val_n_moebius val_n_eq_prod)
open TDLean.Spectral.DirichletConv (mu mu_eq_moebius)
open TDLean.Spectral.MobiusReciprocal (mu_pp mu_pp_eq_moebius)

/-- ORACLE (definition): spectral-theory/MobiusINFSeam.v : smooth. `∏ pᵢ^{kᵢ}`. -/
def smooth (pks : List (ℕ × ℕ)) : ℕ := pks.foldr (fun pk acc => pk.1 ^ pk.2 * acc) 1

@[simp] theorem smooth_nil : smooth [] = 1 := rfl

@[simp] theorem smooth_cons (pk : ℕ × ℕ) (pks : List (ℕ × ℕ)) :
    smooth (pk :: pks) = pk.1 ^ pk.2 * smooth pks := rfl

/-- `smooth` is the list product of the prime powers. -/
theorem smooth_eq_prod (pks : List (ℕ × ℕ)) :
    smooth pks = (pks.map fun pk => pk.1 ^ pk.2).prod := by
  induction pks with
  | nil => rfl
  | cons pk pks ih => simp [ih]

/-- `smooth` is the product over `zipWith` of the bases and exponents (`INFProduct`'s form). -/
theorem smooth_eq_zipWith (pks : List (ℕ × ℕ)) :
    smooth pks = (List.zipWith (· ^ ·) (pks.map Prod.fst) (pks.map Prod.snd)).prod := by
  induction pks with
  | nil => rfl
  | cons pk pks ih => simp [ih]

/-- ORACLE: spectral-theory/MobiusINFSeam.v : mu_ppow_eq_mu_pp. `μ(p^k) = mu_pp k`. -/
theorem mu_ppow_eq_mu_pp (p k : ℕ) (hp : p.Prime) : mu (p ^ k) = mu_pp k := by
  rw [mu_eq_moebius, mu_pp_eq_moebius hp]

/-- ORACLE: spectral-theory/MobiusINFSeam.v : prime_div_ppow. -/
theorem prime_div_ppow (p q e : ℕ) (hp : p.Prime) (h : p ∣ q ^ e) : p ∣ q :=
  hp.dvd_of_dvd_pow h

/-- ORACLE: spectral-theory/MobiusINFSeam.v : not_div_smooth. -/
theorem not_div_smooth (p : ℕ) (pks : List (ℕ × ℕ)) (hp : p.Prime)
    (hF : ∀ pk ∈ pks, pk.1.Prime) (hnin : p ∉ pks.map Prod.fst) : ¬ p ∣ smooth pks := by
  induction pks with
  | nil => simpa using hp.one_lt.ne'
  | cons pk pks ih =>
    intro hdiv
    rw [smooth_cons] at hdiv
    rcases ZmodPStar.prime_mult_nat p _ _ hp hdiv with hq | hrest
    · have hq := prime_div_ppow p pk.1 pk.2 hp hq
      have := (Nat.prime_dvd_prime_iff_eq hp (hF pk (by simp))).1 hq
      exact hnin (by simp [this])
    · exact ih (fun q hq => hF q (by simp [hq])) (fun h => hnin (by simp [h])) hrest

/-- ORACLE: spectral-theory/MobiusINFSeam.v : smooth_pos. -/
theorem smooth_pos (pks : List (ℕ × ℕ)) (hF : ∀ pk ∈ pks, pk.1.Prime) : 1 ≤ smooth pks := by
  induction pks with
  | nil => simp
  | cons pk pks ih =>
    rw [smooth_cons]
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
      (pow_ne_zero _ (hF pk (by simp)).ne_zero)
      (Nat.one_le_iff_ne_zero.1 (ih fun q hq => hF q (by simp [hq]))))

/-- ORACLE: spectral-theory/MobiusINFSeam.v : mu_smooth_eq.
`μ(∏ pᵢ^{kᵢ}) = ∏ mu_pp kᵢ` for distinct primes `pᵢ`. -/
theorem mu_smooth_eq (pks : List (ℕ × ℕ)) (hF : ∀ pk ∈ pks, pk.1.Prime)
    (hnd : (pks.map Prod.fst).Nodup) :
    mu (smooth pks) = pks.foldr (fun pk acc => mu_pp pk.2 * acc) 1 := by
  induction pks with
  | nil => exact DirichletMult.mu_1
  | cons pk pks ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have hp : pk.1.Prime := hF pk (by simp)
    have hF' : ∀ q ∈ pks, q.1.Prime := fun q hq => hF q (by simp [hq])
    have hcop : Nat.gcd (pk.1 ^ pk.2) (smooth pks) = 1 :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2
        (not_div_smooth _ _ hp hF' hnd.1))
    rw [smooth_cons, DirichletMult.mu_mult_prod _ _ (DirichletPPow.ppow_pos _ _ hp)
      (smooth_pos _ hF') hcop, mu_ppow_eq_mu_pp _ _ hp, ih hF' hnd.2, List.foldr_cons]

/-- ORACLE: spectral-theory/MobiusINFSeam.v : mu_smooth_val_n. THE SEAM: `μ` of the smooth
number is the sign of its `{I, N, F}` exponent word. -/
theorem mu_smooth_val_n (pks : List (ℕ × ℕ)) (hF : ∀ pk ∈ pks, pk.1.Prime)
    (hnd : (pks.map Prod.fst).Nodup) :
    mu (smooth pks) = val_n ((pks.map Prod.snd).map sym_of) := by
  rw [mu_smooth_eq pks hF hnd, val_n_mu]
  clear hF hnd
  induction pks with
  | nil => rfl
  | cons pk pks ih => simp [ih]

/-- The seam with mathlib's Möbius function, as wave 4's `INFProduct.val_n_moebius`. -/
theorem mu_smooth_val_n_moebius (pks : List (ℕ × ℕ)) (hF : ∀ pk ∈ pks, pk.1.Prime)
    (hnd : (pks.map Prod.fst).Nodup) :
    ArithmeticFunction.moebius (smooth pks) = val_n ((pks.map Prod.snd).map sym_of) := by
  rw [smooth_eq_zipWith, val_n_moebius _ _ (by simpa using hF) hnd (by simp)]

/-- Through `Sym3 ≃* SignType`: `μ (∏ pᵢ^{kᵢ})` is the `SignType` product of the exponent
symbols, cast to `ℤ` by `SignType.castHom`. -/
theorem moebius_smooth_signType (pks : List (ℕ × ℕ)) (hF : ∀ pk ∈ pks, pk.1.Prime)
    (hnd : (pks.map Prod.fst).Nodup) :
    ArithmeticFunction.moebius (smooth pks)
      = SignType.castHom (pks.map fun pk => Sym3.mulEquiv (sym_of pk.2)).prod := by
  rw [mu_smooth_val_n_moebius pks hF hnd, val_n_eq_prod, map_list_prod]
  congr 1
  simp only [List.map_map]
  congr 1
  funext pk
  exact val_eq_symVal _

/-- The veto: `μ (∏ pᵢ^{kᵢ}) = 0` iff some exponent is `≥ 2`. -/
theorem mu_smooth_eq_zero_iff (pks : List (ℕ × ℕ)) (hF : ∀ pk ∈ pks, pk.1.Prime)
    (hnd : (pks.map Prod.fst).Nodup) :
    mu (smooth pks) = 0 ↔ ∃ pk ∈ pks, 2 ≤ pk.2 := by
  rw [mu_smooth_val_n pks hF hnd, INFProduct.val_n_zero_iff]
  simp only [List.mem_map, Prod.exists]
  constructor
  · rintro ⟨k, ⟨p, k', hk, hkk⟩, hsk⟩
    subst hkk
    refine ⟨p, k', hk, ?_⟩
    match k', hsk with
    | j + 2, _ => simp
  · rintro ⟨p, k, hk, h2⟩
    refine ⟨k, ⟨p, k, hk, rfl⟩, ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h2
    rfl

end TDLean.Spectral.MobiusINFSeam
