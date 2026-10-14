/-
  TDLean.Spectral.DirichletMult

  ORACLE: spectral-theory/DirichletMult.v

  WHAT IS PROVED. The Dirichlet convolution (`DirichletConv.dconv`) of two multiplicative
  functions `ℕ → ℤ` is multiplicative (`dconv_mult`); the Möbius function (`DirichletConv.mu`)
  and Euler's totient (`DirichletConv.dphi`) are multiplicative (`mu_mult`, `mu_mult_prod`,
  `phi_mult`); the constant `1` and the identity are multiplicative (`done_mult`, `did_mult`);
  `Σ_{d ∣ n} μ(d) = ε(n)` (`Sigma_mu_div`). Helpers: coprime-divisor arithmetic (`gcd_of_div`,
  `div_divides`, `gcd_div`, `divmul_div`, `div_pos`), finite-sum lemmas for
  `HopfGroupTensor.sumf` (`sumf_cons'`, `sumf_sub`, `sumf_sep`, `sumf_prodsep`,
  `sumf_single_gen`), decidable equality of pairs (`pair_eq_dec`). All 19 Rocq results and the
  definition `multiplicative` are ported.

  TRANSCRIPTION. Rocq `multiplicative f` is `f 1 = 1 ∧ ∀ m n ≥ 1, gcd m n = 1 → f (mn) = f m f n`
  (kept verbatim). `list_prod` is `×ˢ`; `sumf_single_gen`'s decidability argument `eqd` is
  dropped (Lean decides classically).

  MATHLIB IDENTIFICATIONS.
  * `multiplicative_iff_isMultiplicative`: `multiplicative f ↔ (toAF f).IsMultiplicative`
    (mathlib `ArithmeticFunction.IsMultiplicative`), where `DirichletConv.toAF f` is `f` with
    its value at `0` replaced by `0`. Exact: Rocq only constrains `m, n ≥ 1`, mathlib's
    condition at `0` is automatic for `toAF f`.
  * `dconv_mult` is `ArithmeticFunction.IsMultiplicative.mul` (through
    `DirichletConv.toAF_dconv`); `mu_mult` is `ArithmeticFunction.isMultiplicative_moebius`
    (through `DirichletConv.toAF_mu`); `phi_mult` is `Nat.totient_mul`
    (`Totient.phi_eq_totient`); `Sigma_mu_div` is `ArithmeticFunction.moebius_mul_coe_zeta`
    (via `DirichletConv.mu_one`).
  * `gcd_of_div` is `Nat.Coprime.of_dvd`; `div_divides` is `Nat.div_dvd_of_dvd`;
    `divmul_div` is `Nat.div_mul_div_comm`; `sumf_single_gen` is `Finset.sum_eq_single_of_mem`.

  FINDINGS. All true as stated; nothing vacuous. The Rocq proofs (strong induction for `μ`,
  `φ = id ∗ μ` for `φ`) are replaced by mathlib's. In `div_divides` the hypothesis `1 ≤ a`
  is unnecessary (`Nat.div_dvd_of_dvd`). Rocq "axiom-free"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DirichletConv
import TDLean.Spectral.JacobiRHS
import TDLean.Spectral.R2Count
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace TDLean.Spectral.DirichletMult

open TDLean.Spectral.HopfGroupTensor (sumf sumf_eq sumf_ext sumf_scal sumf_mul_const_r
  sumf_list_prod)
open TDLean.Spectral.Totient (phi divisors divisors_nodup phi_eq_totient)
open TDLean.Spectral.DirichletConv (dconv deps done did dphi mu toAF toAF_apply_of_pos
  toAF_dconv toAF_mu mu_one dconv_as_div)

/-! ## Coprime divisor arithmetic -/

/-- ORACLE: spectral-theory/DirichletMult.v : gcd_of_div. (mathlib `Nat.Coprime.of_dvd`.) -/
theorem gcd_of_div (m n a b : ℕ) (hco : Nat.gcd m n = 1) (ham : a ∣ m) (hbn : b ∣ n) :
    Nat.gcd a b = 1 :=
  Nat.Coprime.of_dvd ham hbn hco

/-- ORACLE: spectral-theory/DirichletMult.v : div_divides. (`1 ≤ a` is not needed.) -/
theorem div_divides (a m : ℕ) (_ha : 1 ≤ a) (h : a ∣ m) : m / a ∣ m := Nat.div_dvd_of_dvd h

/-- ORACLE: spectral-theory/DirichletMult.v : gcd_div. -/
theorem gcd_div (m n a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hco : Nat.gcd m n = 1) (ham : a ∣ m)
    (hbn : b ∣ n) : Nat.gcd (m / a) (n / b) = 1 :=
  gcd_of_div m n _ _ hco (div_divides a m ha ham) (div_divides b n hb hbn)

/-- ORACLE: spectral-theory/DirichletMult.v : divmul_div. (mathlib `Nat.div_mul_div_comm`.) -/
theorem divmul_div (m n a b : ℕ) (ham : a ∣ m) (hbn : b ∣ n) (_ha : 1 ≤ a) (_hb : 1 ≤ b) :
    (m * n) / (a * b) = (m / a) * (n / b) :=
  (Nat.div_mul_div_comm ham hbn).symm

/-- ORACLE: spectral-theory/DirichletMult.v : div_pos. -/
theorem div_pos (a m : ℕ) (ha : 1 ≤ a) (hm : 1 ≤ m) (h : a ∣ m) : 1 ≤ m / a :=
  Nat.div_pos (Nat.le_of_dvd hm h) ha

/-! ## Sum lemmas -/

/-- ORACLE: spectral-theory/DirichletMult.v : sumf_cons'. -/
theorem sumf_cons' {T : Type*} (a : T) (l : List T) (F : T → ℤ) :
    sumf (a :: l) F = F a + sumf l F := rfl

/-- ORACLE: spectral-theory/DirichletMult.v : sumf_sub. -/
theorem sumf_sub {T : Type*} (l : List T) (f g : T → ℤ) :
    sumf l (fun k => f k - g k) = sumf l f - sumf l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sumf_cons', sumf_cons', sumf_cons', ih]; ring

/-- ORACLE: spectral-theory/DirichletMult.v : sumf_sep. -/
theorem sumf_sep (l1 l2 : List ℕ) (X Y : ℕ → ℤ) :
    sumf l1 (fun a => sumf l2 (fun b => X a * Y b)) = sumf l1 X * sumf l2 Y := by
  rw [sumf_ext l1 _ (fun a => X a * sumf l2 Y) fun a _ => sumf_scal l2 (X a) Y,
    sumf_mul_const_r]

/-- ORACLE: spectral-theory/DirichletMult.v : sumf_prodsep. -/
theorem sumf_prodsep (l1 l2 : List ℕ) (X Y : ℕ → ℤ) :
    sumf (l1 ×ˢ l2) (fun ab => X ab.1 * Y ab.2) = sumf l1 X * sumf l2 Y := by
  rw [sumf_list_prod]; exact sumf_sep l1 l2 X Y

/-- ORACLE: spectral-theory/DirichletMult.v : sumf_single_gen.
A sum over a duplicate-free list whose terms vanish off `m ∈ l` is the term at `m`
(mathlib `Finset.sum_eq_single_of_mem`). -/
theorem sumf_single_gen {T : Type*} (l : List T) (m : T) (h : T → ℤ) (hnd : l.Nodup)
    (hin : m ∈ l) (hz : ∀ j ∈ l, j ≠ m → h j = 0) : sumf l h = h m := by
  classical
  rw [sumf_eq, ← List.sum_toFinset _ hnd]
  exact Finset.sum_eq_single_of_mem m (List.mem_toFinset.2 hin)
    fun j hj hjm => hz j (List.mem_toFinset.1 hj) hjm

/-- ORACLE: spectral-theory/DirichletMult.v : pair_eq_dec. Decidable equality on `ℕ × ℕ`. -/
def pair_eq_dec : DecidableEq (ℕ × ℕ) := inferInstance

/-! ## Multiplicative functions -/

/-- ORACLE (definition): spectral-theory/DirichletMult.v : multiplicative. -/
def multiplicative (f : ℕ → ℤ) : Prop :=
  f 1 = 1 ∧ ∀ m n, 1 ≤ m → 1 ≤ n → Nat.gcd m n = 1 → f (m * n) = f m * f n

/-- **Bridge**: Rocq's `multiplicative f` is mathlib's `IsMultiplicative` of `toAF f`. -/
theorem multiplicative_iff_isMultiplicative (f : ℕ → ℤ) :
    multiplicative f ↔ (toAF f).IsMultiplicative := by
  constructor
  · rintro ⟨h1, hm⟩
    refine ⟨by rw [toAF_apply_of_pos f le_rfl, h1], fun {m n} hmn => ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    rw [toAF_apply_of_pos f (Nat.mul_pos hm0 hn0), toAF_apply_of_pos f hm0,
      toAF_apply_of_pos f hn0]
    exact hm m n hm0 hn0 hmn
  · rintro ⟨h1, hm⟩
    refine ⟨by rwa [toAF_apply_of_pos f le_rfl] at h1, fun m n hm0 hn0 hmn => ?_⟩
    have := hm (m := m) (n := n) hmn
    rwa [toAF_apply_of_pos f (Nat.mul_pos hm0 hn0), toAF_apply_of_pos f hm0,
      toAF_apply_of_pos f hn0] at this

/-- ORACLE: spectral-theory/DirichletMult.v : done_mult. -/
theorem done_mult : multiplicative done := ⟨rfl, fun _ _ _ _ _ => by simp [done]⟩

/-- ORACLE: spectral-theory/DirichletMult.v : did_mult. -/
theorem did_mult : multiplicative did := ⟨by simp [did], fun _ _ _ _ _ => by simp [did]⟩

/-- ORACLE: spectral-theory/DirichletMult.v : dconv_mult.
**The Dirichlet convolution of multiplicative functions is multiplicative**
(mathlib `ArithmeticFunction.IsMultiplicative.mul`). -/
theorem dconv_mult (f g : ℕ → ℤ) (hf : multiplicative f) (hg : multiplicative g) :
    multiplicative (dconv f g) := by
  rw [multiplicative_iff_isMultiplicative] at *
  rw [toAF_dconv]; exact hf.mul hg

/-! ## `μ` and `φ` are multiplicative -/

/-- ORACLE: spectral-theory/DirichletMult.v : mu_1. -/
theorem mu_1 : mu 1 = 1 := by rw [DirichletConv.mu_eq_moebius]; simp

/-- ORACLE: spectral-theory/DirichletMult.v : Sigma_mu_div. `Σ_{d ∣ n} μ(d) = ε(n)`. -/
theorem Sigma_mu_div (n : ℕ) (hn : 1 ≤ n) : sumf (divisors n) mu = deps n := by
  rw [← mu_one n hn, dconv_as_div]
  exact sumf_ext _ _ _ fun d _ => by simp [done]

/-- ORACLE: spectral-theory/DirichletMult.v : mu_mult.
`μ` is multiplicative (mathlib `ArithmeticFunction.isMultiplicative_moebius`). -/
theorem mu_mult : multiplicative mu := by
  rw [multiplicative_iff_isMultiplicative, toAF_mu]
  exact ArithmeticFunction.isMultiplicative_moebius

/-- ORACLE: spectral-theory/DirichletMult.v : mu_mult_prod. -/
theorem mu_mult_prod (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hco : Nat.gcd m n = 1) :
    mu (m * n) = mu m * mu n :=
  mu_mult.2 m n hm hn hco

/-- ORACLE: spectral-theory/DirichletMult.v : phi_mult.
`φ` is multiplicative (mathlib `Nat.totient_mul`). -/
theorem phi_mult : multiplicative dphi := by
  refine ⟨by simp [dphi, phi_eq_totient], fun m n _ _ hco => ?_⟩
  simp only [dphi, phi_eq_totient, Nat.totient_mul hco, Nat.cast_mul]

end TDLean.Spectral.DirichletMult
