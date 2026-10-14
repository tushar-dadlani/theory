/-
  TDLean.Spectral.GaussSum

  ORACLE: spectral-theory/GaussSum.v

  WHAT IS PROVED. All 29 Rocq results and the 4 definitions. For a prime `p`, a primitive root
  `g` (`ord p g = p − 1`) and `0 < a₀ < p − 1`, the Gauss sum of the nonprincipal character
  `χ = dchar p g a₀` against `ζ = w p = e^{2πi/p}`,
    `gauss = Σ_{n=1}^{p−1} χ(n) ζ^n`, satisfies `gauss · conj gauss = p` (`gauss_abs`);
  `gauss_sum_abs` packages it with the existence of a primitive root. Rocq's route is replayed:
  list sums `Sf` and their algebra (`Sf_*`, `Cconj_Sf`), the reindexing `a = b·x mod p`
  (`Sf_reindex_mul`, `inner_reindex`), `|χ(n)| = 1` (`chi_norm1`), `Σ χ = 0` (`char_sum_zero`),
  `β(c) = ζ^c ζ̄` and the inner sums `T(c) = Σ_{b=1}^{p−1} β(c)^b` (`T_1 = p − 1`,
  `T_neq = −1` for `c ≠ 1`), and `gauss · conj gauss = Σ_c χ(c) T(c)` (`gauss_sq_reindex`).

  TRANSCRIPTION. Rocq's `C` is `ℂ` (`ComplexField.toComplex`), `Cmul/Cadd/Copp/C0/C1` are
  `* + − 0 1`, `Cpow` is `^`, `Cconj` is `starRingEnd ℂ`, `Cnorm2` is `Complex.normSq`,
  `RtoC (INR n)` is `(n : ℂ)`. `Sf f l = Σ_{x ∈ l} f x` is `(l.map f).sum`, `seq a n` is
  `List.range' a n`. `prime (Z.of_nat p)` is `p.Prime`. `w`, `wc`, `dchar`, `ord` are the
  ported `RootsOfUnity.w`, `DFTInversion.wc = conj w`, `DirichletModP.dchar`, `ZmodOrder.ord`.
  Section variables become explicit arguments; `Hp2`, `H0p` take `p.Prime`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `gauss_eq_gaussSum`: `gauss p g a₀ = gaussSum (dcharMC p g a₀) ZMod.stdAddChar`, mathlib's
    Gauss sum of the Dirichlet character `dcharMC` (= `dchar`, wave 16) against the standard
    primitive additive character of `ZMod p`.
  * `dcharMC_ne_one`: for `0 < a₀ < p − 1` the character is nontrivial.
  * `gaussSum_mul_conj_eq_card`: for EVERY nontrivial `χ : MulChar (ZMod p) ℂ`,
    `gaussSum χ ψ₀ · conj (gaussSum χ ψ₀) = p` (mathlib's `gaussSum_mul_gaussSum_eq_card` with
    `conj ∘ χ = χ⁻¹`, `conj ∘ ψ₀ = ψ₀⁻¹`); `gauss_abs_mathlib` re-derives `gauss_abs` from it.
  * `norm_gauss`: `‖gauss‖ = √p`.

  FINDINGS. All true as stated, none vacuous. The hypothesis `0 < a₀` is needed: for the
  principal character `gauss p g 0 = −1` (`gauss_principal`), so `|gauss|² = 1 ≠ p`. Several
  Section lemmas use no hypothesis (`chi_mod`, `chi_norm1`, `beta_1`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DirichletModP
import TDLean.Spectral.DirichletLEuler
import TDLean.Spectral.DFTInversion
import TDLean.Spectral.ZmodPStar
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

namespace TDLean.Spectral.GaussSum

open Complex
open TDLean.Spectral.RootsOfUnity (w w_pow_N sum_pow_eq_0)
open TDLean.Spectral.DFTInversion (wc wc_w_1 wc_pow_N Cnorm2_w w_pow_inj)
open TDLean.Spectral.DirichletModP (dchar dchar_1 dchar_mul dirichlet_orthogonality Cpow_w_mod
  dcharMC dchar_eq_dcharMC)
open TDLean.Spectral.ZmodOrder (ord)

/-! ## Finite sums over a list -/

/-- ORACLE (definition): spectral-theory/GaussSum.v : Sf. `Sf f l = Σ_{x ∈ l} f x`. -/
noncomputable def Sf (f : ℕ → ℂ) (l : List ℕ) : ℂ := (l.map f).sum

/-- ORACLE: spectral-theory/GaussSum.v : Sf_empty. -/
theorem Sf_empty (f : ℕ → ℂ) : Sf f [] = 0 := rfl

/-- ORACLE: spectral-theory/GaussSum.v : Sf_cons. -/
theorem Sf_cons (f : ℕ → ℂ) (x : ℕ) (l : List ℕ) : Sf f (x :: l) = f x + Sf f l := by
  simp [Sf]

/-- ORACLE: spectral-theory/GaussSum.v : Sf_zero. -/
theorem Sf_zero (l : List ℕ) : Sf (fun _ => 0) l = 0 := by simp [Sf]

/-- ORACLE: spectral-theory/GaussSum.v : Sf_ext. -/
theorem Sf_ext (f h : ℕ → ℂ) (l : List ℕ) (H : ∀ x ∈ l, f x = h x) : Sf f l = Sf h l := by
  rw [Sf, Sf, List.map_congr_left H]

/-- ORACLE: spectral-theory/GaussSum.v : Sf_add. -/
theorem Sf_add (f h : ℕ → ℂ) (l : List ℕ) : Sf (fun x => f x + h x) l = Sf f l + Sf h l := by
  simp [Sf, List.sum_map_add]

/-- ORACLE: spectral-theory/GaussSum.v : Sf_scale_l. -/
theorem Sf_scale_l (c : ℂ) (f : ℕ → ℂ) (l : List ℕ) : Sf (fun x => c * f x) l = c * Sf f l := by
  simp [Sf, List.sum_map_mul_left]

/-- ORACLE: spectral-theory/GaussSum.v : Sf_scale_r. -/
theorem Sf_scale_r (c : ℂ) (f : ℕ → ℂ) (l : List ℕ) : Sf (fun x => f x * c) l = Sf f l * c := by
  simp [Sf, List.sum_map_mul_right]

/-- ORACLE: spectral-theory/GaussSum.v : Sf_prod. -/
theorem Sf_prod (f h : ℕ → ℂ) (l1 l2 : List ℕ) :
    Sf f l1 * Sf h l2 = Sf (fun a => Sf (fun b => f a * h b) l2) l1 := by
  induction l1 with
  | nil => simp [Sf]
  | cons a l1 ih => rw [Sf_cons, Sf_cons, add_mul, ih, Sf_scale_l]

/-- ORACLE: spectral-theory/GaussSum.v : Sf_swap. -/
theorem Sf_swap (G : ℕ → ℕ → ℂ) (l1 l2 : List ℕ) :
    Sf (fun a => Sf (fun b => G a b) l2) l1 = Sf (fun b => Sf (fun a => G a b) l1) l2 := by
  induction l1 with
  | nil => simp [Sf]
  | cons a l1 ih =>
    rw [Sf_cons, ih, ← Sf_add]
    exact Sf_ext _ _ _ fun b _ => (Sf_cons (fun a => G a b) a l1).symm

/-- ORACLE: spectral-theory/GaussSum.v : Sf_const. -/
theorem Sf_const (l : List ℕ) : Sf (fun _ => 1) l = ((l.length : ℝ) : ℂ) := by
  simp [Sf]

/-- ORACLE: spectral-theory/GaussSum.v : Sf_reindex_mul.
`x ↦ b·x mod p` permutes `[1, p − 1]` when `p ∤ b`. -/
theorem Sf_reindex_mul (f : ℕ → ℂ) (b p : ℕ) (hp : p.Prime) (hb : ¬ p ∣ b) :
    Sf f (List.range' 1 (p - 1)) = Sf (fun x => f ((b * x) % p)) (List.range' 1 (p - 1)) := by
  unfold Sf
  rw [show (List.range' 1 (p - 1)).map (fun x => f ((b * x) % p))
      = ((List.range' 1 (p - 1)).map fun x => (b * x) % p).map f by rw [List.map_map]; rfl]
  exact (((ZmodPStar.units_perm p b hp hb).map f).sum_eq).symm

/-- ORACLE: spectral-theory/GaussSum.v : Cconj_Sf. -/
theorem Cconj_Sf (f : ℕ → ℂ) (l : List ℕ) :
    starRingEnd ℂ (Sf f l) = Sf (fun x => starRingEnd ℂ (f x)) l := by
  simp [Sf, map_list_sum, List.map_map, Function.comp_def]

/-- `Sf h [1, n] = Σ_{k < n} h (k + 1)`. -/
theorem Sf_range'_one (h : ℕ → ℂ) (n : ℕ) :
    Sf h (List.range' 1 n) = ∑ k ∈ Finset.range n, h (k + 1) := by
  rw [Sf, List.range'_eq_map_range, List.map_map, ← DFTConvolution.sum_range_eq_list_sum]
  exact Finset.sum_congr rfl fun k _ => by simp [add_comm]

/-- Peel the `k = 0` term: `Σ_{k<n} F k = Σ_{k<n−1} F (k+1) + F 0` for `n ≥ 1`. -/
theorem sum_range_peel (F : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, F k = ∑ k ∈ Finset.range (n - 1), F (k + 1) + F 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ', Nat.add_sub_cancel]

/-- `1 + Sf (a^·) [1, p − 1] = Σ_{k<p} a^k`. -/
theorem one_add_Sf_pow (a : ℂ) (p : ℕ) (hp : 1 ≤ p) :
    ∑ k ∈ Finset.range p, a ^ k = Sf (fun b => a ^ b) (List.range' 1 (p - 1)) + 1 := by
  rw [sum_range_peel _ p hp, Sf_range'_one, pow_zero]

/-! ## Modulus of a product / power -/

/-- ORACLE: spectral-theory/GaussSum.v : Cnorm2_mul. -/
theorem Cnorm2_mul (a b : ℂ) : normSq (a * b) = normSq a * normSq b := map_mul _ a b

/-- ORACLE: spectral-theory/GaussSum.v : Cnorm2_pow. -/
theorem Cnorm2_pow (a : ℂ) (k : ℕ) (h : normSq a = 1) : normSq (a ^ k) = 1 := by
  rw [map_pow, h, one_pow]

/-! ## The Gauss sum -/

/-- ORACLE: spectral-theory/GaussSum.v : Hp2. -/
theorem Hp2 (p : ℕ) (hp : p.Prime) : 2 ≤ p := hp.two_le

/-- ORACLE: spectral-theory/GaussSum.v : H0p. -/
theorem H0p (p : ℕ) (hp : p.Prime) : 0 < p := hp.pos

/-- ORACLE (definition): spectral-theory/GaussSum.v : beta. `β(c) = ζ^c ζ̄`. -/
noncomputable def beta (p c : ℕ) : ℂ := w p ^ c * wc p

/-- ORACLE (definition): spectral-theory/GaussSum.v : T. `T(c) = Σ_{b=1}^{p−1} β(c)^b`. -/
noncomputable def T (p c : ℕ) : ℂ := Sf (fun b => beta p c ^ b) (List.range' 1 (p - 1))

/-- ORACLE (definition): spectral-theory/GaussSum.v : gauss.
`g(χ) = Σ_{n=1}^{p−1} χ(n) ζ^n`, `χ = dchar p g a₀`, `ζ = w p`. -/
noncomputable def gauss (p g a0 : ℕ) : ℂ :=
  Sf (fun n => dchar p g a0 n * w p ^ n) (List.range' 1 (p - 1))

/-- ORACLE: spectral-theory/GaussSum.v : beta_pow_p. -/
theorem beta_pow_p (p : ℕ) (hp : p.Prime) (c : ℕ) : beta p c ^ p = 1 := by
  rw [beta, mul_pow, ← pow_mul, mul_comm c p, pow_mul, w_pow_N p hp.pos, one_pow,
    wc_pow_N p hp.pos, one_mul]

/-- ORACLE: spectral-theory/GaussSum.v : beta_1. -/
theorem beta_1 (p : ℕ) : beta p 1 = 1 := by rw [beta, pow_one, mul_comm, wc_w_1]

/-- ORACLE: spectral-theory/GaussSum.v : beta_neq_1. -/
theorem beta_neq_1 (p : ℕ) (c : ℕ) (hc : 2 ≤ c ∧ c ≤ p - 1) : beta p c ≠ 1 := by
  intro h
  have hcw : w p ^ c = w p ^ 1 := by
    calc w p ^ c = w p ^ c * (wc p * w p) := by rw [wc_w_1, mul_one]
      _ = beta p c * w p := by rw [beta]; ring
      _ = w p ^ 1 := by rw [h, one_mul, pow_one]
  have := w_pow_inj p c 1 (by omega) (by omega) hcw
  omega

/-- ORACLE: spectral-theory/GaussSum.v : chi_mod. -/
theorem chi_mod (p g a0 n : ℕ) : dchar p g a0 (n % p) = dchar p g a0 n := by
  simp [dchar]

/-- ORACLE: spectral-theory/GaussSum.v : chi_norm1. `χ(n) conj χ(n) = 1` on `[1, p − 1]`. -/
theorem chi_norm1 (p g a0 n : ℕ) (hn : 1 ≤ n ∧ n ≤ p - 1) :
    dchar p g a0 n * starRingEnd ℂ (dchar p g a0 n) = 1 := by
  have hmod : n % p = n := Nat.mod_eq_of_lt (by omega)
  rw [dchar, if_neg (by omega), mul_conj, Cnorm2_pow _ _ (Cnorm2_w _), ofReal_one]

/-- ORACLE: spectral-theory/GaussSum.v : char_sum_zero. `Σ_{n=1}^{p−1} χ(n) = 0`. -/
theorem char_sum_zero (p g a0 : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (ha0 : 0 < a0 ∧ a0 < p - 1) :
    Sf (dchar p g a0) (List.range' 1 (p - 1)) = 0 := by
  have HO := dirichlet_orthogonality p g a0 0 hp hg hord ha0.2 (by omega)
  rw [if_neg (by omega)] at HO
  rw [← HO, Sf]
  congr 1
  refine List.map_congr_left fun n hn => ?_
  rw [List.mem_range'_1] at hn
  have h0 : dchar p g 0 n = 1 := by
    rw [dchar, if_neg (by rw [Nat.mod_eq_of_lt (by omega)]; omega), zero_mul, pow_zero]
  rw [h0, map_one, mul_one]

/-- ORACLE: spectral-theory/GaussSum.v : T_1. `T(1) = p − 1`. -/
theorem T_1 (p : ℕ) : T p 1 = (((p - 1 : ℕ) : ℝ) : ℂ) := by
  rw [T, beta_1, Sf_ext _ (fun _ => 1) _ fun b _ => one_pow b, Sf_const, List.length_range']

/-- ORACLE: spectral-theory/GaussSum.v : T_neq. `T(c) = −1` for `2 ≤ c ≤ p − 1`. -/
theorem T_neq (p : ℕ) (hp : p.Prime) (c : ℕ) (hc : 2 ≤ c ∧ c ≤ p - 1) : T p c = -1 := by
  have hsum := sum_pow_eq_0 (beta p c) p (beta_neq_1 p c hc) (beta_pow_p p hp c)
  rw [one_add_Sf_pow _ p hp.one_lt.le] at hsum
  rw [T]; linear_combination hsum

/-- ORACLE: spectral-theory/GaussSum.v : gauss_conj_eq. -/
theorem gauss_conj_eq (p g a0 : ℕ) :
    starRingEnd ℂ (gauss p g a0)
      = Sf (fun b => starRingEnd ℂ (dchar p g a0 b) * wc p ^ b) (List.range' 1 (p - 1)) := by
  rw [gauss, Cconj_Sf]
  exact Sf_ext _ _ _ fun b _ => by rw [map_mul, map_pow, wc]

/-- ORACLE: spectral-theory/GaussSum.v : inner_reindex.
For `1 ≤ b ≤ p − 1`, reindexing `a = b·x mod p` turns the `b`-row into `Σ_x χ(x) β(x)^b`. -/
theorem inner_reindex (p g a0 : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (b : ℕ) (hb : 1 ≤ b ∧ b ≤ p - 1) :
    Sf (fun a => (dchar p g a0 a * w p ^ a) * (starRingEnd ℂ (dchar p g a0 b) * wc p ^ b))
        (List.range' 1 (p - 1))
      = Sf (fun x => dchar p g a0 x * beta p x ^ b) (List.range' 1 (p - 1)) := by
  rw [Sf_reindex_mul _ b p hp (ZmodPStar.unit_not_div p b hb.1 hb.2)]
  refine Sf_ext _ _ _ fun x _ => ?_
  rw [chi_mod, dchar_mul p g hp hg hord, ← Cpow_w_mod p _ hp.pos, mul_comm b x, pow_mul,
    beta, mul_pow]
  linear_combination (dchar p g a0 x * (w p ^ x) ^ b * wc p ^ b) * chi_norm1 p g a0 b hb

/-- ORACLE: spectral-theory/GaussSum.v : gauss_sq_reindex.
`g(χ) conj g(χ) = Σ_{c=1}^{p−1} χ(c) T(c)`. -/
theorem gauss_sq_reindex (p g a0 : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) :
    gauss p g a0 * starRingEnd ℂ (gauss p g a0)
      = Sf (fun c => dchar p g a0 c * T p c) (List.range' 1 (p - 1)) := by
  calc gauss p g a0 * starRingEnd ℂ (gauss p g a0)
      = Sf (fun b => Sf (fun x => dchar p g a0 x * beta p x ^ b) (List.range' 1 (p - 1)))
          (List.range' 1 (p - 1)) := by
        rw [gauss_conj_eq, gauss, Sf_prod, Sf_swap]
        refine Sf_ext _ _ _ fun b hb => ?_
        rw [List.mem_range'_1] at hb
        exact inner_reindex p g a0 hp hg hord b ⟨hb.1, by omega⟩
    _ = _ := by
        rw [Sf_swap]
        exact Sf_ext _ _ _ fun x _ => by rw [T, Sf_scale_l]

/-- ORACLE: spectral-theory/GaussSum.v : gauss_abs. **`g(χ) conj g(χ) = p`**. -/
theorem gauss_abs (p g a0 : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (ha0 : 0 < a0 ∧ a0 < p - 1) :
    gauss p g a0 * starRingEnd ℂ (gauss p g a0) = ((p : ℝ) : ℂ) := by
  have hp2 := hp.two_le
  have hseq : List.range' 1 (p - 1) = 1 :: List.range' 2 (p - 2) := by
    rw [show p - 1 = (p - 2) + 1 by omega, List.range'_succ]
  have hrest : Sf (dchar p g a0) (List.range' 2 (p - 2)) = -1 := by
    have HC := char_sum_zero p g a0 hp hg hord ha0
    rw [hseq, Sf_cons, dchar_1 p g a0 hp hg hord] at HC
    linear_combination HC
  rw [gauss_sq_reindex p g a0 hp hg hord, hseq, Sf_cons, dchar_1 p g a0 hp hg hord, T_1,
    Sf_ext _ (fun c => dchar p g a0 c * (-1)) _ fun c hc => by
      rw [List.mem_range'_1] at hc; rw [T_neq p hp c ⟨hc.1, by omega⟩],
    Sf_scale_r, hrest]
  push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
  ring

/-- ORACLE: spectral-theory/GaussSum.v : gauss_sum_abs.
For every prime `p` and `0 < a₀ < p − 1` there is a primitive root `g` with `|g(χ)|² = p`. -/
theorem gauss_sum_abs (p : ℕ) (hp : p.Prime) (a0 : ℕ) (ha0 : 0 < a0 ∧ a0 < p - 1) :
    ∃ g, (1 ≤ g ∧ g ≤ p - 1) ∧ ord p g = p - 1 ∧
      gauss p g a0 * starRingEnd ℂ (gauss p g a0) = ((p : ℝ) : ℂ) := by
  obtain ⟨g, hg, hord⟩ := PrimitiveRoot.units_cyclic p hp
  exact ⟨g, hg, hord, gauss_abs p g a0 hp hg hord ha0⟩

/-! ## Beyond Rocq -/

/-- `‖g(χ)‖ = √p`. -/
theorem norm_gauss (p g a0 : ℕ) (hp : p.Prime) (hg : 1 ≤ g ∧ g ≤ p - 1)
    (hord : ord p g = p - 1) (ha0 : 0 < a0 ∧ a0 < p - 1) :
    ‖gauss p g a0‖ = Real.sqrt p := by
  have h := gauss_abs p g a0 hp hg hord ha0
  rw [mul_conj, ofReal_inj] at h
  rw [norm_def, h]

/-- The principal character: `g(χ₀) = Σ_{n=1}^{p−1} ζ^n = −1`, so `0 < a₀` is needed. -/
theorem gauss_principal (p g : ℕ) (hp : p.Prime) : gauss p g 0 = -1 := by
  have hp2 := hp.two_le
  rcases Nat.lt_or_ge p 3 with h | h
  · obtain rfl : p = 2 := by omega
    simp only [gauss, Sf, dchar, Nat.add_one_sub_one, RootsOfUnity.w_eq_exp, Nat.cast_one,
      div_one, exp_two_pi_mul_I, zero_mul, pow_zero, Nat.cast_ofNat, ite_mul, one_mul,
      List.range'_one, List.map_cons, Nat.mod_succ, one_ne_zero, ↓reduceIte, pow_one,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show (2 * (Real.pi : ℂ) * I / 2) = Real.pi * I by ring, exp_pi_mul_I]
  · have hsum := sum_pow_eq_0 (w p) p ?_ (w_pow_N p hp.pos)
    · rw [one_add_Sf_pow _ p hp.one_lt.le] at hsum
      rw [gauss, show Sf (fun n => dchar p g 0 n * w p ^ n) (List.range' 1 (p - 1))
          = Sf (fun n => w p ^ n) (List.range' 1 (p - 1)) from Sf_ext _ _ _ fun n hn => by
            rw [List.mem_range'_1] at hn
            rw [dchar, if_neg (by rw [Nat.mod_eq_of_lt (by omega)]; omega), zero_mul, pow_zero,
              one_mul]]
      linear_combination hsum
    · intro h1
      have := w_pow_inj p 1 0 (by omega) (by omega) (by rw [pow_one, pow_zero, h1])
      omega

section Mathlib

variable (p : ℕ) [hpF : Fact p.Prime]

/-- `ζ^n = ψ₀(n)` for mathlib's standard additive character `ψ₀ = ZMod.stdAddChar`. -/
theorem w_pow_eq_stdAddChar (n : ℕ) : w p ^ n = ZMod.stdAddChar (n : ZMod p) := by
  have := DFTInversion.stdAddChar_natCast_mul p n 1
  simp only [Nat.cast_one, mul_one] at this
  exact this.symm

/-- **The Rocq Gauss sum is mathlib's `gaussSum`** of the Dirichlet character `dcharMC`
against the standard additive character of `ZMod p`. -/
theorem gauss_eq_gaussSum (g a0 : ℕ) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1) :
    gauss p g a0 = gaussSum (dcharMC p g hpF.out hg hord a0) ZMod.stdAddChar := by
  have hp2 := hpF.out.two_le
  rw [gaussSum, ← DFTInversion.sum_range_eq_sum_zmod p
    (fun k => dcharMC p g hpF.out hg hord a0 (k : ZMod p) * ZMod.stdAddChar (k : ZMod p))
    |>.trans (Finset.sum_congr rfl fun j _ => by rw [ZMod.natCast_zmod_val])]
  rw [sum_range_peel _ p (by omega)]
  simp only [Nat.cast_zero, MulChar.map_zero, zero_mul, add_zero]
  rw [gauss, Sf_range'_one]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dchar_eq_dcharMC p g hpF.out hg hord, w_pow_eq_stdAddChar]

/-- For `0 < a₀ < p − 1`, `dcharMC p g a₀` is not the trivial character. -/
theorem dcharMC_ne_one (g a0 : ℕ) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1)
    (ha0 : 0 < a0 ∧ a0 < p - 1) : dcharMC p g hpF.out hg hord a0 ≠ 1 := by
  intro h
  have hp2 := hpF.out.two_le
  have HC := char_sum_zero p g a0 hpF.out hg hord ha0
  have e : Sf (dchar p g a0) (List.range' 1 (p - 1)) = Sf (fun _ => 1) (List.range' 1 (p - 1)) :=
    Sf_ext _ _ _ fun n hn => by
      rw [List.mem_range'_1] at hn
      have hu : IsUnit (n : ZMod p) := by
        rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
        exact ZmodPStar.unit_not_div p n hn.1 (by omega)
      rw [dchar_eq_dcharMC p g hpF.out hg hord, h, MulChar.one_apply hu]
  rw [e, Sf_const, List.length_range'] at HC
  have : ((p - 1 : ℕ) : ℝ) ≠ 0 := by norm_cast; omega
  exact this (by exact_mod_cast HC)

/-- **mathlib form**: for every nontrivial `χ : MulChar (ZMod p) ℂ`,
`gaussSum χ ψ₀ · conj (gaussSum χ ψ₀) = p`. -/
theorem gaussSum_mul_conj_eq_card (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) :
    gaussSum χ ZMod.stdAddChar * starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) = p := by
  have hconj : starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) = gaussSum χ⁻¹ ZMod.stdAddChar⁻¹ := by
    rw [gaussSum, map_sum, gaussSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, AddChar.starComp_apply (by rw [ZMod.ringChar_zmod_n]; exact hpF.out.pos)]
    rw [← MulChar.star_apply']; rfl
  rw [hconj, gaussSum_mul_gaussSum_eq_card hχ (ZMod.isPrimitive_stdAddChar p), ZMod.card]

/-- `gauss_abs` re-derived from mathlib's `gaussSum_mul_gaussSum_eq_card`. -/
theorem gauss_abs_mathlib (g a0 : ℕ) (hg : 1 ≤ g ∧ g ≤ p - 1) (hord : ord p g = p - 1)
    (ha0 : 0 < a0 ∧ a0 < p - 1) :
    gauss p g a0 * starRingEnd ℂ (gauss p g a0) = p := by
  rw [gauss_eq_gaussSum p g a0 hg hord]
  exact gaussSum_mul_conj_eq_card p _ (dcharMC_ne_one p g a0 hg hord ha0)

end Mathlib

end TDLean.Spectral.GaussSum
