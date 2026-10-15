/-
  TDLean.Spectral.NicolasCriterion

  ORACLE: spectral-theory/NicolasCriterion.v

  WHAT IS PROVED. All 25 Rocq results (22 lemmas/theorems, 3 examples), and the definitions
  `prodl`, `prodR`, `Nicolas_holds`, `NicolasCriterion`, `RH_XiC`, `Nicolas_equiv_RH`. The
  arithmetic side of Nicolas' criterion: `φ(p) = p − 1` (`phi_prime`); a prime is coprime to a
  product of other primes (`rel_prime_prodl`, `gcd_prime_prodl`);
  `φ(Π p) = Π (p − 1)` for distinct primes (`phi_prod_primes`); `φ(N)/N = Π (1 − 1/p)`
  (`reduced_residue_density`) and `N/φ(N) = Π p/(p − 1)` (`primorial_over_phi`); the primorial
  is the product of its primes (`primorial_eq_prodl`); kernel checks at `k = 3, 4`.

  STATED, NOT PROVED (as in Rocq, where they are `Definition`s of `Prop`s): the Nicolas
  inequality `Nicolas_holds k : N_k/φ(N_k) > e^γ log log N_k`, the criterion
  `NicolasCriterion : ∀ k ≥ 1, Nicolas_holds k`, `RH_XiC : ∀ z, ξ(z) = 0 → Re z = 1/2`, and
  Nicolas' theorem `Nicolas_equiv_RH : NicolasCriterion ↔ RH_XiC`. None is asserted here.

  TRANSCRIPTION. `prime (Z.of_nat p)` is `p.Prime` (`EuclidPrimes.zprime_natCast_iff`);
  `Forall P l` is `∀ x ∈ l, P x`; `NoDup` is `List.Nodup`; `In` is `∈`; `rel_prime a b` (`Zis_gcd
  a b 1`) is `IsCoprime a b` in `ℤ`; `fold_right Nat.mul 1` / `fold_right Rmult 1` are `foldr`
  (`= List.prod`, `prodl_eq_prod`, `prodR_eq_prod`); `INR` is the cast. `phi` is `Totient.phi`
  (`= Nat.totient`). Rocq's `ln` is `Real.log` on `(0, ∞)` and `0` elsewhere; in
  `Nicolas_holds` both logarithms have positive arguments (`N_k ≥ 2`), so `Real.log` is used,
  and `Nicolas_holds_coq_iff` checks the literal Rocq form (with `CoqReals.ln`). `egamma` is
  `EulerMascheroni.egamma = e^γ`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `Nicolas_holds_iff_mathlib`: the inequality with `Nat.totient`, mathlib's `primorial`
    at `Nat.nth Nat.Prime k`, and `Real.exp eulerMascheroniConstant`.
  * **`RH_XiC_iff`: `RH_XiC ↔ TDLean.Zeta.RiemannHypothesis`** (zeros of ξ ↔ nontrivial zeros of
    `ζ` on `Re s > 0`, using `ξ(1 − z) = ξ(z)` and `ζ ≠ 0` on `Re s = 1`); hence
    `Nicolas_equiv_RH_iff`: Nicolas' theorem as stated is `NicolasCriterion ↔` the repository's
    RH. Neither side is proved.

  FINDINGS. All proved results are true as stated; none vacuous. Indexing: `primorial k` is the
  product of the first `k + 1` primes, so `k ≥ 1` in `NicolasCriterion` skips only `N = 2`,
  where the inequality holds trivially (`log log 2 < 0`, `Nicolas_holds_zero`); so
  `NicolasCriterion` is the full Nicolas criterion (`NicolasCriterion_iff_all`). The header
  says `phi_prod_primes`/`reduced_residue_density` are about primorials; they hold for every
  list of distinct primes. `RH_XiC` is RH: `Nicolas_equiv_RH` is a genuine, unproved `Prop`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.Totient
import TDLean.Spectral.DirichletConv
import TDLean.Spectral.DirichletMult
import TDLean.Spectral.DirichletPPow
import TDLean.Spectral.PrimeFactorizationN
import TDLean.Spectral.PrimorialSpectralTheory
import TDLean.Spectral.ComplexField
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.CZeta
import TDLean.Spectral.EulerMascheroni
import TDLean.Spectral.CoqReals
import TDLean.FE.Transfer
import TDLean.Zeta.CriticalLine
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace TDLean.Spectral.NicolasCriterion

open TDLean.Spectral.Totient (phi phi_eq_totient)
open TDLean.Spectral.PrimorialSpectralTheory (primorial_primes kth_prime)
open TDLean.Spectral.PrimorialSpectralTheory renaming primorial → primorialN
open TDLean.Spectral.EulerMascheroni (egamma egamma_eq egamma_pos)
open TDLean.Spectral.RiemannXiEntire (XiC)

/-! ## 0. The product of a list of naturals -/

/-- ORACLE: spectral-theory/NicolasCriterion.v : prodl. -/
def prodl (l : List ℕ) : ℕ := l.foldr (· * ·) 1

/-- `prodl` is `List.prod`. -/
theorem prodl_eq_prod (l : List ℕ) : prodl l = l.prod := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.prod_cons, ← ih]; rfl

/-- ORACLE: spectral-theory/NicolasCriterion.v : prodl_cons. -/
theorem prodl_cons (x : ℕ) (l : List ℕ) : prodl (x :: l) = x * prodl l := rfl

/-- ORACLE: spectral-theory/NicolasCriterion.v : prodl_ge1. -/
theorem prodl_ge1 (l : List ℕ) (H : ∀ q ∈ l, 1 ≤ q) : 1 ≤ prodl l := by
  rw [prodl_eq_prod, Nat.one_le_iff_ne_zero, Ne, List.prod_eq_zero_iff]
  exact fun h => by have := H 0 h; omega

/-- ORACLE: spectral-theory/NicolasCriterion.v : primes_ge1. -/
theorem primes_ge1 (ps : List ℕ) (H : ∀ q ∈ ps, q.Prime) : ∀ q ∈ ps, 1 ≤ q :=
  fun q hq => (H q hq).one_lt.le

/-! ## 1. `φ(p) = p − 1` -/

/-- ORACLE: spectral-theory/NicolasCriterion.v : phi_prime. -/
theorem phi_prime (p : ℕ) (hp : p.Prime) : phi p = p - 1 := by
  rw [phi_eq_totient, Nat.totient_prime hp]

/-! ## 2. Coprimality of a prime to a product of other primes -/

/-- ORACLE: spectral-theory/NicolasCriterion.v : nat_div_Z. -/
theorem nat_div_Z (x y : ℕ) (h : x ∣ y) : (x : ℤ) ∣ (y : ℤ) := Int.natCast_dvd_natCast.2 h

/-- ORACLE: spectral-theory/NicolasCriterion.v : natgcd_of_relprime. -/
theorem natgcd_of_relprime (a b : ℕ) (H : IsCoprime (a : ℤ) (b : ℤ)) : Nat.gcd a b = 1 :=
  Nat.isCoprime_iff_coprime.1 H

private theorem coprime_prodl (p : ℕ) (ps : List ℕ) (hp : p.Prime) (hps : ∀ q ∈ ps, q.Prime)
    (hnin : p ∉ ps) : Nat.Coprime p (prodl ps) := by
  rw [prodl_eq_prod, Nat.coprime_list_prod_right_iff]
  intro q hq
  exact (Nat.coprime_primes hp (hps q hq)).2 fun h => hnin (h ▸ hq)

/-- ORACLE: spectral-theory/NicolasCriterion.v : rel_prime_prodl. -/
theorem rel_prime_prodl (p : ℕ) (ps : List ℕ) (hp : p.Prime) (hps : ∀ q ∈ ps, q.Prime)
    (hnin : p ∉ ps) : IsCoprime (p : ℤ) (prodl ps : ℤ) :=
  Nat.isCoprime_iff_coprime.2 (coprime_prodl p ps hp hps hnin)

/-- ORACLE: spectral-theory/NicolasCriterion.v : gcd_prime_prodl. -/
theorem gcd_prime_prodl (p : ℕ) (ps : List ℕ) (hp : p.Prime) (hps : ∀ q ∈ ps, q.Prime)
    (hnin : p ∉ ps) : Nat.gcd p (prodl ps) = 1 :=
  natgcd_of_relprime _ _ (rel_prime_prodl p ps hp hps hnin)

/-! ## 3. `φ(Π p) = Π (p − 1)` -/

/-- ORACLE: spectral-theory/NicolasCriterion.v : phi_prod_primes.
`φ(Π p) = Π (p − 1)` for a list of distinct primes. -/
theorem phi_prod_primes (ps : List ℕ) (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, p.Prime) :
    phi (prodl ps) = prodl (ps.map fun p => p - 1) := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    have hp := hpr p List.mem_cons_self
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    have hc := coprime_prodl p ps hp hps hnd.1
    rw [prodl_cons, phi_eq_totient, Nat.totient_mul hc, ← phi_eq_totient, ← phi_eq_totient,
      phi_prime p hp, ih hnd.2 hps, List.map_cons, prodl_cons]

/-! ## 4. Real forms -/

/-- ORACLE: spectral-theory/NicolasCriterion.v : prodR. -/
noncomputable def prodR (l : List ℝ) : ℝ := l.foldr (· * ·) 1

theorem prodR_eq_prod (l : List ℝ) : prodR l = l.prod := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.prod_cons, ← ih]; rfl

/-- ORACLE: spectral-theory/NicolasCriterion.v : prodR_cons. -/
theorem prodR_cons (x : ℝ) (l : List ℝ) : prodR (x :: l) = x * prodR l := rfl

/-- ORACLE: spectral-theory/NicolasCriterion.v : primes_ge2. -/
theorem primes_ge2 (ps : List ℕ) (H : ∀ q ∈ ps, q.Prime) : ∀ q ∈ ps, 2 ≤ q :=
  fun q hq => (H q hq).two_le

/-- ORACLE: spectral-theory/NicolasCriterion.v : one_lt_INR_ge2. -/
theorem one_lt_INR_ge2 (p : ℕ) (hp : 2 ≤ p) : (1 : ℝ) < p := by exact_mod_cast hp

/-- ORACLE: spectral-theory/NicolasCriterion.v : INR_prodl. -/
theorem INR_prodl (l : List ℕ) : ((prodl l : ℕ) : ℝ) = prodR (l.map fun n : ℕ => (n : ℝ)) := by
  induction l with
  | nil => simp [prodl, prodR]
  | cons x l ih => rw [prodl_cons, Nat.cast_mul, ih, List.map_cons, prodR_cons]

/-- ORACLE: spectral-theory/NicolasCriterion.v : INR_prodl_pred. -/
theorem INR_prodl_pred (ps : List ℕ) (H : ∀ p ∈ ps, 1 ≤ p) :
    ((prodl (ps.map fun p => p - 1) : ℕ) : ℝ) = prodR (ps.map fun p : ℕ => (p : ℝ) - 1) := by
  induction ps with
  | nil => simp [prodl, prodR]
  | cons p ps ih =>
    rw [List.map_cons, prodl_cons, Nat.cast_mul, Nat.cast_sub (H p List.mem_cons_self),
      ih fun q hq => H q (List.mem_cons_of_mem _ hq), List.map_cons, prodR_cons, Nat.cast_one]

/-- ORACLE: spectral-theory/NicolasCriterion.v : prodR_map_INR_pos. -/
theorem prodR_map_INR_pos (l : List ℕ) (H : ∀ p ∈ l, 1 ≤ p) :
    0 < prodR (l.map fun n : ℕ => (n : ℝ)) := by
  rw [← INR_prodl]; exact_mod_cast prodl_ge1 l H

/-- ORACLE: spectral-theory/NicolasCriterion.v : prodR_pred_pos. -/
theorem prodR_pred_pos (ps : List ℕ) (H : ∀ p ∈ ps, 2 ≤ p) :
    0 < prodR (ps.map fun p : ℕ => (p : ℝ) - 1) := by
  induction ps with
  | nil => simp [prodR]
  | cons p ps ih =>
    rw [List.map_cons, prodR_cons]
    have := one_lt_INR_ge2 p (H p List.mem_cons_self)
    exact mul_pos (by linarith) (ih fun q hq => H q (List.mem_cons_of_mem _ hq))

/-- ORACLE: spectral-theory/NicolasCriterion.v : prodR_pred_div. -/
theorem prodR_pred_div (ps : List ℕ) (H : ∀ p ∈ ps, 2 ≤ p) :
    prodR (ps.map fun p : ℕ => (p : ℝ) - 1) / prodR (ps.map fun n : ℕ => (n : ℝ))
      = prodR (ps.map fun p : ℕ => 1 - ((p : ℝ))⁻¹) := by
  induction ps with
  | nil => simp [prodR]
  | cons p ps ih =>
    have Hps : ∀ q ∈ ps, 2 ≤ q := fun q hq => H q (List.mem_cons_of_mem _ hq)
    have hp : (p : ℝ) ≠ 0 := by have := one_lt_INR_ge2 p (H p List.mem_cons_self); positivity
    have hd : prodR (ps.map fun n : ℕ => (n : ℝ)) ≠ 0 :=
      (prodR_map_INR_pos ps fun q hq => (Hps q hq).trans' (by norm_num)).ne'
    simp only [List.map_cons, prodR_cons]
    rw [← ih Hps]
    field_simp

/-- ORACLE: spectral-theory/NicolasCriterion.v : reduced_residue_density.
`φ(N)/N = Π (1 − 1/p)` for `N` a product of distinct primes. -/
theorem reduced_residue_density (ps : List ℕ) (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, p.Prime) :
    (phi (prodl ps) : ℝ) / (prodl ps : ℝ) = prodR (ps.map fun p : ℕ => 1 - ((p : ℝ))⁻¹) := by
  rw [phi_prod_primes ps hnd hpr, INR_prodl_pred ps (primes_ge1 ps hpr), INR_prodl]
  exact prodR_pred_div ps (primes_ge2 ps hpr)

/-- ORACLE: spectral-theory/NicolasCriterion.v : prodR_ratio_div. -/
theorem prodR_ratio_div (ps : List ℕ) (H : ∀ p ∈ ps, 2 ≤ p) :
    prodR (ps.map fun n : ℕ => (n : ℝ)) / prodR (ps.map fun p : ℕ => (p : ℝ) - 1)
      = prodR (ps.map fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1)) := by
  induction ps with
  | nil => simp [prodR]
  | cons p ps ih =>
    have Hps : ∀ q ∈ ps, 2 ≤ q := fun q hq => H q (List.mem_cons_of_mem _ hq)
    have hp : (p : ℝ) - 1 ≠ 0 := by
      have := one_lt_INR_ge2 p (H p List.mem_cons_self); intro h; linarith
    have hd := (prodR_pred_pos ps Hps).ne'
    simp only [List.map_cons, prodR_cons]
    rw [← ih Hps]
    field_simp

/-- ORACLE: spectral-theory/NicolasCriterion.v : primorial_over_phi.
`N/φ(N) = Π p/(p − 1)` for `N` a product of distinct primes. -/
theorem primorial_over_phi (ps : List ℕ) (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, p.Prime) :
    (prodl ps : ℝ) / (phi (prodl ps) : ℝ)
      = prodR (ps.map fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1)) := by
  rw [phi_prod_primes ps hnd hpr, INR_prodl_pred ps (primes_ge1 ps hpr), INR_prodl]
  exact prodR_ratio_div ps (primes_ge2 ps hpr)

/-! ## 5. The concrete primorial -/

/-- ORACLE: spectral-theory/NicolasCriterion.v : prodl_app. -/
theorem prodl_app (l1 l2 : List ℕ) : prodl (l1 ++ l2) = prodl l1 * prodl l2 := by
  simp [prodl_eq_prod, List.prod_append]

/-- ORACLE: spectral-theory/NicolasCriterion.v : primorial_eq_prodl. -/
theorem primorial_eq_prodl (k : ℕ) : primorialN k = prodl (primorial_primes k) := by
  rw [prodl_eq_prod, PrimorialSpectralTheory.primorial_eq_list_prod]

/-- ORACLE: spectral-theory/NicolasCriterion.v : phi_primorial_val_3. (Kernel `decide`.) -/
theorem phi_primorial_val_3 :
    phi (primorialN 3) = prodl ((primorial_primes 3).map fun p => p - 1) := by decide +kernel

/-- ORACLE: spectral-theory/NicolasCriterion.v : phi_primorial_val_4. (Kernel `decide`.) -/
theorem phi_primorial_val_4 :
    phi (primorialN 4) = prodl ((primorial_primes 4).map fun p => p - 1) := by decide +kernel

/-- ORACLE: spectral-theory/NicolasCriterion.v : primorial_over_phi_val_4. (Kernel `decide`.) -/
theorem primorial_over_phi_val_4 : primorialN 4 = 2310 ∧ phi (primorialN 4) = 480 := by
  decide +kernel

/-- The distinct primes of the primorial: `primorial_primes k` is duplicate-free and prime, so
the general identities apply to `primorial k`. -/
theorem primorial_primes_nodup (k : ℕ) : (primorial_primes k).Nodup := by
  rw [primorial_primes]
  refine List.Nodup.map (fun a b h => ?_) List.nodup_range
  rw [PrimorialSpectralTheory.kth_prime_eq_nth, PrimorialSpectralTheory.kth_prime_eq_nth] at h
  exact Nat.nth_injective Nat.infinite_setOf_prime h

theorem primorial_primes_prime (k : ℕ) : ∀ p ∈ primorial_primes k, p.Prime := by
  intro p hp
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
  exact PrimorialSpectralTheory.kth_prime_natPrime i

/-- `N_k/φ(N_k) = Π_{i ≤ k} p_i/(p_i − 1)` for the primorial itself. -/
theorem primorial_over_phi_primorial (k : ℕ) :
    (primorialN k : ℝ) / (phi (primorialN k) : ℝ)
      = prodR ((primorial_primes k).map fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1)) := by
  rw [primorial_eq_prodl]
  exact primorial_over_phi _ (primorial_primes_nodup k) (primorial_primes_prime k)

/-! ## D. The Nicolas criterion, stated (not proved) -/

/-- ORACLE (definition): spectral-theory/NicolasCriterion.v : Nicolas_holds.
`N_k/φ(N_k) > e^γ log log N_k` (`N_k = primorial k`, the product of the first `k+1` primes). -/
def Nicolas_holds (k : ℕ) : Prop :=
  (primorialN k : ℝ) / (phi (primorialN k) : ℝ) > egamma * Real.log (Real.log (primorialN k))

/-- The literal Rocq form, with Rocq's `ln` (`CoqReals.ln`, `0` on `(−∞, 0]`). -/
def Nicolas_holds_coq (k : ℕ) : Prop :=
  (primorialN k : ℝ) / (phi (primorialN k) : ℝ) > egamma * CoqReals.ln (CoqReals.ln (primorialN k))

theorem Nicolas_holds_coq_iff (k : ℕ) : Nicolas_holds_coq k ↔ Nicolas_holds k := by
  have h2 : (2 : ℝ) ≤ primorialN k := by exact_mod_cast PrimorialSpectralTheory.primorial_ge_two k
  have hl : 0 < Real.log (primorialN k) := Real.log_pos (by linarith)
  rw [Nicolas_holds_coq, Nicolas_holds, CoqReals.ln_of_pos (x := (primorialN k : ℝ)) (by linarith),
    CoqReals.ln_of_pos hl]

set_option linter.dupNamespace false in
/-- ORACLE (definition): spectral-theory/NicolasCriterion.v : NicolasCriterion. -/
def NicolasCriterion : Prop := ∀ k, 1 ≤ k → Nicolas_holds k

/-- ORACLE (definition): spectral-theory/NicolasCriterion.v : RH_XiC.
Every zero of `XiC` (`= TDLean.FE.xi`) has real part `1/2`. Stated, not proved. -/
def RH_XiC : Prop := ∀ z : ℂ, XiC z = 0 → z.re = 1 / 2

/-- ORACLE (definition): spectral-theory/NicolasCriterion.v : Nicolas_equiv_RH.
Nicolas' theorem (1983), stated only: `NicolasCriterion ↔ RH_XiC`. Not proved. -/
def Nicolas_equiv_RH : Prop := NicolasCriterion ↔ RH_XiC

/-! ## Beyond Rocq -/

/-- The excluded index `k = 0` (`N = 2`) holds trivially: `2/φ(2) = 2 > 0 > e^γ log log 2`. -/
theorem Nicolas_holds_zero : Nicolas_holds 0 := by
  have hp : primorialN 0 = 2 := rfl
  have hphi : phi 2 = 1 := by decide
  rw [Nicolas_holds, hp, hphi]
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have hneg : Real.log (Real.log 2) < 0 := Real.log_neg hl0 hl1
  have := mul_neg_of_pos_of_neg egamma_pos hneg
  simp only [Nat.cast_ofNat, Nat.cast_one, div_one, gt_iff_lt]
  linarith

/-- `NicolasCriterion` (Rocq's `k ≥ 1`) is the inequality for every primorial. -/
theorem NicolasCriterion_iff_all : NicolasCriterion ↔ ∀ k, Nicolas_holds k := by
  refine ⟨fun h k => ?_, fun h k _ => h k⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nicolas_holds_zero
  · exact h k hk

/-- The Nicolas inequality in mathlib's vocabulary: `Nat.totient`, `primorial (Nat.nth Prime k)`,
`exp eulerMascheroniConstant`. -/
theorem Nicolas_holds_iff_mathlib (k : ℕ) :
    Nicolas_holds k ↔
      Real.exp Real.eulerMascheroniConstant
          * Real.log (Real.log (_root_.primorial (Nat.nth Nat.Prime k)))
        < (_root_.primorial (Nat.nth Nat.Prime k) : ℝ)
          / (Nat.totient (_root_.primorial (Nat.nth Nat.Prime k)) : ℝ) := by
  rw [Nicolas_holds, PrimorialSpectralTheory.primorial_eq_mathlib,
    PrimorialSpectralTheory.kth_prime_eq_nth, phi_eq_totient, egamma_eq, gt_iff_lt]

/-- **`RH_XiC` is the repository's Riemann hypothesis** `TDLean.Zeta.RiemannHypothesis`.
Neither side is proved; this only identifies the two statements. -/
theorem RH_XiC_iff : RH_XiC ↔ TDLean.Zeta.RiemannHypothesis := by
  constructor
  · intro h s hs hs1 hz
    have hs0 : s ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hs; exact lt_irrefl _ hs
    refine h s ?_
    rw [RiemannXiEntire.XiC_eq_zero_iff hs0 hs1, TDLean.FE.completedZeta_eq_zero_iff hs hs1]
    exact hz
  · intro h z hz
    have hxi := hz
    have h0 : z ≠ 0 := fun h0 => by
      rw [h0, (RiemannXiEntire.XiC_zero_one).1] at hz; norm_num at hz
    have h1 : z ≠ 1 := fun h1 => by
      rw [h1, (RiemannXiEntire.XiC_zero_one).2] at hz; norm_num at hz
    have hstrip := RiemannXiEntire.XiC_zeros_in_strip hz
    rw [RiemannXiEntire.XiC_eq_zero_iff h0 h1] at hz
    rcases lt_or_eq_of_le hstrip.1 with hpos | hre
    · exact h z hpos h1 ((TDLean.FE.completedZeta_eq_zero_iff hpos h1).1 hz)
    · exfalso
      set w := 1 - z
      have hw : XiC w = 0 := by rw [← RiemannXiEntire.XiC_symmetric]; exact hxi
      have hwre : w.re = 1 := by simp [w, ← hre]
      have hw0 : w ≠ 0 := fun h' => by rw [h', Complex.zero_re] at hwre; norm_num at hwre
      have hw1 : w ≠ 1 := fun h' => h0 (by simpa [w] using h')
      rw [RiemannXiEntire.XiC_eq_zero_iff hw0 hw1,
        TDLean.FE.completedZeta_eq_zero_iff (by rw [hwre]; norm_num) hw1] at hw
      exact TDLean.Zeta.zetaCont_ne_zero_of_one_le_re (le_of_eq hwre.symm) hw1 hw

/-- Nicolas' theorem as stated in Rocq is `NicolasCriterion ↔ TDLean.Zeta.RiemannHypothesis`.
Not proved (neither side, nor the equivalence). -/
theorem Nicolas_equiv_RH_iff :
    Nicolas_equiv_RH ↔ (NicolasCriterion ↔ TDLean.Zeta.RiemannHypothesis) := by
  rw [Nicolas_equiv_RH, RH_XiC_iff]

end TDLean.Spectral.NicolasCriterion
