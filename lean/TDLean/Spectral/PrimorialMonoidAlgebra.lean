/-
  TDLean.Spectral.PrimorialMonoidAlgebra

  ORACLE: spectral-theory/PrimorialMonoidAlgebra.v

  WHAT IS PROVED. The second primorial `6 = 2 · 3`, on natural-number residues, by finite
  verification (`decide`, kernel-checked; Rocq used `vm_compute`): the CRT map
  `crt x = (x mod 2, x mod 3)` is multiplicative from `M₆` to `M₂ × M₃` on residues
  (`crt_hom`), with inverse `crt_inv (a, b) = (3a + 4b) mod 6` on both sides (`crt_inv_crt`,
  `crt_crt_inv`); the product convolution on `M₂ × M₃` is the curried `tconv`
  (`product_algebra_tensor`, from `HopfGroupTensor.gconv_prod_tensor`); `M₆`'s convolution,
  transported along `crt_inv`, is `M₂ × M₃`'s (`gconv6_eq_gconvGH`) and hence the `tconv`
  (`gconv6_tensor`); `primorial_primes 1 = [2, 3]` (`primorial_6`). All sixteen Rocq results,
  including the boolean `*_check` lemmas.

  MATHLIB IDENTIFICATION. This file is the instance `m = 2, n = 3` of `PrimorialTensorGen`
  (`op2 = PrimorialTensorGen.opm 2`, `crt = PrimorialTensorGen.crt 2 3`, …, all `rfl`);
  `crt_monoid_iso_via_gen` re-derives the CRT part from `crt_monoid_iso_gen` without case
  checking. `crt_eq_mathlib`: on residues, `crt` is `ZMod.chineseRemainder` for
  `ZMod 6 ≃* ZMod 2 × ZMod 3` (`PrimorialTensorGen.crtMulEquiv`); the monoid-algebra
  isomorphism is `PrimorialTensorGen.monoidAlgebraCRT`.

  FINDINGS. All sixteen true (finite checks). As in `HopfGroupTensor`, "`ℤ[M₂] ⊗ ℤ[M₃]`" is
  the curried convolution `tconv`, not a tensor product built in Rocq. `primorial_6` is an
  `Example` restating `PrimorialSpectralTheory.primorial_primes_1`. Lean: the `*_check`
  lemmas use no axioms, the headlines `[propext, Quot.sound]`, the mathlib bridges the standard
  three.
-/
import TDLean.Spectral.PrimorialTensorGen
import TDLean.Spectral.HopfGroupAlgebraGen
import TDLean.Spectral.PrimorialSpectralTheory

namespace TDLean.Spectral.PrimorialMonoidAlgebra

open TDLean.Spectral.HopfGroupTensor

/-- Rocq `op2`. -/
def op2 (x y : ℕ) : ℕ := x * y % 2
/-- Rocq `op3`. -/
def op3 (x y : ℕ) : ℕ := x * y % 3
/-- Rocq `op6`. -/
def op6 (x y : ℕ) : ℕ := x * y % 6
/-- Rocq `crt`. -/
def crt (x : ℕ) : ℕ × ℕ := (x % 2, x % 3)
/-- Rocq `crt_inv` (Bézout: `3 ≡ 1 mod 2`, `4 ≡ 1 mod 3`). -/
def crt_inv (p : ℕ × ℕ) : ℕ := (3 * p.1 + 4 * p.2) % 6
/-- Rocq `cop`. -/
def cop (p q : ℕ × ℕ) : ℕ × ℕ := (op2 p.1 q.1, op3 p.2 q.2)
/-- Rocq `e2 = seq 0 2`. -/
def e2 : List ℕ := List.range 2
/-- Rocq `e3`. -/
def e3 : List ℕ := List.range 3
/-- Rocq `e6`. -/
def e6 : List ℕ := List.range 6
/-- Rocq `eAB = list_prod e2 e3`. -/
def eAB : List (ℕ × ℕ) := e2 ×ˢ e3
/-- Rocq `pair_eqb`. -/
def pair_eqb (p q : ℕ × ℕ) : Bool := Nat.beq p.1 q.1 && Nat.beq p.2 q.2

/-- The file is the instance `m = 2, n = 3` of `PrimorialTensorGen`. -/
theorem instance_of_gen :
    op2 = PrimorialTensorGen.opm 2 ∧ op3 = PrimorialTensorGen.opn 3 ∧
      op6 = PrimorialTensorGen.opmn 2 3 ∧ crt = PrimorialTensorGen.crt 2 3 ∧
      cop = PrimorialTensorGen.cop 2 3 ∧ e6 = PrimorialTensorGen.emn 2 3 ∧
      eAB = PrimorialTensorGen.eAB 2 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ORACLE: spectral-theory/PrimorialMonoidAlgebra.v : pair_eqb_true. -/
theorem pair_eqb_true (p q : ℕ × ℕ) (h : pair_eqb p q = true) : p = q := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  simp only [pair_eqb, Bool.and_eq_true] at h
  rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]

/-- ORACLE: spectral-theory/PrimorialMonoidAlgebra.v : crt_hom_check. -/
theorem crt_hom_check :
    e6.all (fun x => e6.all fun y => pair_eqb (crt (op6 x y)) (cop (crt x) (crt y))) = true := by
  decide

/-- ORACLE: spectral-theory/PrimorialMonoidAlgebra.v : crt_hom. -/
theorem crt_hom (x y : ℕ) (hx : x ∈ e6) (hy : y ∈ e6) : crt (op6 x y) = cop (crt x) (crt y) := by
  have := crt_hom_check
  simp only [List.all_eq_true] at this
  exact pair_eqb_true _ _ (this x hx y hy)

/-- ORACLE: spectral-theory/PrimorialMonoidAlgebra.v : crt_inv_crt_check. -/
theorem crt_inv_crt_check : e6.all (fun x => Nat.beq (crt_inv (crt x)) x) = true := by decide

/-- ORACLE: spectral-theory/PrimorialMonoidAlgebra.v : crt_inv_crt. -/
theorem crt_inv_crt (x : ℕ) (hx : x ∈ e6) : crt_inv (crt x) = x := by
  have := crt_inv_crt_check
  simp only [List.all_eq_true] at this
  simpa using this x hx

/-- ORACLE: spectral-theory/PrimorialMonoidAlgebra.v : crt_crt_inv_check. -/
theorem crt_crt_inv_check : eAB.all (fun p => pair_eqb (crt (crt_inv p)) p) = true := by decide

/-- ORACLE: spectral-theory/PrimorialMonoidAlgebra.v : crt_crt_inv. -/
theorem crt_crt_inv (p : ℕ × ℕ) (hp : p ∈ eAB) : crt (crt_inv p) = p := by
  have := crt_crt_inv_check
  simp only [List.all_eq_true] at this
  exact pair_eqb_true _ _ (this p hp)

/-- ORACLE: spectral-theory/PrimorialMonoidAlgebra.v : crt_monoid_iso. -/
theorem crt_monoid_iso :
    (∀ x y, x ∈ e6 → y ∈ e6 → crt (op6 x y) = cop (crt x) (crt y)) ∧
      (∀ x, x ∈ e6 → crt_inv (crt x) = x) ∧ (∀ p, p ∈ eAB → crt (crt_inv p) = p) :=
  ⟨crt_hom, crt_inv_crt, crt_crt_inv⟩

/-- The CRT part again, from the general coprime theorem (no case check). -/
theorem crt_monoid_iso_via_gen :
    (∀ x y, crt (op6 x y) = cop (crt x) (crt y)) ∧
      (∀ x y, x < 6 → y < 6 → crt x = crt y → x = y) ∧ (e6.map crt).Perm eAB :=
  PrimorialTensorGen.crt_monoid_iso_gen 2 3 (by norm_num) (by norm_num) (by norm_num)

/-- On residues, `crt` is mathlib's CRT isomorphism `ZMod 6 ≃* ZMod 2 × ZMod 3`. -/
theorem crt_eq_mathlib (x : ℕ) :
    PrimorialTensorGen.crtMulEquiv (m := 2) (n := 3) (by norm_num) (x : ZMod (2 * 3)) =
      (((crt x).1 : ZMod 2), ((crt x).2 : ZMod 3)) :=
  PrimorialTensorGen.crt_eq_crtMulEquiv _ x

/-- ORACLE: spectral-theory/PrimorialMonoidAlgebra.v : product_algebra_tensor. -/
theorem product_algebra_tensor (f f' : ℕ × ℕ → ℤ) (g h : ℕ) :
    gconvGH Nat.beq Nat.beq e2 e3 op2 op3 f f' (g, h)
      = tconv Nat.beq Nat.beq e2 e3 op2 op3 (fun a b => f (a, b)) (fun a b => f' (a, b)) g h :=
  gconv_prod_tensor _ _ _ _ _ _ f f' g h

/-- ORACLE: spectral-theory/PrimorialMonoidAlgebra.v : primorial_tensor_factorization. -/
theorem primorial_tensor_factorization :
    ((∀ x y, x ∈ e6 → y ∈ e6 → crt (op6 x y) = cop (crt x) (crt y)) ∧
      (∀ x, x ∈ e6 → crt_inv (crt x) = x) ∧ (∀ p, p ∈ eAB → crt (crt_inv p) = p)) ∧
    ∀ (f f' : ℕ × ℕ → ℤ) (g h : ℕ),
      gconvGH Nat.beq Nat.beq e2 e3 op2 op3 f f' (g, h)
        = tconv Nat.beq Nat.beq e2 e3 op2 op3 (fun a b => f (a, b)) (fun a b => f' (a, b)) g h :=
  ⟨crt_monoid_iso, product_algebra_tensor⟩

/-- ORACLE: spectral-theory/PrimorialMonoidAlgebra.v : primorial_6. -/
theorem primorial_6 : PrimorialSpectralTheory.primorial_primes 1 = [2, 3] :=
  PrimorialSpectralTheory.primorial_primes_1

/-- Rocq `gconv6`: the convolution of `M₆`. -/
def gconv6 (a b : ℕ → ℤ) (r : ℕ) : ℤ :=
  sumf e6 fun x => sumf e6 fun y => if Nat.beq (op6 x y) r then a x * b y else 0

/-- ORACLE: spectral-theory/PrimorialMonoidAlgebra.v : reindex6. -/
theorem reindex6 (F : ℕ → ℤ) : sumf e6 F = sumf eAB fun p => F (crt_inv p) := by
  simp [sumf, e6, eAB, e2, e3, crt_inv, List.range_succ]
  ring

/-- ORACLE: spectral-theory/PrimorialMonoidAlgebra.v : cond_eq_check. -/
theorem cond_eq_check :
    eAB.all (fun p => eAB.all fun q => eAB.all fun r =>
      (Nat.beq (op6 (crt_inv p) (crt_inv q)) (crt_inv r)) == (pair_eqb (cop p q) r)) = true := by
  decide

/-- ORACLE: spectral-theory/PrimorialMonoidAlgebra.v : cond_eq. -/
theorem cond_eq (p q r : ℕ × ℕ) (hp : p ∈ eAB) (hq : q ∈ eAB) (hr : r ∈ eAB) :
    Nat.beq (op6 (crt_inv p) (crt_inv q)) (crt_inv r) = pair_eqb (cop p q) r := by
  have := cond_eq_check
  simp only [List.all_eq_true, beq_iff_eq] at this
  exact this p hp q hq r hr

/-- ORACLE: spectral-theory/PrimorialMonoidAlgebra.v : gconv6_eq_gconvGH. -/
theorem gconv6_eq_gconvGH (a b : ℕ → ℤ) (r : ℕ × ℕ) (hr : r ∈ eAB) :
    gconv6 a b (crt_inv r) = gconvGH Nat.beq Nat.beq e2 e3 op2 op3
      (fun p => a (crt_inv p)) (fun p => b (crt_inv p)) r := by
  unfold gconv6 gconvGH
  rw [reindex6]
  refine sumf_ext _ _ _ fun p hp => ?_
  rw [reindex6]
  refine sumf_ext _ _ _ fun q hq => ?_
  have : ABeq Nat.beq Nat.beq (opAB op2 op3 p q) r = pair_eqb (cop p q) r := rfl
  rw [this, ← cond_eq p q r hp hq hr]

/-- ORACLE: spectral-theory/PrimorialMonoidAlgebra.v : gconv6_tensor. `M₆`'s convolution,
transported along `crt_inv`, is the curried tensor convolution. -/
theorem gconv6_tensor (a b : ℕ → ℤ) (g h : ℕ) (hgh : (g, h) ∈ eAB) :
    gconv6 a b (crt_inv (g, h)) = tconv Nat.beq Nat.beq e2 e3 op2 op3
      (fun i j => a (crt_inv (i, j))) (fun i j => b (crt_inv (i, j))) g h := by
  rw [gconv6_eq_gconvGH a b (g, h) hgh]
  exact gconv_prod_tensor _ _ _ _ _ _ _ _ g h

end TDLean.Spectral.PrimorialMonoidAlgebra
