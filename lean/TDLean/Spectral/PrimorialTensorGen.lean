/-
  TDLean.Spectral.PrimorialTensorGen

  ORACLE: spectral-theory/PrimorialTensorGen.v

  WHAT IS PROVED. For coprime `m, n > 0`, on natural-number residues: the CRT map
  `crt x = (x mod m, x mod n)` carries multiplication mod `mn` to componentwise
  multiplication (`crt_hom`, for all `x, y`), is injective on `[0, mn)` (`crt_inj`), and maps
  the residue list `[0, mn)` to a permutation of the grid `[0, m) × [0, n)` (`crt_perm`), so
  grid sums reindex to residue sums (`sumf_reindex_crt`). With `HopfGroupTensor`'s
  `gconv_prod_tensor` this is `primorial_tensor_factorization_gen`. All fourteen Rocq results
  are ported (including the list lemmas `sumf_perm`, `nodup_map_local`, `modmod_l/_r`,
  `crt_incl`, `len_emn`, `len_eAB`, `nodup_map_crt`).

  MATHLIB IDENTIFICATION.
  * Rocq's `rel_prime (Z.of_nat m) (Z.of_nat n)` is `Nat.Coprime m n`
    (`Nat.isCoprime_iff_coprime`), the hypothesis used here.
  * `crt` is mathlib's CRT: `crtMulEquiv h : ZMod (m n) ≃* ZMod m × ZMod n` (the
    multiplicative part of `ZMod.chineseRemainder`, via `ProfiniteCRT.crtRingEquiv`), and
    `crt_eq_crtMulEquiv` says it agrees with `crt` on every residue. `crt_inj` is
    `Nat.modEq_and_modEq_iff_modEq_mul`; `sumf_perm` is `List.Perm.sum_eq`.
  * The monoid-algebra isomorphism `ℤ[M_{mn}] ≃+* ℤ[M_m × M_n]` is
    `MonoidAlgebra.mapDomainRingEquiv ℤ (crtMulEquiv h)` (`monoidAlgebraCRT`); the second
    factorization step is `HopfGroupTensor.monoidAlgebra_prod_mul_eq_tconv`.
  * The `k`-fold version (all primes of a primorial at once) is
    `TDLean.MonoidAlgebra.primorialMonoidEquiv` (its squarefreeness correction:
    `TDLean.MonoidAlgebra.PrimorialLimit`).

  FINDINGS. All fourteen true. `crt_hom`, `modmod_l/_r` hold for all `m, n` (no positivity or
  coprimality); coprimality is used only by `crt_inj` (hence `crt_perm`, the reindexing).
  As noted in `HopfGroupTensor`, `tconv` acts on curried functions, not on a tensor product,
  so "`ℤ[M_m] ⊗ ℤ[M_n]`" in the Rocq header is the intertwining identity, not an algebra
  isomorphism constructed in Rocq. Lean: `[propext, Classical.choice, Quot.sound]` or fewer.
-/
import TDLean.Spectral.ProfiniteCRT
import TDLean.Spectral.HopfGroupTensor
import TDLean.MonoidAlgebra.PrimorialLimit
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.Nat.ModEq

namespace TDLean.Spectral.PrimorialTensorGen

open TDLean.Spectral.HopfGroupTensor

/-- ORACLE: spectral-theory/PrimorialTensorGen.v : sumf_perm. -/
theorem sumf_perm {A : Type*} (l l' : List A) (F : A → ℤ) (h : l.Perm l') :
    sumf l F = sumf l' F := by
  rw [sumf_eq, sumf_eq]; exact (h.map F).sum_eq

/-- ORACLE: spectral-theory/PrimorialTensorGen.v : nodup_map_local. -/
theorem nodup_map_local {A B : Type*} (f : A → B) (l : List A)
    (hinj : ∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup :=
  hnd.map_on fun x hx y hy => hinj x y hx hy

section GenCRT

variable (m n : ℕ)

/-- Rocq `opm`: multiplication mod `m`. -/
def opm (x y : ℕ) : ℕ := x * y % m
/-- Rocq `opn`. -/
def opn (x y : ℕ) : ℕ := x * y % n
/-- Rocq `opmn`. -/
def opmn (x y : ℕ) : ℕ := x * y % (m * n)
/-- Rocq `crt`. -/
def crt (x : ℕ) : ℕ × ℕ := (x % m, x % n)
/-- Rocq `cop`: componentwise. -/
def cop (p q : ℕ × ℕ) : ℕ × ℕ := (opm m p.1 q.1, opn n p.2 q.2)
/-- Rocq `em = seq 0 m`. -/
def em : List ℕ := List.range m
/-- Rocq `en`. -/
def en : List ℕ := List.range n
/-- Rocq `emn`. -/
def emn : List ℕ := List.range (m * n)
/-- Rocq `eAB = list_prod em en`. -/
def eAB : List (ℕ × ℕ) := em m ×ˢ en n

/-- ORACLE: spectral-theory/PrimorialTensorGen.v : modmod_l. (No hypotheses needed.) -/
theorem modmod_l (a : ℕ) : a % (m * n) % m = a % m := Nat.mod_mul_right_mod a m n

/-- ORACLE: spectral-theory/PrimorialTensorGen.v : modmod_r. (No hypotheses needed.) -/
theorem modmod_r (a : ℕ) : a % (m * n) % n = a % n := Nat.mod_mul_left_mod a m n

/-- ORACLE: spectral-theory/PrimorialTensorGen.v : crt_hom. -/
theorem crt_hom (x y : ℕ) : crt m n (opmn m n x y) = cop m n (crt m n x) (crt m n y) := by
  simp only [crt, opmn, cop, opm, opn, modmod_l, modmod_r, Prod.mk.injEq]
  exact ⟨Nat.mul_mod x y m, Nat.mul_mod x y n⟩

/-- ORACLE: spectral-theory/PrimorialTensorGen.v : crt_inj. -/
theorem crt_inj (hcop : Nat.Coprime m n) (x y : ℕ) (hx : x < m * n) (hy : y < m * n)
    (h : crt m n x = crt m n y) : x = y := by
  simp only [crt, Prod.mk.injEq] at h
  exact ((Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h.1, h.2⟩).eq_of_lt_of_lt hx hy

/-- ORACLE: spectral-theory/PrimorialTensorGen.v : crt_incl. -/
theorem crt_incl (hm : 0 < m) (hn : 0 < n) : (emn m n).map (crt m n) ⊆ eAB m n := by
  intro p hp
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
  simp [eAB, em, en, crt, Nat.mod_lt _ hm, Nat.mod_lt _ hn]

/-- ORACLE: spectral-theory/PrimorialTensorGen.v : len_emn. -/
theorem len_emn : (emn m n).length = m * n := List.length_range

/-- ORACLE: spectral-theory/PrimorialTensorGen.v : len_eAB. -/
theorem len_eAB : (eAB m n).length = m * n := by simp [eAB, em, en, List.length_product]

/-- ORACLE: spectral-theory/PrimorialTensorGen.v : nodup_map_crt. -/
theorem nodup_map_crt (hcop : Nat.Coprime m n) : ((emn m n).map (crt m n)).Nodup :=
  nodup_map_local _ _ (fun x y hx hy => crt_inj m n hcop x y (by simpa [emn] using hx)
    (by simpa [emn] using hy)) List.nodup_range

/-- ORACLE: spectral-theory/PrimorialTensorGen.v : crt_perm. -/
theorem crt_perm (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    ((emn m n).map (crt m n)).Perm (eAB m n) :=
  ((nodup_map_crt m n hcop).subperm (crt_incl m n hm hn)).perm_of_length_le
    (by rw [List.length_map, len_emn, len_eAB])

/-- ORACLE: spectral-theory/PrimorialTensorGen.v : sumf_reindex_crt. -/
theorem sumf_reindex_crt (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (G : ℕ × ℕ → ℤ) : sumf (eAB m n) G = sumf (emn m n) fun x => G (crt m n x) := by
  rw [← sumf_perm _ _ G (crt_perm m n hm hn hcop), sumf_map]

/-- ORACLE: spectral-theory/PrimorialTensorGen.v : crt_monoid_iso_gen. `M_{mn} ≅ M_m × M_n`:
homomorphism, injective on residues, bijective reindexing. -/
theorem crt_monoid_iso_gen (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    (∀ x y, crt m n (opmn m n x y) = cop m n (crt m n x) (crt m n y)) ∧
      (∀ x y, x < m * n → y < m * n → crt m n x = crt m n y → x = y) ∧
      ((emn m n).map (crt m n)).Perm (eAB m n) :=
  ⟨crt_hom m n, crt_inj m n hcop, crt_perm m n hm hn hcop⟩

/-- ORACLE: spectral-theory/PrimorialTensorGen.v : primorial_tensor_factorization_gen. The CRT
monoid isomorphism together with currying of the product convolution (`gconv_prod_tensor`). -/
theorem primorial_tensor_factorization_gen (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) :
    ((∀ x y, crt m n (opmn m n x y) = cop m n (crt m n x) (crt m n y)) ∧
      (∀ x y, x < m * n → y < m * n → crt m n x = crt m n y → x = y) ∧
      ((emn m n).map (crt m n)).Perm (eAB m n)) ∧
    ∀ (f f' : ℕ × ℕ → ℤ) (g h : ℕ),
      gconvGH Nat.beq Nat.beq (em m) (en n) (opm m) (opn n) f f' (g, h)
        = tconv Nat.beq Nat.beq (em m) (en n) (opm m) (opn n)
            (fun a b => f (a, b)) (fun a b => f' (a, b)) g h :=
  ⟨crt_monoid_iso_gen m n hm hn hcop, fun f f' g h => gconv_prod_tensor _ _ _ _ _ _ f f' g h⟩

/-! ## The bridge to mathlib's CRT and monoid algebras -/

/-- The CRT monoid isomorphism `M_{mn} ≃* M_m × M_n` (from `ZMod.chineseRemainder`). -/
noncomputable def crtMulEquiv {m n : ℕ} (h : Nat.Coprime m n) :
    ZMod (m * n) ≃* ZMod m × ZMod n :=
  (TDLean.Spectral.ProfiniteCRT.crtRingEquiv h).toMulEquiv

/-- Rocq's `crt` on residues is mathlib's CRT isomorphism. -/
theorem crt_eq_crtMulEquiv {m n : ℕ} (h : Nat.Coprime m n) (x : ℕ) :
    crtMulEquiv h (x : ZMod (m * n)) = (((crt m n x).1 : ZMod m), ((crt m n x).2 : ZMod n)) := by
  change ZMod.chineseRemainder h (x : ZMod (m * n)) = _
  rw [map_natCast]
  ext <;> simp [crt, ZMod.natCast_mod]

/-- The monoid algebras: `ℤ[M_{mn}] ≃+* ℤ[M_m × M_n]`. -/
noncomputable def monoidAlgebraCRT {m n : ℕ} (h : Nat.Coprime m n) :
    MonoidAlgebra ℤ (ZMod (m * n)) ≃+* MonoidAlgebra ℤ (ZMod m × ZMod n) :=
  MonoidAlgebra.mapDomainRingEquiv ℤ (crtMulEquiv h)

end GenCRT

end TDLean.Spectral.PrimorialTensorGen
