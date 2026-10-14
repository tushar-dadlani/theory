/-
  TDLean.Inference.TPP -- the triple product property (Cohn–Umans 2003).

  NOT a cross-verification file and NOT imported by TDLean.lean. Compile it alone.

  The group-theoretic route to fast matrix multiplication. Three indexed families
  `s : Fin n → G`, `t : Fin m → G`, `u : Fin p → G` in a finite group satisfy the TRIPLE
  PRODUCT PROPERTY when

      s i (s i')⁻¹ · t j (t j')⁻¹ · u k (u k')⁻¹ = 1   ⇒   i = i', j = j', k = k'.

  Then an `n×m` by `m×p` matrix product EMBEDS in one multiplication of the group algebra
  R[G] (`tpp_embedding`): encode `A` as `Σ A i j · (s i)⁻¹ t j`, `B` as
  `Σ B j k · (t j)⁻¹ u k`, multiply, and read `(A * B) i k` off the coefficient of
  `(s i)⁻¹ u k`. It holds over every ring, commutative or not, so it applies to blocks.

  What this file does NOT contain: the payoff. The speed-up comes from the Fourier
  transform on G splitting R[G] into blocks of sizes d₁, d₂, … (Wedderburn), which gives
  `(nmp)^(ω/3) ≤ Σ dᵢ^ω`. For abelian G every dᵢ = 1, so the right side is |G|, and
  `tpp_card_le_comm` (|G| ≥ n·m·p) then yields only ω ≤ 3 -- nothing gained. The gain
  needs non-abelian groups, where only the weaker `tpp_card_le` (|G| ≥ n·m) holds.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Group
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Group.TypeTags.Basic

namespace TDLean.Inference

open Finset

variable {G : Type*} [Group G] {n m p : ℕ}

/-- The triple product property, for indexed families (so it also forces each family to be
    injective). -/
def TPP (s : Fin n → G) (t : Fin m → G) (u : Fin p → G) : Prop :=
  ∀ i i' j j' k k',
    s i * (s i')⁻¹ * (t j * (t j')⁻¹) * (u k * (u k')⁻¹) = 1 → i = i' ∧ j = j' ∧ k = k'

/-! ## The checker -/

/-- Executable checker: plain list folds, so the kernel evaluates it directly. -/
def tppB [DecidableEq G] (s : Fin n → G) (t : Fin m → G) (u : Fin p → G) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun i' =>
  (List.finRange m).all fun j => (List.finRange m).all fun j' =>
  (List.finRange p).all fun k => (List.finRange p).all fun k' =>
    !decide (s i * (s i')⁻¹ * (t j * (t j')⁻¹) * (u k * (u k')⁻¹) = 1) ||
      decide (i = i' ∧ j = j' ∧ k = k')

theorem tppB_sound [DecidableEq G] (s : Fin n → G) (t : Fin m → G) (u : Fin p → G)
    (h : tppB s t u = true) : TPP s t u := by
  intro i i' j j' k k' he
  simp only [tppB, List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  exact (h i i' j j' k k').resolve_left (not_not.mpr he)

/-! ## The size bound: |G| ≥ n·m -/

/-- Under TPP (with `U` nonempty), `(i, j) ↦ (s i)⁻¹ t j` is injective. -/
theorem tpp_quot_injective {s : Fin n → G} {t : Fin m → G} {u : Fin p → G}
    (h : TPP s t u) (hp : 0 < p) :
    Function.Injective fun ij : Fin n × Fin m => (s ij.1)⁻¹ * t ij.2 := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ he
  simp only at he
  have k : Fin p := ⟨0, hp⟩
  -- (s i)⁻¹ t j = (s i')⁻¹ t j'  ⇒  s i' (s i)⁻¹ · t j (t j')⁻¹ · u k (u k)⁻¹ = 1
  have h1 : s i' * (s i)⁻¹ * (t j * (t j')⁻¹) * (u k * (u k)⁻¹) = 1 := by
    rw [inv_mul_eq_iff_eq_mul] at he
    rw [he]; group
  obtain ⟨hi, hj, -⟩ := h _ _ _ _ _ _ h1
  rw [hi, hj]

/-- So a TPP realisation of `⟨n, m, p⟩` needs a group of order at least `n·m` (and by
    symmetry `m·p`, `n·p`). This does NOT rule out a gain: it still allows |G| near
    `(nmp)^(2/3)`, i.e. ω = 2. -/
theorem tpp_card_le [Fintype G] {s : Fin n → G} {t : Fin m → G} {u : Fin p → G}
    (h : TPP s t u) (hp : 0 < p) : n * m ≤ Fintype.card G := by
  simpa using Fintype.card_le_of_injective _ (tpp_quot_injective h hp)

/-- **The abelian barrier.** In an abelian group, `(i, j, k) ↦ s i · t j · u k` is
    injective under TPP, so |G| ≥ n·m·p. With every Fourier block 1×1, the Cohn–Umans
    inequality `(nmp)^(ω/3) ≤ |G|` then gives only ω ≤ 3. -/
theorem tpp_card_le_comm {H : Type*} [CommGroup H] [Fintype H]
    {s : Fin n → H} {t : Fin m → H} {u : Fin p → H} (h : TPP s t u) :
    n * m * p ≤ Fintype.card H := by
  have hinj : Function.Injective fun x : Fin n × Fin m × Fin p => s x.1 * t x.2.1 * u x.2.2 := by
    rintro ⟨i, j, k⟩ ⟨i', j', k'⟩ he
    simp only at he
    have h1 : s i * (s i')⁻¹ * (t j * (t j')⁻¹) * (u k * (u k')⁻¹) = 1 := by
      have : s i * (s i')⁻¹ * (t j * (t j')⁻¹) * (u k * (u k')⁻¹)
          = (s i * t j * u k) * (s i' * t j' * u k')⁻¹ := by
        simp only [mul_inv_rev]; ac_rfl
      rw [this, he, mul_inv_cancel]
    obtain ⟨hi, hj, hk⟩ := h _ _ _ _ _ _ h1
    rw [hi, hj, hk]
  simpa [mul_assoc] using Fintype.card_le_of_injective _ hinj

/-! ## The embedding theorem -/

/-- The group algebra R[G], as functions `G → R` with convolution. -/
def conv {R : Type*} [Ring R] [Fintype G] (f g : G → R) (x : G) : R :=
  ∑ y, f y * g (y⁻¹ * x)

/-- Encode `A` as `Σ A i j · (s i)⁻¹ t j`. -/
def embA {R : Type*} [Ring R] [DecidableEq G] (s : Fin n → G) (t : Fin m → G)
    (A : Matrix (Fin n) (Fin m) R) (x : G) : R :=
  ∑ i, ∑ j, if (s i)⁻¹ * t j = x then A i j else 0

/-- Encode `B` as `Σ B j k · (t j)⁻¹ u k`. -/
def embB {R : Type*} [Ring R] [DecidableEq G] (t : Fin m → G) (u : Fin p → G)
    (B : Matrix (Fin m) (Fin p) R) (x : G) : R :=
  ∑ j, ∑ k, if (t j)⁻¹ * u k = x then B j k else 0

/-- The one place TPP is used: a term of the product lands on `(s i)⁻¹ u k` exactly when
    its indices match. -/
theorem tpp_match {s : Fin n → G} {t : Fin m → G} {u : Fin p → G} (h : TPP s t u)
    (i i' : Fin n) (j j' : Fin m) (k k' : Fin p) :
    (t j')⁻¹ * u k' = ((s i')⁻¹ * t j)⁻¹ * ((s i)⁻¹ * u k) ↔
      k' = k ∧ j' = j ∧ i' = i := by
  constructor
  · intro he
    rw [inv_mul_eq_iff_eq_mul] at he
    have h1 : s i * (s i')⁻¹ * (t j * (t j')⁻¹) * (u k' * (u k)⁻¹) = 1 := by
      rw [he]; group
    obtain ⟨hi, hj, hk⟩ := h _ _ _ _ _ _ h1
    exact ⟨hk, hj.symm, hi.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    group

/-- **Cohn–Umans embedding.** Under TPP, the `(i, k)` entry of `A * B` is the coefficient
    of `(s i)⁻¹ u k` in the group-algebra product of the encodings -- over any ring. -/
theorem tpp_embedding {R : Type*} [Ring R] [Fintype G] [DecidableEq G]
    {s : Fin n → G} {t : Fin m → G} {u : Fin p → G} (h : TPP s t u)
    (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin p) R) (i : Fin n) (k : Fin p) :
    conv (embA s t A) (embB t u B) ((s i)⁻¹ * u k) = (A * B) i k := by
  -- Collapse the convolution's sum over G against the encoding of A.
  have hA : conv (embA s t A) (embB t u B) ((s i)⁻¹ * u k)
      = ∑ i', ∑ j, A i' j * embB t u B (((s i')⁻¹ * t j)⁻¹ * ((s i)⁻¹ * u k)) := by
    simp only [conv, embA, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  rw [hA]
  simp only [embB, tpp_match h, Finset.mul_sum, mul_ite, mul_zero, ite_and]
  simp [Finset.sum_ite_eq', Matrix.mul_apply]

/-! ## Examples -/

/-- The standard abelian realisation of `⟨2, 2, 2⟩` in `(ℤ/2)³`: one coordinate axis per
    family. TPP holds, and it meets `tpp_card_le_comm` with equality: |G| = 8 = 2·2·2.
    Abelian groups can do no better, so this is the baseline any search has to beat. -/
abbrev G8 := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)

def axisS : Fin 2 → G8 := fun i => Multiplicative.ofAdd ((i.val : ZMod 2), 0, 0)
def axisT : Fin 2 → G8 := fun j => Multiplicative.ofAdd (0, (j.val : ZMod 2), 0)
def axisU : Fin 2 → G8 := fun k => Multiplicative.ofAdd (0, 0, (k.val : ZMod 2))

theorem axis_tpp : TPP axisS axisT axisU := tppB_sound _ _ _ (by decide +kernel)

/-- The checker rejects: putting two families on the same axis breaks TPP. -/
theorem shared_axis_rejected : tppB axisS axisS axisU = false := by decide +kernel

end TDLean.Inference
