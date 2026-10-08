/-
  TDLean.Inference.Cost -- a SKETCH of a formal cost model for inference.

  NOT a cross-verification file: it has no Coq oracle, and it is deliberately NOT
  imported by TDLean.lean, so it does not enter the audited build. Compile it alone:

      lake env lean TDLean/Inference/Cost.lean

  Four layers, each a theorem rather than an analogy:

  1. COST MODEL.  `Costed α` pairs a value with a step count. Primitive multiply-adds
     cost 1. A program's cost is then a definitional fact, proved exactly.
  2. LOWER BOUND.  Algorithms as query trees over the input. Any query tree that
     computes a dot product with all-nonzero weights reads EVERY input coordinate on
     EVERY input. This is the direction certificate_cost.md says it does not have.
  3. NUMBER THEORY -> COST.  Exact integer inference in a residue number system:
     pairwise-coprime moduli whose product exceeds 2B recover any |y| <= B (CRT
     uniqueness). The number of moduli, i.e. the number of parallel channels, is
     the cost, and it is set by the magnitude bound B.
  4. PRECISION.  The certificate_cost.md lesson -- divide out a known positive factor
     instead of resolving it -- is, for softmax, the max-shift: the value is unchanged
     and every exponential is <= 1.
-/
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field

namespace TDLean.Inference

/-! ## 1. The cost model -/

/-- A value together with the number of primitive steps spent computing it. -/
structure Costed (α : Type) where
  val : α
  cost : ℕ

namespace Costed

instance : Monad Costed where
  pure a := ⟨a, 0⟩
  bind m f := ⟨(f m.val).val, m.cost + (f m.val).cost⟩

@[simp] theorem val_pure {α} (a : α) : (pure a : Costed α).val = a := rfl
@[simp] theorem cost_pure {α} (a : α) : (pure a : Costed α).cost = 0 := rfl
@[simp] theorem val_bind {α β} (m : Costed α) (f : α → Costed β) :
    (m >>= f).val = (f m.val).val := rfl
@[simp] theorem cost_bind {α β} (m : Costed α) (f : α → Costed β) :
    (m >>= f).cost = m.cost + (f m.val).cost := rfl

/-- Spend `c` steps. -/
def tick (c : ℕ) : Costed Unit := ⟨(), c⟩

@[simp] theorem cost_tick (c : ℕ) : (tick c).cost = c := rfl

end Costed

open Costed

/-- Dot product; one tick per multiply-add. -/
def dot : List ℤ → List ℤ → Costed ℤ
  | a :: as, b :: bs => do
      let r ← dot as bs
      tick 1
      pure (a * b + r)
  | _, _ => pure 0

/-- The specification the cost-annotated program must meet. -/
def dotSpec : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotSpec as bs
  | _, _ => 0

theorem dot_val (u v : List ℤ) : (dot u v).val = dotSpec u v := by
  induction u generalizing v with
  | nil => simp [dot, dotSpec]
  | cons a as ih => cases v <;> simp [dot, dotSpec, ih]

theorem dot_cost (u v : List ℤ) : (dot u v).cost = min u.length v.length := by
  induction u generalizing v with
  | nil => simp [dot]
  | cons a as ih =>
    cases v with
    | nil => simp [dot]
    | cons b bs => simp [dot, ih, Nat.succ_min_succ]

/-- Matrix-vector product, one row at a time. -/
def matVec : List (List ℤ) → List ℤ → Costed (List ℤ)
  | [], _ => pure []
  | r :: rs, x => do
      let y ← dot r x
      let ys ← matVec rs x
      pure (y :: ys)

/-- An `m × n` matrix times an `n`-vector costs exactly `m * n`. -/
theorem matVec_cost (A : List (List ℤ)) (x : List ℤ)
    (h : ∀ r ∈ A, r.length = x.length) :
    (matVec A x).cost = A.length * x.length := by
  induction A with
  | nil => simp [matVec]
  | cons r rs ih =>
    simp only [matVec, cost_bind, cost_pure, dot_cost, List.length_cons]
    rw [h r (by simp), Nat.min_self, ih (fun r' hr' => h r' (by simp [hr']))]
    ring

/-- A stack of linear layers (activations elided: they add a per-layer constant). -/
def forward : List (List (List ℤ)) → List ℤ → Costed (List ℤ)
  | [], x => pure x
  | W :: Ws, x => do
      let y ← matVec W x
      forward Ws y

/-! ## 2. A lower bound in the query model -/

/-- A deterministic algorithm that reads coordinates of an input `Fin n → ℤ`. -/
inductive QTree (n : ℕ) (β : Type)
  | leaf : β → QTree n β
  | query : Fin n → (ℤ → QTree n β) → QTree n β

namespace QTree

variable {n : ℕ} {β : Type}

def eval : QTree n β → (Fin n → ℤ) → β
  | leaf b, _ => b
  | query i k, x => eval (k (x i)) x

/-- The coordinates read on input `x`, in order. Its length is the cost on `x`. -/
def path : QTree n β → (Fin n → ℤ) → List (Fin n)
  | leaf _, _ => []
  | query i k, x => i :: path (k (x i)) x

/-- If `i` is never read on input `x`, changing `x i` cannot change the answer. -/
theorem eval_update_of_not_mem (t : QTree n β) (x : Fin n → ℤ) (i : Fin n) (v : ℤ)
    (hi : i ∉ t.path x) : t.eval (Function.update x i v) = t.eval x := by
  induction t with
  | leaf b => rfl
  | query j k ih =>
    simp only [path, List.mem_cons, not_or] at hi
    have hj : Function.update x i v j = x j :=
      Function.update_of_ne (Ne.symm hi.1) _ _
    simp only [eval, hj]
    exact ih _ hi.2

/-- Any query tree computing a function that is sensitive to every coordinate at `x`
    reads all `n` coordinates on `x`. -/
theorem path_length_ge (t : QTree n β) (f : (Fin n → ℤ) → β)
    (hcorrect : ∀ x, t.eval x = f x) (x : Fin n → ℤ)
    (hsens : ∀ i, ∃ v, f (Function.update x i v) ≠ f x) :
    n ≤ (t.path x).length := by
  have hall : ∀ i, i ∈ t.path x := by
    intro i
    by_contra hi
    obtain ⟨v, hv⟩ := hsens i
    exact hv (by rw [← hcorrect, ← hcorrect, eval_update_of_not_mem t x i v hi])
  calc n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ (t.path x).toFinset.card :=
        Finset.card_le_card (fun i _ => List.mem_toFinset.mpr (hall i))
    _ ≤ (t.path x).length := List.toFinset_card_le _

/-- So a dot product against all-nonzero weights needs `n` reads on every input:
    the `n` in `dot_cost` is optimal, not an artifact of the algorithm. -/
theorem dot_lower_bound (w : Fin n → ℤ) (hw : ∀ i, w i ≠ 0)
    (t : QTree n ℤ) (hcorrect : ∀ x, t.eval x = ∑ i, w i * x i) (x : Fin n → ℤ) :
    n ≤ (t.path x).length := by
  refine path_length_ge t _ hcorrect x (fun i => ⟨x i + 1, ?_⟩)
  intro h
  have key : ∑ j, w j * Function.update x i (x i + 1) j = (∑ j, w j * x j) + w i := by
    have : ∀ j, w j * Function.update x i (x i + 1) j
        = w j * x j + if j = i then w i else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji; simp; ring
      · simp [hji]
    simp [this, Finset.sum_add_distrib]
  rw [key] at h
  exact hw i (by linarith)

end QTree

/-! ## 3. Number theory -> cost: residue-number-system inference -/

/-- CRT uniqueness: residues modulo pairwise-coprime moduli whose product exceeds `2B`
    determine any integer of absolute value at most `B`. -/
theorem rns_determines {ι : Type} (s : Finset ι) (m : ι → ℤ)
    (hcop : (s : Set ι).Pairwise (Function.onFun IsCoprime m))
    (B a b : ℤ) (ha : |a| ≤ B) (hb : |b| ≤ B) (hprod : 2 * B < ∏ i ∈ s, m i)
    (hres : ∀ i ∈ s, a ≡ b [ZMOD m i]) : a = b := by
  have hdvd : (∏ i ∈ s, m i) ∣ a - b :=
    Finset.prod_dvd_of_coprime hcop (fun i hi => (hres i hi).symm.dvd)
  have hlt : |a - b| < ∏ i ∈ s, m i := by
    calc |a - b| ≤ |a| + |b| := abs_sub _ _
      _ ≤ 2 * B := by linarith
      _ < _ := hprod
  linarith [Int.eq_zero_of_abs_lt_dvd hdvd hlt]

/-! ## 4. Precision: the max-shift in softmax -/

/-- Shifting every logit by the same `c` leaves softmax unchanged. -/
theorem softmax_shift {ι : Type} (s : Finset ι) (x : ι → ℝ) (c : ℝ) (i : ι) :
    Real.exp (x i - c) / ∑ j ∈ s, Real.exp (x j - c)
      = Real.exp (x i) / ∑ j ∈ s, Real.exp (x j) := by
  simp only [Real.exp_sub, ← Finset.sum_div]
  rw [div_div_div_cancel_right₀ (Real.exp_pos c).ne']

/-- With `c` an upper bound on the logits, every shifted exponential is in `(0, 1]`:
    nothing large is ever subtracted from anything large. -/
theorem shifted_exp_le_one (x : ℝ) (c : ℝ) (h : x ≤ c) : Real.exp (x - c) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

end TDLean.Inference
