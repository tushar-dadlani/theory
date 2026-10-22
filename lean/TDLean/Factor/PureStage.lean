/-
  TDLean.Factor.PureStage -- **stages, the colimit, truncation, the squarefree tower, the
  primorial ladder and the projective limit, with no axioms at all** (the axiom-free counterpart
  of wave 1's `Stage`/`colimLift`/`restrict`/`SqStage`/`primorial`/`ProjLim`).

  * `Stage n = {v // InStage n v}` (support in the first `n` primes), closed under `mul`;
    `transition`, `incl`;
  * **covering as data**: every vector lies in stage `length v` (`inStage_length`) -- a number,
    where the quotient layer only had `∃ n`;
  * **truncation** `trunc n`: agrees below `n`, vanishes from `n`, a monoid map up to `Eqv`,
    a retraction on its own stage (`trunc_incl`) but not a global inverse
    (`trunc_not_inverse`), compatible (`trunc_compat`);
  * **the colimit**: a compatible family of stage maps into any monoid-like target (`Family`)
    lifts to `colimLift F v = F.f (length v) ⟨v, _⟩` -- no quotient needed; it restricts to each
    `F.f n` (`colimLift_spec`), respects `Eqv`, is multiplicative (`colimLift_mul`), and is the
    only such map (`colimLift_unique`);
  * the squarefree stages are sets, not submonoids (`sq_not_closed`), and cover (`sq_covering`);
  * **the primorial ladder** P1–P5, and `eval (primorial n) = p₀ ⋯ pₙ₋₁`;
  * **the projective limit**: vectors embed (`toProj_injective`), the all-ones ladder is a
    compatible family (`allOnes`) that is **no vector** (`allOnes_not_graph`).

  Guards: `TDLean/Audit/FactorWave19.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.Factor.PureEval

namespace TDLean.Factor.Pure

/-! ### Stages -/

/-- `v` lives over the first `n` primes. -/
def InStage (n : Nat) (v : Vec) : Prop := ∀ i, n ≤ i → get v i = 0

/-- **Covering, as data**: every vector lies in stage `length v`. -/
theorem inStage_length : ∀ v : Vec, InStage v.length v
  | [], i, _ => get_nil i
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: v, i + 1, h => inStage_length v i (Nat.le_of_succ_le_succ h)

theorem inStage_mono {n m : Nat} (h : n ≤ m) {v : Vec} (hv : InStage n v) : InStage m v :=
  fun i hi => hv i (Nat.le_trans h hi)

theorem inStage_mul {n : Nat} {v w : Vec} (hv : InStage n v) (hw : InStage n w) : InStage n (mul v w) :=
  fun i hi => by rw [get_mul, hv i hi, hw i hi]

theorem inStage_respects {n : Nat} {v w : Vec} (e : Eqv v w) (hv : InStage n v) : InStage n w :=
  fun i hi => (e i).symm.trans (hv i hi)

/-- **The `n`-th stage.** -/
def Stage (n : Nat) : Type := {v : Vec // InStage n v}

def Stage.mul {n : Nat} (x y : Stage n) : Stage n := ⟨Pure.mul x.1 y.1, inStage_mul x.2 y.2⟩
def Stage.one (n : Nat) : Stage n := ⟨Pure.one, fun i _ => get_nil i⟩

/-- The transition `Stage n → Stage m`, `n ≤ m`. -/
def transition {n m : Nat} (h : n ≤ m) (x : Stage n) : Stage m := ⟨x.1, inStage_mono h x.2⟩

def incl (n : Nat) (x : Stage n) : Vec := x.1

theorem incl_transition {n m : Nat} (h : n ≤ m) (x : Stage n) : incl m (transition h x) = incl n x := rfl

/-- The stage of a vector, as data. -/
def stageOf (v : Vec) : Stage v.length := ⟨v, inStage_length v⟩

theorem incl_stageOf (v : Vec) : incl _ (stageOf v) = v := rfl

/-! ### Truncation -/

/-- **Truncation** to the first `n` primes. -/
def trunc : Nat → Vec → Vec
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: v => a :: trunc n v

theorem get_trunc_lt : ∀ {n i : Nat} (v : Vec), i < n → get (trunc n v) i = get v i
  | 0, i, _, h => absurd h (Nat.not_lt_zero i)
  | _ + 1, i, [], _ => (get_nil i).trans (get_nil i).symm
  | _ + 1, 0, _ :: _, _ => rfl
  | _ + 1, _ + 1, _ :: v, h => get_trunc_lt v (Nat.lt_of_succ_lt_succ h)

theorem get_trunc_ge : ∀ {n i : Nat} (v : Vec), n ≤ i → get (trunc n v) i = 0
  | 0, i, _, _ => get_nil i
  | _ + 1, i, [], _ => get_nil i
  | _ + 1, 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, _ :: v, h => get_trunc_ge v (Nat.le_of_succ_le_succ h)

theorem inStage_trunc (n : Nat) (v : Vec) : InStage n (trunc n v) := fun _ h => get_trunc_ge v h

/-- Truncation into a stage. -/
def restrict (n : Nat) (v : Vec) : Stage n := ⟨trunc n v, inStage_trunc n v⟩

/-- **A retraction on its own stage.** -/
theorem trunc_incl {n : Nat} (x : Stage n) : Eqv (trunc n (incl n x)) (incl n x) := fun i => by
  cases Nat.lt_or_ge i n with
  | inl h => exact get_trunc_lt _ h
  | inr h => rw [get_trunc_ge _ h]; exact (x.2 i h).symm

/-- It agrees below `n` … -/
theorem trunc_agree (n : Nat) (v : Vec) {i : Nat} (hi : i < n) : get (trunc n v) i = get v i :=
  get_trunc_lt v hi

/-- … **but is not a global inverse** of the inclusion. -/
theorem trunc_not_inverse (n : Nat) : ¬ Eqv (trunc n (single n 1)) (single n 1) := fun e => by
  have := e n
  rw [get_trunc_ge _ (Nat.le_refl n), get_single_self] at this
  exact Nat.noConfusion this

theorem trunc_mul (n : Nat) (v w : Vec) : Eqv (trunc n (mul v w)) (mul (trunc n v) (trunc n w)) := fun i => by
  rw [get_mul]
  cases Nat.lt_or_ge i n with
  | inl h => rw [get_trunc_lt _ h, get_trunc_lt _ h, get_trunc_lt _ h, get_mul]
  | inr h => rw [get_trunc_ge _ h, get_trunc_ge _ h, get_trunc_ge _ h]

theorem trunc_one (n : Nat) : Eqv (trunc n one) one := fun i => by
  cases Nat.lt_or_ge i n with
  | inl h => exact get_trunc_lt _ h
  | inr h => rw [get_trunc_ge _ h]; exact (get_nil i).symm

theorem trunc_respects (n : Nat) {v w : Vec} (e : Eqv v w) : Eqv (trunc n v) (trunc n w) := fun i => by
  cases Nat.lt_or_ge i n with
  | inl h => rw [get_trunc_lt _ h, get_trunc_lt _ h, e i]
  | inr h => rw [get_trunc_ge _ h, get_trunc_ge _ h]

/-- **Truncations are compatible.** -/
theorem trunc_compat {n m : Nat} (h : n ≤ m) (v : Vec) : Eqv (trunc n (trunc m v)) (trunc n v) := fun i => by
  cases Nat.lt_or_ge i n with
  | inl hi => rw [get_trunc_lt _ hi, get_trunc_lt _ hi, get_trunc_lt _ (Nat.lt_of_lt_of_le hi h)]
  | inr hi => rw [get_trunc_ge _ hi, get_trunc_ge _ hi]

/-! ### The colimit -/

/-- A monoid-like target: an operation and a unit (no laws are needed for the lift). -/
structure Target where
  carrier : Type
  op : carrier → carrier → carrier
  unit : carrier

/-- **A compatible family** of multiplicative maps out of the stages, respecting graph equality. -/
structure Family (T : Target) where
  f : ∀ n, Stage n → T.carrier
  resp : ∀ {n} (x y : Stage n), Eqv x.1 y.1 → f n x = f n y
  map_mul : ∀ {n} (x y : Stage n), f n (Stage.mul x y) = T.op (f n x) (f n y)
  map_one : ∀ n, f n (Stage.one n) = T.unit
  compat : ∀ {n m : Nat} (h : n ≤ m) (x : Stage n), f m (transition h x) = f n x

variable {T : Target}

/-- The value does not depend on the stage. -/
theorem Family.indep (F : Family T) {v : Vec} {n m : Nat} (hn : InStage n v) (hm : InStage m v) :
    F.f n ⟨v, hn⟩ = F.f m ⟨v, hm⟩ :=
  (F.compat (Nat.le_add_right n m) ⟨v, hn⟩).symm.trans (F.compat (Nat.le_add_left m n) ⟨v, hm⟩)

/-- **The colimit map**: evaluate at the vector's own stage. No quotient is needed. -/
def colimLift (F : Family T) (v : Vec) : T.carrier := F.f v.length (stageOf v)

/-- **Existence**: the colimit map restricts to each `F.f n`. -/
theorem colimLift_spec (F : Family T) (n : Nat) (x : Stage n) : colimLift F (incl n x) = F.f n x :=
  F.indep (inStage_length x.1) x.2

theorem colimLift_at (F : Family T) {v : Vec} {n : Nat} (hv : InStage n v) : colimLift F v = F.f n ⟨v, hv⟩ :=
  colimLift_spec F n ⟨v, hv⟩

theorem colimLift_respects (F : Family T) {v w : Vec} (e : Eqv v w) : colimLift F v = colimLift F w := by
  have hv : InStage (v.length + w.length) v := inStage_mono (Nat.le_add_right _ _) (inStage_length v)
  have hw : InStage (v.length + w.length) w := inStage_mono (Nat.le_add_left _ _) (inStage_length w)
  rw [colimLift_at F hv, colimLift_at F hw]
  exact F.resp _ _ e

/-- The colimit map is multiplicative. -/
theorem colimLift_mul (F : Family T) (v w : Vec) :
    colimLift F (mul v w) = T.op (colimLift F v) (colimLift F w) := by
  have hv : InStage (v.length + w.length) v := inStage_mono (Nat.le_add_right _ _) (inStage_length v)
  have hw : InStage (v.length + w.length) w := inStage_mono (Nat.le_add_left _ _) (inStage_length w)
  rw [colimLift_at F (inStage_mul hv hw), colimLift_at F hv, colimLift_at F hw]
  exact F.map_mul ⟨v, hv⟩ ⟨w, hw⟩

theorem colimLift_one (F : Family T) : colimLift F Pure.one = T.unit := F.map_one 0

/-- **Uniqueness**: any map agreeing with the family on every stage is the colimit map. -/
theorem colimLift_unique (F : Family T) (G : Vec → T.carrier)
    (hG : ∀ n (x : Stage n), G (incl n x) = F.f n x) (v : Vec) : G v = colimLift F v :=
  hG _ (stageOf v)

/-! ### The squarefree tower -/

/-- Every exponent is at most `1`. -/
def Squarefree (v : Vec) : Prop := ∀ i, get v i ≤ 1

/-- The squarefree stage: a set, **not** a submonoid. -/
def SqStage (n : Nat) : Type := {v : Vec // InStage n v ∧ Squarefree v}

theorem sq_not_closed : Squarefree (single 0 1) ∧ ¬ Squarefree (mul (single 0 1) (single 0 1)) :=
  ⟨fun i => by
    cases Nat.decEq i 0 with
    | isTrue e => rw [e, get_single_self]; exact Nat.le_refl 1
    | isFalse ne => rw [get_single_ne 1 ne]; exact Nat.zero_le 1,
   fun h => absurd (h 0) (Nat.not_succ_le_self 1)⟩

/-- **Every squarefree vector lies in a squarefree stage**, given as data. -/
def sq_covering (v : Vec) (hv : Squarefree v) : SqStage v.length := ⟨v, inStage_length v, hv⟩

/-! ### The primorial ladder -/

/-- **The primorial graph**: exponent `1` at the first `n` primes. -/
def primorial : Nat → Vec
  | 0 => []
  | n + 1 => 1 :: primorial n

theorem get_primorial_lt : ∀ {n i : Nat}, i < n → get (primorial n) i = 1
  | 0, i, h => absurd h (Nat.not_lt_zero i)
  | _ + 1, 0, _ => rfl
  | n + 1, i + 1, h => @get_primorial_lt n i (Nat.lt_of_succ_lt_succ h)

theorem get_primorial_ge : ∀ {n i : Nat}, n ≤ i → get (primorial n) i = 0
  | 0, i, _ => get_nil i
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, i + 1, h => @get_primorial_ge n i (Nat.le_of_succ_le_succ h)

/-- (P1) -/
theorem primorial_zero : primorial 0 = one := rfl

/-- (P2): `primorial (n+1) ≈ primorial n · pₙ`. -/
theorem primorial_succ (n : Nat) : Eqv (primorial (n + 1)) (mul (primorial n) (single n 1)) := fun i => by
  rw [get_mul]
  cases Nat.lt_trichotomy i n with
  | inl h =>
    rw [get_primorial_lt (Nat.lt_succ_of_lt h), get_primorial_lt h, get_single_ne 1 (Nat.ne_of_lt h)]
  | inr h' =>
    cases h' with
    | inl e => rw [e, get_primorial_lt (Nat.lt_succ_self n), get_primorial_ge (Nat.le_refl n), get_single_self]
    | inr h =>
      rw [get_primorial_ge (Nat.succ_le_of_lt h), get_primorial_ge (Nat.le_of_lt h),
        get_single_ne 1 (Nat.ne_of_gt h)]

/-- (P3), (P4) -/
theorem primorial_extends {n m : Nat} (h : n ≤ m) : Extends (primorial n) (primorial m) := fun i => by
  cases Nat.lt_or_ge i n with
  | inl hi => rw [get_primorial_lt hi, get_primorial_lt (Nat.lt_of_lt_of_le hi h)]; exact Nat.le_refl 1
  | inr hi => rw [get_primorial_ge hi]; exact Nat.zero_le _

/-- (P5): support exactly the first `n` primes, multiplicity `1`. -/
theorem primorial_stage (n : Nat) :
    InStage n (primorial n) ∧ Squarefree (primorial n) ∧ ∀ i, i < n → get (primorial n) i = 1 :=
  ⟨fun _ h => get_primorial_ge h, fun i => by
    cases Nat.lt_or_ge i n with
    | inl h => rw [get_primorial_lt h]; exact Nat.le_refl 1
    | inr h => rw [get_primorial_ge h]; exact Nat.zero_le 1,
   fun _ h => get_primorial_lt h⟩

/-- `p₀ ⋯ pₙ₋₁`. -/
def primorialNat : Nat → Nat
  | 0 => 1
  | n + 1 => primorialNat n * nthPrime n

/-- **The primorial graph evaluates to `p₀ ⋯ pₙ₋₁`.** -/
theorem eval_primorial : ∀ n, eval (primorial n) = primorialNat n
  | 0 => rfl
  | n + 1 => by
    rw [eval_respects (primorial_succ n), eval_mul, eval_primorial n, eval_single]
    rfl

theorem primorialNat_five : primorialNat 5 = 2310 := by decide

/-! ### The projective limit -/

/-- **The projective limit of truncations**: compatible families of stage vectors. -/
def ProjLim : Type :=
  {x : (n : Nat) → Stage n // ∀ {n m : Nat}, n ≤ m → Eqv (trunc n (x m).1) (x n).1}

/-- Equality in the projective limit. -/
def ProjEqv (x y : ProjLim) : Prop := ∀ n, Eqv (x.1 n).1 (y.1 n).1

/-- Vectors embed in the projective limit … -/
def toProj (v : Vec) : ProjLim := ⟨fun n => restrict n v, fun h => trunc_compat h v⟩

theorem toProj_injective {v w : Vec} (e : ProjEqv (toProj v) (toProj w)) : Eqv v w := fun i => by
  have := e (i + 1) i
  rw [show ((toProj v).1 (i + 1)).1 = trunc (i + 1) v from rfl,
    show ((toProj w).1 (i + 1)).1 = trunc (i + 1) w from rfl,
    get_trunc_lt _ (Nat.lt_succ_self i), get_trunc_lt _ (Nat.lt_succ_self i)] at this
  exact this

/-- … the all-ones family (the primorial ladder) is compatible … -/
def allOnes : ProjLim :=
  ⟨fun n => ⟨primorial n, (primorial_stage n).1⟩, fun {n m} h i => by
    show get (trunc n (primorial m)) i = get (primorial n) i
    cases Nat.lt_or_ge i n with
    | inl hi => rw [get_trunc_lt _ hi, get_primorial_lt hi, get_primorial_lt (Nat.lt_of_lt_of_le hi h)]
    | inr hi => rw [get_trunc_ge _ hi, get_primorial_ge hi]⟩

/-- … **but is not the image of any vector**: the projective limit is strictly larger. -/
theorem allOnes_not_graph (v : Vec) : ¬ ProjEqv (toProj v) allOnes := fun e => by
  have := e (v.length + 1) v.length
  rw [show ((toProj v).1 (v.length + 1)).1 = trunc (v.length + 1) v from rfl,
    show (allOnes.1 (v.length + 1)).1 = primorial (v.length + 1) from rfl,
    get_trunc_lt _ (Nat.lt_succ_self _), inStage_length v _ (Nat.le_refl _),
    get_primorial_lt (Nat.lt_succ_self _)] at this
  exact Nat.noConfusion this

end TDLean.Factor.Pure
