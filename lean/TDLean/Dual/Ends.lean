/-
  TDLean.Dual.Ends -- **Dual boundary emergence, phases A–C: three infinities, two completions, one universal property**.

  *Three forms of infinity, kept apart* (`PotentialExt`, `NonClosure`, `ActualInf`):
  * `actual_of_nonclosure`: a point `x` and `NonClosure T` give an explicit embedding `n ↦ Tⁿ x` of `Nat`
    (the extra data needed is exactly the point); `nonclosure_empty`: on an empty type `NonClosure` holds and
    there is no embedding, so the point cannot be dropped.
  * `actual_of_inf_order`: at infinite order, `n ↦ pⁿ` is an embedding.

  *Completions of the two-ended progression `ℤ`* (convergence by neighbourhood bases, `NbSpace`):
  * `Ends` (**E₂**, two ends `lo`, `hi`) and `Ends1` (**E₁**, one point `inf`) are both Hausdorff
    (`ends_t2`, `ends1_t2`), both receive `ℤ` with `k ↦ −∞` and `k ↦ +∞` converging (`ends_lo`, …), and both
    carry a continuous involution extending `k ↦ −k`. In E₁ the two boundaries coincide; in E₂ they are apart.
    **P06/P12**: the bare data (an embedding, convergence of both paths, an inversion) does not force two
    boundaries (`bare_insufficient`), and there is no continuous map E₁ → E₂ over `ℤ` (`no_map_E1_E2`).
  * **Universal property** (`ends_lift`, `ends_lift_unique`): for any Hausdorff space `C` with a map
    `i : ℤ → C` whose two ends converge, to `z` and `ω`, there is exactly one continuous `Φ : E₂ → C` with
    `Φ ∘ fin = i`, and it sends `lo ↦ z`, `hi ↦ ω`. So E₂ is initial among such "ends-convergent" spaces,
    and E₁ is the quotient of E₂ that glues the ends.
  * `dual_forced`: in any such `C`, a continuous `D` with `D (i k) = i (−k)` must exchange the boundaries,
    `D z = ω` and `D ω = z` — the exchange is forced, not postulated.
  * `order_separates`: if `C` has a preorder with `z ≤ i 0`, `i 1 ≤ ω` and `¬ i 1 ≤ i 0`, then `z ≠ ω`.

  What this does **not** show: that "ends-convergent Hausdorff spaces over `ℤ`" is the right category (it
  is chosen, and the convergence of both ends is an input), or anything about a general monoid.
-/
import TDLean.Dual.Orbit

namespace TDLean.Dual

/-! ### Three forms of infinity -/

/-- **Potential extension**: every finite stage has a certified next element outside it (data). -/
def PotentialExt (X : Type) : Type := ∀ (m : Nat) (f : Fin m → X), { x : X // ∀ i, f i ≠ x }

/-- **Operational non-closure** of `T`: no nonempty finite subset is closed under `T` (closure given as data). -/
def NonClosure {X : Type} (T : X → X) : Prop :=
  ∀ (m : Nat) (f : Fin m → X) (σ : Fin m → Fin m), (∀ i, f (σ i) = T (f i)) → Fin m → False

/-- **Actual infinity**: an injection of `Nat` (data). -/
structure ActualInf (X : Type) where
  e : Nat → X
  inj : ∀ a b, e a = e b → a = b

/-- A repeated value of an orbit gives a finite closed set: the cycle `Tⁱx, …, Tʲ⁻¹x`. -/
theorem orbit_ne {X : Type} {T : X → X} (h : NonClosure T) (x : X) (i d : Nat)
    (he : Nat.repeat T i x = Nat.repeat T (i + (d + 1)) x) : False := by
  let f : Fin (d + 1) → X := fun r => Nat.repeat T (i + r.val) x
  let σ : Fin (d + 1) → Fin (d + 1) := fun r => if hr : r.val < d then ⟨r.val + 1, by omega⟩ else ⟨0, by omega⟩
  refine h (d + 1) f σ (fun r => ?_) ⟨0, by omega⟩
  show Nat.repeat T (i + (σ r).val) x = T (Nat.repeat T (i + r.val) x)
  simp only [σ]
  split
  · rfl
  · have hr : r.val = d := by have := r.isLt; omega
    rw [hr]; show Nat.repeat T (i + 0) x = Nat.repeat T (i + (d + 1)) x; exact he

/-- **Non-closure and a point give actual infinity**: `n ↦ Tⁿ x` is injective. -/
def actual_of_nonclosure {X : Type} {T : X → X} (h : NonClosure T) (x : X) : ActualInf X where
  e := fun n => Nat.repeat T n x
  inj := fun a b hab => by
    cases Nat.lt_trichotomy a b with
    | inl hl =>
      obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
      exact (orbit_ne h x a d hab).elim
    | inr hr =>
      cases hr with
      | inl he => exact he
      | inr hl =>
        obtain ⟨d, rfl⟩ : ∃ d, a = b + (d + 1) := ⟨a - b - 1, by omega⟩
        exact (orbit_ne h x b d hab.symm).elim

/-- On an empty type non-closure holds vacuously ... -/
theorem nonclosure_empty : NonClosure (fun x : Empty => x) := fun _ f _ _ r => (f r).elim

/-- ... and there is no embedding of `Nat`: the point in `actual_of_nonclosure` is needed. -/
theorem no_actual_empty (A : ActualInf Empty) : False := (A.e 0).elim

/-- **Actual infinity of the progression**: at infinite order `n ↦ pⁿ` is an embedding. -/
def actual_of_inf_order {G : Type} (g : Grp G) {p : G} (hp : g.InfOrder p) : ActualInf G where
  e := g.npow p
  inj := fun _ _ h => g.npow_inj hp h

/-- **Non-closure of the progression** (P02 restated): `T x = p·x` at infinite order. -/
theorem nonclosure_of_inf_order {G : Type} (g : Grp G) {p : G} (hp : g.InfOrder p) : NonClosure (g.T p) :=
  fun m f σ hc i0 => g.no_finite_orbit hp ⟨m, f, σ, hc⟩ i0

/-! ### Convergence by neighbourhood bases -/

/-- A space with a countable neighbourhood base at each point (`nb c k`, shrinking in `k` is not required). -/
structure NbSpace (C : Type) where
  nb : C → Nat → C → Prop
  refl : ∀ c k, nb c k c

variable {C C' : Type}

def Tends (S : NbSpace C) (s : Nat → C) (c : C) : Prop := ∀ k, ∃ N, ∀ n, N ≤ n → S.nb c k (s n)

/-- `i` tends to `c` at `−∞`. -/
def TendsLo (S : NbSpace C) (i : Int → C) (c : C) : Prop := ∀ k, ∃ N : Nat, ∀ j : Int, j ≤ -(N : Int) → S.nb c k (i j)

/-- `i` tends to `c` at `+∞`. -/
def TendsHi (S : NbSpace C) (i : Int → C) (c : C) : Prop := ∀ k, ∃ N : Nat, ∀ j : Int, (N : Int) ≤ j → S.nb c k (i j)

def Cont (S : NbSpace C) (S' : NbSpace C') (f : C → C') : Prop :=
  ∀ c k, ∃ k', ∀ x, S.nb c k' x → S'.nb (f c) k (f x)

/-- **Hausdorff**: limits of sequences are unique. -/
def T2 (S : NbSpace C) : Prop := ∀ s a b, Tends S s a → Tends S s b → a = b

theorem tends_lo_seq {S : NbSpace C} {i : Int → C} {c : C} (h : TendsLo S i c) :
    Tends S (fun n => i (-(n : Int))) c := fun k => by
  obtain ⟨N, hN⟩ := h k; exact ⟨N, fun n hn => hN _ (by omega)⟩

theorem tends_hi_seq {S : NbSpace C} {i : Int → C} {c : C} (h : TendsHi S i c) :
    Tends S (fun n => i (n : Int)) c := fun k => by
  obtain ⟨N, hN⟩ := h k; exact ⟨N, fun n hn => hN _ (by omega)⟩

theorem cont_tends {S : NbSpace C} {S' : NbSpace C'} {f : C → C'} (hf : Cont S S' f) {s : Nat → C} {c : C}
    (h : Tends S s c) : Tends S' (fun n => f (s n)) (f c) := fun k => by
  obtain ⟨k', hk'⟩ := hf c k
  obtain ⟨N, hN⟩ := h k'
  exact ⟨N, fun n hn => hk' _ (hN n hn)⟩

/-! ### E₂: the two-ended completion -/

/-- **E₂** = `ℤ ∪ {lo, hi}`. -/
inductive Ends where
  | fin (k : Int)
  | lo
  | hi

def endsNb : Ends → Nat → Ends → Prop
  | .fin j, _, x => x = .fin j
  | .lo, k, .fin j => j ≤ -(k : Int)
  | .lo, _, .lo => True
  | .lo, _, .hi => False
  | .hi, k, .fin j => (k : Int) ≤ j
  | .hi, _, .hi => True
  | .hi, _, .lo => False

def endsS : NbSpace Ends where
  nb := endsNb
  refl := fun c k => by cases c <;> simp [endsNb]

theorem ends_lo : TendsLo endsS Ends.fin Ends.lo := fun k => ⟨k, fun j hj => hj⟩
theorem ends_hi : TendsHi endsS Ends.fin Ends.hi := fun k => ⟨k, fun j hj => hj⟩

/-- The reflection of E₂: `fin k ↦ fin (−k)`, `lo ↔ hi`. -/
def endsD : Ends → Ends
  | .fin k => .fin (-k)
  | .lo => .hi
  | .hi => .lo

theorem endsD_invol (c : Ends) : endsD (endsD c) = c := by
  cases c <;> simp [endsD, Int.neg_neg]

theorem endsD_cont : Cont endsS endsS endsD := fun c k => ⟨k, fun x hx => by
  cases c <;> cases x <;> simp_all [endsS, endsNb, endsD] <;> omega⟩

theorem lo_ne_hi : Ends.lo ≠ Ends.hi := fun h => Ends.noConfusion h

/-- Two sequences' tails meet: a common index past both thresholds. -/
theorem common {P Q : Nat → Prop} (hP : ∃ N, ∀ n, N ≤ n → P n) (hQ : ∃ N, ∀ n, N ≤ n → Q n) : ∃ n, P n ∧ Q n := by
  obtain ⟨N1, h1⟩ := hP; obtain ⟨N2, h2⟩ := hQ
  exact ⟨N1 + N2, h1 _ (by omega), h2 _ (by omega)⟩

theorem lohi_absurd {x : Ends} (h1 : endsNb .lo 1 x) (h2 : endsNb .hi 1 x) : False := by
  cases x with
  | fin j => change j ≤ -((1 : Nat) : Int) at h1; change ((1 : Nat) : Int) ≤ j at h2; omega
  | lo => exact h2
  | hi => exact h1

theorem ends_t2 : T2 endsS := fun s a b ha hb => by
  cases a with
  | fin j =>
    cases b with
    | fin j' =>
      obtain ⟨n, h1, h2⟩ := common (ha 0) (hb 0)
      change s n = .fin j at h1; change s n = .fin j' at h2; rw [← h1, ← h2]
    | lo =>
      obtain ⟨n, h1, h2⟩ := common (ha 0) (hb (j.natAbs + 1))
      change s n = .fin j at h1; change endsNb .lo _ (s n) at h2; rw [h1] at h2; change j ≤ -((j.natAbs + 1 : Nat) : Int) at h2; exact (show False by omega).elim
    | hi =>
      obtain ⟨n, h1, h2⟩ := common (ha 0) (hb (j.natAbs + 1))
      change s n = .fin j at h1; change endsNb .hi _ (s n) at h2; rw [h1] at h2; change ((j.natAbs + 1 : Nat) : Int) ≤ j at h2; exact (show False by omega).elim
  | lo =>
    cases b with
    | fin j =>
      obtain ⟨n, h1, h2⟩ := common (hb 0) (ha (j.natAbs + 1))
      change s n = .fin j at h1; change endsNb .lo _ (s n) at h2; rw [h1] at h2; change j ≤ -((j.natAbs + 1 : Nat) : Int) at h2; exact (show False by omega).elim
    | lo => rfl
    | hi =>
      obtain ⟨n, h1, h2⟩ := common (ha 1) (hb 1)
      change endsNb .lo 1 (s n) at h1; change endsNb .hi 1 (s n) at h2
      exact (lohi_absurd h1 h2).elim
  | hi =>
    cases b with
    | fin j =>
      obtain ⟨n, h1, h2⟩ := common (hb 0) (ha (j.natAbs + 1))
      change s n = .fin j at h1; change endsNb .hi _ (s n) at h2; rw [h1] at h2; change ((j.natAbs + 1 : Nat) : Int) ≤ j at h2; exact (show False by omega).elim
    | lo =>
      obtain ⟨n, h1, h2⟩ := common (ha 1) (hb 1)
      change endsNb .hi 1 (s n) at h1; change endsNb .lo 1 (s n) at h2
      exact (lohi_absurd h2 h1).elim
    | hi => rfl

/-! ### E₁: the one-point completion -/

/-- **E₁** = `ℤ ∪ {inf}`: both ends glued. -/
inductive Ends1 where
  | fin (k : Int)
  | inf

def ends1Nb : Ends1 → Nat → Ends1 → Prop
  | .fin j, _, x => x = .fin j
  | .inf, k, .fin j => k ≤ j.natAbs
  | .inf, _, .inf => True

def ends1S : NbSpace Ends1 where
  nb := ends1Nb
  refl := fun c k => by cases c <;> simp [ends1Nb]

theorem ends1_lo : TendsLo ends1S Ends1.fin Ends1.inf := fun k => ⟨k, fun j hj => by
  show k ≤ j.natAbs; omega⟩
theorem ends1_hi : TendsHi ends1S Ends1.fin Ends1.inf := fun k => ⟨k, fun j hj => by
  show k ≤ j.natAbs; omega⟩

def ends1D : Ends1 → Ends1
  | .fin k => .fin (-k)
  | .inf => .inf

theorem ends1D_cont : Cont ends1S ends1S ends1D := fun c k => ⟨k, fun x hx => by
  cases c <;> cases x <;> simp_all [ends1S, ends1Nb, ends1D] <;> omega⟩

theorem ends1_t2 : T2 ends1S := fun s a b ha hb => by
  cases a with
  | fin j =>
    cases b with
    | fin j' =>
      obtain ⟨n, h1, h2⟩ := common (ha 0) (hb 0)
      change s n = .fin j at h1; change s n = .fin j' at h2; rw [← h1, ← h2]
    | inf =>
      obtain ⟨n, h1, h2⟩ := common (ha 0) (hb (j.natAbs + 1))
      change s n = .fin j at h1; change ends1Nb .inf _ (s n) at h2; rw [h1] at h2; change j.natAbs + 1 ≤ j.natAbs at h2; exact (show False by omega).elim
  | inf =>
    cases b with
    | fin j =>
      obtain ⟨n, h1, h2⟩ := common (hb 0) (ha (j.natAbs + 1))
      change s n = .fin j at h1; change ends1Nb .inf _ (s n) at h2; rw [h1] at h2; change j.natAbs + 1 ≤ j.natAbs at h2; exact (show False by omega).elim
    | inf => rfl

/-! ### P06 / P12: the bare data does not force two boundaries -/

/-- The bare data of a dual completion of `ℤ`: a Hausdorff space, an embedding whose two ends converge,
and a continuous map extending `k ↦ −k`. -/
structure BareDual (C : Type) where
  S : NbSpace C
  t2 : T2 S
  i : Int → C
  z : C
  ω : C
  lo : TendsLo S i z
  hi : TendsHi S i ω
  D : C → C
  D_cont : Cont S S D
  D_i : ∀ k, D (i k) = i (-k)

def E2 : BareDual Ends := ⟨endsS, ends_t2, .fin, .lo, .hi, ends_lo, ends_hi, endsD, endsD_cont, fun _ => rfl⟩
def E1 : BareDual Ends1 := ⟨ends1S, ends1_t2, .fin, .inf, .inf, ends1_lo, ends1_hi, ends1D, ends1D_cont, fun _ => rfl⟩

/-- **P12 (negative)**: both satisfy the bare data; in one the boundaries coincide, in the other they are apart. -/
theorem bare_insufficient : E1.z = E1.ω ∧ E2.z ≠ E2.ω := ⟨rfl, lo_ne_hi⟩

/-! ### The universal property of E₂ -/

/-- The canonical map `E₂ → C`. -/
def lift {C : Type} (i : Int → C) (z ω : C) : Ends → C
  | .fin k => i k
  | .lo => z
  | .hi => ω

/-- **Existence**: for an ends-convergent `i`, the canonical map is continuous. -/
theorem ends_lift {C : Type} {S : NbSpace C} {i : Int → C} {z ω : C} (hz : TendsLo S i z) (hω : TendsHi S i ω) :
    Cont endsS S (lift i z ω) := fun c k => by
  cases c with
  | fin j => exact ⟨0, fun x hx => by change x = .fin j at hx; subst hx; exact S.refl _ _⟩
  | lo =>
    obtain ⟨N, hN⟩ := hz k
    exact ⟨N, fun x hx => by
      cases x with
      | fin j => exact hN j hx
      | lo => exact S.refl _ _
      | hi => exact hx.elim⟩
  | hi =>
    obtain ⟨N, hN⟩ := hω k
    exact ⟨N, fun x hx => by
      cases x with
      | fin j => exact hN j hx
      | hi => exact S.refl _ _
      | lo => exact hx.elim⟩

/-- **Uniqueness**: into a Hausdorff space, a continuous map out of E₂ is fixed by its values on `ℤ`;
in particular it sends `lo` and `hi` to the limits of the two ends. -/
theorem ends_lift_unique {C : Type} {S : NbSpace C} (ht : T2 S) {i : Int → C} {z ω : C} (hz : TendsLo S i z)
    (hω : TendsHi S i ω) {Φ : Ends → C} (hΦ : Cont endsS S Φ) (hfin : ∀ k, Φ (.fin k) = i k) :
    ∀ c, Φ c = lift i z ω c := by
  have s_lo : Tends endsS (fun n => Ends.fin (-(n : Int))) .lo := tends_lo_seq ends_lo
  have s_hi : Tends endsS (fun n => Ends.fin (n : Int)) .hi := tends_hi_seq ends_hi
  intro c
  cases c with
  | fin k => exact hfin k
  | lo =>
    have h1 := cont_tends hΦ s_lo
    simp only [hfin] at h1
    exact ht _ _ _ h1 (tends_lo_seq hz)
  | hi =>
    have h1 := cont_tends hΦ s_hi
    simp only [hfin] at h1
    exact ht _ _ _ h1 (tends_hi_seq hω)

/-- **No map E₁ → E₂ over `ℤ`**: it would send `inf` to both `lo` and `hi`. -/
theorem no_map_E1_E2 {Φ : Ends1 → Ends} (hΦ : Cont ends1S endsS Φ) (hfin : ∀ k, Φ (.fin k) = .fin k) : False := by
  have a := cont_tends hΦ (tends_lo_seq ends1_lo)
  have b := cont_tends hΦ (tends_hi_seq ends1_hi)
  simp only [hfin] at a b
  have e1 := ends_t2 _ _ _ a (tends_lo_seq ends_lo)
  have e2 := ends_t2 _ _ _ b (tends_hi_seq ends_hi)
  exact lo_ne_hi (e1.symm.trans e2)

/-- **The boundary exchange is forced**: in any bare dual completion, `D z = ω` and `D ω = z`. -/
theorem dual_forced {C : Type} (B : BareDual C) : B.D B.z = B.ω ∧ B.D B.ω = B.z := by
  constructor
  · have h := cont_tends B.D_cont (tends_lo_seq B.lo)
    simp only [B.D_i, Int.neg_neg] at h
    exact B.t2 _ _ _ h (tends_hi_seq B.hi)
  · have h := cont_tends B.D_cont (tends_hi_seq B.hi)
    simp only [B.D_i] at h
    exact B.t2 _ _ _ h (tends_lo_seq B.lo)

/-- **An order separates the boundaries**: `z ≤ i 0`, `i 1 ≤ ω` and `¬ i 1 ≤ i 0` give `z ≠ ω`. -/
theorem order_separates {C : Type} (le : C → C → Prop) (trans : ∀ a b c, le a b → le b c → le a c)
    {i : Int → C} {z ω : C} (hz : le z (i 0)) (hω : le (i 1) ω) (hstrict : ¬ le (i 1) (i 0)) : z ≠ ω :=
  fun h => hstrict (trans _ _ _ hω (h ▸ hz))

end TDLean.Dual
