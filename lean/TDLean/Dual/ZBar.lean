/-
  TDLean.Dual.ZBar -- **Direction 1: the constructive two-ended completion `ℤ̄` of the orbit**.

  A point of `ℤ̄` is a down-closed `c : ℤ → Bool` ("is `k` below the point?") — the two-sided analogue of
  Escardó's `ℕ∞`. Finite points `fin m` (`c k = (k < m)`), the bottom `zb` (never) and the top `om` (always).
  * `D c k = ¬ c (−k−1)`: the extension of `k ↦ −k`; `D_invol`, `D_fin`, `D_zb`, `D_om`, `D_anti`, `D_cont`.
  * Order: `zb ≤ c ≤ om`, `fin` strictly monotone; `zb`, `om`, `fin m` pairwise distinct.
  * Topology: agreement on `|k| ≤ K` (`zbS`, Cantor-like). `zb_lo`, `zb_hi`: `fin (−n) → zb`, `fin n → om`;
    `zbS_t2`: Hausdorff; `zb_lift`: the canonical continuous `E₂ → ℤ̄` (`Dual.Ends`), unique (`ends_lift_unique`).
  * **The boundary is not decidable** (`classify_iff_LPO`): "every point of `ℤ̄` is `zb`, `om` or some `fin m`"
    holds **iff** LPO (every Boolean sequence is all-false or has a `true`). So `ℤ̄` contains both boundaries
    and the orbit, constructively, but recognising a point as an end costs exactly LPO; classically `ℤ̄ = E₂`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Dual.Ends

namespace TDLean.Dual

/-- Down-closed: `c (k+1) → c k`. -/
def DownC (c : Int → Bool) : Prop := ∀ k, c (k + 1) = true → c k = true

/-- **`ℤ̄`**: down-closed Boolean predicates on `ℤ`. -/
structure ZBar where
  c : Int → Bool
  down : DownC c

namespace ZBar

theorem ext {x y : ZBar} (h : ∀ k, x.c k = y.c k) : x = y := by
  cases x; cases y; congr; exact funext h

theorem down_le (x : ZBar) {j : Int} (hj : x.c j = true) : ∀ k, k ≤ j → x.c k = true := by
  have : ∀ d : Nat, x.c (j - d) = true := by
    intro d
    induction d with
    | zero => simpa using hj
    | succ d ih => exact x.down _ (by rw [show j - ((d + 1 : Nat) : Int) + 1 = j - d by omega]; exact ih)
  intro k hk
  have := this (j - k).toNat
  rwa [show j - ((j - k).toNat : Int) = k by omega] at this

theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd (h.mpr rfl) Bool.false_ne_true
  · exact absurd (h.mp rfl) Bool.false_ne_true
  · rfl

/-- The finite point `m`: everything strictly below `m`. -/
def fin (m : Int) : ZBar := ⟨fun k => decide (k < m), fun k h => by
  have : k + 1 < m := of_decide_eq_true h
  exact decide_eq_true (by omega)⟩

/-- The bottom end `z`. -/
def zb : ZBar := ⟨fun _ => false, fun _ h => h⟩
/-- The top end `ω`. -/
def om : ZBar := ⟨fun _ => true, fun _ _ => rfl⟩

/-- The extension of `k ↦ −k`. -/
def D (x : ZBar) : ZBar := ⟨fun k => !x.c (-k - 1), fun k h => by
  change (!x.c (-(k + 1) - 1)) = true at h
  show (!x.c (-k - 1)) = true
  cases hx : x.c (-k - 1)
  · rfl
  · have := x.down (-(k + 1) - 1) (by rw [show -(k + 1) - 1 + 1 = -k - 1 by omega]; exact hx)
    rw [this] at h; exact absurd h Bool.false_ne_true⟩

theorem D_invol (x : ZBar) : D (D x) = x := ext fun k => by
  show (!(!x.c (-(-k - 1) - 1))) = x.c k
  rw [show -(-k - 1) - 1 = k by omega, Bool.not_not]

theorem D_fin (m : Int) : D (fin m) = fin (-m) := ext fun k => by
  show (!decide (-k - 1 < m)) = decide (k < -m)
  apply bool_ext
  constructor
  · intro h; cases hd : decide (-k - 1 < m)
    · exact decide_eq_true (by have := of_decide_eq_false hd; omega)
    · rw [hd] at h; exact absurd h Bool.false_ne_true
  · intro h; have : k < -m := of_decide_eq_true h
    rw [decide_eq_false (show ¬ (-k - 1 < m) by omega)]; rfl

theorem D_zb : D zb = om := rfl
theorem D_om : D om = zb := rfl

/-! ### Order -/

def Le (x y : ZBar) : Prop := ∀ k, x.c k = true → y.c k = true

theorem zb_le (x : ZBar) : Le zb x := fun _ h => absurd h Bool.false_ne_true
theorem le_om (x : ZBar) : Le x om := fun _ _ => rfl

theorem D_anti {x y : ZBar} (h : Le x y) : Le (D y) (D x) := fun k hk => by
  show (!x.c (-k - 1)) = true
  cases hx : x.c (-k - 1)
  · rfl
  · have := h _ hx
    change (!y.c (-k - 1)) = true at hk; rw [this] at hk; exact absurd hk Bool.false_ne_true

theorem fin_le {m n : Int} (h : m ≤ n) : Le (fin m) (fin n) := fun k hk =>
  decide_eq_true (by have := of_decide_eq_true hk; omega)

theorem fin_not_le {m n : Int} (h : n < m) : ¬ Le (fin m) (fin n) := fun hl => by
  have := of_decide_eq_true (hl n (decide_eq_true h)); omega

theorem zb_ne_om : zb ≠ om := fun h => Bool.false_ne_true (congrArg (fun x => x.c 0) h)
theorem fin_ne_zb (m : Int) : fin m ≠ zb := fun h => by
  have := congrArg (fun x => x.c (m - 1)) h
  simp only [fin, zb] at this; exact absurd (decide_eq_true (by omega : m - 1 < m)) (by rw [this]; exact Bool.false_ne_true)
theorem fin_ne_om (m : Int) : fin m ≠ om := fun h => by
  have := congrArg (fun x => x.c m) h
  simp only [fin, om] at this; exact absurd (of_decide_eq_true this) (Int.lt_irrefl m)

/-! ### Topology -/

/-- Agreement on `|k| ≤ K`. -/
def zbS : NbSpace ZBar where
  nb := fun x K y => ∀ k : Int, k.natAbs ≤ K → y.c k = x.c k
  refl := fun _ _ _ _ => rfl

theorem zb_lo : TendsLo zbS fin zb := fun K => ⟨K + 1, fun j hj k hk => by
  show decide (k < j) = false
  exact decide_eq_false (by omega)⟩

theorem zb_hi : TendsHi zbS fin om := fun K => ⟨K + 1, fun j hj k hk => by
  show decide (k < j) = true
  exact decide_eq_true (by omega)⟩

theorem zbS_t2 : T2 zbS := fun s a b ha hb => ext fun k => by
  obtain ⟨n, h1, h2⟩ := common (ha k.natAbs) (hb k.natAbs)
  rw [← h1 k (Nat.le_refl _), h2 k (Nat.le_refl _)]

theorem D_cont : Cont zbS zbS D := fun x K => ⟨K + 1, fun y hy k hk => by
  show (!y.c (-k - 1)) = (!x.c (-k - 1))
  rw [hy (-k - 1) (by omega)]⟩

theorem D_i (k : Int) : D (fin k) = fin (-k) := D_fin k

/-- `ℤ̄` with `fin` and `D` satisfies the bare dual-completion data (`Dual.Ends.BareDual`). -/
def bare : BareDual ZBar := ⟨zbS, zbS_t2, fin, zb, om, zb_lo, zb_hi, D, D_cont, D_i⟩

/-- **The canonical continuous map `E₂ → ℤ̄`**: `lo ↦ zb`, `hi ↦ om`. -/
theorem zb_lift : Cont endsS zbS (lift fin zb om) := ends_lift zb_lo zb_hi

/-! ### The boundary costs exactly LPO -/

/-- **LPO**: every Boolean sequence is all-`false` or has a `true`. -/
def LPO : Prop := ∀ f : Nat → Bool, (∃ n, f n = true) ∨ (∀ n, f n = false)

/-- A point of `ℤ̄` is **classified**: an end or a finite point. -/
def Classified (x : ZBar) : Prop := x = zb ∨ x = om ∨ ∃ m, x = fin m

/-- Between a `true` and a `false` there is a step. -/
theorem step (x : ZBar) : ∀ (d : Nat) (a : Int), x.c a = true → x.c (a + d + 1) = false →
    ∃ m, x.c (m - 1) = true ∧ x.c m = false
  | 0, a, ha, hb => ⟨a + 1, by rw [show a + 1 - 1 = a by omega]; exact ha, by simpa using hb⟩
  | d + 1, a, ha, hb => by
    cases h : x.c (a + 1)
    · exact ⟨a + 1, by rw [show a + 1 - 1 = a by omega]; exact ha, h⟩
    · exact step x d (a + 1) h (by rw [show a + 1 + (d : Int) + 1 = a + ((d + 1 : Nat) : Int) + 1 by omega]; exact hb)

theorem eq_fin_of_step (x : ZBar) {m : Int} (h1 : x.c (m - 1) = true) (h2 : x.c m = false) : x = fin m :=
  ext fun k => by
    show x.c k = decide (k < m)
    cases Int.lt_or_le k m with
    | inl hk => rw [x.down_le h1 k (by omega)]; exact (decide_eq_true hk).symm
    | inr hk =>
      refine Eq.trans ?_ (decide_eq_false (show ¬ k < m by omega)).symm
      cases hc : x.c k
      · rfl
      · rw [x.down_le hc m (by omega)] at h2; exact absurd h2 (by decide)

/-- **LPO classifies every point.** -/
theorem classify_of_LPO (hL : LPO) (x : ZBar) : Classified x := by
  cases hL (fun n => !x.c n) with
  | inr hall =>
    refine .inr (.inl (ext fun k => ?_))
    have h := hall k.toNat
    have h' : x.c (k.toNat : Int) = true := by
      cases hc : x.c (k.toNat : Int)
      · simp only [hc] at h; exact absurd h (by decide)
      · rfl
    exact x.down_le h' k (by omega)
  | inl hex =>
    obtain ⟨n0, hn0⟩ := hex
    have hf : x.c (n0 : Int) = false := by
      cases hc : x.c (n0 : Int)
      · rfl
      · simp only [hc] at hn0; exact absurd hn0 Bool.false_ne_true
    cases hL (fun n => x.c (-(n : Int))) with
    | inr hall =>
      refine .inl (ext fun k => ?_)
      show x.c k = false
      cases hc : x.c k
      · rfl
      · have := x.down_le hc (-(k.natAbs : Int)) (by omega)
        rw [hall k.natAbs] at this; exact absurd this Bool.false_ne_true
    | inl hex1 =>
      obtain ⟨n1, hn1⟩ := hex1
      have hlt : -(n1 : Int) < n0 := by
        cases Int.decLt (-(n1 : Int)) n0 with
        | isTrue h => exact h
        | isFalse h =>
          have := x.down_le hn1 (n0 : Int) (by omega)
          rw [hf] at this; exact absurd this Bool.false_ne_true
      obtain ⟨m, hm1, hm2⟩ := step x ((n0 : Int) + n1 - 1).toNat (-(n1 : Int)) hn1
        (by rw [show -(n1 : Int) + (((n0 : Int) + n1 - 1).toNat : Int) + 1 = n0 by omega]; exact hf)
      exact .inr (.inr ⟨m, eq_fin_of_step x hm1 hm2⟩)

/-- "No `true` among `f 0, …, f n`." -/
def noneUpTo (f : Nat → Bool) : Nat → Bool
  | 0 => !f 0
  | n + 1 => noneUpTo f n && !f (n + 1)

theorem noneUpTo_prev (f : Nat → Bool) (n : Nat) (h : noneUpTo f (n + 1) = true) : noneUpTo f n = true := by
  simp only [noneUpTo, Bool.and_eq_true] at h; exact h.1

theorem noneUpTo_at (f : Nat → Bool) : ∀ n, noneUpTo f n = true → f n = false
  | 0, h => by simp only [noneUpTo] at h; cases hf : f 0 <;> simp_all
  | n + 1, h => by simp only [noneUpTo, Bool.and_eq_true] at h; cases hf : f (n + 1) <;> simp_all

theorem exists_of_noneUpTo_false (f : Nat → Bool) : ∀ n, noneUpTo f n = false → ∃ j, f j = true
  | 0, h => ⟨0, by simp only [noneUpTo] at h; cases hf : f 0 <;> simp_all⟩
  | n + 1, h => by
    cases hp : noneUpTo f n
    · exact exists_of_noneUpTo_false f n hp
    · exact ⟨n + 1, by simp only [noneUpTo, hp, Bool.true_and] at h; cases hf : f (n + 1) <;> simp_all⟩

/-- The point of `ℤ̄` coded by a sequence: `true` below `0`, then `true` while `f` has shown no `true`. -/
def ofSeq (f : Nat → Bool) : ZBar where
  c := fun k => if k < 0 then true else noneUpTo f k.toNat
  down := fun k h => by
    cases Int.decLt k 0 with
    | isTrue hk => simp only [hk, if_true]
    | isFalse hk =>
      have hk1 : ¬ (k + 1 < 0) := by omega
      simp only [hk1, if_false] at h
      simp only [hk, if_false]
      rw [show (k + 1).toNat = k.toNat + 1 by omega] at h
      exact noneUpTo_prev f _ h

/-- **Classification gives LPO.** -/
theorem LPO_of_classify (hC : ∀ x, Classified x) : LPO := fun f => by
  rcases hC (ofSeq f) with h | h | ⟨m, h⟩
  · have := congrArg (fun x => x.c (-1)) h
    simp only [ofSeq, zb] at this; rw [if_pos (by decide)] at this; exact Bool.noConfusion this
  · refine .inr fun n => noneUpTo_at f n ?_
    have := congrArg (fun x => x.c (n : Int)) h
    simp only [ofSeq, om] at this
    rw [if_neg (by omega), show ((n : Int)).toNat = n by omega] at this; exact this
  · have := congrArg (fun x => x.c m) h
    simp only [ofSeq, fin] at this
    rw [decide_eq_false (Int.lt_irrefl m)] at this
    cases Int.decLt m 0 with
    | isTrue hm => rw [if_pos hm] at this; exact absurd this (by decide)
    | isFalse hm => rw [if_neg hm] at this; exact .inl (exists_of_noneUpTo_false f _ this)

/-- **The boundary of `ℤ̄` is recognisable exactly under LPO.** -/
theorem classify_iff_LPO : (∀ x, Classified x) ↔ LPO := ⟨LPO_of_classify, classify_of_LPO⟩

end ZBar

end TDLean.Dual
