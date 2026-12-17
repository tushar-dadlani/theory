/-
  TDLean.Algorithms.Matching.GaleShapley -- the proposer-proposing deferred-acceptance
  algorithm of Gale and Shapley (1962), as a discrete dynamical system, with its correctness
  proved for every input.

  State: how many proposals each proposer has made (`next m`), and which proposer each receiver
  currently holds (`holds w`). One step: the first free proposer `m` who still has someone to
  propose to proposes to the next receiver `w` on his list; `w` keeps whichever of `m` and her
  current proposer she prefers, and the other becomes (or stays) free. The process stops when no
  free proposer has anyone left to propose to.

  Proved here, for every preference profile `P` (theorem names in brackets):

  * termination within `n²` proposals: the measure "proposals still possible",
    `∑ₘ (n - next m)`, starts at `n²` and drops by one per step, so `run (step P) (n * n)` ends
    in a terminal state, and the number of proposals made is at most `n²`
    [`terminates`, `proposals_le`];
  * the result is a perfect matching: every proposer and every receiver is matched, as a
    bijection [`galeShapley`, `galeShapley_holds`, `galeShapley_bijective`];
  * stability: no blocking pair [`galeShapley_stable`, `isStable_galeShapley`];
  * proposer-optimality: every proposer is matched to his best partner among all stable
    matchings [`galeShapley_proposer_optimal`].

  The proofs are invariant arguments, packaged with the generic kit `TDLean.Dynamics.Iterate`:
  `Inv` (proposal bookkeeping) and `NoStableRejected ν` (no proposer has been rejected by his
  partner in the stable matching `ν`) are preserved by every step (`run_invariant`), and the
  measure gives termination (`run_terminal`). The only counting argument is the constructive
  pigeonhole principle `fin_inj_surj`.
-/
import TDLean.Dynamics.Iterate
import TDLean.Algorithms.Matching.Basic

namespace TDLean.Algorithms.Matching

open TDLean.Dynamics

/-! ## States and the step -/

/-- A state of deferred acceptance. -/
structure State (n : Nat) where
  /-- number of proposals proposer `m` has made (he next proposes to choice `next m`) -/
  next : Fin n → Nat
  /-- the proposer receiver `w` currently holds, if any -/
  holds : Fin n → Option (Fin n)

/-- Nobody has proposed, nobody is held. -/
def State.init (n : Nat) : State n := ⟨fun _ => 0, fun _ => none⟩

/-- `heldBy o m`: the option `o` is `some m`. -/
def heldBy {n : Nat} (o : Option (Fin n)) (m : Fin n) : Bool :=
  match o with
  | some x => decide (x = m)
  | none => false

theorem heldBy_iff {n : Nat} (o : Option (Fin n)) (m : Fin n) : heldBy o m = true ↔ o = some m := by
  cases o with
  | none => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | some x =>
    constructor
    · intro h; rw [of_decide_eq_true h]
    · intro h; cases h; exact decide_eq_true rfl

/-- Proposer `m` is free: no receiver holds him. -/
def isFree {n : Nat} (s : State n) (m : Fin n) : Bool := allFin (fun w => !heldBy (s.holds w) m)

theorem isFree_iff {n : Nat} (s : State n) (m : Fin n) :
    isFree s m = true ↔ ∀ w, s.holds w ≠ some m := by
  unfold isFree
  rw [allFin_iff]
  constructor
  · intro h w e
    have := h w
    rw [(heldBy_iff _ _).2 e] at this
    exact nomatch this
  · intro h w
    cases hb : heldBy (s.holds w) m
    · rfl
    · exact absurd ((heldBy_iff _ _).1 hb) (h w)

/-- Proposer `m` may propose: he is free and has not exhausted his list. -/
def canPropose {n : Nat} (s : State n) (m : Fin n) : Bool := isFree s m && decide (s.next m < n)

/-- `v` as an element of `Fin n`, or the default `d` if `v ≥ n`. -/
def toFin {n : Nat} (v : Nat) (d : Fin n) : Fin n := if h : v < n then ⟨v, h⟩ else d

theorem toFin_of_lt {n v : Nat} (d : Fin n) (h : v < n) : toFin v d = ⟨v, h⟩ := by
  unfold toFin; rw [dif_pos h]

/-- Does receiver `w`, currently holding `o`, accept a proposal from `m`? -/
def accepts {n : Nat} (P : Prefs n) (w m : Fin n) : Option (Fin n) → Bool
  | none => true
  | some m' => decide ((P.rRank w m).val < (P.rRank w m').val)

/-- The receiver proposer `m` proposes to next. -/
def target {n : Nat} (P : Prefs n) (s : State n) (m : Fin n) : Fin n :=
  P.pList m (toFin (s.next m) m)

/-- Proposer `m` proposes to his next choice. -/
def propose {n : Nat} (P : Prefs n) (s : State n) (m : Fin n) : State n :=
  let w := target P s m
  { next := fun x => if x = m then s.next x + 1 else s.next x
    holds := if accepts P w m (s.holds w) then (fun v => if v = w then some m else s.holds v)
             else s.holds }

/-- One step of deferred acceptance; `none` when no free proposer can propose. -/
def step {n : Nat} (P : Prefs n) (s : State n) : Option (State n) :=
  match findFin (canPropose s) with
  | none => none
  | some m => some (propose P s m)

/-- The final state: run the step `n²` times (enough, by `terminates`). -/
def finalState {n : Nat} (P : Prefs n) : State n := run (step P) (n * n) (State.init n)

/-- Total proposals made. -/
def proposals {n : Nat} (s : State n) : Nat := sumBelow s.next n

/-! ## Facts about one proposal -/

theorem step_some {n : Nat} {P : Prefs n} {s t : State n} (h : step P s = some t) :
    ∃ m, isFree s m = true ∧ s.next m < n ∧ t = propose P s m := by
  unfold step at h
  cases hf : findFin (canPropose s) with
  | none => rw [hf] at h; exact nomatch h
  | some m =>
    rw [hf] at h
    cases h
    have hc := findFin_some hf
    unfold canPropose at hc
    cases h1 : isFree s m
    · rw [h1] at hc; exact nomatch hc
    · rw [h1] at hc
      exact ⟨m, h1, of_decide_eq_true hc, rfl⟩

theorem step_none {n : Nat} {P : Prefs n} {s : State n} (h : step P s = none) (m : Fin n)
    (hm : isFree s m = true) : n ≤ s.next m := by
  unfold step at h
  cases hf : findFin (canPropose s) with
  | some x => rw [hf] at h; exact nomatch h
  | none =>
    have hc := findFin_none hf m
    unfold canPropose at hc
    rw [hm] at hc
    exact Nat.le_of_not_lt (of_decide_eq_false hc)

theorem pRank_target {n : Nat} (P : Prefs n) (s : State n) (m : Fin n) (hk : s.next m < n) :
    (P.pRank m (target P s m)).val = s.next m := by
  unfold target
  rw [toFin_of_lt m hk, P.pRank_pList]

theorem propose_next {n : Nat} (P : Prefs n) (s : State n) (m x : Fin n) :
    (propose P s m).next x = if x = m then s.next x + 1 else s.next x := rfl

theorem propose_next_self {n : Nat} (P : Prefs n) (s : State n) (m : Fin n) :
    (propose P s m).next m = s.next m + 1 := by
  rw [propose_next, if_pos rfl]

theorem propose_next_ne {n : Nat} (P : Prefs n) (s : State n) {m x : Fin n} (h : x ≠ m) :
    (propose P s m).next x = s.next x := by
  rw [propose_next, if_neg h]

theorem propose_holds_acc {n : Nat} (P : Prefs n) (s : State n) (m v : Fin n)
    (ha : accepts P (target P s m) m (s.holds (target P s m)) = true) :
    (propose P s m).holds v = if v = target P s m then some m else s.holds v := by
  show (if accepts P (target P s m) m (s.holds (target P s m)) then _ else s.holds) v = _
  rw [if_pos ha]

theorem propose_holds_rej {n : Nat} (P : Prefs n) (s : State n) (m v : Fin n)
    (ha : accepts P (target P s m) m (s.holds (target P s m)) = false) :
    (propose P s m).holds v = s.holds v := by
  show (if accepts P (target P s m) m (s.holds (target P s m)) then _ else s.holds) v = _
  rw [if_neg (by rw [ha]; exact Bool.false_ne_true)]

/-- A rejection: the receiver holds someone she ranks above the proposer. -/
theorem rej_holder {n : Nat} (P : Prefs n) (s : State n) (m : Fin n)
    (ha : accepts P (target P s m) m (s.holds (target P s m)) = false) :
    ∃ m', s.holds (target P s m) = some m' ∧
      (P.rRank (target P s m) m').val ≤ (P.rRank (target P s m) m).val := by
  cases hh : s.holds (target P s m) with
  | none => rw [hh] at ha; exact nomatch ha
  | some m' =>
    rw [hh] at ha
    exact ⟨m', rfl, Nat.le_of_not_lt (of_decide_eq_false ha)⟩

/-- An acceptance displacing `m'`: the receiver ranks the proposer above `m'`. -/
theorem acc_holder {n : Nat} (P : Prefs n) (s : State n) (m m' : Fin n)
    (ha : accepts P (target P s m) m (s.holds (target P s m)) = true)
    (hh : s.holds (target P s m) = some m') :
    (P.rRank (target P s m) m).val < (P.rRank (target P s m) m').val := by
  rw [hh] at ha
  exact of_decide_eq_true ha

/-! ## The bookkeeping invariant -/

/-- The bookkeeping invariant of deferred acceptance. -/
structure Inv {n : Nat} (P : Prefs n) (s : State n) : Prop where
  /-- nobody proposes past the end of his list -/
  next_le : ∀ m, s.next m ≤ n
  /-- a held proposer's latest proposal is to the receiver holding him -/
  held : ∀ w m, s.holds w = some m → (P.pRank m w).val + 1 = s.next m
  /-- a receiver who has been proposed to holds someone ... -/
  prop_held : ∀ m w, (P.pRank m w).val < s.next m → s.holds w ≠ none
  /-- ... whom she ranks at least as high as every proposer she has seen -/
  prop_pref : ∀ m w y, (P.pRank m w).val < s.next m → s.holds w = some y →
    (P.rRank w y).val ≤ (P.rRank w m).val

theorem Inv.init {n : Nat} (P : Prefs n) : Inv P (State.init n) where
  next_le _ := Nat.zero_le _
  held _ _ h := nomatch h
  prop_held _ _ h := absurd h (Nat.not_lt_zero _)
  prop_pref _ _ _ h := absurd h (Nat.not_lt_zero _)

/-- Each proposer is held by at most one receiver. -/
theorem Inv.holds_inj {n : Nat} {P : Prefs n} {s : State n} (hI : Inv P s) {a b x : Fin n}
    (ha : s.holds a = some x) (hb : s.holds b = some x) : a = b :=
  P.pRank_val_inj (Nat.succ.inj ((hI.held a x ha).trans (hI.held b x hb).symm))

/-- Having proposed: the new proposal or an old one. -/
theorem lt_next_propose {n : Nat} (P : Prefs n) (s : State n) {m x w : Fin n} (hk : s.next m < n)
    (h : (P.pRank x w).val < (propose P s m).next x) :
    (P.pRank x w).val < s.next x ∨ (x = m ∧ w = target P s m) := by
  by_cases hx : x = m
  · subst hx
    rw [propose_next_self] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨rfl, P.pRank_val_inj (h'.trans (pRank_target P s x hk).symm)⟩
  · rw [propose_next_ne P s hx] at h
    exact Or.inl h

theorem lt_next_of_lt {n : Nat} (P : Prefs n) (s : State n) (m x : Fin n) {v : Nat}
    (h : v < s.next x) : v < (propose P s m).next x := by
  by_cases hx : x = m
  · subst hx; rw [propose_next_self]; exact Nat.lt_succ_of_lt h
  · rw [propose_next_ne P s hx]; exact h

theorem Inv.propose {n : Nat} {P : Prefs n} {s : State n} (hI : Inv P s) {m : Fin n}
    (hfree : ∀ w, s.holds w ≠ some m) (hk : s.next m < n) : Inv P (propose P s m) := by
  have hrank := pRank_target P s m hk
  constructor
  · -- next_le
    intro x
    by_cases hx : x = m
    · subst hx; rw [propose_next_self]; exact hk
    · rw [propose_next_ne P s hx]; exact hI.next_le x
  · -- held
    intro w x hw
    cases ha : accepts P (target P s m) m (s.holds (target P s m)) with
    | false =>
      rw [propose_holds_rej P s m w ha] at hw
      have hxm : x ≠ m := fun e => hfree w (e ▸ hw)
      rw [propose_next_ne P s hxm]
      exact hI.held w x hw
    | true =>
      rw [propose_holds_acc P s m w ha] at hw
      by_cases hwt : w = target P s m
      · rw [if_pos hwt] at hw
        cases hw
        rw [propose_next_self, hwt, hrank]
      · rw [if_neg hwt] at hw
        have hxm : x ≠ m := fun e => hfree w (e ▸ hw)
        rw [propose_next_ne P s hxm]
        exact hI.held w x hw
  · -- prop_held
    intro x w hlt
    cases ha : accepts P (target P s m) m (s.holds (target P s m)) with
    | false =>
      rw [propose_holds_rej P s m w ha]
      rcases lt_next_propose P s hk hlt with h | ⟨_, hw⟩
      · exact hI.prop_held x w h
      · obtain ⟨m', hm', _⟩ := rej_holder P s m ha
        rw [hw, hm']
        exact fun h => nomatch h
    | true =>
      rw [propose_holds_acc P s m w ha]
      by_cases hwt : w = target P s m
      · rw [if_pos hwt]; exact fun h => nomatch h
      · rw [if_neg hwt]
        rcases lt_next_propose P s hk hlt with h | ⟨_, hw⟩
        · exact hI.prop_held x w h
        · exact absurd hw hwt
  · -- prop_pref
    intro x w y hlt hy
    cases ha : accepts P (target P s m) m (s.holds (target P s m)) with
    | false =>
      rw [propose_holds_rej P s m w ha] at hy
      rcases lt_next_propose P s hk hlt with h | ⟨hx, hw⟩
      · exact hI.prop_pref x w y h hy
      · obtain ⟨m', hm', hle⟩ := rej_holder P s m ha
        subst hx; subst hw
        rw [hm'] at hy
        cases hy
        exact hle
    | true =>
      rw [propose_holds_acc P s m w ha] at hy
      by_cases hwt : w = target P s m
      · rw [if_pos hwt] at hy
        cases hy
        rcases lt_next_propose P s hk hlt with h | ⟨hx, _⟩
        · -- an earlier proposer `x` of `w`: `w` held someone at least as good, and `y` beats them
          subst hwt
          cases hh : s.holds (target P s m) with
          | none => exact absurd hh (hI.prop_held x _ h)
          | some m' =>
            have h1 := hI.prop_pref x _ m' h hh
            have h2 := acc_holder P s m m' ha hh
            exact Nat.le_of_lt (Nat.lt_of_lt_of_le h2 h1)
        · rw [hx]; exact Nat.le_refl _
      · rw [if_neg hwt] at hy
        rcases lt_next_propose P s hk hlt with h | ⟨_, hw⟩
        · exact hI.prop_pref x w y h hy
        · exact absurd hw hwt

theorem Inv.step {n : Nat} {P : Prefs n} {s t : State n} (hI : Inv P s) (h : step P s = some t) :
    Inv P t := by
  obtain ⟨m, hfree, hk, rfl⟩ := step_some h
  exact hI.propose ((isFree_iff s m).1 hfree) hk

/-! ## Termination within `n²` proposals -/

/-- Proposals still possible: `∑ₘ (n - next m)`. -/
def measure {n : Nat} (s : State n) : Nat := sumBelow (fun m => n - s.next m) n

theorem measure_step {n : Nat} {P : Prefs n} {s t : State n} (h : step P s = some t) :
    measure t < measure s := by
  obtain ⟨m, _, hk, rfl⟩ := step_some h
  unfold measure
  apply sumBelow_lt (j := m) _ _ n m.isLt
  · intro x
    by_cases hx : x = m
    · subst hx; rw [propose_next_self]; exact Nat.sub_le_sub_left (Nat.le_succ _) n
    · rw [propose_next_ne P s hx]; exact Nat.le_refl _
  · rw [propose_next_self]
    exact Nat.sub_lt_sub_left hk (Nat.lt_succ_self _)

theorem measure_init (n : Nat) : measure (State.init n) = n * n :=
  sumBelow_const n n (Nat.le_refl n)

theorem proposals_step {n : Nat} {P : Prefs n} {s t : State n} (h : step P s = some t) :
    proposals t = proposals s + 1 := by
  obtain ⟨m, _, hk, rfl⟩ := step_some h
  unfold proposals
  -- one coordinate goes up by one
  have key : ∀ k, sumBelow (propose P s m).next k =
      sumBelow s.next k + (if m.val < k then 1 else 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [sumBelow, ih]
      by_cases hk' : k < n
      · rw [dif_pos hk', dif_pos hk']
        by_cases hmk : m.val = k
        · have hm : (⟨k, hk'⟩ : Fin n) = m := Fin.ext hmk.symm
          have hn1 : ¬ m.val < k := fun h => by rw [hmk] at h; exact Nat.lt_irrefl k h
          have hp1 : m.val < k + 1 := by rw [hmk]; exact Nat.lt_succ_self k
          rw [hm, propose_next_self, if_neg hn1, if_pos hp1, Nat.add_zero, Nat.add_assoc]
        · have hm : (⟨k, hk'⟩ : Fin n) ≠ m := fun e => hmk (congrArg Fin.val e).symm
          rw [propose_next_ne P s hm]
          by_cases hlt : m.val < k
          · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]; exact Nat.add_right_comm _ _ _
          · have hn : ¬ m.val < k + 1 := fun h =>
              (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).elim hlt hmk
            rw [if_neg hlt, if_neg hn, Nat.add_zero, Nat.add_zero]
      · rw [dif_neg hk', dif_neg hk']
        have h1 : m.val < k := Nat.lt_of_lt_of_le m.isLt (Nat.le_of_not_lt hk')
        rw [if_pos h1, if_pos (Nat.lt_succ_of_lt h1)]
  rw [key n, if_pos m.isLt]

/-- **Termination.** After `n²` steps no free proposer can propose. -/
theorem terminates {n : Nat} (P : Prefs n) : step P (finalState P) = none :=
  run_terminal (step P) (Inv P) measure (fun _ _ hI h => hI.step h) (fun _ _ _ h => measure_step h)
    (n * n) (State.init n) (Inv.init P) (Nat.le_of_eq (measure_init n))

theorem finalState_inv {n : Nat} (P : Prefs n) : Inv P (finalState P) :=
  run_invariant (step P) (Inv P) (fun _ _ hI h => hI.step h) (n * n) (State.init n) (Inv.init P)

/-- The number of proposals made equals the number of steps taken, at most `n²`. -/
theorem proposals_eq_steps {n : Nat} (P : Prefs n) : ∀ (k : Nat) (s : State n),
    proposals (run (step P) k s) = proposals s + steps (step P) k s
  | 0, _ => rfl
  | k + 1, s => by
    cases hs : step P s with
    | none => rw [run_of_terminal _ s hs, steps_of_terminal _ s hs]; rfl
    | some t =>
      rw [run_of_step _ s t hs, steps_of_step _ s t hs, proposals_eq_steps P k t, proposals_step hs,
        Nat.add_assoc, Nat.add_comm 1]

/-- **At most `n²` proposals.** -/
theorem proposals_le {n : Nat} (P : Prefs n) : proposals (finalState P) ≤ n * n := by
  unfold finalState
  rw [proposals_eq_steps P (n * n) (State.init n)]
  have h0 : proposals (State.init n) = 0 := by
    unfold proposals; exact (sumBelow_const 0 n (Nat.le_refl n)).trans (Nat.mul_zero n)
  rw [h0, Nat.zero_add]
  refine Nat.le_trans ?_ (Nat.le_of_eq (measure_init n))
  exact steps_le (step P) (Inv P) measure (fun _ _ hI h => hI.step h) (fun _ _ _ h => measure_step h)
    (n * n) (State.init n) (Inv.init P)

/-! ## The terminal state is a perfect matching -/

/-- At a terminal state every proposer is held by some receiver. -/
theorem all_engaged {n : Nat} {P : Prefs n} {s : State n} (hI : Inv P s) (hT : step P s = none)
    (m : Fin n) : ∃ w, s.holds w = some m := by
  cases hs : findFin (fun w => heldBy (s.holds w) m) with
  | some w => exact ⟨w, (heldBy_iff _ _).1 (findFin_some (p := fun w => heldBy (s.holds w) m) hs)⟩
  | none =>
    exfalso
    have hfree : ∀ w, s.holds w ≠ some m := fun w e => by
      have := findFin_none hs w
      rw [(heldBy_iff _ _).2 e] at this
      exact nomatch this
    have hn : n ≤ s.next m := step_none hT m ((isFree_iff s m).2 hfree)
    -- every receiver has been proposed to by `m`, so holds someone
    have hall : ∀ w, s.holds w ≠ none := fun w =>
      hI.prop_held m w (Nat.lt_of_lt_of_le (P.pRank m w).isLt hn)
    let g : Fin n → Fin n := fun w => (s.holds w).getD m
    have hg : ∀ w, s.holds w = some (g w) := fun w => by
      cases h : s.holds w with
      | none => exact absurd h (hall w)
      | some x => simp only [g, h, Option.getD_some]
    have ginj : ∀ a b, g a = g b → a = b := fun a b e => by
      have hb := hg b
      rw [← e] at hb
      exact hI.holds_inj (hg a) hb
    obtain ⟨w, hw⟩ := fin_inj_surj g ginj m
    exact hfree w (hw ▸ hg w)

/-- The receiver holding `m` (found by search). -/
def partnerOf {n : Nat} (s : State n) (m : Fin n) : Fin n :=
  match findFin (fun w => heldBy (s.holds w) m) with
  | some w => w
  | none => m

theorem partnerOf_spec {n : Nat} (s : State n) (m : Fin n) (h : ∃ w, s.holds w = some m) :
    s.holds (partnerOf s m) = some m := by
  obtain ⟨w, hw⟩ := h
  unfold partnerOf
  cases hs : findFin (fun w => heldBy (s.holds w) m) with
  | some x => exact (heldBy_iff _ _).1 (findFin_some (p := fun w => heldBy (s.holds w) m) hs)
  | none =>
    have := findFin_none hs w
    rw [(heldBy_iff _ _).2 hw] at this
    exact nomatch this

/-- At a terminal state every receiver holds someone. -/
theorem all_held {n : Nat} {P : Prefs n} {s : State n} (hI : Inv P s) (hT : step P s = none)
    (w : Fin n) : ∃ m, s.holds w = some m := by
  have hp : ∀ m, s.holds (partnerOf s m) = some m := fun m => partnerOf_spec s m (all_engaged hI hT m)
  have hinj : ∀ a b, partnerOf s a = partnerOf s b → a = b := fun a b e => by
    have ha := hp a
    rw [e, hp b] at ha
    exact (Option.some.inj ha).symm
  obtain ⟨m, hm⟩ := fin_inj_surj (partnerOf s) hinj w
  exact ⟨m, hm ▸ hp m⟩

/-- The proposer held by `w` (or `w` itself if none; never happens at a terminal state). -/
def heldOf {n : Nat} (s : State n) (w : Fin n) : Fin n := (s.holds w).getD w

theorem heldOf_spec {n : Nat} {s : State n} {w m : Fin n} (h : s.holds w = some m) :
    heldOf s w = m := by
  unfold heldOf; rw [h]; rfl

/-- The matching read off a terminal state. -/
def matchingOf {n : Nat} {P : Prefs n} (s : State n) (hI : Inv P s) (hT : step P s = none) :
    Matching n where
  pr := partnerOf s
  rp := heldOf s
  rp_pr m := heldOf_spec (partnerOf_spec s m (all_engaged hI hT m))
  pr_rp w := by
    obtain ⟨m, hm⟩ := all_held hI hT w
    rw [heldOf_spec hm]
    exact hI.holds_inj (partnerOf_spec s m (all_engaged hI hT m)) hm

/-- **Deferred acceptance**: the matching produced by the proposer-proposing algorithm. -/
def galeShapley {n : Nat} (P : Prefs n) : Matching n :=
  matchingOf (finalState P) (finalState_inv P) (terminates P)

/-- The output matches each proposer to the receiver holding him at the end. -/
theorem galeShapley_holds {n : Nat} (P : Prefs n) (m : Fin n) :
    (finalState P).holds ((galeShapley P).pr m) = some m :=
  partnerOf_spec _ m (all_engaged (finalState_inv P) (terminates P) m)

/-- **Perfect matching.** The output is a bijection between proposers and receivers. -/
theorem galeShapley_bijective {n : Nat} (P : Prefs n) :
    (∀ a b, (galeShapley P).pr a = (galeShapley P).pr b → a = b) ∧
      (∀ w, ∃ m, (galeShapley P).pr m = w) :=
  (galeShapley P).bijective

/-! ## Stability -/

/-- **Stability.** The deferred-acceptance matching has no blocking pair. -/
theorem galeShapley_stable {n : Nat} (P : Prefs n) : Stable P (galeShapley P) := by
  intro m w ⟨h1, h2⟩
  have hI := finalState_inv P
  have hm := galeShapley_holds P m
  have hw : (finalState P).holds w = some ((galeShapley P).rp w) := by
    have := galeShapley_holds P ((galeShapley P).rp w)
    rwa [(galeShapley P).pr_rp] at this
  have hlast := hI.held _ _ hm
  -- `m` proposed to `w` before his current partner, so `w` holds someone at least as good as `m`
  have hprop : (P.pRank m w).val < (finalState P).next m := by
    rw [← hlast]; exact Nat.lt_succ_of_lt h1
  have := hI.prop_pref m w _ hprop hw
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 this)

/-- The certificate check agrees: `isStable` returns `true` on every output. -/
theorem isStable_galeShapley {n : Nat} (P : Prefs n) : isStable P (galeShapley P) = true :=
  (isStable_iff P _).2 (galeShapley_stable P)

/-! ## Proposer-optimality -/

/-- No proposer has been rejected by his partner in the stable matching `ν`: if `m` has proposed
to `ν.pr m`, she still holds him. -/
def NoStableRejected {n : Nat} (P : Prefs n) (ν : Matching n) (s : State n) : Prop :=
  ∀ m, (P.pRank m (ν.pr m)).val < s.next m → s.holds (ν.pr m) = some m

theorem NoStableRejected.init {n : Nat} (P : Prefs n) (ν : Matching n) :
    NoStableRejected P ν (State.init n) := fun _ h => absurd h (Nat.not_lt_zero _)

private theorem not_blocks {n : Nat} {P : Prefs n} {ν : Matching n} (hν : Stable P ν) {m w : Fin n}
    (h1 : (P.pRank m w).val < (P.pRank m (ν.pr m)).val)
    (h2 : (P.rRank w m).val < (P.rRank w (ν.rp w)).val) : False :=
  hν m w ⟨h1, h2⟩

theorem NoStableRejected.propose {n : Nat} {P : Prefs n} {ν : Matching n} (hν : Stable P ν)
    {s : State n} (hI : Inv P s) (hJ : NoStableRejected P ν s) {m : Fin n}
    (hfree : ∀ w, s.holds w ≠ some m) (hk : s.next m < n) :
    NoStableRejected P ν (propose P s m) := by
  have hrank := pRank_target P s m hk
  -- `m` has not yet proposed to his `ν`-partner
  have hmν : s.next m ≤ (P.pRank m (ν.pr m)).val :=
    Nat.le_of_not_lt fun h => hfree _ (hJ m h)
  intro x hx
  rcases lt_next_propose P s hk hx with hold | ⟨hxm, hw⟩
  · -- an old proposal of `x` to his `ν`-partner: she held `x` and must still hold him
    have hh := hJ x hold
    have hxm : x ≠ m := fun e => hfree _ (e ▸ hh)
    cases ha : accepts P (target P s m) m (s.holds (target P s m)) with
    | false => rw [propose_holds_rej P s m _ ha]; exact hh
    | true =>
      rw [propose_holds_acc P s m _ ha]
      by_cases ht : ν.pr x = target P s m
      · exfalso
        -- `w := ν.pr x` left `x` for `m`; then `(m, w)` blocks `ν`
        have hacc := acc_holder P s m x ha (ht ▸ hh)
        have hrp : ν.rp (target P s m) = x := by rw [← ht, ν.rp_pr]
        have hne : ν.pr m ≠ target P s m := fun e => hxm (ν.pr_inj (ht.trans e.symm))
        have hlt : (P.pRank m (target P s m)).val < (P.pRank m (ν.pr m)).val := by
          rw [hrank]
          exact Nat.lt_of_le_of_ne hmν fun e => hne (P.pRank_val_inj (e.symm.trans hrank.symm))
        exact not_blocks hν hlt (by rw [hrp]; exact hacc)
      · rw [if_neg ht]; exact hh
  · -- the new proposal is to `m`'s `ν`-partner; it cannot be rejected
    subst hxm
    cases ha : accepts P (target P s x) x (s.holds (target P s x)) with
    | true => rw [propose_holds_acc P s x _ ha, if_pos hw]
    | false =>
      exfalso
      obtain ⟨m', hm', hle⟩ := rej_holder P s x ha
      have hm'x : m' ≠ x := fun e => hfree _ (e ▸ hm')
      have hlt' : (P.rRank (target P s x) m').val < (P.rRank (target P s x) x).val :=
        Nat.lt_of_le_of_ne hle fun e => hm'x (P.rRank_val_inj e)
      have hrp : ν.rp (target P s x) = x := by rw [← hw, ν.rp_pr]
      -- `m'` prefers `target` to his own `ν`-partner, since he has not reached her yet
      have hlast := hI.held _ _ hm'
      have hnot : ¬ (P.pRank m' (ν.pr m')).val < s.next m' := fun h => by
        have := hI.holds_inj (hJ m' h) hm'
        exact hm'x (ν.pr_inj (this.trans hw.symm))
      have hpref : (P.pRank m' (target P s x)).val < (P.pRank m' (ν.pr m')).val := by
        rw [← hlast] at hnot
        exact Nat.lt_of_succ_le (Nat.le_of_not_lt hnot)
      exact not_blocks hν hpref (by rw [hrp]; exact hlt')

/-- **Proposer-optimality.** Every proposer weakly prefers his deferred-acceptance partner to his
partner in any stable matching. -/
theorem galeShapley_proposer_optimal {n : Nat} (P : Prefs n) (ν : Matching n) (hν : Stable P ν)
    (m : Fin n) : (P.pRank m ((galeShapley P).pr m)).val ≤ (P.pRank m (ν.pr m)).val := by
  have hboth : Inv P (finalState P) ∧ NoStableRejected P ν (finalState P) :=
    run_invariant (step P) (fun s => Inv P s ∧ NoStableRejected P ν s)
      (fun s t ⟨hI, hJ⟩ h => by
        obtain ⟨m, hfree, hk, rfl⟩ := step_some h
        exact ⟨hI.propose ((isFree_iff s m).1 hfree) hk,
          hJ.propose hν hI ((isFree_iff s m).1 hfree) hk⟩)
      (n * n) (State.init n) ⟨Inv.init P, NoStableRejected.init P ν⟩
  have hm := galeShapley_holds P m
  have hlast := hboth.1.held _ _ hm
  by_cases h : (P.pRank m (ν.pr m)).val < (finalState P).next m
  · have := hboth.1.holds_inj hm (hboth.2 m h)
    rw [this]; exact Nat.le_refl _
  · have h' := Nat.le_of_not_lt h
    rw [← hlast] at h'
    exact Nat.le_of_succ_le h'

/-! ## The receiver-proposing version -/

/-- Deferred acceptance with the receivers proposing, read back as a matching of `P`. -/
def galeShapleyRecv {n : Nat} (P : Prefs n) : Matching n := (galeShapley P.swap).swap

theorem galeShapleyRecv_stable {n : Nat} (P : Prefs n) : Stable P (galeShapleyRecv P) :=
  (stable_swap P (galeShapleyRecv P)).1 (galeShapley_stable P.swap)

/-- **Receiver-optimality** of the receiver-proposing version. -/
theorem galeShapleyRecv_receiver_optimal {n : Nat} (P : Prefs n) (ν : Matching n)
    (hν : Stable P ν) (w : Fin n) :
    (P.rRank w ((galeShapleyRecv P).rp w)).val ≤ (P.rRank w (ν.rp w)).val :=
  galeShapley_proposer_optimal P.swap ν.swap ((stable_swap P ν).2 hν) w

end TDLean.Algorithms.Matching
