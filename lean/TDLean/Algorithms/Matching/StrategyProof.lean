/-
  TDLean.Algorithms.Matching.StrategyProof -- the Dubins–Freedman theorem: in proposer-proposing
  deferred acceptance, no proposer can get a better partner by misreporting his preferences.

  The proof goes through the *blocking lemma* (Gale–Sotomayor 1985; Roth–Sotomayor, *Two-Sided
  Matching*, Lemma 4.8 in the one-to-one form): let `μ` be the deferred-acceptance matching for
  the true preferences `P`, and `μ'` any perfect matching that some proposers (the set `M'`)
  strictly prefer to `μ`. Then some pair `(m, w)` with `m ∉ M'` blocks `μ'`.

  * If some receiver is matched under `μ'` to a member of `M'` but under `μ` to a non-member `m`,
    stability of `μ` makes `(m, w)` blocking.
  * Otherwise `μ` and `μ'` match `M'` to the same set of receivers. (The orbit of a permutation
    of `Fin n` returns to its start, found by the pigeonhole principle on the iterates: a use of
    the dynamics kit.) Look at the run of the algorithm and at the last step `t*` at which a
    member of `M'` proposes. That proposal, by `m₁` to `w = μ(m₁)`, is accepted and kept; `w` was
    already holding some `m` at least as good (for her) as her `μ'`-partner, who proposed to her
    earlier. The released `m` must propose again after `t*`, so `m ∉ M'`, and `(m, w)` blocks
    `μ'`.

  Dubins–Freedman then follows: if proposer `m₀` gains by reporting `P'`, the output `μ'` for
  `P'` is stable for `P'`; under the true `P`, `m₀ ∈ M'`, and the blocking pair `(m, w)` has
  `m ≠ m₀`, whose preferences are the same in `P'`, so it also blocks `μ'` for `P'`.

  The time-indexed reasoning uses `st P t = run (step P) t init`, the state after `t` steps,
  and `mover P t`, the proposer who moves at step `t`.
-/
import TDLean.Algorithms.Matching.GaleShapley

namespace TDLean.Algorithms.Matching

open TDLean.Dynamics

/-! ## Time-indexed runs -/

/-- The state after `t` steps. -/
def st {n : Nat} (P : Prefs n) (t : Nat) : State n := run (step P) t (State.init n)

/-- The proposer who moves at step `t` (none once the run has stopped). -/
def mover {n : Nat} (P : Prefs n) (t : Nat) : Option (Fin n) := findFin (canPropose (st P t))

theorem st_succ_none {n : Nat} {P : Prefs n} {t : Nat} (h : mover P t = none) :
    st P (t + 1) = st P t := by
  have hs : step P (st P t) = none := by
    unfold step; unfold mover at h; rw [h]
  show run (step P) (t + 1) (State.init n) = st P t
  rw [run_succ']
  show stepOrStay (step P) (st P t) = st P t
  simp only [stepOrStay, hs]

theorem st_succ_some {n : Nat} {P : Prefs n} {t : Nat} {m : Fin n} (h : mover P t = some m) :
    st P (t + 1) = propose P (st P t) m := by
  have hs : step P (st P t) = some (propose P (st P t) m) := by
    unfold step; unfold mover at h; rw [h]
  show run (step P) (t + 1) (State.init n) = _
  rw [run_succ']
  show stepOrStay (step P) (st P t) = _
  simp only [stepOrStay, hs]

theorem mover_spec {n : Nat} {P : Prefs n} {t : Nat} {m : Fin n} (h : mover P t = some m) :
    (∀ w, (st P t).holds w ≠ some m) ∧ (st P t).next m < n := by
  have hc := findFin_some (p := canPropose (st P t)) h
  unfold canPropose at hc
  cases h1 : isFree (st P t) m
  · rw [h1] at hc; exact nomatch hc
  · rw [h1] at hc
    exact ⟨(isFree_iff _ _).1 h1, of_decide_eq_true hc⟩

theorem st_inv {n : Nat} (P : Prefs n) (t : Nat) : Inv P (st P t) :=
  run_invariant (step P) (Inv P) (fun _ _ hI h => hI.step h) t (State.init n) (Inv.init P)

theorem st_final {n : Nat} (P : Prefs n) : st P (n * n) = finalState P := rfl

/-- The final partner of `m` is his last proposal. -/
theorem final_next {n : Nat} (P : Prefs n) (m : Fin n) :
    (P.pRank m ((galeShapley P).pr m)).val + 1 = (st P (n * n)).next m :=
  (finalState_inv P).held _ _ (galeShapley_holds P m)

/-! ### One step -/

theorem next_succ_le {n : Nat} (P : Prefs n) (t : Nat) (x : Fin n) :
    (st P t).next x ≤ (st P (t + 1)).next x := by
  cases h : mover P t with
  | none => rw [st_succ_none h]; exact Nat.le_refl _
  | some m =>
    rw [st_succ_some h]
    by_cases hx : x = m
    · subst hx; rw [propose_next_self]; exact Nat.le_succ _
    · rw [propose_next_ne P _ hx]; exact Nat.le_refl _

theorem next_succ_mover {n : Nat} {P : Prefs n} {t : Nat} {m : Fin n} (h : mover P t = some m) :
    (st P (t + 1)).next m = (st P t).next m + 1 := by
  rw [st_succ_some h, propose_next_self]

theorem next_succ_other {n : Nat} {P : Prefs n} {t : Nat} {x : Fin n} (h : mover P t ≠ some x) :
    (st P (t + 1)).next x = (st P t).next x := by
  cases hm : mover P t with
  | none => rw [st_succ_none hm]
  | some m =>
    rw [st_succ_some hm]
    have hx : x ≠ m := fun e => h (by rw [hm, e])
    exact propose_next_ne P _ hx

/-- A free proposer who does not move stays free. -/
theorem free_succ_other {n : Nat} {P : Prefs n} {t : Nat} {x : Fin n} (h : mover P t ≠ some x)
    (hfree : ∀ w, (st P t).holds w ≠ some x) : ∀ w, (st P (t + 1)).holds w ≠ some x := by
  cases hm : mover P t with
  | none => rw [st_succ_none hm]; exact hfree
  | some m =>
    rw [st_succ_some hm]
    have hx : m ≠ x := fun e => h (by rw [hm, e])
    intro w
    cases ha : accepts P (target P (st P t) m) m ((st P t).holds (target P (st P t) m)) with
    | false => rw [propose_holds_rej P _ m w ha]; exact hfree w
    | true =>
      rw [propose_holds_acc P _ m w ha]
      by_cases hw : w = target P (st P t) m
      · rw [if_pos hw]; exact fun e => hx (Option.some.inj e)
      · rw [if_neg hw]; exact hfree w

/-! ### Intervals of time -/

theorem next_mono {n : Nat} (P : Prefs n) (a : Nat) (x : Fin n) :
    ∀ d, (st P a).next x ≤ (st P (a + d)).next x
  | 0 => Nat.le_refl _
  | d + 1 => Nat.le_trans (next_mono P a x d) (next_succ_le P (a + d) x)

/-- If `x`'s count of proposals grows over `[a, a + d)`, he moves at some step in between. -/
theorem exists_move {n : Nat} (P : Prefs n) (a : Nat) (x : Fin n) :
    ∀ d, (st P a).next x < (st P (a + d)).next x →
      ∃ t, a ≤ t ∧ t < a + d ∧ mover P t = some x
  | 0, h => absurd h (Nat.lt_irrefl _)
  | d + 1, h => by
    cases hm : mover P (a + d) with
    | some m =>
      by_cases hx : m = x
      · subst hx; exact ⟨a + d, Nat.le_add_right a d, Nat.lt_succ_self _, hm⟩
      · have hne : mover P (a + d) ≠ some x := fun e => hx (Option.some.inj (hm.symm.trans e))
        rw [← Nat.add_assoc, next_succ_other hne] at h
        obtain ⟨t, h1, h2, h3⟩ := exists_move P a x d h
        exact ⟨t, h1, Nat.lt_succ_of_lt h2, h3⟩
    | none =>
      have hne : mover P (a + d) ≠ some x := fun e => nomatch hm.symm.trans e
      rw [← Nat.add_assoc, next_succ_other hne] at h
      obtain ⟨t, h1, h2, h3⟩ := exists_move P a x d h
      exact ⟨t, h1, Nat.lt_succ_of_lt h2, h3⟩

/-- A proposer who is free at time `a` and held at time `a + d` moved in between. -/
theorem exists_move_of_free {n : Nat} (P : Prefs n) (a : Nat) (x : Fin n)
    (hfree : ∀ w, (st P a).holds w ≠ some x) :
    ∀ d (w : Fin n), (st P (a + d)).holds w = some x →
      ∃ t, a ≤ t ∧ t < a + d ∧ mover P t = some x
  | 0, w, h => absurd h (hfree w)
  | d + 1, w, h => by
    have hrec : mover P (a + d) ≠ some x → ∃ t, a ≤ t ∧ t < a + (d + 1) ∧ mover P t = some x := by
      intro hne
      cases hs : findFin (fun v => heldBy ((st P (a + d)).holds v) x) with
      | some v =>
        have hv := (heldBy_iff _ _).1 (findFin_some (p := fun v => heldBy ((st P (a + d)).holds v) x) hs)
        obtain ⟨t, h1, h2, h3⟩ := exists_move_of_free P a x hfree d v hv
        exact ⟨t, h1, Nat.lt_succ_of_lt h2, h3⟩
      | none =>
        exfalso
        have hf : ∀ v, (st P (a + d)).holds v ≠ some x := fun v e => by
          have := findFin_none hs v
          rw [(heldBy_iff _ _).2 e] at this
          exact nomatch this
        rw [← Nat.add_assoc] at h
        exact free_succ_other hne hf w h
    cases hm : mover P (a + d) with
    | some m =>
      by_cases hx : m = x
      · subst hx; exact ⟨a + d, Nat.le_add_right a d, Nat.lt_succ_self _, hm⟩
      · exact hrec fun e => hx (Option.some.inj (hm.symm.trans e))
    | none => exact hrec fun e => nomatch hm.symm.trans e

/-! ## A generic "last time" lemma -/

/-- If `Q` holds somewhere below `T`, there is a last such time. -/
theorem exists_last (Q : Nat → Bool) : ∀ (T t : Nat), t < T → Q t = true →
    ∃ s, s < T ∧ Q s = true ∧ ∀ u, s < u → u < T → Q u = false
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | T + 1, t, ht, hq => by
    cases hT : Q T with
    | true =>
      refine ⟨T, Nat.lt_succ_self T, hT, fun u h1 h2 => absurd h2 ?_⟩
      exact Nat.not_lt.2 (Nat.succ_le_of_lt h1)
    | false =>
      have htT : t < T := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | h
        · exact h
        · subst h; rw [hT] at hq; exact nomatch hq
      obtain ⟨s, h1, h2, h3⟩ := exists_last Q T t htT hq
      refine ⟨s, Nat.lt_succ_of_lt h1, h2, fun u hu1 hu2 => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu2) with h | h
      · exact h3 u hu1 h
      · rw [h]; exact hT

/-! ## Returning orbits -/

/-- If an injective self-map `σ` of `Fin n` maps a set `S` into itself, every element of `S` has a
preimage in `S`: follow the orbit of `y` until it returns (pigeonhole on `n + 1` iterates). -/
theorem orbit_back {n : Nat} (σ : Fin n → Fin n) (hσ : ∀ a b, σ a = σ b → a = b) (S : Fin n → Bool)
    (hS : ∀ x, S x = true → S (σ x) = true) (y : Fin n) (hy : S y = true) :
    ∃ z, S z = true ∧ σ z = y := by
  have hit : ∀ k, S (iter σ k y) = true := fun k =>
    iter_invariant σ (fun x => S x = true) hS k y hy
  obtain ⟨i, j, hij, _, he⟩ := nat_pigeonhole n (fun i => (iter σ i y).val)
    (fun i _ => (iter σ i y).isLt)
  have he' : iter σ i y = iter σ j y := Fin.ext he
  have hsplit : iter σ j y = iter σ i (iter σ (j - i) y) := by
    rw [← iter_add]
    have : j - i + i = j := Nat.sub_add_cancel (Nat.le_of_lt hij)
    rw [this]
  have hback : iter σ (j - i) y = y := iter_inj σ hσ i _ _ (hsplit.symm.trans he'.symm)
  cases hd : j - i with
  | zero => exact absurd hd (Nat.sub_ne_zero_of_lt hij)
  | succ d =>
    rw [hd, iter_succ'] at hback
    exact ⟨iter σ d y, hit d, hback⟩

/-! ## The blocking lemma -/

/-- `m` strictly prefers his partner in `μ'` to his deferred-acceptance partner. -/
def gains {n : Nat} (P : Prefs n) (μ' : Matching n) (m : Fin n) : Bool :=
  decide ((P.pRank m (μ'.pr m)).val < (P.pRank m ((galeShapley P).pr m)).val)

theorem gains_iff {n : Nat} (P : Prefs n) (μ' : Matching n) (m : Fin n) :
    gains P μ' m = true ↔ (P.pRank m (μ'.pr m)).val < (P.pRank m ((galeShapley P).pr m)).val :=
  ⟨of_decide_eq_true, decide_eq_true⟩

theorem not_gains {n : Nat} {P : Prefs n} {μ' : Matching n} {m : Fin n} (h : gains P μ' m = false) :
    (P.pRank m ((galeShapley P).pr m)).val ≤ (P.pRank m (μ'.pr m)).val :=
  Nat.le_of_not_lt (of_decide_eq_false h)

/-- Case 1 of the blocking lemma: a receiver matched to a gainer in `μ'` and to a non-gainer in
the deferred-acceptance matching. -/
theorem blocking_case1 {n : Nat} (P : Prefs n) (μ' : Matching n) (w : Fin n)
    (h1 : gains P μ' (μ'.rp w) = true) (h2 : gains P μ' ((galeShapley P).rp w) = false) :
    Blocks P μ' ((galeShapley P).rp w) w := by
  have hμ := galeShapley_stable P
  have hne : (galeShapley P).rp w ≠ μ'.rp w := fun e => by rw [e, h1] at h2; exact nomatch h2
  have g1 := (gains_iff P μ' _).1 h1
  rw [μ'.pr_rp] at g1
  -- `μ` is stable, and `μ'.rp w` prefers `w`: so `w` prefers her `μ`-partner
  have hw : (P.rRank w ((galeShapley P).rp w)).val < (P.rRank w (μ'.rp w)).val := by
    have hle : (P.rRank w ((galeShapley P).rp w)).val ≤ (P.rRank w (μ'.rp w)).val :=
      Nat.le_of_not_lt fun h => hμ (μ'.rp w) w ⟨g1, h⟩
    exact Nat.lt_of_le_of_ne hle fun e => hne (P.rRank_val_inj e)
  have g2 := not_gains h2
  rw [(galeShapley P).pr_rp] at g2
  have hne2 : w ≠ μ'.pr ((galeShapley P).rp w) := fun e => by
    apply hne
    have := congrArg μ'.rp e
    rw [μ'.rp_pr] at this
    exact this.symm
  exact ⟨Nat.lt_of_le_of_ne g2 fun e => hne2 (P.pRank_val_inj e), hw⟩

/-- After the last step at which a gainer moves, gainers' proposal counts are frozen. -/
private theorem frozen {n : Nat} (P : Prefs n) (a d : Nat) (x : Fin n)
    (h : ∀ u, a ≤ u → u < a + d → mover P u ≠ some x) :
    (st P (a + d)).next x = (st P a).next x :=
  Nat.le_antisymm
    (Nat.le_of_not_lt fun hlt => by
      obtain ⟨t, h1, h2, h3⟩ := exists_move P a x d hlt
      exact h t h1 h2 h3)
    (next_mono P a x d)

/-- Case 2 of the blocking lemma: the gainers have the same partners, as a set, in both
matchings. The blocking pair is found at the last step at which a gainer proposes. -/
theorem blocking_case2 {n : Nat} (P : Prefs n) (μ' : Matching n) (m0 : Fin n)
    (hm0 : gains P μ' m0 = true)
    (hrev : ∀ w, gains P μ' ((galeShapley P).rp w) = true → gains P μ' (μ'.rp w) = true) :
    ∃ m w, Blocks P μ' m w ∧ gains P μ' m = false := by
  let μ := galeShapley P
  let T := n * n
  let Q : Nat → Bool := fun t =>
    match mover P t with
    | some m => gains P μ' m
    | none => false
  have hQs : ∀ t m, mover P t = some m → Q t = gains P μ' m := by
    intro t m h
    show (match mover P t with | some m => gains P μ' m | none => false) = _
    rw [h]
  -- some gainer moves before `T`
  have hfirst : ∃ t, t < T ∧ Q t = true := by
    have h0 : (st P 0).next m0 < (st P (0 + T)).next m0 := by
      rw [Nat.zero_add, ← final_next P m0]
      exact Nat.succ_pos _
    obtain ⟨t, _, h2, h3⟩ := exists_move P 0 m0 T h0
    refine ⟨t, by rw [Nat.zero_add] at h2; exact h2, ?_⟩
    rw [hQs t m0 h3]; exact hm0
  obtain ⟨t0, ht0, hq0⟩ := hfirst
  -- the last such step `ts`, by `m₁`
  obtain ⟨ts, hts, hq, hlast⟩ := exists_last Q T t0 ht0 hq0
  have noMove : ∀ x, gains P μ' x = true → ∀ u, ts < u → u < T → mover P u ≠ some x := by
    intro x hx u h1 h2 e
    have := hlast u h1 h2
    rw [hQs u x e, hx] at this
    exact nomatch this
  cases hmv : mover P ts with
  | none =>
    have hQ : Q ts = false := by
      show (match mover P ts with | some m => gains P μ' m | none => false) = _
      rw [hmv]
    rw [hQ] at hq; exact nomatch hq
  | some m1 =>
  have hg1 : gains P μ' m1 = true := by rw [← hQs ts m1 hmv]; exact hq
  obtain ⟨hfree1, hk1⟩ := mover_spec hmv
  let s := st P ts
  let w := target P s m1
  let d := T - (ts + 1)
  have hT : ts + 1 + d = T := Nat.add_sub_cancel' (Nat.succ_le_of_lt hts)
  have hfin : st P (ts + 1 + d) = finalState P := by rw [hT]; rfl
  -- gainers are frozen after `ts`
  have hconst : ∀ x, gains P μ' x = true → (st P T).next x = (st P (ts + 1)).next x := by
    intro x hx
    rw [← hT]
    exact frozen P (ts + 1) d x fun u h1 h2 => noMove x hx u h1 (hT ▸ h2)
  have hfinal : ∀ x, (P.pRank x (μ.pr x)).val + 1 = (st P T).next x := final_next P
  -- (A) `w` is `m₁`'s final partner
  have hA : μ.pr m1 = w := by
    apply P.pRank_val_inj
    have e1 := hfinal m1
    rw [hconst m1 hg1, next_succ_mover hmv] at e1
    rw [pRank_target P s m1 hk1]
    exact Nat.succ.inj e1
  -- (B) `w` accepts `m₁` at step `ts`
  have hacc : accepts P w m1 (s.holds w) = true := by
    cases ha : accepts P w m1 (s.holds w) with
    | true => rfl
    | false =>
      exfalso
      have hfree' : ∀ v, (st P (ts + 1)).holds v ≠ some m1 := by
        intro v
        rw [st_succ_some hmv, propose_holds_rej P _ m1 v ha]
        exact hfree1 v
      have hheld : (st P (ts + 1 + d)).holds (μ.pr m1) = some m1 := by
        rw [hfin]; exact galeShapley_holds P m1
      obtain ⟨u, h1, h2, h3⟩ := exists_move_of_free P (ts + 1) m1 hfree' d _ hheld
      exact noMove m1 hg1 u h1 (hT ▸ h2) h3
  -- (C) `w`'s partner in `μ'` is a gainer other than `m₁`, who proposed to `w` before `ts`
  let m' := μ'.rp w
  have hrpw : μ.rp w = m1 := by rw [← hA, μ.rp_pr]
  have hg' : gains P μ' m' = true := hrev w (by rw [hrpw]; exact hg1)
  have hm'1 : m' ≠ m1 := by
    intro e
    have g := (gains_iff P μ' m1).1 hg1
    have e2 : μ'.pr m1 = w := by rw [← e]; exact μ'.pr_rp w
    rw [e2, hA] at g
    exact Nat.lt_irrefl _ g
  have hmvne : ∀ x, x ≠ m1 → mover P ts ≠ some x :=
    fun x hx e => hx (Option.some.inj (hmv.symm.trans e)).symm
  have hlt' : (P.pRank m' w).val < s.next m' := by
    have g := (gains_iff P μ' m').1 hg'
    have e2 : μ'.pr m' = w := μ'.pr_rp w
    rw [e2] at g
    have e1 := hfinal m'
    rw [hconst m' hg', next_succ_other (hmvne m' hm'1)] at e1
    exact Nat.lt_of_lt_of_le g (Nat.le_of_succ_le_succ (Nat.le_succ_of_le (Nat.le_of_eq e1)))
  -- (D) so at step `ts` she holds some `m` she ranks at least as high as `m'`
  have hI := st_inv P ts
  cases hh : s.holds w with
  | none => exact absurd hh (hI.prop_held m' w hlt')
  | some m =>
  have hpref : (P.rRank w m).val ≤ (P.rRank w m').val := hI.prop_pref m' w m hlt' hh
  have hm1 : m ≠ m1 := fun e => hfree1 w (e ▸ hh)
  -- (E) `m` is released at `ts`, so moves again later: he is not a gainer
  have hfreem : ∀ v, (st P (ts + 1)).holds v ≠ some m := by
    intro v
    rw [st_succ_some hmv, propose_holds_acc P _ m1 v hacc]
    by_cases hv : v = w
    · rw [if_pos hv]; exact fun e => hm1 (Option.some.inj e).symm
    · rw [if_neg hv]
      exact fun e => hv (hI.holds_inj e hh)
  have hheldm : (st P (ts + 1 + d)).holds (μ.pr m) = some m := by
    rw [hfin]; exact galeShapley_holds P m
  obtain ⟨u, hu1, hu2, hu3⟩ := exists_move_of_free P (ts + 1) m hfreem d _ hheldm
  have hgm : gains P μ' m = false := by
    cases hgm : gains P μ' m with
    | false => rfl
    | true => exact absurd hu3 (noMove m hgm u hu1 (hT ▸ hu2))
  have hnextm : s.next m + 1 ≤ (st P T).next m := by
    have e0 : (st P (ts + 1)).next m = s.next m := next_succ_other (hmvne m hm1)
    have m1' := next_mono P (ts + 1) m (u - (ts + 1))
    have eu : ts + 1 + (u - (ts + 1)) = u := Nat.add_sub_cancel' hu1
    rw [eu, e0] at m1'
    have m2 := next_mono P (u + 1) m (T - (u + 1))
    have eT : u + 1 + (T - (u + 1)) = T := Nat.add_sub_cancel' (Nat.succ_le_of_lt (hT ▸ hu2))
    rw [eT, next_succ_mover hu3] at m2
    exact Nat.le_trans (Nat.succ_le_succ m1') m2
  -- (F) `m` prefers `w` to his partner in `μ'`, and `w` prefers `m` to hers
  have hheld := hI.held w m hh
  have hG : (P.pRank m w).val < (P.pRank m (μ'.pr m)).val := by
    have e1 := hfinal m
    have g := not_gains hgm
    have h3 : (P.pRank m w).val + 1 + 1 ≤ (P.pRank m (μ.pr m)).val + 1 := by
      rw [hheld, e1]; exact hnextm
    exact Nat.lt_of_lt_of_le (Nat.le_of_succ_le_succ h3) g
  have hmm' : m ≠ m' := fun e => by rw [e, hg'] at hgm; exact nomatch hgm
  have hF : (P.rRank w m).val < (P.rRank w (μ'.rp w)).val :=
    Nat.lt_of_le_of_ne hpref fun e => hmm' (P.rRank_val_inj e)
  exact ⟨m, w, ⟨hG, hF⟩, hgm⟩

/-- **Blocking lemma.** If some proposer strictly prefers `μ'` to the deferred-acceptance
matching, then `μ'` is blocked by a pair whose proposer does not. -/
theorem blocking_lemma {n : Nat} (P : Prefs n) (μ' : Matching n) (m0 : Fin n)
    (hm0 : gains P μ' m0 = true) :
    ∃ m w, Blocks P μ' m w ∧ gains P μ' m = false := by
  cases hc : findFin (fun w => gains P μ' (μ'.rp w) && !gains P μ' ((galeShapley P).rp w)) with
  | some w =>
    have hw : (gains P μ' (μ'.rp w) && !gains P μ' ((galeShapley P).rp w)) = true := findFin_some
      (p := fun w => gains P μ' (μ'.rp w) && !gains P μ' ((galeShapley P).rp w)) hc
    cases h1 : gains P μ' (μ'.rp w)
    · rw [h1] at hw; exact nomatch hw
    · cases h2 : gains P μ' ((galeShapley P).rp w)
      · exact ⟨_, w, blocking_case1 P μ' w h1 h2, h2⟩
      · rw [h1, h2] at hw; exact nomatch hw
  | none =>
    -- Case 2: gainers' `μ'`-partners have gainers as `μ`-partners ...
    have hcase : ∀ w, gains P μ' (μ'.rp w) = true → gains P μ' ((galeShapley P).rp w) = true :=
      fun w h => by
        have := findFin_none hc w
        rw [h] at this
        cases h2 : gains P μ' ((galeShapley P).rp w)
        · rw [h2] at this; exact nomatch this
        · rfl
    -- ... and conversely, by following orbits of `m ↦ μ(μ'(m))`
    have hrev : ∀ w, gains P μ' ((galeShapley P).rp w) = true → gains P μ' (μ'.rp w) = true := by
      intro w hw
      obtain ⟨z, hz, hσ⟩ := orbit_back (fun m => (galeShapley P).rp (μ'.pr m))
        (fun a b e => μ'.pr_inj ((galeShapley P).rp_inj e)) (gains P μ')
        (fun x hx => hcase (μ'.pr x) (by rw [μ'.rp_pr]; exact hx)) _ hw
      have : μ'.pr z = w := (galeShapley P).rp_inj hσ
      rw [← this, μ'.rp_pr]
      exact hz
    exact blocking_case2 P μ' m0 hm0 hrev

/-! ## Strategy-proofness -/

/-- **Dubins–Freedman.** Truthful reporting is a dominant strategy for proposers in
proposer-proposing deferred acceptance: if `P'` differs from the true preferences `P` only in
proposer `m₀`'s list, `m₀`'s partner under `P'` is, by his true preferences, no better than under
`P`. -/
theorem galeShapley_strategyproof {n : Nat} (P P' : Prefs n) (m0 : Fin n)
    (hp : ∀ m w, m ≠ m0 → P'.pRank m w = P.pRank m w)
    (hr : ∀ w m, P'.rRank w m = P.rRank w m) :
    (P.pRank m0 ((galeShapley P).pr m0)).val ≤ (P.pRank m0 ((galeShapley P').pr m0)).val := by
  apply Nat.le_of_not_lt
  intro hlt
  have hg : gains P (galeShapley P') m0 = true := decide_eq_true hlt
  obtain ⟨m, w, ⟨h1, h2⟩, hm⟩ := blocking_lemma P (galeShapley P') m0 hg
  have hne : m ≠ m0 := fun e => by rw [e, hg] at hm; exact nomatch hm
  apply galeShapley_stable P' m w
  refine ⟨?_, ?_⟩
  · rw [hp m w hne, hp m _ hne]; exact h1
  · rw [hr, hr]; exact h2

end TDLean.Algorithms.Matching
