/-
  TDLean.Topology3D.SCComplete -- completeness of the SC witness format (M2).

  `SC T` (a checked list of products of conjugated relators) is not only sound for the word-problem
  semantics (`checkSC_sound`) but complete: `SC_iff_SCsem : SC T ↔ SCsem T.pres`. So the Σ⁰₁ witness is
  exactly "the edge-path group is trivial" in the inductive semantics, with no loss.

  Ingredients:
  * free reduction as a fold of `pushL` over a reduced stack; one free cancellation does not change the
    result (`freeRed_red`), so `Equiv [] u v → freeRed u = freeRed v` (`freeRed_of_free`); with
    `freeRed_equiv` this makes `freeRed` a complete invariant of free equality;
  * every derivation `Equiv R u v` yields a product of conjugated relators `p` with `p v` freely equal
    to `u` (`equiv_cert`), by induction on the derivation.
-/
import TDLean.Topology3D.SC

namespace TDLean.Topology3D

/-! ### Free reduction as a fold over a reduced stack -/

/-- `x == x`, proved via `beq_iff_eq` (mathlib/core's `beq_self_eq_true` pulls in `Classical.choice`
through its `ReflBEq` instance path). -/
theorem beqSelf {α : Type} [BEq α] [LawfulBEq α] (x : α) : (x == x) = true := beq_iff_eq.2 rfl

/-- Push one letter onto a stack (top = head), cancelling if possible. -/
def pushL : List Int → Int → List Int
  | [], x => [x]
  | y :: s, x => if y == -x then s else x :: y :: s

theorem freeRedAux_eq_foldl : ∀ (s w : List Int), freeRedAux s w = (w.foldl pushL s).reverse
  | s, [] => rfl
  | [], x :: w => by simp only [freeRedAux, List.foldl_cons, pushL]; exact freeRedAux_eq_foldl [x] w
  | y :: s, x :: w => by
    simp only [freeRedAux, List.foldl_cons, pushL]
    cases y == -x with
    | true => exact freeRedAux_eq_foldl s w
    | false => exact freeRedAux_eq_foldl (x :: y :: s) w

theorem freeRed_eq_foldl (w : Word) : freeRed w = (w.foldl pushL []).reverse := freeRedAux_eq_foldl [] w

/-- A stack with no cancelling adjacent pair. -/
def RedS : List Int → Prop
  | y :: z :: s => y ≠ -z ∧ RedS (z :: s)
  | _ => True

theorem RedS.tail : ∀ {y : Int} {s : List Int}, RedS (y :: s) → RedS s
  | _, [], _ => trivial
  | _, _ :: _, h => h.2

theorem pushL_true {y x : Int} (s : List Int) (h : (y == -x) = true) : pushL (y :: s) x = s := by
  show (if (y == -x) = true then s else x :: y :: s) = s
  rw [if_pos h]

theorem pushL_false {y x : Int} (s : List Int) (h : (y == -x) = false) :
    pushL (y :: s) x = x :: y :: s := by
  show (if (y == -x) = true then s else x :: y :: s) = x :: y :: s
  rw [h]; rfl

theorem RedS_pushL : ∀ (s : List Int) (x : Int), RedS s → RedS (pushL s x)
  | [], _, _ => trivial
  | y :: s, x, h => by
    cases hb : y == -x with
    | true => rw [pushL_true s hb]; exact RedS.tail h
    | false =>
      rw [pushL_false s hb]
      have hne : y ≠ -x := fun e => by rw [e, beqSelf] at hb; exact Bool.noConfusion hb
      refine ⟨fun e => hne ?_, h⟩
      rw [e, Int.neg_neg]

theorem RedS_foldl : ∀ (w : List Int) (s : List Int), RedS s → RedS (w.foldl pushL s)
  | [], _, h => h
  | x :: w, s, h => RedS_foldl w (pushL s x) (RedS_pushL s x h)

theorem neg_neg_beq (x : Int) : (x == -(-x)) = true := by rw [Int.neg_neg]; exact beqSelf x

/-- Pushing `x` then `x⁻¹` onto a reduced stack changes nothing. -/
theorem pushL_pushL_neg : ∀ (s : List Int) (x : Int), RedS s → pushL (pushL s x) (-x) = s
  | [], x, _ => pushL_true [] (neg_neg_beq x)
  | y :: s, x, h => by
    cases hb : y == -x with
    | true =>
      have hy : y = -x := eq_of_beq hb
      rw [pushL_true s hb]
      cases s with
      | nil => rw [hy]; rfl
      | cons z s =>
        have hz : (z == -(-x)) = false := by
          rw [Int.neg_neg]
          cases hz' : z == x with
          | false => rfl
          | true => exact absurd (by rw [hy, eq_of_beq hz']) h.1
        rw [pushL_false s hz, hy]
    | false => rw [pushL_false s hb, pushL_true _ (neg_neg_beq x)]

theorem freeRed_red (u v : Word) (x : Int) : freeRed (u ++ x :: -x :: v) = freeRed (u ++ v) := by
  rw [freeRed_eq_foldl, freeRed_eq_foldl, List.foldl_append, List.foldl_append, List.foldl_cons,
    List.foldl_cons, pushL_pushL_neg _ x (RedS_foldl u [] trivial)]

/-- Free equality (`Equiv` with no relators) preserves the free reduction. -/
theorem freeRed_of_free {u v : Word} (h : Equiv [] u v) : freeRed u = freeRed v := by
  induction h with
  | refl => rfl
  | step s =>
    cases s with
    | red u v x => exact freeRed_red u v x
    | rel _ _ _ hr => exact absurd hr (List.not_mem_nil)
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- `freeRed` is a complete invariant of free equality. -/
theorem free_iff_freeRed (u v : Word) : Equiv [] u v ↔ freeRed u = freeRed v :=
  ⟨freeRed_of_free, equiv_of_freeRed_eq []⟩

/-! ### Certificates from derivations -/

theorem prodCert_append (R : List Word) : ∀ (c d : ConjCert) (p q : Word),
    prodCert R c = some p → prodCert R d = some q → prodCert R (c ++ d) = some (p ++ q)
  | [], d, p, q, hc, hd => by
    simp only [prodCert, Option.some.injEq] at hc; subst hc; simpa using hd
  | x :: c, d, p, q, hc, hd => by
    simp only [prodCert] at hc
    split at hc
    · rename_i u v hu hv
      simp only [Option.some.injEq] at hc
      subst hc
      simp only [List.cons_append, prodCert, hu, prodCert_append R c d v q hv hd, List.append_assoc]
    · simp at hc

theorem prodCert_invCert (R : List Word) : ∀ (c : ConjCert) (p : Word),
    prodCert R c = some p → prodCert R (invCert c) = some (invW p)
  | [], p, h => by simp only [prodCert, Option.some.injEq] at h; subst h; rfl
  | x :: c, p, h => by
    simp only [prodCert] at h
    split at h
    · rename_i u v hu hv
      simp only [Option.some.injEq] at h
      subst h
      have hinv : invCert (x :: c) = invCert c ++ [(x.1, x.2.1, !x.2.2)] := by
        simp [invCert]
      rw [hinv, invW_append]
      apply prodCert_append R _ _ _ _ (prodCert_invCert R c v hv)
      obtain ⟨w, j, e⟩ := x
      simp only [conjWord, Option.map_eq_some_iff] at hu
      obtain ⟨r, hr, rfl⟩ := hu
      simp only [prodCert, conjWord, hr, Option.map_some, List.append_nil]
      cases e with
      | true => simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, invW_append, invW_invW,
          List.append_assoc]
      | false => simp only [Bool.not_false, Bool.false_eq_true, ite_false, ite_true, invW_append, invW_invW,
          List.append_assoc]
    · simp at h

theorem exists_nthL {α : Type} : ∀ (l : List α) (x : α), x ∈ l → ∃ j, nthL l j = some x
  | [], _, h => absurd h List.not_mem_nil
  | y :: l, x, h => by
    cases List.mem_cons.1 h with
    | inl e => exact ⟨0, by rw [e]; rfl⟩
    | inr e =>
      obtain ⟨j, hj⟩ := exists_nthL l x e
      exact ⟨j + 1, hj⟩

theorem free_invW_mul (w : Word) : Equiv [] (invW w ++ w) [] := by
  have := Equiv.mul_inv (R := []) (invW w)
  rwa [invW_invW] at this

/-- **Every derivation is witnessed by a product of conjugated relators**: if `u = v` in `⟨gens | R⟩`
then some checked product `p` has `p v` freely equal to `u`. -/
theorem equiv_cert (R : List Word) {u v : Word} (h : Equiv R u v) :
    ∃ (c : ConjCert) (p : Word), prodCert R c = some p ∧ Equiv [] (p ++ v) u := by
  induction h with
  | refl u => exact ⟨[], [], rfl, Equiv.refl _⟩
  | step s =>
    cases s with
    | red a b x => exact ⟨[], [], rfl, Equiv.symm (Equiv.red a b x)⟩
    | rel a b r hr =>
      -- p = a r⁻¹ a⁻¹, and a r⁻¹ a⁻¹ a r b is freely a b.
      obtain ⟨j, hj⟩ := exists_nthL R r hr
      refine ⟨[(a, j, true)], a ++ invW r ++ invW a ++ [], ?_, ?_⟩
      · simp only [prodCert, conjWord, hj, Option.map_some, ite_true]
      · have h1 : Equiv [] ((a ++ invW r) ++ (invW a ++ a) ++ (r ++ b)) ((a ++ invW r) ++ [] ++ (r ++ b)) :=
          Equiv.congr_mul _ _ (free_invW_mul a)
        have h2 : Equiv [] (a ++ (invW r ++ r) ++ b) (a ++ [] ++ b) :=
          Equiv.congr_mul _ _ (free_invW_mul r)
        simp only [List.append_assoc, List.append_nil] at h1 h2 ⊢
        exact Equiv.trans h1 h2
  | @symm a b _ ih =>
    obtain ⟨c, p, hc, hp⟩ := ih
    refine ⟨invCert c, invW p, prodCert_invCert R c p hc, ?_⟩
    have h1 := Equiv.congr_mul (invW p) [] (Equiv.symm hp)
    have h2 := Equiv.congr_mul [] b (free_invW_mul p)
    simp only [List.append_assoc, List.append_nil, List.nil_append] at h1 h2 ⊢
    exact Equiv.trans h1 h2
  | trans _ _ ih1 ih2 =>
    obtain ⟨c, p, hc, hp⟩ := ih1
    obtain ⟨d, q, hd, hq⟩ := ih2
    refine ⟨c ++ d, p ++ q, prodCert_append R c d p q hc hd, ?_⟩
    have h1 := Equiv.congr_mul p [] hq
    simp only [List.append_assoc, List.append_nil] at h1 hp ⊢
    exact Equiv.trans h1 hp

theorem checkGen_complete (R : List Word) (i : Nat) (h : Equiv R (gen i) []) :
    ∃ c, checkGen R i c = true := by
  obtain ⟨c, p, hc, hp⟩ := equiv_cert R h
  refine ⟨c, ?_⟩
  have hf : freeRed p = gen i := by
    have := freeRed_of_free hp
    rw [List.append_nil] at this
    exact this
  simp only [checkGen, hc, hf, beqSelf]

theorem exists_checkFrom (R : List Word) : ∀ (k i : Nat),
    (∀ j, i ≤ j → j < i + k → Equiv R (gen j) []) → ∃ W : SCWitness, W.length = k ∧ checkFrom R i W = true
  | 0, _, _ => ⟨[], rfl, rfl⟩
  | k + 1, i, h => by
    obtain ⟨c, hc⟩ := checkGen_complete R i (h i (Nat.le_refl i) (Nat.lt_add_of_pos_right (Nat.succ_pos k)))
    obtain ⟨W, hW, hW'⟩ := exists_checkFrom R k (i + 1) (fun j hj hj' =>
      h j (Nat.le_of_succ_le hj) (by rw [Nat.add_assoc, Nat.add_comm 1 k] at hj'; exact hj'))
    exact ⟨c :: W, by rw [List.length_cons, hW], by simp only [checkFrom, hc, hW', Bool.and_self]⟩

/-- **Completeness of the SC witness format.** -/
theorem checkSCPres_complete (P : Pres) (h : SCsem P) : ∃ W, checkSCPres P W = true := by
  obtain ⟨W, hW, hW'⟩ := exists_checkFrom P.rels P.ngen 0 (fun j _ hj => h j (by rw [Nat.zero_add] at hj; exact hj))
  exact ⟨W, by simp only [checkSCPres, hW, beqSelf, hW', Bool.and_self]⟩

/-- **`SC` is exactly triviality of the edge-path group** (in the inductive word-problem semantics). -/
theorem SC_iff_SCsem (T : Cx) : SC T ↔ SCsem T.pres :=
  ⟨SC.sem, checkSCPres_complete T.pres⟩

end TDLean.Topology3D
