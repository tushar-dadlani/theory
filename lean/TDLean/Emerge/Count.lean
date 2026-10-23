/-
  TDLean.Emerge.Count -- **S2: counting as an invariant of distinguishable repetition** (and the counting half of S3).

  A *repetition* is a list of copies; it is *distinguishable* when the copies come from a type with a decision
  procedure for equality (`DecidableEq`) and no copy occurs twice (`ND`). Its **count** is the point of the
  succession reached by stepping once per copy (`cnt`) — no numbers involved.
  * **S2** `count_invariant`: two distinguishable repetitions with the same members have the same count,
    however they are listed. `count_mono`: inclusion of repetitions gives order of counts (counting and
    ordering agree). `count_faithful`: with a preserved succession (`Inj`, `NoRet`), equal counts mean equal
    lengths, so the count loses nothing.
  * **S3 (counting)**: each ingredient is needed.
    - `dup_breaks` (copies not distinguished): `[t]` and `[t, t]` have the same members, different counts.
    - `unit_count` (no distinction at all, a one-element type): a distinguishable repetition has at most one copy.
    - `sat_collapse` (succession not preserved, `Succ.satS`): two and three copies get the same count.
-/
import TDLean.Emerge.Succ

namespace TDLean.Emerge

variable {A X : Type}

/-- No copy occurs twice. -/
def ND : List A → Prop
  | [] => True
  | a :: r => a ∉ r ∧ ND r

/-- Remove the first occurrence. -/
def rm [DecidableEq A] (a : A) : List A → List A
  | [] => []
  | b :: r => if b = a then r else b :: rm a r

/-- **The count**: one step per copy, from the start. -/
def cnt (o : X) (s : X → X) : List A → X
  | [] => o
  | _ :: r => s (cnt o s r)

section
variable [DecidableEq A]

theorem mem_of_mem_rm {a x : A} : ∀ {l : List A}, x ∈ rm a l → x ∈ l
  | [], h => h
  | b :: r, h => by
    unfold rm at h
    cases Decidable.em (b = a) with
    | inl e => rw [if_pos e] at h; exact .tail _ h
    | inr e =>
      rw [if_neg e] at h
      cases h with
      | head => exact .head _
      | tail _ h' => exact .tail _ (mem_of_mem_rm h')

theorem mem_rm_of_ne {a x : A} (hx : x ≠ a) : ∀ {l : List A}, x ∈ l → x ∈ rm a l
  | [], h => h
  | b :: r, h => by
    unfold rm
    cases Decidable.em (b = a) with
    | inl e =>
      rw [if_pos e]
      cases h with
      | head => exact absurd e hx
      | tail _ h' => exact h'
    | inr e =>
      rw [if_neg e]
      cases h with
      | head => exact .head _
      | tail _ h' => exact .tail _ (mem_rm_of_ne hx h')

theorem not_mem_rm_self {a : A} : ∀ {l : List A}, ND l → a ∉ rm a l
  | [], _, h => nomatch h
  | b :: r, ⟨hb, hr⟩, h => by
    unfold rm at h
    cases Decidable.em (b = a) with
    | inl e => rw [if_pos e] at h; subst e; exact hb h
    | inr e =>
      rw [if_neg e] at h
      cases h with
      | head => exact e rfl
      | tail _ h' => exact not_mem_rm_self hr h'

theorem ND_rm {a : A} : ∀ {l : List A}, ND l → ND (rm a l)
  | [], _ => trivial
  | b :: r, ⟨hb, hr⟩ => by
    unfold rm
    cases Decidable.em (b = a) with
    | inl e => rw [if_pos e]; exact hr
    | inr e => rw [if_neg e]; exact ⟨fun h => hb (mem_of_mem_rm h), ND_rm hr⟩

theorem cnt_rm (o : X) (s : X → X) {a : A} : ∀ {l : List A}, a ∈ l → cnt o s l = s (cnt o s (rm a l))
  | [], h => nomatch h
  | b :: r, h => by
    unfold rm
    cases Decidable.em (b = a) with
    | inl e => rw [if_pos e]; rfl
    | inr e =>
      rw [if_neg e]
      have ha : a ∈ r := by
        cases h with
        | head => exact absurd rfl e
        | tail _ h' => exact h'
      show s (cnt o s r) = s (s (cnt o s (rm a r)))
      rw [cnt_rm o s ha]

/-- **S2: the count is an invariant of the repetition** — it depends only on which distinguishable copies
are present, not on how they are listed. -/
theorem count_invariant (o : X) (s : X → X) : ∀ {l1 l2 : List A}, ND l1 → ND l2 → (∀ x, x ∈ l1 ↔ x ∈ l2) →
    cnt o s l1 = cnt o s l2
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => nomatch (h b).mpr (.head _)
  | a :: t, l2, ⟨ha, ht⟩, h2, h => by
    have hal : a ∈ l2 := (h a).mp (.head _)
    rw [cnt_rm o s hal]
    show s (cnt o s t) = _
    congr 1
    refine count_invariant o s ht (ND_rm h2) fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · exact mem_rm_of_ne (fun (e : x = a) => ha (e ▸ hx)) ((h x).mp (.tail _ hx))
    · have hx2 := (h x).mpr (mem_of_mem_rm hx)
      cases hx2 with
      | head => exact absurd hx (not_mem_rm_self h2)
      | tail _ h' => exact h'

omit [DecidableEq A] in
theorem reach_cnt (o : X) (s : X → X) : ∀ l : List A, Reach s o (cnt o s l)
  | [] => .refl _
  | _ :: r => .step (reach_cnt o s r)

/-- **Counting and ordering agree**: a sub-repetition has a smaller (or equal) count. -/
theorem count_mono (o : X) (s : X → X) : ∀ {l1 l2 : List A}, ND l1 → ND l2 → (∀ x, x ∈ l1 → x ∈ l2) →
    Reach s (cnt o s l1) (cnt o s l2)
  | [], l2, _, _, _ => reach_cnt o s l2
  | a :: t, l2, ⟨ha, ht⟩, h2, h => by
    have hal : a ∈ l2 := h a (.head _)
    rw [cnt_rm o s hal]
    exact reach_mono (count_mono o s ht (ND_rm h2) fun x hx =>
      mem_rm_of_ne (fun (e : x = a) => ha (e ▸ hx)) (h x (.tail _ hx)))

end

/-- **The count is faithful** under a preserved succession: equal counts, equal lengths. -/
theorem count_faithful {o : X} {s : X → X} (hi : Inj s) (hr : NoRet o s) :
    ∀ l1 l2 : List A, cnt o s l1 = cnt o s l2 → l1.length = l2.length
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h.symm (hr _)
  | _ :: _, [], h => absurd h (hr _)
  | _ :: t1, _ :: t2, h => by
    have := count_faithful hi hr t1 t2 (hi _ _ h)
    simp only [List.length_cons, this]

/-! ### S3 (counting) -/

/-- **Copies not distinguished**: same members, different counts. -/
theorem dup_breaks : (∀ x, x ∈ [true] ↔ x ∈ [true, true]) ∧ cnt 0 Nat.succ [true] ≠ cnt 0 Nat.succ [true, true] := by
  refine ⟨fun x => ⟨fun h => ?_, fun h => ?_⟩, by decide⟩
  · cases h with
    | head => exact .head _
    | tail _ h' => nomatch h'
  · cases h with
    | head => exact .head _
    | tail _ h' => exact h'

/-- **No distinction at all**: over a one-element type a distinguishable repetition has at most one copy. -/
theorem unit_count : ∀ l : List Unit, ND l → l = [] ∨ l = [()]
  | [], _ => .inl rfl
  | [()], _ => .inr rfl
  | () :: () :: _, ⟨h, _⟩ => absurd (.head _) h

/-- **Succession not preserved**: two and three distinct copies get the same count. -/
theorem sat_collapse : cnt (0 : Fin 3) satS [(0 : Fin 3), 1] = cnt (0 : Fin 3) satS [(0 : Fin 3), 1, 2] := rfl

end TDLean.Emerge
