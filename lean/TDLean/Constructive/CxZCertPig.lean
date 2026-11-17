/-
  TDLean.Constructive.CxZCertPig -- **a point far from the near roots: a centre for the next Hurwitz model**
  (follow-up 6e (d), stage 4a; W812).

  * **`Cx.pig_kill`**: a finite pigeonhole. If each element of a list `L` "kills" at most one index (a decidable
    relation) and `|L| ≤ n`, some index `j ≤ n` is killed by nobody. Proved with hand-made filter lemmas
    (`flt_mem`, `flt_len`, `flt_lt`): the core `List.Nodup`/`List.range` lemmas use `Classical.choice`.
  * **`Cx.hur_cand`**: for any Hurwitz family `H` (`CxHurwitz`), among the `B + 1` rational points
    `u + k·s + iy` (`k ≤ B`, spacing `s = 5/(4S₀+4)`) one is `1/(4S₀+4)`-far from every near root of the first model
    (an approximant test of the real parts decides "far"; each root is "near" to at most one candidate), so
    `H.hgood` and `H.hmod` give **`‖G‖ ≥ 1/(E₀+1)` there**.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZCert

namespace TDLean.Constructive

open Q

set_option linter.style.longLine false

namespace Cx

/-! ## A finite pigeonhole -/

theorem flt_mem {α : Type} (p : α → Bool) : ∀ (L : List α) (a : α), a ∈ L.filter p → a ∈ L ∧ p a = true
  | [], a, h => absurd h List.not_mem_nil
  | b :: L, a, h => by
    cases hb : p b with
    | false =>
      have h' : a ∈ L.filter p := by simpa only [List.filter, hb] using h
      exact ⟨List.Mem.tail _ (flt_mem p L a h').1, (flt_mem p L a h').2⟩
    | true =>
      have h' : a ∈ b :: L.filter p := by simpa only [List.filter, hb] using h
      cases h' with
      | head => exact ⟨List.Mem.head _, hb⟩
      | tail _ h2 => exact ⟨List.Mem.tail _ (flt_mem p L a h2).1, (flt_mem p L a h2).2⟩

theorem flt_len {α : Type} (p : α → Bool) : ∀ L : List α, (L.filter p).length ≤ L.length
  | [] => Nat.le_refl _
  | b :: L => by
    cases hb : p b with
    | false => simp only [List.filter, hb, List.length_cons]; exact Nat.le_succ_of_le (flt_len p L)
    | true => simp only [List.filter, hb, List.length_cons]; exact Nat.succ_le_succ (flt_len p L)

theorem flt_lt {α : Type} (p : α → Bool) : ∀ (L : List α) (a : α), a ∈ L → p a = false → (L.filter p).length < L.length
  | [], a, h, _ => absurd h List.not_mem_nil
  | b :: L, a, h, ha => by
    cases h with
    | head => simp only [List.filter, ha, List.length_cons]; exact Nat.lt_succ_of_le (flt_len p L)
    | tail _ h2 =>
      cases hb : p b with
      | false => simp only [List.filter, hb, List.length_cons]; exact Nat.lt_succ_of_le (flt_len p L)
      | true => simp only [List.filter, hb, List.length_cons]; exact Nat.succ_lt_succ (flt_lt p L a h2 ha)

/-- **Pigeonhole**: each element of `L` kills at most one index; `|L| ≤ n` ⇒ some index `j ≤ n` survives. -/
theorem pig_kill {α : Type} (K : α → Nat → Prop) [∀ a j, Decidable (K a j)]
    (hK : ∀ a j1 j2, K a j1 → K a j2 → j1 = j2) :
    ∀ (n : Nat) (L : List α), L.length ≤ n → ∃ j, j ≤ n ∧ ∀ a, a ∈ L → ¬ K a j
  | n, L, hl => by
    by_cases h : ∃ a, a ∈ L ∧ K a n
    · obtain ⟨a0, ha0, hk0⟩ := h
      have hlt := flt_lt (fun a => !decide (K a n)) L a0 ha0 (by simp only [decide_eq_true hk0, Bool.not_true])
      cases n with
      | zero => exact absurd hlt (by omega)
      | succ n =>
        obtain ⟨j, hj, hall⟩ := pig_kill K hK n (L.filter (fun a => !decide (K a (n + 1)))) (by omega)
        refine ⟨j, Nat.le_succ_of_le hj, fun b hb hkj => ?_⟩
        by_cases hbn : K b (n + 1)
        · exact absurd (hK _ _ _ hkj hbn) (by omega)
        · have hbf : b ∈ L.filter (fun a => !decide (K a (n + 1))) := by
            exact List.mem_filter.2 ⟨hb, by simp only [decide_eq_false hbn, Bool.not_false]⟩
          exact hall b hbf hkj
    · exact ⟨n, Nat.le_refl _, fun a ha hk => h ⟨a, ha, hk⟩⟩
termination_by n => n

/-! ## The candidates -/

/-- The candidate spacing `5/(N+1)`. -/
abbrev cs (N : Nat) : Q := mq 5 * invSucc N

/-- The `k`-th candidate `u + k·s + iy`. -/
abbrev cand (N : Nat) (u y : Q) (k : Nat) : Cx := ctr (u + mq k * cs N) y

/-- "Near" (the killing relation): the approximant of `Re a` at level `N` is within `2/(N+1)` of the candidate. -/
abbrev cNear (N : Nat) (u : Q) (a : Cx) (k : Nat) : Prop :=
  ¬ Q.Le (invSucc N + invSucc N) (Q.abs (u + mq k * cs N + -(a.re.seq N)))

theorem cn_bounds {N : Nat} {u : Q} {a : Cx} {k : Nat} (h : cNear N u a k) :
    Q.Le (-(invSucc N + invSucc N)) (u + mq k * cs N + -(a.re.seq N)) ∧
      Q.Le (u + mq k * cs N + -(a.re.seq N)) (invSucc N + invSucc N) :=
  qabs_lo (Q.le_of_lt (Q.lt_of_not_le h))

theorem cs_gap (N d : Nat) : Q.Le (cs N) (mq (d + 1) * cs N) := by
  refine Q.le_trans (Q.le_of_eqv (show Q.Eqv (cs N) (1 * cs N) by unfold cs; qeq)) ?_
  exact Q.mul_le_mul (by decide) (show Q.Le 1 (mq (d + 1)) by unfold mq ofInt Q.Le; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega) (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) (Q.le_refl _)

theorem cs_big (N : Nat) : ¬ Q.Le (cs N) ((invSucc N + invSucc N) + (invSucc N + invSucc N)) := by
  intro h
  have h2 := Q.le_of_le_of_eqv h (show Q.Eqv ((invSucc N + invSucc N) + (invSucc N + invSucc N)) (mq 4 * invSucc N) by qeq)
  unfold cs mq ofInt invSucc Q.Le at h2; simp only [mul_num, mul_den] at h2; push_cast at h2; omega

/-- Each root is near at most one candidate. -/
theorem cn_unique (N : Nat) (u : Q) (a : Cx) (k1 k2 : Nat) (h1 : cNear N u a k1) (h2 : cNear N u a k2) : k1 = k2 := by
  have key : ∀ i j, i < j → cNear N u a i → cNear N u a j → False := fun i j hij hi hj => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have bi := cn_bounds hi
    have bj := cn_bounds hj
    have hsum := Q.add_le_add bj.2 (qneg_mono bi.1)
    have e : Q.Eqv ((u + mq (i + d + 1) * cs N + -(a.re.seq N)) + -(u + mq i * cs N + -(a.re.seq N))) (mq (d + 1) * cs N) := by
      unfold cs; qeq
    have e2 : Q.Eqv (-(-(invSucc N + invSucc N))) (invSucc N + invSucc N) := by qeq
    exact cs_big N (Q.le_trans (cs_gap N d) (Q.le_of_eqv_of_le e (Q.le_of_le_of_eqv hsum (Q.add_respects (Q.eqv_refl _) e2))))
  rcases Nat.lt_trichotomy k1 k2 with h | h | h
  · exact (key _ _ h h1 h2).elim
  · exact h
  · exact (key _ _ h h2 h1).elim

/-- A candidate not near a root is `1/(N+1)` away from it. -/
theorem cn_far {N : Nat} {u y : Q} {a : Cx} {k : Nat} (h : ¬ cNear N u a k) :
    R.Le (R.ofQ (invSucc N)) (norm (cand N u y k + -a)) := by
  have h' : Q.Le (invSucc N + invSucc N) (Q.abs (u + mq k * cs N + -(a.re.seq N))) := Decidable.of_not_not h
  -- `|p − a| ≥ |p − a_N| − |a_N − a|`
  have hq : R.Eqv (R.abs (R.ofQ (u + mq k * cs N + -(a.re.seq N)))) (R.ofQ (Q.abs (u + mq k * cs N + -(a.re.seq N)))) :=
    RE.eqv [] (e1 := .abs (.const _)) (e2 := .const _) fun _ => Q.eqv_refl _
  have e : R.Eqv (R.ofQ (u + mq k * cs N + -(a.re.seq N))) ((R.ofQ (u + mq k * cs N) + -a.re) + (a.re + -R.ofQ (a.re.seq N))) :=
    RE.eqv [a.re] (e1 := .const _) (e2 := .add (.add (.const (u + mq k * cs N)) (.neg (.var 0))) (.add (.var 0) (.neg (.const (a.re.seq N)))))
      fun v => by qrc
  have t := R.le_trans (R.le_of_eqv (R.abs_respects e)) (R.abs_add_le _ _)
  have hs : R.Le (R.abs (a.re + -R.ofQ (a.re.seq N))) (R.ofQ (invSucc N)) :=
    R.le_of_eqv_of_le (R.abs_sub_comm' _ _) (abs_seq_le a.re N)
  have t2 := R.le_trans (R.ofQ_le h') (R.le_trans (R.le_of_eqv (R.eqv_symm hq)) (R.le_trans t (R.add_le_add (R.le_refl _) hs)))
  have t3 : R.Le (R.ofQ (invSucc N)) (R.abs (R.ofQ (u + mq k * cs N) + -a.re)) := by
    refine R.le_of_sub_nonneg (R.le_trans (R.sub_nonneg t2) (R.le_of_eqv ?_))
    exact RE.eqv [R.abs (R.ofQ (u + mq k * cs N) + -a.re)] (e1 := .add (.add (.var 0) (.const (invSucc N)))
      (.neg (.const (invSucc N + invSucc N)))) (e2 := .add (.var 0) (.neg (.const (invSucc N)))) fun v => by qrc
  exact R.le_trans t3 (abs_re_le _)

/-! ## A good candidate for any Hurwitz family -/

variable {G : Cx → Cx}

/-- **Among the `B+1` candidates one is far from all near roots, so `‖G‖ ≥ 1/(E₀+1)` there.** -/
theorem hur_cand (H : HurM G) (u y : Q)
    (hwin : ∀ k, k ≤ H.B → H.W.In (cand (4 * Sc H.S0 0 + 3) u y k)) :
    ∃ k, k ≤ H.B ∧ R.Le (R.ofQ (invSucc (H.E 0))) (norm (G (cand (4 * Sc H.S0 0 + 3) u y k))) := by
  obtain ⟨k, hkB, hall⟩ := pig_kill (cNear (4 * Sc H.S0 0 + 3) u) (cn_unique _ u) H.B (H.Near 0) (H.nearLen 0)
  refine ⟨k, hkB, ?_⟩
  have hW := hwin k hkB
  have hgd := H.hgood 0 _ hW (fun a ha => cn_far (y := y) (hall a ha))
  have hmd := H.hmod 0 _ hW
  refine R.le_trans ?_ (sub_le_norm hmd)
  refine R.le_trans ?_ (R.add_le_add hgd (R.le_refl _))
  exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (H.E 0)))
    (e2 := .add (.const (mq 2 * invSucc (H.E 0))) (.neg (.const (invSucc (H.E 0))))) fun _ => by simp only [RE.ev]; qeq)

end Cx

end TDLean.Constructive
