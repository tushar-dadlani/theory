/-
  TDLean.PureReal.CPigeon308 -- **H357: choosing a height away from finitely many roots, with no axioms at all** (the
  parts of `TDLean.Constructive.CxPigeon`, `CxPolyLine`, `CxPigData` and `CxPolyPt` that the Hurwitz chain uses): a
  list of length `≤ B` misses some `i ≤ B` (`C.pg_kill`), splitting a root product by a filter
  (`C.prodLin_filter`), rounding and uniqueness (`C.pg_unique`), the height pigeonhole (`C.pgFind_spec`), its data form
  (`C.dpig_spec`), and the polynomial bounds on a line (`C.poly_pt`). The list lemmas are proved by structural recursion
  (`List.mem_filter` and `List.length_filter_le` carry `propext`).

  Guards: `TDLean/Audit/PureRealWave457.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CPolyLow308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## Lists (structural recursion) -/

theorem filter_len_le {α : Type} (p : α → Bool) : ∀ l : List α, (l.filter p).length ≤ l.length
  | [] => Nat.le_refl _
  | a :: t => by
    unfold List.filter
    cases p a
    · exact Nat.le_succ_of_le (filter_len_le p t)
    · exact Nat.succ_le_succ (filter_len_le p t)

theorem filter_len_lt {α : Type} (p : α → Bool) : ∀ (l : List α) (x : α), x ∈ l → p x = false →
    (l.filter p).length < l.length
  | [], _, h, _ => absurd h List.not_mem_nil
  | a :: t, x, h, hx => by
    cases h with
    | head => unfold List.filter; rw [hx]; exact Nat.lt_succ_of_le (filter_len_le p t)
    | tail _ e =>
      unfold List.filter
      cases p a
      · exact Nat.lt_succ_of_lt (filter_len_lt p t x e hx)
      · exact Nat.succ_lt_succ (filter_len_lt p t x e hx)

theorem mem_filter_of {α : Type} {p : α → Bool} : ∀ {l : List α} {x : α}, x ∈ l → p x = true → x ∈ l.filter p
  | [], _, h, _ => absurd h List.not_mem_nil
  | a :: t, x, h, hx => by
    unfold List.filter
    cases h with
    | head => rw [hx]; exact List.mem_cons_self
    | tail _ e =>
      cases p a
      · exact mem_filter_of e hx
      · exact List.mem_cons_of_mem _ (mem_filter_of e hx)

theorem mem_of_mem_filter {α : Type} {p : α → Bool} : ∀ {l : List α} {x : α}, x ∈ l.filter p → x ∈ l ∧ p x = true
  | [], _, h => absurd h List.not_mem_nil
  | a :: t, x, h => by
    unfold List.filter at h
    cases hpa : p a
    · rw [hpa] at h; exact ⟨List.mem_cons_of_mem _ (mem_of_mem_filter h).1, (mem_of_mem_filter h).2⟩
    · rw [hpa] at h
      cases h with
      | head => exact ⟨List.mem_cons_self, hpa⟩
      | tail _ e => exact ⟨List.mem_cons_of_mem _ (mem_of_mem_filter e).1, (mem_of_mem_filter e).2⟩

theorem pg_filter_sublist {α : Type} (p : α → Bool) : ∀ L : List α, (L.filter p).Sublist L
  | [] => List.Sublist.slnil
  | a :: L => by
    unfold List.filter
    cases p a
    · exact List.Sublist.cons a (pg_filter_sublist p L)
    · exact List.Sublist.cons₂ a (pg_filter_sublist p L)

/-- **Pigeonhole**: each element of `L` kills at most one index; `|L| ≤ n` ⇒ some index `j ≤ n` survives
  (by structural recursion on `n`). -/
theorem pg_kill {α : Type} (K : α → Nat → Prop) [∀ a j, Decidable (K a j)]
    (hK : ∀ a j1 j2, K a j1 → K a j2 → j1 = j2) :
    ∀ (n : Nat) (L : List α), L.length ≤ n → ∃ j, j ≤ n ∧ ∀ a, a ∈ L → ¬ K a j
  | 0, [], _ => ⟨0, Nat.le_refl 0, fun _ h => absurd h List.not_mem_nil⟩
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, L, hl =>
    match List.decidableBEx (fun a => K a (n + 1)) L with
    | isTrue h => by
      obtain ⟨a0, ha0, hk0⟩ := h
      have hlt := filter_len_lt (fun a => !decide (K a (n + 1))) L a0 ha0 (by show (!decide (K a0 (n + 1))) = false; rw [decide_eq_true hk0]; rfl)
      obtain ⟨j, hj, hall⟩ := pg_kill K hK n (L.filter (fun a => !decide (K a (n + 1))))
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hl))
      refine ⟨j, Nat.le_succ_of_le hj, fun b hb hkj => ?_⟩
      match (inferInstance : Decidable (K b (n + 1))) with
      | isTrue hbn => exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hj (Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
          (Nat.le_of_eq (hK _ _ _ hbn hkj))))
      | isFalse hbn => exact hall b (mem_filter_of hb (by show (!decide (K b (n + 1))) = true; rw [decide_eq_false hbn]; rfl)) hkj
    | isFalse h => ⟨n + 1, Nat.le_refl _, fun a ha hk => h ⟨a, ha, hk⟩⟩

theorem prodLin_filter (f : C → Bool) (x : C) : ∀ zs : List C,
    Eqv (prodLin zs x) (prodLin (zs.filter f) x * prodLin (zs.filter (fun a => !f a)) x)
  | [] => eqv_symm (mul_one_eqv _)
  | a :: zs => by
    have ih := prodLin_filter f x zs
    unfold List.filter
    cases f a
    · exact eqv_trans (mul_respects (eqv_refl _) ih) (jl1 x a _ _)
    · exact eqv_trans (mul_respects (eqv_refl _) ih) (jl2 x a _ _)

/-! ## The rational nearness test -/

/-- The rational nearness test. -/
def nearB (N : Nat) (τ : Q) (a : C) : Bool := decide (Q.Le ((normSq a).seq N) τ)

theorem near_bd {N : Nat} {τ ρ : Q} (hτ : R.Le (R.ofQ τ + R.ofQ (invSucc N)) (R.ofQ ρ * R.ofQ ρ)) {a : C}
    (h : nearB N τ a = true) : R.Le (normSq a) (R.ofQ ρ * R.ofQ ρ) :=
  R.le_trans (R.upper_seq _ N) (R.le_trans (R.add_le_add (R.ofQ_le (of_decide_eq_true h)) (R.le_refl _)) hτ)

theorem far_bd {N : Nat} {τ c : Q} (hc : R.Le (R.ofQ c) (R.ofQ τ + -R.ofQ (invSucc N))) {a : C}
    (h : (!nearB N τ a) = true) : R.Le (R.ofQ c) (normSq a) := by
  have h1 : ¬ Q.Le ((normSq a).seq N) τ := by
    intro hl
    have e : nearB N τ a = true := decide_eq_true hl
    rw [e] at h; exact Bool.noConfusion h
  exact R.le_trans hc (R.le_trans (R.add_le_add (R.ofQ_le (Q.le_of_lt (Q.lt_of_not_le h1))) (R.le_refl _))
    (R.lower_seq _ N))

/-! ## The data pigeonhole (without rounding) -/

/-- The candidate heights `y₀ + i/(S+1)`. -/
abbrev pgH (y0 : Q) (S i : Nat) : Q := y0 + qn i * invSucc S

/-- `a` kills the index `i`: the approximant of `co a` lies within `1/(2(S+1))` of the height `i`. -/
abbrev pgBad (co : C → R) (S N : Nat) (y0 : Q) (a : C) (i : Nat) : Prop :=
  Q.Lt (Q.abs ((co a).seq N + -pgH y0 S i)) (invSucc 1 * invSucc S)

/-- All elements of a list pass a Boolean test. -/
def pgAll (p : C → Bool) : List C → Bool
  | [] => true
  | a :: L => p a && pgAll p L

theorem pgAll_mem {p : C → Bool} : ∀ {L : List C}, pgAll p L = true → ∀ a, a ∈ L → p a = true
  | [], _, _, h => absurd h List.not_mem_nil
  | b :: L, h, a, ha => by
    cases hb : p b with
    | false => rw [pgAll, hb] at h; exact Bool.noConfusion h
    | true =>
      have hL : pgAll p L = true := by rw [pgAll, hb] at h; exact h
      cases ha with
      | head => exact hb
      | tail _ e => exact pgAll_mem hL a e

theorem pgAll_of {p : C → Bool} : ∀ {L : List C}, (∀ a, a ∈ L → p a = true) → pgAll p L = true
  | [], _ => rfl
  | b :: L, h => by
    show (p b && pgAll p L) = true
    rw [h b List.mem_cons_self, pgAll_of (fun a ha => h a (List.mem_cons_of_mem _ ha))]; rfl

/-- The index `i` is good: no point kills it. -/
def pgGood (co : C → R) (S N : Nat) (y0 : Q) (L : List C) (i : Nat) : Bool :=
  pgAll (fun a => !decide (pgBad co S N y0 a i)) L

/-- Search upward from `i` for a good index, with `f` more steps. -/
def pgFind (g : Nat → Bool) : Nat → Nat → Nat
  | 0, i => i
  | f + 1, i => if g i = true then i else pgFind g f (i + 1)

theorem pgFind_spec (g : Nat → Bool) : ∀ (f i j : Nat), i ≤ j → j ≤ i + f → g j = true →
    pgFind g f i ≤ i + f ∧ g (pgFind g f i) = true
  | 0, i, j, h1, h2, hj => by
    have e : j = i := Nat.le_antisymm h2 h1
    subst e; exact ⟨Nat.le_refl _, hj⟩
  | f + 1, i, j, h1, h2, hj => by
    unfold pgFind
    by_cases hi : g i = true
    · rw [if_pos hi]; exact ⟨Nat.le_add_right _ _, hi⟩
    · rw [if_neg hi]
      have hne : i ≠ j := fun e => hi (e ▸ hj)
      have h1' : i + 1 ≤ j := Nat.lt_of_le_of_ne h1 hne
      have h2' : j ≤ (i + 1) + f := Nat.le_trans h2 (Nat.le_of_eq (Nat.succ_add i f).symm)
      obtain ⟨a, b⟩ := pgFind_spec g f (i + 1) j h1' h2' hj
      exact ⟨Nat.le_trans a (Nat.le_of_eq (Nat.succ_add i f)), b⟩

/-- **The pigeonhole index**, as data. -/
def dpig (co : C → R) (B S N : Nat) (y0 : Q) (L : List C) : Nat :=
  pgFind (pgGood co S N y0 L) B 0

theorem pg_half (S : Nat) : Q.Eqv (invSucc 1 * invSucc S + invSucc 1 * invSucc S) (invSucc S) := by pring

/-- Two heights at most `1/(2(S+1))`-close to one rational are the same height. -/
theorem pg_unique (S : Nat) (v y0 : Q) (i j : Nat) (hi : Q.Lt (Q.abs (v + -pgH y0 S i)) (invSucc 1 * invSucc S))
    (hj : Q.Lt (Q.abs (v + -pgH y0 S j)) (invSucc 1 * invSucc S)) : i = j := by
  have key : ∀ i t : Nat, Q.Lt (Q.abs (v + -pgH y0 S i)) (invSucc 1 * invSucc S) →
      Q.Lt (Q.abs (v + -pgH y0 S (i + t + 1))) (invSucc 1 * invSucc S) → False := by
    intro i t h1 h2
    have e : Q.Eqv (pgH y0 S (i + t + 1) + -pgH y0 S i) ((v + -pgH y0 S i) + -(v + -pgH y0 S (i + t + 1))) := by
      generalize pgH y0 S (i + t + 1) = A; generalize pgH y0 S i = B; pring
    have e2 : Q.Eqv (pgH y0 S (i + t + 1) + -pgH y0 S i) (qn (t + 1) * invSucc S) := by
      unfold pgH; generalize invSucc S = I; pring
    have l1 : Q.Le (invSucc S) (qn (t + 1) * invSucc S) :=
      Q.le_trans (Q.le_of_eqv (show Q.Eqv (invSucc S) (1 * invSucc S) by generalize invSucc S = I; pring))
        (Q.mul_le_mul (by decide) (mq_le_of (Nat.le_add_left 1 t)) (Q.invSucc_nonneg S) (Q.le_refl _))
    have l2 : Q.Le ((v + -pgH y0 S i) + -(v + -pgH y0 S (i + t + 1)))
        (Q.abs (v + -pgH y0 S i) + Q.abs (v + -pgH y0 S (i + t + 1))) :=
      Q.add_le_add (Q.le_abs_self _) (Q.le_of_le_of_eqv (Q.le_abs_self _) (Q.abs_neg _))
    have l3 := Q.add_lt_add_of_lt_of_le h1 (Q.le_of_lt h2)
    have l4 : Q.Lt (invSucc S) (invSucc S) :=
      Q.lt_of_le_of_lt (Q.le_trans l1 (Q.le_trans (Q.le_of_eqv (Q.eqv_trans' (Q.eqv_symm' e2) e)) l2))
        (Q.lt_of_lt_of_le l3 (Q.le_of_eqv (pg_half S)))
    exact Q.lt_irrefl _ l4
  rcases Nat.lt_trichotomy i j with h | h | h
  · obtain ⟨t, ht⟩ : ∃ t, j = i + t + 1 := ⟨j - (i + 1), by
      have := TDLean.Factor.Pure.add_sub_of_le' h
      exact (this.symm.trans (by nring))⟩
    subst ht; exact absurd (key i t hi hj) id
  · exact h
  · obtain ⟨t, ht⟩ : ∃ t, i = j + t + 1 := ⟨i - (j + 1), by
      have := TDLean.Factor.Pure.add_sub_of_le' h
      exact (this.symm.trans (by nring))⟩
    subst ht; exact absurd (key j t hj hi) id

/-- **The data pigeonhole**: `dpig ≤ B` and every `a ∈ L` keeps `co a` at distance
  `≥ 1/(2(S+1)) − 1/(N+1)` from `y₀ + dpig/(S+1)`. -/
theorem dpig_spec (co : C → R) {B S N : Nat} (y0 : Q) (L : List C) (hL : L.length ≤ B) :
    dpig co B S N y0 L ≤ B ∧ ∀ a, a ∈ L → R.Le (R.ofQ (invSucc 1 * invSucc S) + -R.ofQ (invSucc N))
      (R.abs (co a + -R.ofQ (y0 + qn (dpig co B S N y0 L) * invSucc S))) := by
  obtain ⟨j, hj, hall⟩ := pg_kill (pgBad co S N y0) (fun a j1 j2 h1 h2 => pg_unique S _ y0 j1 j2 h1 h2) B L hL
  have hg : pgGood co S N y0 L j = true :=
    pgAll_of (fun a ha => by show (!decide (pgBad co S N y0 a j)) = true; rw [decide_eq_false (hall a ha)]; rfl)
  obtain ⟨h1, h2⟩ := pgFind_spec (pgGood co S N y0 L) B 0 j (Nat.zero_le _) (Nat.le_trans hj (Nat.le_of_eq (Nat.zero_add B).symm)) hg
  refine ⟨Nat.le_trans h1 (Nat.le_of_eq (Nat.zero_add B)), fun a ha => ?_⟩
  unfold dpig
  generalize pgFind (pgGood co S N y0 L) B 0 = i at h2 ⊢
  have hb := pgAll_mem h2 a ha
  have hnb : ¬ pgBad co S N y0 a i := fun h => by rw [decide_eq_true h] at hb; exact Bool.noConfusion hb
  have hq := Q.le_of_not_lt hnb
  have hsc : R.Le (R.ofQ (invSucc 1 * invSucc S)) (R.abs (R.ofQ ((co a).seq N) + -R.ofQ (y0 + qn i * invSucc S))) :=
    R.le_trans (R.ofQ_le hq) (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.abs_respects (RE.eqv []
      (e1 := .add (.const ((co a).seq N)) (.neg (.const (y0 + qn i * invSucc S))))
      (e2 := .const ((co a).seq N + -(y0 + qn i * invSucc S))) fun _ => Q.eqv_refl' _)) (R.abs_ofQ_eqv _))))
  have ht : R.Le (R.abs (R.ofQ ((co a).seq N) + -R.ofQ (y0 + qn i * invSucc S)))
      (R.ofQ (invSucc N) + R.abs (co a + -R.ofQ (y0 + qn i * invSucc S))) :=
    R.le_of_eqv_of_le (R.abs_respects (RE.eqv [co a] (e1 := .add (.const ((co a).seq N)) (.neg (.const (y0 + qn i * invSucc S))))
      (e2 := .add (.add (.const ((co a).seq N)) (.neg (.var 0))) (.add (.var 0) (.neg (.const (y0 + qn i * invSucc S)))))
      fun vv => by show Q.Eqv (((co a).seq N) + (-(y0 + qn i * invSucc S))) ((((co a).seq N) + (-(vv 0))) + ((vv 0) + (-(y0 + qn i * invSucc S)))); generalize vv 0 = v0; pring)) (R.le_trans (R.abs_add_le _ _) (R.add_le_add (abs_seq_le _ N) (R.le_refl _)))
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.sub_nonneg (R.le_trans hsc ht)) ?_)
  exact RE.eqv [R.abs (co a + -R.ofQ (y0 + qn i * invSucc S))]
    (e1 := .add (.add (.const (invSucc N)) (.var 0)) (.neg (.const (invSucc 1 * invSucc S))))
    (e2 := .add (.var 0) (.neg (.add (.const (invSucc 1 * invSucc S)) (.neg (.const (invSucc N)))))) fun v => by
      show Q.Eqv ((invSucc N + v 0) + -(invSucc 1 * invSucc S)) (v 0 + -(invSucc 1 * invSucc S + -invSucc N))
      generalize v 0 = u; generalize invSucc 1 * invSucc S = c; pring

/-! ## From `CxPolyPt` -/

/-- **A monic polynomial off its near roots**: the near roots number at most `B`, and every admissible `x`
  `δ`-away from them has `(ρ²)^B|p(x)|² ≥ (δ²)^B m₀ · ½(e^{−C}/4)²`. -/
theorem poly_pt {p : List C} {n m K nθ mq_ k N B : Nat} (hlen : p.length = n + 1)
    (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1))) (hM : n + 1 ≤ 2 ^ m)
    {τ R1 ρn Rs q θ c m0 : Q} (hR1 : Z.Lt 0 R1.num) (hρn : Z.Lt 0 ρn.num) (hρR : R.Le (R.ofQ ρn) (R.ofQ R1))
    (hg : Z.Lt 0 ((R1 + -ρn) * (R1 + -ρn)).num) (hg1 : R.Le (R.ofQ ((R1 + -ρn) * (R1 + -ρn))) (R.ofQ 1))
    (hρ1 : R.Le (R.ofQ 1) (R.ofQ ρn * R.ofQ ρn))
    (hτ : R.Le (R.ofQ τ + R.ofQ (invSucc N)) (R.ofQ ρn * R.ofQ ρn)) (hτc : R.Le (R.ofQ c) (R.ofQ τ + -R.ofQ (invSucc N)))
    (hRs0 : Q.Le 0 Rs) (hRsR : R.Le (R.ofQ Rs * R.ofQ Rs) (R.ofQ R1 * R.ofQ R1))
    (hc : Z.Lt 0 c.num) (hq : Z.Lt 0 q.num) (hck : R.Le (R.ofQ (invSucc k)) (R.ofQ c)) (hm0p : Z.Lt 0 m0.num)
    {Mb : R} (hMb0 : R.Le (R.ofQ 0) Mb) (hMb : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR (R.ofQ R1) * pow (ωm m) j))) Mb)
    (hm0 : R.Le (R.ofQ m0) (normSq (peval p (ofR (R.ofQ 0)))))
    (hB : R.Lt (R.pw (R.ofQ ρn * R.ofQ ρn) (B + 1) * (R.pw (R.ofQ R1 * R.ofQ R1) (B + 1) * Mb))
      (R.pw (R.ofQ R1 * R.ofQ R1 * (R.ofQ R1 * R.ofQ R1)) (B + 1) * R.ofQ m0))
    (hq0 : Q.Le 0 q) (hqm : R.Le (R.ofQ q + R.ofQ (invSucc mq_)) (R.ofQ 1))
    (hε : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) n + -R.ofQ 1) (R.ofQ (invSucc 1)))
    (hK : 2 * K < 2 ^ m) (hθ0 : Q.Le 0 θ) (hθ : R.Le (R.ofQ θ + R.ofQ (invSucc nθ)) (R.ofQ 1))
    (hus : R.Le (R.ofQ (qn 2) * (R.ofQ Rs * R.ofQ Rs)) (R.ofQ q * R.ofQ q * R.ofQ c))
    {lam0 : R} (hl0 : R.Le (R.ofQ 0) lam0)
    (hlam : R.Le (R.ofQ (qn 2) * (R.pw (R.ofQ ρn * R.ofQ ρn) B * (R.ofQ (qn (2 ^ m)) * R.ofQ (qn (2 ^ m)) * Mb)))
      (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) B * m0) * (R.exp lam0 * R.exp lam0)))
    {δ : R} (hδ0 : R.Le (R.ofQ 0) δ) (hδ1 : R.Le (δ * δ) (R.ofQ 1)) :
    ((pfactor n p hlen hlead).1.filter (nearB N τ)).length ≤ B ∧
    ∀ x : C, R.Le (n1 x) (R.ofQ θ * R.ofQ Rs) → R.Le (R.ofQ (qn 2) * normSq x) (R.ofQ q * R.ofQ q * R.ofQ c) →
      (∀ a, a ∈ (pfactor n p hlen hlead).1.filter (nearB N τ) → R.Le (δ * δ) (normSq (x + -a))) →
      R.Le (R.pw (δ * δ) B *
          (R.ofQ m0 * (R.ofQ (invSucc 1) *
          ((R.ofQ (invSucc 3) * R.exp (-((R.ofQ (qn 4) * (lam0 + R.ofQ 2)) * R.ofQ (qn (nθ + 1))))) *
           (R.ofQ (invSucc 3) * R.exp (-((R.ofQ (qn 4) * (lam0 + R.ofQ 2)) * R.ofQ (qn (nθ + 1)))))))))
        (R.pw (R.ofQ ρn * R.ofQ ρn) B * normSq (peval p x)) := by
  have hz := (pfactor n p hlen hlead).2.1
  have hp : ∀ x, Eqv (peval p x) (prodLin ((pfactor n p hlen hlead).1.filter (nearB N τ)) x *
      prodLin ((pfactor n p hlen hlead).1.filter (fun a => !nearB N τ a)) x) := fun x =>
    eqv_trans ((pfactor n p hlen hlead).2.2 x) (prodLin_filter _ x _)
  have hnear : ∀ a, a ∈ (pfactor n p hlen hlead).1.filter (nearB N τ) → R.Le (normSq a) (R.ofQ ρn * R.ofQ ρn) :=
    fun a ha => near_bd hτ (mem_of_mem_filter ha).2
  have hfar : ∀ a, a ∈ (pfactor n p hlen hlead).1.filter (fun a => !nearB N τ a) → R.Le (R.ofQ c) (normSq a) :=
    fun a ha => far_bd hτc (mem_of_mem_filter ha).2
  have hcount := jensen_circ_count hlen hlead hM hMb0 hMb (R.mul_self_nonneg _) hm0 hB (pg_filter_sublist _ _) hnear
  have hL'len : ((pfactor n p hlen hlead).1.filter (fun a => !nearB N τ a)).length ≤ n := by
    exact Nat.le_trans (filter_len_le (fun a => !nearB N τ a) (pfactor n p hlen hlead).1) (Nat.le_of_eq hz)
  refine ⟨hcount, fun x hx hxs hδ => ?_⟩
  generalize hLd : (pfactor n p hlen hlead).1.filter (nearB N τ) = L at *
  generalize hL'd : (pfactor n p hlen hlead).1.filter (fun a => !nearB N τ a) = L' at *
  obtain ⟨d, hd⟩ : ∃ d, B = L.length + d := ⟨B - L.length, (TDLean.Factor.Pure.add_sub_of_le' hcount).symm⟩
  have hρ0 : R.Le (R.ofQ 0) (R.ofQ ρn * R.ofQ ρn) := R.mul_self_nonneg _
  have hgq0 : R.Le (R.ofQ 0) (R.ofQ ((R1 + -ρn) * (R1 + -ρn))) := R.ofQ_le (qle_of_pos hg)
  -- the `|L|`-version of `hlam`
  have hlamL : R.Le (R.ofQ (qn 2) * (R.pw (R.ofQ ρn * R.ofQ ρn) L.length * (R.ofQ (qn (2 ^ m)) * R.ofQ (qn (2 ^ m)) * Mb)))
      (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length * m0) * (R.exp lam0 * R.exp lam0)) := by
    refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.mul_le_mul_right_r
      (R.le_trans (R.pw_mono_exp hρ1 L.length d) (R.le_of_eqv (by rw [hd]; exact R.eqv_refl _)))
      (R.mul_nonneg (R.mul_self_nonneg _) hMb0))) (R.le_trans hlam (R.mul_le_mul_right_r ?_
        (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _))))
    refine R.le_of_eqv_of_le (R.eqv_symm (R.ofQ_mulE _ _)) (R.le_of_le_of_eqv (R.mul_le_mul_right_r ?_
      (R.ofQ_le (qle_of_pos hm0p))) (R.ofQ_mulE _ _))
    refine R.le_of_eqv_of_le (R.eqv_symm (pw_ofQc _ _)) (R.le_of_le_of_eqv ?_ (pw_ofQc _ _))
    rw [hd]; exact R.pw_anti hgq0 hg1 L.length d
  have hε' : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) L'.length + -R.ofQ 1) (R.ofQ (invSucc 1)) := by
    have hε0 : R.Le (R.ofQ 1) (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) :=
      R.le_of_eqv_of_le (RE.eqvQ [] (e1 := .const 1) (e2 := .add (.const 1) (.const 0)) (by decide +kernel))
        (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.add_nonneg (Q.mul_nonneg (Q.ofNat_nonneg _) (qpw_nonneg' hq0 _))
          (Q.mul_nonneg (Q.ofNat_nonneg _) (qpw_nonneg' hq0 _)))))
    obtain ⟨e, he⟩ : ∃ e, n = L'.length + e := ⟨n - L'.length, (TDLean.Factor.Pure.add_sub_of_le' hL'len).symm⟩
    refine R.le_trans (R.add_le_add (R.pw_mono_exp hε0 L'.length e) (R.le_refl _)) ?_
    rw [← he]; exact hε
  have pl := poly_low (m := m) (K := K) (nθ := nθ) (mq_ := mq_) (k := k) (Nat.le_trans (Nat.succ_le_succ hL'len) hM) hp hR1 hρn hρR hg hRs0 hRsR hc hq hck
    hm0p hnear hfar hMb0 hMb hm0 hq0 hqm hε' hK hθ0 hθ hus hl0 hlamL hx hxs (prodLin_circ_low (R.mul_self_nonneg _) L hδ)
  have hK0 : R.Le (R.ofQ 0) (R.ofQ m0 * (R.ofQ (invSucc 1) *
      ((R.ofQ (invSucc 3) * R.exp (-((R.ofQ (qn 4) * (lam0 + R.ofQ 2)) * R.ofQ (qn (nθ + 1))))) *
       (R.ofQ (invSucc 3) * R.exp (-((R.ofQ (qn 4) * (lam0 + R.ofQ 2)) * R.ofQ (qn (nθ + 1)))))))) :=
    R.mul_nonneg (R.ofQ_le (qle_of_pos hm0p)) (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg 1))
      (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg 3)) (R.exp_nonneg _))
        (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg 3)) (R.exp_nonneg _))))
  rw [hd]
  exact R.le_trans (R.mul_le_mul_right_r (R.pw_anti (R.mul_self_nonneg _) hδ1 L.length d) hK0)
    (R.le_trans pl (R.mul_le_mul_right_r (R.pw_mono_exp hρ1 L.length d) (normSq_nn _)))


end C

end TDLean.PureReal
