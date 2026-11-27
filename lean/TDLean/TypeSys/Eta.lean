/-
  TDLean.TypeSys.Eta -- **exact canonicity for `Nat`**: with η, the closed normal terms of type `Nat` are the
  numerals and nothing else, one class for each `n`.

  * `EStep`: one η-step `λA. (↑t) 0 → t`, in any position; `ConvE`: βη-conversion (`conv_convE`: β-conversion
    is part of it);
  * βη is **not** Church–Rosser on annotated terms (Nederpelt): `λx:*. (λy:□. y) x` β-reduces to `λx:*. x` and
    η-reduces to `λy:□. y`, two different βη-normal forms (`annot_not_cr`);
  * so annotations are erased (`er`: every `λA` becomes `λ*`); on erased terms (`Er`) β and η commute
    (`be_comm`), η is subcommutative (`eta_local`), β is confluent (`par_confl`), and by Hindley–Rosen
    (`hindley_rosen`) **`cr_er`**: βη-reduction of erased terms is confluent; `convE_join`: annotated
    βη-convertible terms have erasures with a common βη-reduct;
  * `num_eta`: `1̄ →η λX f. f`; the βη-normal numerals are `cnum n` (`λX f. f` for `1`, `n̄` otherwise);
    **`convE_num_inj`**: `m̄ =βη n̄` only if `m = n`;
  * **`nat_exact`**: a β-normal closed term of type `Nat` is βη-convertible to `n̄` for exactly one `n`;
    **`nat_canonical_bn`**: a βη-normal closed term of type `Nat` is `cnum n` (`cnum_bn`, `cnum_typed`,
    `cnum_inj`): the βη-normal closed terms of type `Nat` are in bijection with the counts.

  Nothing here uses `Classical.choice`.
-/
import TDLean.TypeSys.Canon

namespace TDLean.TypeSys

open Tm

set_option linter.unusedSimpArgs false

/-! ## η-steps and βη-conversion -/

/-- One η-step `λA. (↑t) 0 → t`, in any position. -/
inductive EStep : Tm → Tm → Prop where
  | eta (A t : Tm) : EStep (lam A (app (lift 1 0 t) (var 0))) t
  | piL {A A' : Tm} (B : Tm) : EStep A A' → EStep (pi A B) (pi A' B)
  | piR (A : Tm) {B B' : Tm} : EStep B B' → EStep (pi A B) (pi A B')
  | lamL {A A' : Tm} (b : Tm) : EStep A A' → EStep (lam A b) (lam A' b)
  | lamR (A : Tm) {b b' : Tm} : EStep b b' → EStep (lam A b) (lam A b')
  | appL {f f' : Tm} (a : Tm) : EStep f f' → EStep (app f a) (app f' a)
  | appR (f : Tm) {a a' : Tm} : EStep a a' → EStep (app f a) (app f a')

/-- βη-conversion. -/
inductive ConvE : Tm → Tm → Prop where
  | refl (t : Tm) : ConvE t t
  | beta {t u : Tm} : Step t u → ConvE t u
  | eta {t u : Tm} : EStep t u → ConvE t u
  | symm {t u : Tm} : ConvE t u → ConvE u t
  | trans {t u v : Tm} : ConvE t u → ConvE u v → ConvE t v

theorem conv_convE {t u : Tm} (h : Conv t u) : ConvE t u := by
  induction h with
  | refl t => exact .refl t
  | step s => exact .beta s
  | symm _ ih => exact .symm ih
  | trans _ _ i1 i2 => exact .trans i1 i2

/-! ## Abstract rewriting -/

/-- Zero or one step. -/
def Opt (R : Tm → Tm → Prop) (a b : Tm) : Prop := a = b ∨ R a b

/-- The union of two relations. -/
def Un (R S : Tm → Tm → Prop) (a b : Tm) : Prop := R a b ∨ S a b

theorem Star.of_opt {R : Tm → Tm → Prop} {a b : Tm} (h : Opt R a b) : Star R a b := by
  rcases h with rfl | h
  · exact .refl _
  · exact .single h

theorem Star.mono {R S : Tm → Tm → Prop} (hRS : ∀ a b, R a b → S a b) {a b : Tm} (h : Star R a b) :
    Star S a b := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact .tail ih (hRS _ _ h)

theorem Star.map {R S : Tm → Tm → Prop} (f : Tm → Tm) (hf : ∀ a b, R a b → S (f a) (f b)) {a b : Tm}
    (h : Star R a b) : Star S (f a) (f b) := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact .tail ih (hf _ _ h)

theorem Opt.map {R S : Tm → Tm → Prop} (f : Tm → Tm) (hf : ∀ a b, R a b → S (f a) (f b)) {a b : Tm}
    (h : Opt R a b) : Opt S (f a) (f b) := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (hf _ _ h)

theorem sub_strip {R : Tm → Tm → Prop} (hR : ∀ a b c, R a b → R a c → ∃ d, Opt R b d ∧ Opt R c d)
    {a b c : Tm} (h1 : R a b) (h2 : Star R a c) : ∃ d, Star R b d ∧ Opt R c d := by
  induction h2 with
  | refl => exact ⟨b, .refl b, Or.inr h1⟩
  | @tail c' c _ hc ih =>
    obtain ⟨d', hb, hc'⟩ := ih
    rcases hc' with rfl | hc'
    · exact ⟨c, .tail hb hc, Or.inl rfl⟩
    · obtain ⟨e, he1, he2⟩ := hR _ _ _ hc' hc
      exact ⟨e, hb.trans (Star.of_opt he1), he2⟩

/-- A subcommutative relation is confluent. -/
theorem confl_sub {R : Tm → Tm → Prop} (hR : ∀ a b c, R a b → R a c → ∃ d, Opt R b d ∧ Opt R c d)
    {a b c : Tm} (h1 : Star R a b) (h2 : Star R a c) : ∃ d, Star R b d ∧ Star R c d := by
  induction h1 with
  | refl => exact ⟨c, h2, .refl c⟩
  | @tail b' b _ hb ih =>
    obtain ⟨d', h1', h2'⟩ := ih
    obtain ⟨e, he1, he2⟩ := sub_strip hR hb h1'
    exact ⟨e, he1, h2'.trans (Star.of_opt he2)⟩

theorem comm_strip {R S : Tm → Tm → Prop} (h : ∀ a b c, R a b → S a c → ∃ d, Star S b d ∧ Opt R c d)
    {a b c : Tm} (h1 : R a b) (h2 : Star S a c) : ∃ d, Star S b d ∧ Opt R c d := by
  induction h2 with
  | refl => exact ⟨b, .refl b, Or.inr h1⟩
  | @tail c' c _ hc ih =>
    obtain ⟨d', hb, hc'⟩ := ih
    rcases hc' with rfl | hc'
    · exact ⟨c, .tail hb hc, Or.inl rfl⟩
    · obtain ⟨e, he1, he2⟩ := h _ _ _ hc' hc
      exact ⟨e, hb.trans he1, he2⟩

/-- One-step commutation gives commutation of the reflexive-transitive closures. -/
theorem comm_star {R S : Tm → Tm → Prop} (h : ∀ a b c, R a b → S a c → ∃ d, Star S b d ∧ Opt R c d)
    {a b c : Tm} (h1 : Star R a b) (h2 : Star S a c) : ∃ d, Star S b d ∧ Star R c d := by
  induction h1 with
  | refl => exact ⟨c, h2, .refl c⟩
  | @tail b' b _ hb ih =>
    obtain ⟨d', h1', h2'⟩ := ih
    obtain ⟨e, he1, he2⟩ := comm_strip h hb h1'
    exact ⟨e, he1, h2'.trans (Star.of_opt he2)⟩

/-- **Hindley–Rosen**: two confluent relations whose closures commute have a confluent union. -/
theorem hindley_rosen {R S : Tm → Tm → Prop}
    (cR : ∀ {a b c}, Star R a b → Star R a c → ∃ d, Star R b d ∧ Star R c d)
    (cS : ∀ {a b c}, Star S a b → Star S a c → ∃ d, Star S b d ∧ Star S c d)
    (cRS : ∀ {a b c}, Star R a b → Star S a c → ∃ d, Star S b d ∧ Star R c d)
    {a b c : Tm} (h1 : Star (Un R S) a b) (h2 : Star (Un R S) a c) :
    ∃ d, Star (Un R S) b d ∧ Star (Un R S) c d := by
  let T : Tm → Tm → Prop := fun x y => Star R x y ∨ Star S x y
  have hT : ∀ a b c, T a b → T a c → ∃ d, Opt T b d ∧ Opt T c d := by
    intro a b c h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · obtain ⟨d, x, y⟩ := cR h1 h2; exact ⟨d, Or.inr (Or.inl x), Or.inr (Or.inl y)⟩
    · obtain ⟨d, x, y⟩ := cRS h1 h2; exact ⟨d, Or.inr (Or.inr x), Or.inr (Or.inl y)⟩
    · obtain ⟨d, x, y⟩ := cRS h2 h1; exact ⟨d, Or.inr (Or.inl y), Or.inr (Or.inr x)⟩
    · obtain ⟨d, x, y⟩ := cS h1 h2; exact ⟨d, Or.inr (Or.inr x), Or.inr (Or.inr y)⟩
  have up : ∀ {x y}, Star (Un R S) x y → Star T x y := fun h =>
    Star.mono (fun _ _ h => h.elim (fun h => Or.inl (.single h)) (fun h => Or.inr (.single h))) h
  have down : ∀ {x y}, Star T x y → Star (Un R S) x y := by
    intro x y h
    induction h with
    | refl => exact .refl _
    | tail _ h ih =>
      rcases h with h | h
      · exact ih.trans (Star.mono (fun _ _ h => Or.inl h) h)
      · exact ih.trans (Star.mono (fun _ _ h => Or.inr h) h)
  obtain ⟨d, x, y⟩ := confl_sub hT (up h1) (up h2)
  exact ⟨d, down x, down y⟩

/-! ## De Bruijn lemmas for η -/

theorem lift_pi_inv {d c : Nat} {t A B : Tm} (h : lift d c t = pi A B) :
    ∃ A0 B0, t = pi A0 B0 ∧ A = lift d c A0 ∧ B = lift d (c + 1) B0 := by
  cases t with
  | pi A0 B0 => simp only [lift, pi.injEq] at h; exact ⟨A0, B0, rfl, h.1.symm, h.2.symm⟩
  | var i => simp only [lift] at h; split at h <;> exact nomatch h
  | srt _ => exact nomatch h
  | lam _ _ => exact nomatch h
  | app _ _ => exact nomatch h

theorem lift_inj {d : Nat} : ∀ {c : Nat} {a b : Tm}, lift d c a = lift d c b → a = b
  | _, srt _, b, h => by cases b <;> simp only [lift] at h <;> first | exact h ▸ rfl | (split at h <;> exact nomatch h) | exact nomatch h
  | c, var i, b, h => by
    cases b with
    | var j =>
      simp only [lift] at h
      split at h <;> split at h <;> simp only [var.injEq] at h ⊢ <;> omega
    | _ => simp only [lift] at h; split at h <;> exact nomatch h
  | c, pi A B, b, h => by
    cases b with
    | pi A' B' => simp only [lift, pi.injEq] at h; rw [lift_inj h.1, lift_inj h.2]
    | var _ => simp only [lift] at h; split at h <;> exact nomatch h
    | _ => exact nomatch h
  | c, lam A B, b, h => by
    cases b with
    | lam A' B' => simp only [lift, lam.injEq] at h; rw [lift_inj h.1, lift_inj h.2]
    | var _ => simp only [lift] at h; split at h <;> exact nomatch h
    | _ => exact nomatch h
  | c, app A B, b, h => by
    cases b with
    | app A' B' => simp only [lift, app.injEq] at h; rw [lift_inj h.1, lift_inj h.2]
    | var _ => simp only [lift] at h; split at h <;> exact nomatch h
    | _ => exact nomatch h

/-- A term whose lift above `k` equals a lift at `k` does not mention `k`: it is itself a lift at `k`. -/
theorem lift_below {d : Nat} : ∀ (f : Tm) {c k : Nat} {s : Tm}, k ≤ c → lift d (c + 1) f = lift 1 k s →
    ∃ g, f = lift 1 k g
  | srt n, _, _, _, _, _ => ⟨srt n, rfl⟩
  | var i, c, k, s, hk, h => by
    cases s with
    | var j =>
      simp only [lift] at h
      by_cases hi : i < k
      · exact ⟨var i, by simp [lift, hi]⟩
      · have hne : i ≠ k := by
          intro e; subst e
          split at h <;> split at h <;> simp only [var.injEq] at h <;> omega
        refine ⟨var (i - 1), ?_⟩
        have h1 : ¬ i - 1 < k := by omega
        simp only [lift, h1, if_false]; congr 1; omega
    | _ => simp only [lift] at h; split at h <;> exact nomatch h
  | pi A B, c, k, s, hk, h => by
    cases s with
    | pi S1 S2 =>
      simp only [lift, pi.injEq] at h
      obtain ⟨g1, rfl⟩ := lift_below A hk h.1
      obtain ⟨g2, rfl⟩ := lift_below B (c := c + 1) (k := k + 1) (by omega) h.2
      exact ⟨pi g1 g2, rfl⟩
    | var _ => simp only [lift] at h; split at h <;> exact nomatch h
    | _ => exact nomatch h
  | lam A B, c, k, s, hk, h => by
    cases s with
    | lam S1 S2 =>
      simp only [lift, lam.injEq] at h
      obtain ⟨g1, rfl⟩ := lift_below A hk h.1
      obtain ⟨g2, rfl⟩ := lift_below B (c := c + 1) (k := k + 1) (by omega) h.2
      exact ⟨lam g1 g2, rfl⟩
    | var _ => simp only [lift] at h; split at h <;> exact nomatch h
    | _ => exact nomatch h
  | app A B, c, k, s, hk, h => by
    cases s with
    | app S1 S2 =>
      simp only [lift, app.injEq] at h
      obtain ⟨g1, rfl⟩ := lift_below A hk h.1
      obtain ⟨g2, rfl⟩ := lift_below B hk h.2
      exact ⟨app g1 g2, rfl⟩
    | var _ => simp only [lift] at h; split at h <;> exact nomatch h
    | _ => exact nomatch h

/-- `(↑¹ₖ₊₁ c)[k := 0] = c`. -/
theorem inst_var_lift : ∀ (k : Nat) (c : Tm), inst k (var 0) (lift 1 (k + 1) c) = c
  | _, srt _ => rfl
  | k, var i => by
    by_cases h : i < k + 1
    · simp only [lift, h, if_true, inst]
      by_cases h2 : i < k
      · simp [h2]
      · have : i = k := by omega
        subst this; simp [lift]
    · simp only [lift, h, if_false, inst]
      have h2 : ¬ i + 1 < k := by omega
      have h3 : ¬ i + 1 = k := by omega
      simp [h2, h3]
  | k, pi A B => by simp only [lift, inst, inst_var_lift k A, inst_var_lift (k + 1) B]
  | k, lam A B => by simp only [lift, inst, inst_var_lift k A, inst_var_lift (k + 1) B]
  | k, app f a => by simp only [lift, inst, inst_var_lift k f, inst_var_lift k a]

theorem inst0_lift (a t : Tm) : inst 0 a (lift 1 0 t) = t := by
  have := inst_lift_skip a 0 0 0 t (Nat.le_refl _) (Nat.le_refl _)
  rw [this, lift_zero]

/-! ## η and substitution -/

theorem estep_lift {t u : Tm} (h : EStep t u) : ∀ d c, EStep (lift d c t) (lift d c u) := by
  induction h with
  | eta A t =>
    intro d c
    have e1 : lift d (c + 1) (var 0) = var 0 := by simp [lift]
    have e2 : lift d (c + 1) (lift 1 0 t) = lift 1 0 (lift d c t) := lift_comm d 1 c 0 t (Nat.zero_le _)
    show EStep (lam (lift d c A) (app (lift d (c + 1) (lift 1 0 t)) (lift d (c + 1) (var 0)))) _
    rw [e1, e2]
    exact EStep.eta _ _
  | piL B _ ih => intro d c; exact EStep.piL _ (ih d c)
  | piR A _ ih => intro d c; exact EStep.piR _ (ih d (c + 1))
  | lamL b _ ih => intro d c; exact EStep.lamL _ (ih d c)
  | lamR A _ ih => intro d c; exact EStep.lamR _ (ih d (c + 1))
  | appL a _ ih => intro d c; exact EStep.appL _ (ih d c)
  | appR f _ ih => intro d c; exact EStep.appR _ (ih d c)

theorem estep_inst {t u : Tm} (h : EStep t u) : ∀ (j : Nat) (s : Tm), EStep (inst j s t) (inst j s u) := by
  induction h with
  | eta A t =>
    intro j s
    have e1 : inst (j + 1) s (var 0) = var 0 := by simp [inst]
    have e2 : inst (j + 1) s (lift 1 0 t) = lift 1 0 (inst j s t) := inst_lift_comm s 1 j 0 t (Nat.zero_le _)
    show EStep (lam (inst j s A) (app (inst (j + 1) s (lift 1 0 t)) (inst (j + 1) s (var 0)))) _
    rw [e1, e2]
    exact EStep.eta _ _
  | piL B _ ih => intro j s; exact EStep.piL _ (ih j s)
  | piR A _ ih => intro j s; exact EStep.piR _ (ih (j + 1) s)
  | lamL b _ ih => intro j s; exact EStep.lamL _ (ih j s)
  | lamR A _ ih => intro j s; exact EStep.lamR _ (ih (j + 1) s)
  | appL a _ ih => intro j s; exact EStep.appL _ (ih j s)
  | appR f _ ih => intro j s; exact EStep.appR _ (ih j s)

/-- An η-step in the substituted term: one step for each copy. -/
theorem estep_inst_arg {s s' : Tm} (h : EStep s s') : ∀ (j : Nat) (t : Tm), Star EStep (inst j s t) (inst j s' t)
  | _, srt _ => .refl _
  | j, var i => by
    simp only [inst]
    split
    · exact .refl _
    · split
      · exact .single (estep_lift h j 0)
      · exact .refl _
  | j, pi A B => by
    simp only [inst]
    exact (Star.map (fun x => pi x (inst (j + 1) s B)) (fun _ _ h => EStep.piL _ h) (estep_inst_arg h j A)).trans
      (Star.map (fun x => pi (inst j s' A) x) (fun _ _ h => EStep.piR _ h) (estep_inst_arg h (j + 1) B))
  | j, lam A B => by
    simp only [inst]
    exact (Star.map (fun x => lam x (inst (j + 1) s B)) (fun _ _ h => EStep.lamL _ h) (estep_inst_arg h j A)).trans
      (Star.map (fun x => lam (inst j s' A) x) (fun _ _ h => EStep.lamR _ h) (estep_inst_arg h (j + 1) B))
  | j, app f a => by
    simp only [inst]
    exact (Star.map (fun x => app x (inst j s a)) (fun _ _ h => EStep.appL _ h) (estep_inst_arg h j f)).trans
      (Star.map (fun x => app (inst j s' f) x) (fun _ _ h => EStep.appR _ h) (estep_inst_arg h j a))

/-- A β-step from a lift is the lift of a β-step. -/
theorem step_lift_inv {d : Nat} {M u : Tm} (h : Step M u) :
    ∀ {c : Nat} {t : Tm}, lift d c t = M → ∃ t', u = lift d c t' ∧ Step t t' := by
  induction h with
  | beta A b a =>
    intro c t ht
    obtain ⟨f0, a0, rfl, hf, ha⟩ := lift_app_inv ht
    obtain ⟨A0, b0, rfl, _, hb⟩ := lift_lam_inv hf.symm
    refine ⟨inst 0 a0 b0, ?_, Step.beta _ _ _⟩
    have e := lift_inst d c 0 a0 b0 (Nat.zero_le _)
    rw [Nat.sub_zero] at e
    rw [e, ha, hb]
  | piL B _ ih =>
    intro c t ht
    obtain ⟨A0, B0, rfl, hA, hB⟩ := lift_pi_inv ht
    obtain ⟨t', rfl, hs⟩ := ih hA.symm
    exact ⟨pi t' B0, by simp only [lift, hB], Step.piL _ hs⟩
  | piR A _ ih =>
    intro c t ht
    obtain ⟨A0, B0, rfl, hA, hB⟩ := lift_pi_inv ht
    obtain ⟨t', rfl, hs⟩ := ih hB.symm
    exact ⟨pi A0 t', by simp only [lift, hA], Step.piR _ hs⟩
  | lamL b _ ih =>
    intro c t ht
    obtain ⟨A0, B0, rfl, hA, hB⟩ := lift_lam_inv ht
    obtain ⟨t', rfl, hs⟩ := ih hA.symm
    exact ⟨lam t' B0, by simp only [lift, hB], Step.lamL _ hs⟩
  | lamR A _ ih =>
    intro c t ht
    obtain ⟨A0, B0, rfl, hA, hB⟩ := lift_lam_inv ht
    obtain ⟨t', rfl, hs⟩ := ih hB.symm
    exact ⟨lam A0 t', by simp only [lift, hA], Step.lamR _ hs⟩
  | appL a _ ih =>
    intro c t ht
    obtain ⟨A0, B0, rfl, hA, hB⟩ := lift_app_inv ht
    obtain ⟨t', rfl, hs⟩ := ih hA.symm
    exact ⟨app t' B0, by simp only [lift, hB], Step.appL _ hs⟩
  | appR f _ ih =>
    intro c t ht
    obtain ⟨A0, B0, rfl, hA, hB⟩ := lift_app_inv ht
    obtain ⟨t', rfl, hs⟩ := ih hB.symm
    exact ⟨app A0 t', by simp only [lift, hA], Step.appR _ hs⟩

/-- An η-step from a lift is the lift of an η-step. -/
theorem estep_lift_inv {d : Nat} {M u : Tm} (h : EStep M u) :
    ∀ {c : Nat} {t : Tm}, lift d c t = M → ∃ t', u = lift d c t' ∧ EStep t t' := by
  induction h with
  | eta A s =>
    intro c t ht
    obtain ⟨A0, b0, rfl, _, hb⟩ := lift_lam_inv ht
    obtain ⟨f0, v0, rfl, hf, hv⟩ := lift_app_inv hb.symm
    have hv0 : v0 = var 0 := by
      cases v0 with
      | var i =>
        simp only [lift] at hv
        split at hv
        · simp only [var.injEq] at hv; rw [hv]
        · rename_i hi
          simp only [var.injEq] at hv
          have h1 : 0 < i + d :=
            Nat.lt_of_lt_of_le (Nat.succ_pos c) (Nat.le_trans (Nat.not_lt.mp hi) (Nat.le_add_right i d))
          rw [← hv] at h1
          exact absurd h1 (Nat.lt_irrefl 0)
      | srt _ => exact nomatch hv
      | pi _ _ => exact nomatch hv
      | lam _ _ => exact nomatch hv
      | app _ _ => exact nomatch hv
    subst hv0
    obtain ⟨g, rfl⟩ := lift_below f0 (Nat.zero_le c) hf.symm
    refine ⟨g, ?_, EStep.eta A0 g⟩
    rw [lift_comm d 1 c 0 g (Nat.zero_le _)] at hf
    exact lift_inj hf
  | piL B _ ih =>
    intro c t ht
    obtain ⟨A0, B0, rfl, hA, hB⟩ := lift_pi_inv ht
    obtain ⟨t', rfl, hs⟩ := ih hA.symm
    exact ⟨pi t' B0, by simp only [lift, hB], EStep.piL _ hs⟩
  | piR A _ ih =>
    intro c t ht
    obtain ⟨A0, B0, rfl, hA, hB⟩ := lift_pi_inv ht
    obtain ⟨t', rfl, hs⟩ := ih hB.symm
    exact ⟨pi A0 t', by simp only [lift, hA], EStep.piR _ hs⟩
  | lamL b _ ih =>
    intro c t ht
    obtain ⟨A0, B0, rfl, hA, hB⟩ := lift_lam_inv ht
    obtain ⟨t', rfl, hs⟩ := ih hA.symm
    exact ⟨lam t' B0, by simp only [lift, hB], EStep.lamL _ hs⟩
  | lamR A _ ih =>
    intro c t ht
    obtain ⟨A0, B0, rfl, hA, hB⟩ := lift_lam_inv ht
    obtain ⟨t', rfl, hs⟩ := ih hB.symm
    exact ⟨lam A0 t', by simp only [lift, hA], EStep.lamR _ hs⟩
  | appL a _ ih =>
    intro c t ht
    obtain ⟨A0, B0, rfl, hA, hB⟩ := lift_app_inv ht
    obtain ⟨t', rfl, hs⟩ := ih hA.symm
    exact ⟨app t' B0, by simp only [lift, hB], EStep.appL _ hs⟩
  | appR f _ ih =>
    intro c t ht
    obtain ⟨A0, B0, rfl, hA, hB⟩ := lift_app_inv ht
    obtain ⟨t', rfl, hs⟩ := ih hB.symm
    exact ⟨app A0 t', by simp only [lift, hA], EStep.appR _ hs⟩

/-! ## η is subcommutative -/

theorem eta_local {M N P : Tm} (h1 : EStep M N) (h2 : EStep M P) : ∃ Q, Opt EStep N Q ∧ Opt EStep P Q := by
  induction h1 generalizing P with
  | eta A t =>
    generalize hX : lift 1 0 t = X at h2
    cases h2 with
    | eta _ _ => exact ⟨t, Or.inl rfl, Or.inl (lift_inj hX).symm⟩
    | lamL _ _ => exact ⟨t, Or.inl rfl, Or.inr (hX ▸ EStep.eta _ t)⟩
    | lamR _ hb =>
      cases hb with
      | appL _ hf =>
        obtain ⟨t', rfl, hs⟩ := estep_lift_inv hf hX
        exact ⟨t', Or.inr hs, Or.inr (EStep.eta _ t')⟩
      | appR _ hv => exact nomatch hv
  | piL B _ ih =>
    cases h2 with
    | piL _ h => obtain ⟨Q, x, y⟩ := ih h
                 exact ⟨pi Q B, x.map _ (fun _ _ h => EStep.piL B h), y.map _ (fun _ _ h => EStep.piL B h)⟩
    | piR _ h => exact ⟨_, Or.inr (EStep.piR _ h), Or.inr (EStep.piL _ ‹_›)⟩
  | piR A _ ih =>
    cases h2 with
    | piR _ h => obtain ⟨Q, x, y⟩ := ih h
                 exact ⟨pi A Q, x.map _ (fun _ _ h => EStep.piR A h), y.map _ (fun _ _ h => EStep.piR A h)⟩
    | piL _ h => exact ⟨_, Or.inr (EStep.piL _ h), Or.inr (EStep.piR _ ‹_›)⟩
  | @lamL A A' b hA ih =>
    cases h2 with
    | eta _ _ => exact ⟨P, Or.inr (EStep.eta _ P), Or.inl rfl⟩
    | lamL _ h => obtain ⟨Q, x, y⟩ := ih h
                  exact ⟨lam Q b, x.map _ (fun _ _ h => EStep.lamL b h), y.map _ (fun _ _ h => EStep.lamL b h)⟩
    | lamR _ h => exact ⟨_, Or.inr (EStep.lamR _ h), Or.inr (EStep.lamL _ hA)⟩
  | @lamR A b b' hb ih =>
    cases h2 with
    | eta _ _ =>
      generalize hX : lift 1 0 P = X at hb
      cases hb with
      | appL _ hf =>
        obtain ⟨t', rfl, hs⟩ := estep_lift_inv hf hX
        exact ⟨t', Or.inr (EStep.eta _ t'), Or.inr hs⟩
      | appR _ hv => exact nomatch hv
    | lamL _ h => exact ⟨_, Or.inr (EStep.lamL _ h), Or.inr (EStep.lamR _ hb)⟩
    | lamR _ h => obtain ⟨Q, x, y⟩ := ih h
                  exact ⟨lam A Q, x.map _ (fun _ _ h => EStep.lamR A h), y.map _ (fun _ _ h => EStep.lamR A h)⟩
  | appL a _ ih =>
    cases h2 with
    | appL _ h => obtain ⟨Q, x, y⟩ := ih h
                  exact ⟨app Q a, x.map _ (fun _ _ h => EStep.appL a h), y.map _ (fun _ _ h => EStep.appL a h)⟩
    | appR _ h => exact ⟨_, Or.inr (EStep.appR _ h), Or.inr (EStep.appL _ ‹_›)⟩
  | appR f _ ih =>
    cases h2 with
    | appR _ h => obtain ⟨Q, x, y⟩ := ih h
                  exact ⟨app f Q, x.map _ (fun _ _ h => EStep.appR f h), y.map _ (fun _ _ h => EStep.appR f h)⟩
    | appL _ h => exact ⟨_, Or.inr (EStep.appL _ h), Or.inr (EStep.appR _ ‹_›)⟩

/-! ## Erased terms -/

/-- Erased terms: every abstraction is annotated by `*`. -/
def Er : Tm → Prop
  | srt _ => True
  | var _ => True
  | pi A B => Er A ∧ Er B
  | lam A b => A = srt 0 ∧ Er b
  | app f a => Er f ∧ Er a

/-- Erasure of the annotations of abstractions. -/
def er : Tm → Tm
  | srt s => srt s
  | var i => var i
  | pi A B => pi (er A) (er B)
  | lam _ b => lam (srt 0) (er b)
  | app f a => app (er f) (er a)

theorem er_Er : ∀ t, Er (er t)
  | srt _ => trivial
  | var _ => trivial
  | pi A B => by simp only [er, Er]; exact ⟨er_Er A, er_Er B⟩
  | lam _ b => by simp only [er, Er]; exact ⟨trivial, er_Er b⟩
  | app f a => by simp only [er, Er]; exact ⟨er_Er f, er_Er a⟩

theorem lift_eq_srt {d c : Nat} {A : Tm} {s : Nat} : lift d c A = srt s ↔ A = srt s := by
  cases A with
  | srt s' => simp [lift]
  | var i => simp only [lift]; split <;> simp
  | pi _ _ => simp [lift]
  | lam _ _ => simp [lift]
  | app _ _ => simp [lift]

theorem Er_lift (d : Nat) : ∀ (c : Nat) (t : Tm), Er (lift d c t) ↔ Er t
  | _, srt _ => Iff.rfl
  | c, var i => by simp only [lift]; split <;> simp [Er]
  | c, pi A B => by simp only [lift, Er, Er_lift d c A, Er_lift d (c + 1) B]
  | c, lam A b => by simp only [lift, Er, Er_lift d (c + 1) b, lift_eq_srt]
  | c, app f a => by simp only [lift, Er, Er_lift d c f, Er_lift d c a]

theorem Er_inst {s : Tm} (hs : Er s) : ∀ (j : Nat) (t : Tm), Er t → Er (inst j s t)
  | _, srt _, _ => trivial
  | j, var i, _ => by
    simp only [inst]
    split
    · trivial
    · split
      · exact (Er_lift j 0 s).mpr hs
      · trivial
  | j, pi A B, h => by
    simp only [Er, inst] at h ⊢; exact ⟨Er_inst hs j A h.1, Er_inst hs (j + 1) B h.2⟩
  | j, lam A b, h => by
    simp only [Er, inst] at h ⊢
    obtain ⟨rfl, hb⟩ := h
    exact ⟨rfl, Er_inst hs (j + 1) b hb⟩
  | j, app f a, h => by
    simp only [Er, inst] at h ⊢; exact ⟨Er_inst hs j f h.1, Er_inst hs j a h.2⟩

theorem Er_step {t u : Tm} (h : Step t u) (hE : Er t) : Er u := by
  induction h with
  | beta A b a => simp only [Er] at hE; exact Er_inst hE.2 0 b hE.1.2
  | piL B _ ih => simp only [Er] at hE ⊢; exact ⟨ih hE.1, hE.2⟩
  | piR A _ ih => simp only [Er] at hE ⊢; exact ⟨hE.1, ih hE.2⟩
  | lamL b hA _ => simp only [Er] at hE; obtain ⟨rfl, _⟩ := hE; exact nomatch hA
  | lamR A _ ih => simp only [Er] at hE ⊢; exact ⟨hE.1, ih hE.2⟩
  | appL a _ ih => simp only [Er] at hE ⊢; exact ⟨ih hE.1, hE.2⟩
  | appR f _ ih => simp only [Er] at hE ⊢; exact ⟨hE.1, ih hE.2⟩

theorem Er_estep {t u : Tm} (h : EStep t u) (hE : Er t) : Er u := by
  induction h with
  | eta A t => simp only [Er] at hE; exact (Er_lift 1 0 t).mp hE.2.1
  | piL B _ ih => simp only [Er] at hE ⊢; exact ⟨ih hE.1, hE.2⟩
  | piR A _ ih => simp only [Er] at hE ⊢; exact ⟨hE.1, ih hE.2⟩
  | lamL b hA _ => simp only [Er] at hE; obtain ⟨rfl, _⟩ := hE; exact nomatch hA
  | lamR A _ ih => simp only [Er] at hE ⊢; exact ⟨hE.1, ih hE.2⟩
  | appL a _ ih => simp only [Er] at hE ⊢; exact ⟨ih hE.1, hE.2⟩
  | appR f _ ih => simp only [Er] at hE ⊢; exact ⟨hE.1, ih hE.2⟩

theorem er_lift (d : Nat) : ∀ (c : Nat) (t : Tm), er (lift d c t) = lift d c (er t)
  | _, srt _ => rfl
  | c, var i => by by_cases h : i < c <;> simp [lift, er, h]
  | c, pi A B => by simp only [lift, er, er_lift d c A, er_lift d (c + 1) B]
  | c, lam A b => by simp only [lift, er, er_lift d (c + 1) b]
  | c, app f a => by simp only [lift, er, er_lift d c f, er_lift d c a]

theorem er_inst (s : Tm) : ∀ (j : Nat) (t : Tm), er (inst j s t) = inst j (er s) (er t)
  | _, srt _ => rfl
  | j, var i => by
    simp only [inst, er]
    split
    · rfl
    · split
      · exact er_lift j 0 s
      · rfl
  | j, pi A B => by simp only [inst, er, er_inst s j A, er_inst s (j + 1) B]
  | j, lam A b => by simp only [inst, er, er_inst s (j + 1) b]
  | j, app f a => by simp only [inst, er, er_inst s j f, er_inst s j a]

theorem step_er {t u : Tm} (h : Step t u) : er t = er u ∨ Step (er t) (er u) := by
  induction h with
  | beta A b a => right; simp only [er, er_inst]; exact Step.beta _ _ _
  | piL B _ ih => rcases ih with e | s
                  · left; simp only [er, e]
                  · right; exact Step.piL _ s
  | piR A _ ih => rcases ih with e | s
                  · left; simp only [er, e]
                  · right; exact Step.piR _ s
  | lamL b _ _ => left; rfl
  | lamR A _ ih => rcases ih with e | s
                   · left; simp only [er, e]
                   · right; exact Step.lamR _ s
  | appL a _ ih => rcases ih with e | s
                   · left; simp only [er, e]
                   · right; exact Step.appL _ s
  | appR f _ ih => rcases ih with e | s
                   · left; simp only [er, e]
                   · right; exact Step.appR _ s

theorem estep_er {t u : Tm} (h : EStep t u) : er t = er u ∨ EStep (er t) (er u) := by
  induction h with
  | eta A t =>
    right
    show EStep (lam (srt 0) (app (er (lift 1 0 t)) (var 0))) (er t)
    rw [er_lift]; exact EStep.eta _ _
  | piL B _ ih => rcases ih with e | s
                  · left; simp only [er, e]
                  · right; exact EStep.piL _ s
  | piR A _ ih => rcases ih with e | s
                  · left; simp only [er, e]
                  · right; exact EStep.piR _ s
  | lamL b _ _ => left; rfl
  | lamR A _ ih => rcases ih with e | s
                   · left; simp only [er, e]
                   · right; exact EStep.lamR _ s
  | appL a _ ih => rcases ih with e | s
                   · left; simp only [er, e]
                   · right; exact EStep.appL _ s
  | appR f _ ih => rcases ih with e | s
                   · left; simp only [er, e]
                   · right; exact EStep.appR _ s

/-! ## β and η commute on erased terms -/

/-- **β and η commute** on erased terms: a β-step and an η-step from the same term meet after some η-steps and
at most one β-step. (On annotated terms the case `λA. (λB. c) 0` fails: it is `annot_not_cr`.) -/
theorem be_comm {M N P : Tm} (h1 : Step M N) (hE : Er M) (h2 : EStep M P) :
    ∃ Q, Star EStep N Q ∧ Opt Step P Q := by
  induction h1 generalizing P with
  | beta A b a =>
    cases h2 with
    | @appL _ t _ hl =>
      cases hl with
      | eta _ _ =>
        refine ⟨app t a, ?_, Or.inl rfl⟩
        have e : inst 0 a (app (lift 1 0 t) (var 0)) = app t a := by
          simp only [inst, inst0_lift]; simp [lift_zero]
        rw [e]; exact .refl _
      | lamL _ _ => exact ⟨_, .refl _, Or.inr (Step.beta _ _ _)⟩
      | lamR _ hb => exact ⟨_, .single (estep_inst hb 0 a), Or.inr (Step.beta _ _ _)⟩
    | appR _ ha => exact ⟨_, estep_inst_arg ha 0 b, Or.inr (Step.beta _ _ _)⟩
  | piL B _ ih =>
    simp only [Er] at hE
    cases h2 with
    | piL _ h => obtain ⟨Q, x, y⟩ := ih hE.1 h
                 exact ⟨pi Q B, x.map _ (fun _ _ h => EStep.piL B h), y.map _ (fun _ _ h => Step.piL B h)⟩
    | piR _ h => exact ⟨_, .single (EStep.piR _ h), Or.inr (Step.piL _ ‹_›)⟩
  | piR A _ ih =>
    simp only [Er] at hE
    cases h2 with
    | piR _ h => obtain ⟨Q, x, y⟩ := ih hE.2 h
                 exact ⟨pi A Q, x.map _ (fun _ _ h => EStep.piR A h), y.map _ (fun _ _ h => Step.piR A h)⟩
    | piL _ h => exact ⟨_, .single (EStep.piL _ h), Or.inr (Step.piR _ ‹_›)⟩
  | lamL b hA _ =>
    simp only [Er] at hE; obtain ⟨rfl, _⟩ := hE; exact nomatch hA
  | @lamR A b b' hb ih =>
    simp only [Er] at hE
    cases h2 with
    | eta _ _ =>
      simp only [Er, and_true] at hE
      generalize hX : lift 1 0 P = X at hb
      cases hb with
      | beta B c =>
        have hEt := (Er_lift 1 0 P).mp hE.2
        obtain ⟨B0, c0, rfl, _, hc⟩ := lift_lam_inv hX
        subst hc
        simp only [Er] at hEt
        obtain ⟨rfl, _⟩ := hEt
        obtain ⟨rfl, _⟩ := hE
        rw [inst_var_lift 0 c0]
        exact ⟨_, .refl _, Or.inl rfl⟩
      | appL _ hf =>
        obtain ⟨t', rfl, hs⟩ := step_lift_inv hf hX
        exact ⟨t', .single (EStep.eta _ t'), Or.inr hs⟩
      | appR _ hv => exact nomatch hv
    | lamL _ h => exact ⟨_, .single (EStep.lamL _ h), Or.inr (Step.lamR _ hb)⟩
    | lamR _ h => obtain ⟨Q, x, y⟩ := ih hE.2 h
                  exact ⟨lam A Q, x.map _ (fun _ _ h => EStep.lamR A h), y.map _ (fun _ _ h => Step.lamR A h)⟩
  | appL a _ ih =>
    simp only [Er] at hE
    cases h2 with
    | appL _ h => obtain ⟨Q, x, y⟩ := ih hE.1 h
                  exact ⟨app Q a, x.map _ (fun _ _ h => EStep.appL a h), y.map _ (fun _ _ h => Step.appL a h)⟩
    | appR _ h => exact ⟨_, .single (EStep.appR _ h), Or.inr (Step.appL _ ‹_›)⟩
  | appR f _ ih =>
    simp only [Er] at hE
    cases h2 with
    | appR _ h => obtain ⟨Q, x, y⟩ := ih hE.2 h
                  exact ⟨app f Q, x.map _ (fun _ _ h => EStep.appR f h), y.map _ (fun _ _ h => Step.appR f h)⟩
    | appL _ h => exact ⟨_, .single (EStep.appL _ h), Or.inr (Step.appR _ ‹_›)⟩

/-! ## Church–Rosser for βη on erased terms -/

/-- A relation restricted to erased sources. -/
def Rs (R : Tm → Tm → Prop) (x y : Tm) : Prop := Er x ∧ R x y

/-- βη-steps of erased terms. -/
def RBE : Tm → Tm → Prop := Un (Rs Step) (Rs EStep)

theorem star_rs_head {R : Tm → Tm → Prop} {a b : Tm} (h : Star (Rs R) a b) : a = b ∨ Er a := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hs ih => rcases ih with rfl | e
                    · exact Or.inr hs.1
                    · exact Or.inr e

theorem star_Er {R : Tm → Tm → Prop} (hR : ∀ x y, R x y → Er x → Er y) {a b : Tm} (h : Star R a b)
    (ha : Er a) : Er b := by
  induction h with
  | refl => exact ha
  | tail _ hs ih => exact hR _ _ hs ih

theorem star_rs {R : Tm → Tm → Prop} (hR : ∀ x y, R x y → Er x → Er y) {a b : Tm} (h : Star R a b)
    (ha : Er a) : Star (Rs R) a b := by
  induction h with
  | refl => exact .refl _
  | tail h0 hs ih => exact .tail ih ⟨star_Er hR h0 ha, hs⟩

theorem opt_rs {R : Tm → Tm → Prop} {a b : Tm} (h : Opt R a b) (ha : Er a) : Opt (Rs R) a b :=
  h.elim Or.inl (fun h => Or.inr ⟨ha, h⟩)

theorem par_star {t u : Tm} (h : Par t u) : Star Step t u := by
  induction h with
  | srt s => exact .refl _
  | var i => exact .refl _
  | @pi A A' B B' _ _ i1 i2 =>
    exact (Star.map (fun x => pi x B) (fun _ _ h => Step.piL B h) i1).trans
      (Star.map (fun x => pi A' x) (fun _ _ h => Step.piR A' h) i2)
  | @lam A A' b b' _ _ i1 i2 =>
    exact (Star.map (fun x => lam x b) (fun _ _ h => Step.lamL b h) i1).trans
      (Star.map (fun x => lam A' x) (fun _ _ h => Step.lamR A' h) i2)
  | @app f f' a a' _ _ i1 i2 =>
    exact (Star.map (fun x => app x a) (fun _ _ h => Step.appL a h) i1).trans
      (Star.map (fun x => app f' x) (fun _ _ h => Step.appR f' h) i2)
  | @beta A b b' a a' _ _ i1 i2 =>
    exact ((Star.map (fun x => app (lam A x) a) (fun _ _ h => Step.appL a (Step.lamR A h)) i1).trans
      (Star.map (fun x => app (lam A b') x) (fun _ _ h => Step.appR _ h) i2)).tail (Step.beta _ _ _)

theorem par_stars {t u : Tm} (h : Star Par t u) : Star Step t u := by
  induction h with
  | refl => exact .refl _
  | tail _ p ih => exact ih.trans (par_star p)

theorem confl_B {a b c : Tm} (h1 : Star (Rs Step) a b) (h2 : Star (Rs Step) a c) :
    ∃ d, Star (Rs Step) b d ∧ Star (Rs Step) c d := by
  rcases star_rs_head h1 with rfl | hE
  · exact ⟨c, h2, .refl c⟩
  have er_s : ∀ x y, Step x y → Er x → Er y := fun _ _ h e => Er_step h e
  have p1 := (Star.mono (fun _ _ h => par_of_step h.2) h1 : Star Par a b)
  have p2 := (Star.mono (fun _ _ h => par_of_step h.2) h2 : Star Par a c)
  obtain ⟨w, q1, q2⟩ := par_confl p1 p2
  have eb := star_Er er_s (Star.mono (fun _ _ h => h.2) h1) hE
  have ec := star_Er er_s (Star.mono (fun _ _ h => h.2) h2) hE
  exact ⟨w, star_rs er_s (par_stars q1) eb, star_rs er_s (par_stars q2) ec⟩

theorem confl_E {a b c : Tm} (h1 : Star (Rs EStep) a b) (h2 : Star (Rs EStep) a c) :
    ∃ d, Star (Rs EStep) b d ∧ Star (Rs EStep) c d := by
  refine confl_sub (fun a b c h1 h2 => ?_) h1 h2
  obtain ⟨Q, x, y⟩ := eta_local h1.2 h2.2
  exact ⟨Q, opt_rs x (Er_estep h1.2 h1.1), opt_rs y (Er_estep h2.2 h2.1)⟩

theorem comm_BE {a b c : Tm} (h1 : Star (Rs Step) a b) (h2 : Star (Rs EStep) a c) :
    ∃ d, Star (Rs EStep) b d ∧ Star (Rs Step) c d := by
  refine comm_star (fun a b c h1 h2 => ?_) h1 h2
  obtain ⟨Q, x, y⟩ := be_comm h1.2 h1.1 h2.2
  exact ⟨Q, star_rs (fun _ _ h e => Er_estep h e) x (Er_step h1.2 h1.1), opt_rs y (Er_estep h2.2 h2.1)⟩

/-- **Church–Rosser for βη on erased terms.** -/
theorem cr_er {a b c : Tm} (h1 : Star RBE a b) (h2 : Star RBE a c) : ∃ d, Star RBE b d ∧ Star RBE c d :=
  hindley_rosen confl_B confl_E comm_BE h1 h2

/-- βη-convertible terms have erasures with a common βη-reduct. -/
theorem convE_join {t u : Tm} (h : ConvE t u) : ∃ w, Star RBE (er t) w ∧ Star RBE (er u) w := by
  induction h with
  | refl t => exact ⟨er t, .refl _, .refl _⟩
  | @beta t u s =>
    rcases step_er s with e | s'
    · exact ⟨er u, e ▸ .refl _, .refl _⟩
    · exact ⟨er u, .single (Or.inl ⟨er_Er t, s'⟩), .refl _⟩
  | @eta t u s =>
    rcases estep_er s with e | s'
    · exact ⟨er u, e ▸ .refl _, .refl _⟩
    · exact ⟨er u, .single (Or.inr ⟨er_Er t, s'⟩), .refl _⟩
  | symm _ ih => obtain ⟨w, h1, h2⟩ := ih; exact ⟨w, h2, h1⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨w1, a1, b1⟩ := ih1
    obtain ⟨w2, a2, b2⟩ := ih2
    obtain ⟨w, c1, c2⟩ := cr_er b1 a2
    exact ⟨w, a1.trans c1, b2.trans c2⟩

/-- Normal for erased βη-steps (a β-step may only return the term itself). -/
def NfE (x : Tm) : Prop := ∀ y, RBE x y → y = x

theorem star_NfE {x y : Tm} (hn : NfE x) (h : Star RBE x y) : y = x := by
  induction h with
  | refl => rfl
  | tail _ hs ih => subst ih; exact hn _ hs

theorem reach_nf {x w n : Tm} (hw : Star RBE x w) (hn : Star RBE x n) (nn : NfE n) : Star RBE w n := by
  obtain ⟨d, h1, h2⟩ := cr_er hw hn
  rw [star_NfE nn h2] at h1
  exact h1

/-! ## Normal forms -/

/-- No λ anywhere: no η-step. -/
def NoLam : Tm → Prop
  | srt _ => True
  | var _ => True
  | pi A B => NoLam A ∧ NoLam B
  | lam _ _ => False
  | app f a => NoLam f ∧ NoLam a

theorem estep_nolam {t u : Tm} (h : EStep t u) (hn : NoLam t) : False := by
  induction h with
  | eta => exact hn
  | piL _ _ ih => exact ih hn.1
  | piR _ _ ih => exact ih hn.2
  | lamL => exact hn
  | lamR => exact hn
  | appL _ _ ih => exact ih hn.1
  | appR _ _ ih => exact ih hn.2

theorem nolam_iter : ∀ n, NoLam (iter (var 1) n (var 0))
  | 0 => trivial
  | n + 1 => by simp only [iter, NoLam]; exact ⟨trivial, nolam_iter n⟩

theorem no_estep_lam {A b : Tm} (hA : NoLam A) (hb : ∀ y, ¬ EStep b y)
    (hn : ∀ t, b ≠ app (lift 1 0 t) (var 0)) : ∀ y, ¬ EStep (lam A b) y := by
  intro y h
  cases h with
  | eta _ _ => exact hn y rfl
  | lamL _ h => exact estep_nolam h hA
  | lamR _ h => exact hb _ h

theorem iter_ne_eta {n : Nat} (h1 : n ≠ 1) (t : Tm) : iter (var 1) n (var 0) ≠ app (lift 1 0 t) (var 0) := by
  intro h
  match n, h1, h with
  | 0, _, h => exact nomatch h
  | 1, h1, _ => exact h1 rfl
  | k + 2, _, h => simp only [iter, app.injEq] at h; exact nomatch h.2

/-- A λ-body that is a λ is not an η-redex body. -/
theorem lam_ne_eta (A b t : Tm) : lam A b ≠ app (lift 1 0 t) (var 0) := fun h => nomatch h

/-- The numeral with a lam-free annotation stack has no η-step, unless it is `1̄`. -/
theorem num_shape_en {A1 A2 A3 : Tm} (h1 : NoLam A1) (h2 : NoLam A2) (h3 : NoLam A3) {n : Nat} (hn : n ≠ 1) :
    ∀ y, ¬ EStep (lam A1 (lam A2 (lam A3 (iter (var 1) n (var 0))))) y :=
  no_estep_lam h1 (no_estep_lam h2 (no_estep_lam h3 (fun _ h => estep_nolam h (nolam_iter n)) (iter_ne_eta hn))
    (lam_ne_eta _ _)) (lam_ne_eta _ _)

theorem etaOne_shape_en {A1 A2 : Tm} (h1 : NoLam A1) (h2 : NoLam A2) :
    ∀ y, ¬ EStep (lam A1 (lam A2 (var 0))) y :=
  no_estep_lam h1 (no_estep_lam h2 (fun _ h => estep_nolam h trivial) (fun _ h => nomatch h)) (lam_ne_eta _ _)

/-! ## Numerals up to βη -/

/-- `1̄ →η λX f. f`. -/
theorem num_eta : EStep (num 1) etaOne :=
  EStep.lamR _ (EStep.lamR _ (EStep.eta (var 1) (var 0)))

/-- The βη-normal numerals: `λX f. f` for `1`, `n̄` otherwise. -/
def cnum (n : Nat) : Tm := if n = 1 then etaOne else num n

theorem convE_cnum (n : Nat) : ConvE (num n) (cnum n) := by
  unfold cnum
  split
  · subst_vars; exact .eta num_eta
  · exact .refl _

theorem er_iter : ∀ n, er (iter (var 1) n (var 0)) = iter (var 1) n (var 0)
  | 0 => rfl
  | n + 1 => by simp only [iter, er, er_iter n]

theorem er_num (n : Nat) :
    er (num n) = lam (srt 0) (lam (srt 0) (lam (srt 0) (iter (var 1) n (var 0)))) := by
  simp only [num, er, er_iter]

theorem er_etaOne : er etaOne = lam (srt 0) (lam (srt 0) (var 0)) := rfl

theorem nf_par_eq {x y : Tm} (hn : isNf x = true) (h : Step x y) : y = x := (par_nf (par_of_step h)).1 hn

theorem nfE_cnum (n : Nat) : NfE (er (cnum n)) := by
  intro y h
  by_cases hn1 : n = 1
  · simp only [cnum, hn1, ↓reduceIte, er_etaOne] at h ⊢
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact nf_par_eq rfl h
    · exact (etaOne_shape_en (by simp [NoLam]) (by simp [NoLam]) y h).elim
  · simp only [cnum, hn1, ↓reduceIte, er_num] at h ⊢
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · refine nf_par_eq ?_ h
      simp only [isNf, Bool.and_true, Bool.true_and]
      exact ne_nf (isNe_iter n)
    · exact (num_shape_en (by simp [NoLam]) (by simp [NoLam]) (by simp [NoLam]) hn1 y h).elim

theorem num_reach_cnum (n : Nat) : Star RBE (er (num n)) (er (cnum n)) := by
  unfold cnum
  split
  · subst_vars
    refine .single (Or.inr ⟨er_Er _, ?_⟩)
    rw [er_num, er_etaOne]
    exact EStep.lamR _ (EStep.lamR _ (EStep.eta (srt 0) (var 0)))
  · exact .refl _

theorem er_cnum_inj {m n : Nat} (h : er (cnum m) = er (cnum n)) : m = n := by
  unfold cnum at h
  split at h <;> split at h
  · subst_vars; rfl
  · rw [er_etaOne, er_num] at h; simp only [lam.injEq] at h; exact nomatch h.2.2
  · rw [er_etaOne, er_num] at h; simp only [lam.injEq] at h; exact nomatch h.2.2
  · rw [er_num, er_num] at h; simp only [lam.injEq, true_and] at h; exact iter_inj h

/-- **Distinct numerals are not βη-convertible.** -/
theorem convE_num_inj {m n : Nat} (h : ConvE (num m) (num n)) : m = n := by
  obtain ⟨w, h1, h2⟩ := convE_join h
  have a := reach_nf h1 (num_reach_cnum m) (nfE_cnum m)
  have b := reach_nf h2 (num_reach_cnum n) (nfE_cnum n)
  obtain ⟨d, x, y⟩ := cr_er a b
  rw [star_NfE (nfE_cnum m) x] at y
  exact er_cnum_inj (star_NfE (nfE_cnum n) y)

/-- **Exact canonicity**: a β-normal closed term of type `Nat` is βη-convertible to `n̄` for exactly one `n`. -/
theorem nat_exact {t : Tm} (hn : isNf t = true) (d : Der lam2 [] t NatT) :
    ∃ n, ConvE t (num n) ∧ ∀ m, ConvE t (num m) → m = n := by
  rcases nat_canonical hn d with ⟨n, rfl⟩ | rfl
  · exact ⟨n, .refl _, fun m h => (convE_num_inj h).symm⟩
  · exact ⟨1, .symm (.eta num_eta), fun m h => (convE_num_inj ((ConvE.eta num_eta).trans h)).symm⟩

theorem cnum_typed (n : Nat) : Der lam2 [] (cnum n) NatT := by
  unfold cnum
  split
  · exact checks_sound etaOne_check
  · exact num_typed n

/-- `cnum n` is β-normal and η-normal. -/
theorem cnum_bn (n : Nat) : isNf (cnum n) = true ∧ ∀ u, ¬ EStep (cnum n) u := by
  unfold cnum
  split
  · exact ⟨rfl, etaOne_shape_en (by simp [NoLam]) (by simp [NoLam])⟩
  · rename_i hn1
    exact ⟨num_nf n, num_shape_en (by simp [NoLam]) (by simp [NoLam]) (by simp [NoLam]) hn1⟩

theorem cnum_inj {m n : Nat} (h : cnum m = cnum n) : m = n := er_cnum_inj (congrArg er h)

/-- **Canonicity for βη-normal terms**: a βη-normal closed term of type `Nat` is `cnum n`. -/
theorem nat_canonical_bn {t : Tm} (hn : isNf t = true) (he : ∀ u, ¬ EStep t u) (d : Der lam2 [] t NatT) :
    ∃ n, t = cnum n := by
  rcases nat_canonical hn d with ⟨n, rfl⟩ | rfl
  · refine ⟨n, ?_⟩
    unfold cnum
    split
    · subst_vars; exact (he _ num_eta).elim
    · rfl
  · exact ⟨1, rfl⟩

/-! ## Why erasure: βη is not Church–Rosser on annotated terms -/

/-- `λx:*. (λy:□. y) x`. -/
def nedM : Tm := lam (srt 0) (app (lam (srt 1) (var 0)) (var 0))

theorem ned_beta : Step nedM (lam (srt 0) (var 0)) := by
  have : inst 0 (var 0) (var 0) = var 0 := by simp [inst, lift_zero]
  have s := Step.lamR (srt 0) (Step.beta (srt 1) (var 0) (var 0))
  rw [this] at s
  exact s

theorem ned_eta : EStep nedM (lam (srt 1) (var 0)) := EStep.eta (srt 0) (lam (srt 1) (var 0))

theorem lamvar_nf (k : Nat) : ∀ y, ¬ Un Step EStep (lam (srt k) (var 0)) y := by
  intro y h
  rcases h with h | h
  · cases h with
    | lamL _ h => exact nomatch h
    | lamR _ h => exact nomatch h
  · cases h with
    | lamL _ h => exact nomatch h
    | lamR _ h => exact nomatch h

/-- **Nederpelt**: the two reducts of `nedM` are βη-normal and different, so they have no common reduct. -/
theorem annot_not_cr :
    ¬ ∃ w, Star (Un Step EStep) (lam (srt 0) (var 0)) w ∧ Star (Un Step EStep) (lam (srt 1) (var 0)) w := by
  have stuck : ∀ k w, Star (Un Step EStep) (lam (srt k) (var 0)) w → w = lam (srt k) (var 0) := by
    intro k w h
    induction h with
    | refl => rfl
    | tail _ hs ih => subst ih; exact (lamvar_nf k _ hs).elim
  rintro ⟨w, h1, h2⟩
  have e := (stuck 0 w h1).symm.trans (stuck 1 w h2)
  simp at e

end TDLean.TypeSys
