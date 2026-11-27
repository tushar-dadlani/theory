/-
  TDLean.TypeSys.Canon -- **canonicity for `Nat`**: a β-normal closed term of System F whose type is
  `Nat = Π X : *. (X → X) → X → X` is a numeral `λX f x. fⁿ x`, or `λX f. f`, the η-short form of `1`.

  * `step_lift`, `conv_lift`: β-steps and conversion commute with lifting;
  * **`thin`**: thinning, `Γ ⊢ t : T` gives `Γ'` `⊢ lift t : lift T` for `Γ'` with one more entry at any depth
    (Barendregt's weakening rule only adds at the head);
  * generation lemmas `gen_var`, `gen_app`, `gen_lam`, `gen_sp` (any PTS): the last rule of a derivation, up to
    weakening and conversion;
  * in System F types are β-normal, so a conversion between a type and a normal term is an equality
    (`conv_sh_nf`, from `sh_fix` of W1);
  * the normal forms in the three contexts under the binders of `Nat` (`ne_x`, `canon_x`, `ne_f`, `canon_f`,
    `ne_X`, `canon_X`, `ne_nil`); **`nat_canonical`**: `isNf t`, `⊢ t : Nat` give `t = n̄` or `t = λX f. f`;
  * `etaOne` is not β-convertible to `1̄` (`etaOne_ne_one`) but acts as `1` (`etaOne_app`); **`nat_counts`**:
    every normal closed term of type `Nat` is an iterator, `t A F x ≅ Fⁿ x` for one `n` and all `A F x`, and
    the `n` is unique (`count_unique`).
  So the type `Nat` alone picks out the counts, up to one η-variant; numerals are what the type means.

  Nothing here uses `Classical.choice`.
-/
import TDLean.TypeSys.Numerals

namespace TDLean.TypeSys

open Tm

set_option linter.unusedSimpArgs false

/-! ## Lifting and conversion -/

theorem step_lift {t u : Tm} (h : Step t u) : ∀ d c, Step (lift d c t) (lift d c u) := by
  induction h with
  | beta A b a =>
    intro d c
    have e := lift_inst d c 0 a b (Nat.zero_le _)
    rw [Nat.sub_zero] at e
    show Step (app (lam (lift d c A) (lift d (c + 1) b)) (lift d c a)) _
    rw [e]
    exact Step.beta _ _ _
  | piL B _ ih => intro d c; exact Step.piL _ (ih d c)
  | piR A _ ih => intro d c; exact Step.piR _ (ih d (c + 1))
  | lamL b _ ih => intro d c; exact Step.lamL _ (ih d c)
  | lamR A _ ih => intro d c; exact Step.lamR _ (ih d (c + 1))
  | appL a _ ih => intro d c; exact Step.appL _ (ih d c)
  | appR f _ ih => intro d c; exact Step.appR _ (ih d c)

theorem conv_lift {t u : Tm} (h : Conv t u) (d c : Nat) : Conv (lift d c t) (lift d c u) := by
  induction h with
  | refl t => exact .refl _
  | step s => exact .step (step_lift s d c)
  | symm _ ih => exact .symm ih
  | trans _ _ i1 i2 => exact .trans i1 i2

/-! ## Thinning -/

/-- Insert `C` at depth `k`, lifting the entries above it. -/
def ins : Nat → Tm → List Tm → List Tm
  | 0, C, Γ => C :: Γ
  | _ + 1, _, [] => []
  | k + 1, C, A :: Γ => lift 1 k A :: ins k C Γ

theorem lift_up (k : Nat) (t : Tm) : lift 1 (k + 1) (lift 1 0 t) = lift 1 0 (lift 1 k t) :=
  lift_comm 1 1 k 0 t (Nat.zero_le _)

/-- **Thinning**: a judgement survives the insertion of a well-typed entry at any depth. -/
theorem thin {sp : Spec} {Γ : List Tm} {t T : Tm} (h : Der sp Γ t T) :
    ∀ (k : Nat) {C : Tm} {s : Nat}, k ≤ Γ.length → Der sp (Γ.drop k) C (srt s) →
      Der sp (ins k C Γ) (lift 1 k t) (lift 1 k T) := by
  induction h with
  | ax hs =>
    intro k C s hk hC
    cases k with
    | zero => exact .weak (.ax hs) hC
    | succ k => exact absurd hk (by simp)
  | @start Γ A s0 hA ih =>
    intro k C s hk hC
    cases k with
    | zero => exact .weak (.start hA) hC
    | succ k =>
      rw [lift_up]
      have hv : lift 1 (k + 1) (var 0) = var 0 := by simp [lift]
      rw [hv]
      exact .start (ih k (Nat.le_of_succ_le_succ hk) hC)
  | @weak Γ t0 T0 A s0 ht hA ih1 ih2 =>
    intro k C s hk hC
    cases k with
    | zero => exact .weak (.weak ht hA) hC
    | succ k =>
      rw [lift_up, lift_up]
      exact .weak (ih1 k (Nat.le_of_succ_le_succ hk) hC) (ih2 k (Nat.le_of_succ_le_succ hk) hC)
  | prod _ _ hr ih1 ih2 =>
    intro k C s hk hC
    exact .prod (ih1 k hk hC) (ih2 (k + 1) (Nat.succ_le_succ hk) hC) hr
  | @app Γ f a A B _ _ ih1 ih2 =>
    intro k C s hk hC
    have e := lift_inst 1 k 0 a B (Nat.zero_le _)
    rw [Nat.sub_zero] at e
    rw [e]
    exact .app (ih1 k hk hC) (ih2 k hk hC)
  | abs _ _ ih1 ih2 =>
    intro k C s hk hC
    exact .abs (ih1 (k + 1) (Nat.succ_le_succ hk) hC) (ih2 k hk hC)
  | conv _ hc _ ih1 ih2 =>
    intro k C s hk hC
    exact .conv (ih1 k hk hC) (conv_lift hc 1 k) (ih2 k hk hC)

/-! ## Generation lemmas -/

theorem lift_lam_inv {d c : Nat} {t A b : Tm} (h : lift d c t = lam A b) :
    ∃ A0 b0, t = lam A0 b0 ∧ A = lift d c A0 ∧ b = lift d (c + 1) b0 := by
  cases t with
  | lam A0 b0 => simp only [lift, lam.injEq] at h; exact ⟨A0, b0, rfl, h.1.symm, h.2.symm⟩
  | var i => simp only [lift] at h; split at h <;> exact nomatch h
  | srt _ => exact nomatch h
  | pi _ _ => exact nomatch h
  | app _ _ => exact nomatch h

theorem lift_app_inv {d c : Nat} {t f a : Tm} (h : lift d c t = app f a) :
    ∃ f0 a0, t = app f0 a0 ∧ f = lift d c f0 ∧ a = lift d c a0 := by
  cases t with
  | app f0 a0 => simp only [lift, app.injEq] at h; exact ⟨f0, a0, rfl, h.1.symm, h.2.symm⟩
  | var i => simp only [lift] at h; split at h <;> exact nomatch h
  | srt _ => exact nomatch h
  | pi _ _ => exact nomatch h
  | lam _ _ => exact nomatch h

theorem lift_var_inv {t : Tm} {i : Nat} (h : lift 1 0 t = var i) : ∃ j, t = var j ∧ i = j + 1 := by
  cases t with
  | var j => simp only [lift, Nat.not_lt_zero, if_false, var.injEq] at h; exact ⟨j, rfl, h.symm⟩
  | srt _ => exact nomatch h
  | pi _ _ => exact nomatch h
  | lam _ _ => exact nomatch h
  | app _ _ => exact nomatch h

/-- The last rule for an abstraction. -/
theorem gen_lam {sp : Spec} {Γ : List Tm} {A b T : Tm} (h : Der sp Γ (lam A b) T) :
    ∃ B s, Der sp (A :: Γ) b B ∧ Der sp Γ (pi A B) (srt s) ∧ Conv (pi A B) T := by
  generalize e : lam A b = t at h
  induction h generalizing A b with
  | abs hb hP => cases e; exact ⟨_, _, hb, hP, .refl _⟩
  | conv _ hc _ ih _ => obtain ⟨B, s, h1, h2, h3⟩ := ih e; exact ⟨B, s, h1, h2, h3.trans hc⟩
  | @weak Γ t0 T0 C s0 _ hC ih _ =>
    obtain ⟨A0, b0, rfl, rfl, rfl⟩ := lift_lam_inv e.symm
    obtain ⟨B, s, h1, h2, h3⟩ := ih rfl
    exact ⟨lift 1 1 B, s, thin h1 1 (by simp) hC, .weak h2 hC, conv_lift h3 1 0⟩
  | ax _ => exact nomatch e
  | start _ => exact nomatch e
  | prod _ _ _ => exact nomatch e
  | app _ _ => exact nomatch e

/-- The last rule for an application. -/
theorem gen_app {sp : Spec} {Γ : List Tm} {f a T : Tm} (h : Der sp Γ (app f a) T) :
    ∃ A B, Der sp Γ f (pi A B) ∧ Der sp Γ a A ∧ Conv (inst 0 a B) T := by
  generalize e : app f a = t at h
  induction h generalizing f a with
  | app hf ha => cases e; exact ⟨_, _, hf, ha, .refl _⟩
  | conv _ hc _ ih _ => obtain ⟨A, B, h1, h2, h3⟩ := ih e; exact ⟨A, B, h1, h2, h3.trans hc⟩
  | @weak Γ t0 T0 C s0 _ hC ih _ =>
    obtain ⟨f0, a0, rfl, rfl, rfl⟩ := lift_app_inv e.symm
    obtain ⟨A, B, h1, h2, h3⟩ := ih rfl
    have e2 := lift_inst 1 0 0 a0 B (Nat.le_refl _)
    rw [Nat.sub_zero] at e2
    have c := conv_lift h3 1 0
    rw [e2] at c
    exact ⟨lift 1 0 A, lift 1 1 B, .weak h1 hC, .weak h2 hC, c⟩
  | ax _ => exact nomatch e
  | start _ => exact nomatch e
  | prod _ _ _ => exact nomatch e
  | abs _ _ => exact nomatch e

/-- The last rule for a variable. -/
theorem gen_var {sp : Spec} {Γ : List Tm} {i : Nat} {T : Tm} (h : Der sp Γ (var i) T) :
    ∃ A, nth Γ i = some A ∧ Conv (lift (i + 1) 0 A) T := by
  generalize e : var i = t at h
  induction h generalizing i with
  | start _ => cases e; exact ⟨_, rfl, .refl _⟩
  | conv _ hc _ ih _ => obtain ⟨A, h1, h2⟩ := ih e; exact ⟨A, h1, h2.trans hc⟩
  | @weak Γ t0 T0 C s0 _ _ ih _ =>
    obtain ⟨j, rfl, rfl⟩ := lift_var_inv e.symm
    obtain ⟨A, h1, h2⟩ := ih rfl
    refine ⟨A, h1, ?_⟩
    have c := conv_lift h2 1 0
    rwa [lift_lift, Nat.add_comm 1 (j + 1)] at c
  | ax _ => exact nomatch e
  | prod _ _ _ => exact nomatch e
  | app _ _ => exact nomatch e
  | abs _ _ => exact nomatch e

/-- Sorts and products. -/
def isSP : Tm → Bool
  | srt _ | pi _ _ => true
  | _ => false

theorem isSP_lift {d c : Nat} : ∀ {t : Tm}, isSP (lift d c t) = true → isSP t = true
  | srt _, _ => rfl
  | pi _ _, _ => rfl
  | var i, h => by simp only [lift] at h; split at h <;> exact nomatch h
  | lam _ _, h => nomatch h
  | app _ _, h => nomatch h

/-- The type of a sort or a product is convertible to a sort. -/
theorem gen_sp {sp : Spec} {Γ : List Tm} {t T : Tm} (h : Der sp Γ t T) (hs : isSP t = true) :
    ∃ s, Conv (srt s) T := by
  induction h with
  | ax _ => exact ⟨_, .refl _⟩
  | prod _ _ _ => exact ⟨_, .refl _⟩
  | conv _ hc _ ih _ => obtain ⟨s, h1⟩ := ih hs; exact ⟨s, h1.trans hc⟩
  | weak _ _ ih _ => obtain ⟨s, h1⟩ := ih (isSP_lift hs); exact ⟨s, conv_lift h1 1 0⟩
  | start _ => exact nomatch hs
  | app _ _ => exact nomatch hs
  | abs _ _ => exact nomatch hs

/-! ## Types of System F are normal -/

theorem sh_der {Γ : List Tm} {t T : Tm} (d : Der lam2 Γ t T) : Sh (mask Γ) T := shape_sh (lam2_main d).1

theorem sh_ty {Γ : List Tm} {X : Tm} {s : Nat} (d : Der lam2 Γ X (srt s)) : Sh (mask Γ) X := by
  rcases shape_sort (lam2_main d).1 with ⟨_, h⟩ | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

/-- **A type of System F convertible to a normal term is that term.** -/
theorem conv_sh_nf {m : Nat → Bool} {X Y : Tm} (hX : Sh m X) (hY : isNf Y = true) (h : Conv X Y) : X = Y := by
  obtain ⟨w, h1, h2⟩ := conv_join h
  rw [← star_fix (sh_fix hX) h1, star_nf h2 hY]

theorem nf_ne {t : Tm} (h : isNf t = true) (hs : isSP t = false) (hl : ∀ A b, t ≠ lam A b) : isNe t = true := by
  cases t with
  | var _ => rfl
  | app f a => simp only [isNf] at h; simpa only [isNe] using h
  | srt _ => exact nomatch hs
  | pi _ _ => exact nomatch hs
  | lam A b => exact absurd rfl (hl A b)

/-! ## Normal forms under the binders of `Nat` -/

abbrev Gx : List Tm := [var 1, pi (var 0) (var 1), srt 0]
abbrev Gf : List Tm := [pi (var 0) (var 1), srt 0]
abbrev GX : List Tm := [srt 0]

theorem ne_x : ∀ {t T : Tm}, isNe t = true → Der lam2 Gx t T →
    (t = var 0 ∧ T = var 2) ∨ (t = var 1 ∧ T = pi (var 2) (var 3)) ∨ (t = var 2 ∧ T = srt 0) ∨
      (∃ a, t = app (var 1) a ∧ Der lam2 Gx a (var 2) ∧ T = var 2)
  | var i, T, _, d => by
    obtain ⟨A, hA, hc⟩ := gen_var d
    have hT := sh_der d
    match i, hA with
    | 0, hA =>
      simp only [nth, Option.some.injEq] at hA; subst hA
      exact Or.inl ⟨rfl, (conv_sh_nf hT rfl hc.symm)⟩
    | 1, hA =>
      simp only [nth, Option.some.injEq] at hA; subst hA
      exact Or.inr (Or.inl ⟨rfl, (conv_sh_nf hT rfl hc.symm)⟩)
    | 2, hA =>
      simp only [nth, Option.some.injEq] at hA; subst hA
      exact Or.inr (Or.inr (Or.inl ⟨rfl, (conv_sh_nf hT rfl hc.symm)⟩))
    | _ + 3, hA => simp only [nth] at hA; exact nomatch hA
  | app f a, T, hn, d => by
    simp only [isNe, Bool.and_eq_true] at hn
    obtain ⟨A, B, df, da, hc⟩ := gen_app d
    rcases ne_x hn.1 df with ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩
    · exact nomatch h
    · simp only [pi.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inr (Or.inr ⟨a, rfl, da, conv_sh_nf (sh_der d) rfl hc.symm⟩))
    · exact nomatch h
    · exact nomatch h
  | srt _, _, hn, _ => nomatch hn
  | pi _ _, _, hn, _ => nomatch hn
  | lam _ _, _, hn, _ => nomatch hn

/-- Normal terms of type `X` in `x : X, f : X → X, X : *` are `fⁿ x`. -/
theorem canon_x : ∀ {t : Tm}, isNf t = true → Der lam2 Gx t (var 2) → ∃ n, t = iter (var 1) n (var 0)
  | srt _, _, d => by
    obtain ⟨s, hc⟩ := gen_sp d rfl
    exact nomatch conv_sh_nf (sh_der d) rfl hc.symm
  | pi _ _, _, d => by
    obtain ⟨s, hc⟩ := gen_sp d rfl
    exact nomatch conv_sh_nf (sh_der d) rfl hc.symm
  | lam _ _, _, d => by
    obtain ⟨B, s, _, hP, hc⟩ := gen_lam d
    exact nomatch conv_sh_nf (sh_ty hP) rfl hc
  | var i, _, d => by
    rcases ne_x rfl d with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h, _⟩
    · exact ⟨0, h⟩
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
  | app f a, hn, d => by
    have hne : isNe (app f a) = true := by simpa only [isNf, isNe] using hn
    simp only [isNf, Bool.and_eq_true] at hn
    rcases ne_x hne d with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨a', h, da, _⟩
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · simp only [app.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨n, rfl⟩ := canon_x hn.2 da
      exact ⟨n + 1, rfl⟩

theorem ne_f : ∀ {t T : Tm}, isNe t = true → Der lam2 Gf t T →
    (t = var 0 ∧ T = pi (var 1) (var 2)) ∨ (t = var 1 ∧ T = srt 0) ∨ (∃ a, t = app (var 0) a ∧ T = var 1)
  | var i, T, _, d => by
    obtain ⟨A, hA, hc⟩ := gen_var d
    have hT := sh_der d
    match i, hA with
    | 0, hA =>
      simp only [nth, Option.some.injEq] at hA; subst hA
      exact Or.inl ⟨rfl, (conv_sh_nf hT rfl hc.symm)⟩
    | 1, hA =>
      simp only [nth, Option.some.injEq] at hA; subst hA
      exact Or.inr (Or.inl ⟨rfl, (conv_sh_nf hT rfl hc.symm)⟩)
    | _ + 2, hA => simp only [nth] at hA; exact nomatch hA
  | app f a, T, hn, d => by
    simp only [isNe, Bool.and_eq_true] at hn
    obtain ⟨A, B, df, _, hc⟩ := gen_app d
    rcases ne_f hn.1 df with ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩
    · simp only [pi.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr (Or.inr ⟨a, rfl, conv_sh_nf (sh_der d) rfl hc.symm⟩)
    · exact nomatch h
    · exact nomatch h
  | srt _, _, hn, _ => nomatch hn
  | pi _ _, _, hn, _ => nomatch hn
  | lam _ _, _, hn, _ => nomatch hn

/-- Normal terms of type `X → X` in `f : X → X, X : *` are `f` and `λx. fⁿ x`. -/
theorem canon_f {t : Tm} (hn : isNf t = true) (d : Der lam2 Gf t (pi (var 1) (var 2))) :
    t = var 0 ∨ ∃ n, t = lam (var 1) (iter (var 1) n (var 0)) := by
  cases t with
  | lam A b =>
    obtain ⟨B, s, db, hP, hc⟩ := gen_lam d
    have e := conv_sh_nf (sh_ty hP) rfl hc
    simp only [pi.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp only [isNf, Bool.and_eq_true] at hn
    obtain ⟨n, rfl⟩ := canon_x hn.2 db
    exact Or.inr ⟨n, rfl⟩
  | srt _ =>
    obtain ⟨s, hc⟩ := gen_sp d rfl
    exact nomatch conv_sh_nf (sh_der d) rfl hc.symm
  | pi _ _ =>
    obtain ⟨s, hc⟩ := gen_sp d rfl
    exact nomatch conv_sh_nf (sh_der d) rfl hc.symm
  | var i =>
    rcases ne_f rfl d with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, h⟩
    · exact Or.inl h
    · exact nomatch h
    · exact nomatch h
  | app f a =>
    have hne : isNe (app f a) = true := by simpa only [isNf, isNe] using hn
    rcases ne_f hne d with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h

theorem ne_X : ∀ {t T : Tm}, isNe t = true → Der lam2 GX t T → t = var 0 ∧ T = srt 0
  | var i, T, _, d => by
    obtain ⟨A, hA, hc⟩ := gen_var d
    match i, hA with
    | 0, hA =>
      simp only [nth, Option.some.injEq] at hA; subst hA
      exact ⟨rfl, conv_sh_nf (sh_der d) rfl hc.symm⟩
    | _ + 1, hA => simp only [nth] at hA; exact nomatch hA
  | app f a, T, hn, d => by
    simp only [isNe, Bool.and_eq_true] at hn
    obtain ⟨A, B, df, _, _⟩ := gen_app d
    exact nomatch (ne_X hn.1 df).2
  | srt _, _, hn, _ => nomatch hn
  | pi _ _, _, hn, _ => nomatch hn
  | lam _ _, _, hn, _ => nomatch hn

/-- Normal terms of type `(X → X) → X → X` in `X : *`. -/
theorem canon_X {t : Tm} (hn : isNf t = true)
    (d : Der lam2 GX t (pi (pi (var 0) (var 1)) (pi (var 1) (var 2)))) :
    t = lam (pi (var 0) (var 1)) (var 0) ∨ ∃ n, t = lam (pi (var 0) (var 1)) (lam (var 1) (iter (var 1) n (var 0))) := by
  cases t with
  | lam A b =>
    obtain ⟨B, s, db, hP, hc⟩ := gen_lam d
    have e := conv_sh_nf (sh_ty hP) rfl hc
    simp only [pi.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp only [isNf, Bool.and_eq_true] at hn
    rcases canon_f hn.2 db with rfl | ⟨n, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨n, rfl⟩
  | srt _ =>
    obtain ⟨s, hc⟩ := gen_sp d rfl
    exact nomatch conv_sh_nf (sh_der d) rfl hc.symm
  | pi _ _ =>
    obtain ⟨s, hc⟩ := gen_sp d rfl
    exact nomatch conv_sh_nf (sh_der d) rfl hc.symm
  | var i => exact nomatch (ne_X rfl d).2
  | app f a =>
    have hne : isNe (app f a) = true := by simpa only [isNf, isNe] using hn
    exact nomatch (ne_X hne d).2

theorem ne_nil : ∀ {t T : Tm}, isNe t = true → Der lam2 [] t T → False
  | var i, _, _, d => by
    obtain ⟨A, hA, _⟩ := gen_var d
    simp only [nth] at hA; exact nomatch hA
  | app f a, _, hn, d => by
    simp only [isNe, Bool.and_eq_true] at hn
    obtain ⟨_, _, df, _, _⟩ := gen_app d
    exact ne_nil hn.1 df
  | srt _, _, hn, _ => nomatch hn
  | pi _ _, _, hn, _ => nomatch hn
  | lam _ _, _, hn, _ => nomatch hn

/-! ## Canonicity -/

/-- `λX f. f`: the η-short form of `1`. -/
def etaOne : Tm := lam (srt 0) (lam (pi (var 0) (var 1)) (var 0))

/-- **Canonicity for `Nat`**: a β-normal closed term of type `Nat` is a numeral or `λX f. f`. -/
theorem nat_canonical {t : Tm} (hn : isNf t = true) (d : Der lam2 [] t NatT) : (∃ n, t = num n) ∨ t = etaOne := by
  cases t with
  | lam A b =>
    obtain ⟨B, s, db, hP, hc⟩ := gen_lam d
    have e := conv_sh_nf (sh_ty hP) rfl hc
    simp only [NatT, pi.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp only [isNf, Bool.and_eq_true] at hn
    rcases canon_X hn.2 db with rfl | ⟨n, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl ⟨n, rfl⟩
  | srt _ =>
    obtain ⟨s, hc⟩ := gen_sp d rfl
    exact nomatch conv_sh_nf (sh_der d) rfl hc.symm
  | pi _ _ =>
    obtain ⟨s, hc⟩ := gen_sp d rfl
    exact nomatch conv_sh_nf (sh_der d) rfl hc.symm
  | var i => exact (ne_nil rfl d).elim
  | app f a =>
    have hne : isNe (app f a) = true := by simpa only [isNf, isNe] using hn
    exact (ne_nil hne d).elim

theorem etaOne_check : checks lam2 50 40 etaOne NatT = true := by decide +kernel

/-- `λX f. f` is not β-convertible to `1̄` (both are normal and different). -/
theorem etaOne_ne_one : ¬ Conv etaOne (num 1) := fun h => nomatch conv_nf h rfl (num_nf 1)

/-- `λX f. f` acts as `1`: `(λX f. f) A F x ≅ F x`. -/
theorem etaOne_app (A F x : Tm) : Conv (app (app (app etaOne A) F) x) (iter F 1 x) := by
  have s1 := conv_appL x (conv_appL F (beta_c (srt 0) (lam (pi (var 0) (var 1)) (var 0)) A))
  have e1 : inst 0 A (lam (pi (var 0) (var 1)) (var 0)) = lam (inst 0 A (pi (var 0) (var 1))) (var 0) := by
    simp [inst]
  rw [e1] at s1
  have s2 := conv_appL x (beta_c (inst 0 A (pi (var 0) (var 1))) (var 0) F)
  have e2 : inst 0 F (var 0) = F := by simp [inst, lift_zero]
  rw [e2] at s2
  exact s1.trans s2

/-- **Every normal closed term of type `Nat` counts**: it acts as the iterator `Fⁿ x` for one `n`. -/
theorem nat_counts {t : Tm} (hn : isNf t = true) (d : Der lam2 [] t NatT) :
    ∃ n, ∀ A F x, Conv (app (app (app t A) F) x) (iter F n x) := by
  rcases nat_canonical hn d with ⟨n, rfl⟩ | rfl
  · exact ⟨n, num_app n⟩
  · exact ⟨1, etaOne_app⟩

/-- The count is unique: a term cannot act as `Fⁿ x` and `Fᵐ x` for `n ≠ m`. -/
theorem count_unique {t : Tm} {n m : Nat} (hn : ∀ A F x, Conv (app (app (app t A) F) x) (iter F n x))
    (hm : ∀ A F x, Conv (app (app (app t A) F) x) (iter F m x)) : n = m :=
  iter_inj (conv_nf ((hn (srt 0) (var 1) (var 0)).symm.trans (hm (srt 0) (var 1) (var 0)))
    (ne_nf (isNe_iter n)) (ne_nf (isNe_iter m)))

end TDLean.TypeSys
