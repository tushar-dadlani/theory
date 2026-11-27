/-
  TDLean.TypeSys.Subred -- **subject reduction for System F**, and canonicity for every strongly normalising
  closed term of type `Nat`.

  * `step_inst`, `conv_inst`: β-steps and conversion commute with instantiation;
  * **`der_subst`** (any PTS): the substitution lemma, `Γ' ⊢ t : T` with `Γ'` having `A` at depth `k` and
    `Γ'_{>k} ⊢ a : A` give `Γ'[a] ⊢ t[k := a] : T[k := a]`;
  * **`subred`**: in `lam2` a β-step preserves the type (`subred_star`: so does reduction); the β-case uses
    `gen_lam`, `sh_conv` (Π-injectivity, from Church–Rosser) and `der_subst`; types are normal, so they never step;
  * `step?_complete`: the one-step function finds a step whenever there is one; **`typed_nf`**: a typed term of
    `lam2` with no β-step is β-normal (`isNf`);
  * `SN`: strong normalisation (every reduction sequence ends), constructive (an inductive predicate);
    `sn_nf`: a strongly normalising term reduces to a term with no step;
  * **`nat_sn_canonical`**, **`nat_sn_exact`**: a strongly normalising closed term of type `Nat` is β-convertible to
    a numeral or `λX f. f`, and βη-convertible to `n̄` for exactly one `n`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.TypeSys.Eta

namespace TDLean.TypeSys

open Tm

set_option linter.unusedSimpArgs false

/-! ## Instantiation and β -/

theorem step_inst {t u : Tm} (h : Step t u) : ∀ (j : Nat) (s : Tm), Step (inst j s t) (inst j s u) := by
  induction h with
  | beta A b a =>
    intro j s
    have e := inst_inst s j 0 a b (Nat.zero_le _)
    rw [Nat.sub_zero] at e
    show Step (app (lam (inst j s A) (inst (j + 1) s b)) (inst j s a)) _
    rw [e]
    exact Step.beta _ _ _
  | piL B _ ih => intro j s; exact Step.piL _ (ih j s)
  | piR A _ ih => intro j s; exact Step.piR _ (ih (j + 1) s)
  | lamL b _ ih => intro j s; exact Step.lamL _ (ih j s)
  | lamR A _ ih => intro j s; exact Step.lamR _ (ih (j + 1) s)
  | appL a _ ih => intro j s; exact Step.appL _ (ih j s)
  | appR f _ ih => intro j s; exact Step.appR _ (ih j s)

theorem conv_inst {t u : Tm} (h : Conv t u) (j : Nat) (s : Tm) : Conv (inst j s t) (inst j s u) := by
  induction h with
  | refl t => exact .refl _
  | step s' => exact .step (step_inst s' j s)
  | symm _ ih => exact .symm ih
  | trans _ _ i1 i2 => exact .trans i1 i2

theorem star_conv {t u : Tm} (h : Star Step t u) : Conv t u := by
  induction h with
  | refl => exact .refl _
  | tail _ s ih => exact ih.trans (.step s)

/-! ## The substitution lemma -/

/-- Substitute `a` for the entry at depth `k` of a context: the entry goes, the entries above it are
instantiated. -/
def sbs : Nat → Tm → List Tm → List Tm
  | _, _, [] => []
  | 0, _, _ :: Γ => Γ
  | k + 1, a, B :: Γ => inst k a B :: sbs k a Γ

theorem inst_var0 (a : Tm) : inst 0 a (var 0) = a := by simp [inst, lift_zero]

/-- **The substitution lemma**, at any depth of the context. -/
theorem der_subst {sp : Spec} {Γ : List Tm} {t T : Tm} (h : Der sp Γ t T) :
    ∀ (k : Nat) {a A : Tm}, nth Γ k = some A → Der sp (Γ.drop (k + 1)) a A →
      Der sp (sbs k a Γ) (inst k a t) (inst k a T) := by
  induction h with
  | ax _ => intro k a A hn; exact nomatch hn
  | @start Γ A0 s hA ih =>
    intro k a A hn ha
    cases k with
    | zero =>
      simp only [nth, Option.some.injEq] at hn
      subst hn
      rw [inst_var0, inst0_lift]
      exact ha
    | succ k =>
      have e1 : inst (k + 1) a (var 0) = var 0 := by simp [inst]
      have e2 : inst (k + 1) a (lift 1 0 A0) = lift 1 0 (inst k a A0) := inst_lift_comm a 1 k 0 A0 (Nat.zero_le _)
      rw [e1, e2]
      exact .start (ih k hn ha)
  | @weak Γ t0 T0 C s ht hC ih1 ih2 =>
    intro k a A hn ha
    cases k with
    | zero =>
      simp only [nth, Option.some.injEq] at hn
      subst hn
      rw [inst0_lift, inst0_lift]
      exact ht
    | succ k =>
      rw [inst_lift_comm a 1 k 0 t0 (Nat.zero_le _), inst_lift_comm a 1 k 0 T0 (Nat.zero_le _)]
      exact .weak (ih1 k hn ha) (ih2 k hn ha)
  | prod _ _ hr ih1 ih2 =>
    intro k a A hn ha
    exact .prod (ih1 k hn ha) (ih2 (k + 1) hn ha) hr
  | @app Γ f b A0 B _ _ ih1 ih2 =>
    intro k a A hn ha
    have e := inst_inst a k 0 b B (Nat.zero_le _)
    rw [Nat.sub_zero] at e
    rw [e]
    exact .app (ih1 k hn ha) (ih2 k hn ha)
  | abs _ _ ih1 ih2 =>
    intro k a A hn ha
    exact .abs (ih1 (k + 1) hn ha) (ih2 k hn ha)
  | conv _ hc _ ih1 ih2 =>
    intro k a A hn ha
    exact .conv (ih1 k hn ha) (conv_inst hc k a) (ih2 k hn ha)

/-! ## Subject reduction -/

theorem sh_step {m : Nat → Bool} {X u : Tm} (h : Sh m X) (hs : Step X u) : u = X := sh_fix h (par_of_step hs)

/-- A variable outside the mask does not occur, so what is substituted for it does not matter. -/
theorem inst_free {M : Nat → Bool} {B : Tm} (h : TyM M B) : ∀ (j : Nat) (a a' : Tm), M j = false →
    inst j a B = inst j a' B := by
  induction h with
  | @var M i hi =>
    intro j a a' hj
    have hne : i ≠ j := fun e => by subst e; rw [hi] at hj; exact nomatch hj
    simp only [inst, hne, if_false]
  | arr _ _ ihA ihB =>
    intro j a a' hj
    simp only [inst, ihA j a a' hj, ihB (j + 1) a a' hj]
  | all _ ihB =>
    intro j a a' hj
    simp only [inst, ihB (j + 1) a a' hj]

/-- **Subject reduction** for System F: a β-step preserves the type. -/
theorem subred {Γ : List Tm} {t T : Tm} (d : Der lam2 Γ t T) : ∀ {u : Tm}, Step t u → Der lam2 Γ u T := by
  induction d with
  | ax _ => intro u hs; exact nomatch hs
  | start _ => intro u hs; exact nomatch hs
  | weak _ hC ih1 _ =>
    intro u hs
    obtain ⟨t', rfl, st⟩ := step_lift_inv hs rfl
    exact .weak (ih1 st) hC
  | prod hA hB hr =>
    intro u hs
    rw [sh_step (sh_ty (Der.prod hA hB hr)) hs]
    exact .prod hA hB hr
  | @abs Γ A b B s hb hP ih1 _ =>
    intro u hs
    cases hs with
    | lamL _ hA =>
      have e := sh_step (sh_ty hP) (Step.piL B hA)
      simp only [pi.injEq, and_true] at e
      subst e
      exact .abs hb hP
    | lamR _ hb' => exact .abs (ih1 hb') hP
  | @app Γ f a A B hf ha ih1 ih2 =>
    intro u hs
    cases hs with
    | beta A0 b _ =>
      obtain ⟨B', s, hb, hP, hc⟩ := gen_lam hf
      have e := sh_conv (sh_ty hP) (sh_der hf) hc
      simp only [pi.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact der_subst hb 0 rfl ha
    | appL _ hf' => exact .app (ih1 hf') ha
    | @appR _ _ a' ha' =>
      have hd := Der.app hf (ih2 ha')
      rcases sh_der hf with h | h | h
      · exact nomatch h
      · exact nomatch h
      · cases h with
        | arr _ hB => rw [inst_free hB 0 a' a rfl] at hd; exact hd
        | all _ =>
          have e := sh_step (sh_ty ha) ha'
          subst e
          exact hd
  | conv _ hc hB ih1 _ =>
    intro u hs
    exact .conv (ih1 hs) hc hB

theorem subred_star {Γ : List Tm} {t u T : Tm} (d : Der lam2 Γ t T) (h : Star Step t u) : Der lam2 Γ u T := by
  induction h with
  | refl => exact d
  | tail _ s ih => exact subred ih s

/-! ## Typed terms without a step are normal -/

theorem step?_complete {t u : Tm} (h : Step t u) : ∃ v, step? t = some v := by
  induction h with
  | beta A b a => exact ⟨_, rfl⟩
  | @piL A A' B _ ih =>
    obtain ⟨v, hv⟩ := ih
    exact ⟨_, by simp only [step?, hv]; try rfl⟩
  | @piR A B B' _ ih =>
    obtain ⟨v, hv⟩ := ih
    cases hA : step? A with
    | some A' => exact ⟨_, by simp only [step?, hA]; try rfl⟩
    | none => exact ⟨_, by simp only [step?, hA, hv]; try rfl⟩
  | @lamL A A' b _ ih =>
    obtain ⟨v, hv⟩ := ih
    exact ⟨_, by simp only [step?, hv]; try rfl⟩
  | @lamR A b b' _ ih =>
    obtain ⟨v, hv⟩ := ih
    cases hA : step? A with
    | some A' => exact ⟨_, by simp only [step?, hA]; try rfl⟩
    | none => exact ⟨_, by simp only [step?, hA, hv]; try rfl⟩
  | @appL f f' a _ ih =>
    obtain ⟨v, hv⟩ := ih
    cases f with
    | lam A b => exact ⟨_, rfl⟩
    | srt _ => exact nomatch hv
    | var _ => exact nomatch hv
    | pi A B => exact ⟨_, by simp only [step?] at hv ⊢; rw [hv]; try rfl⟩
    | app g c => exact ⟨_, by simp only [step?] at hv ⊢; rw [hv]; try rfl⟩
  | @appR f a a' _ ih =>
    obtain ⟨v, hv⟩ := ih
    cases f with
    | lam A b => exact ⟨_, rfl⟩
    | srt _ => exact ⟨_, by simp only [step?, hv]; try rfl⟩
    | var _ => exact ⟨_, by simp only [step?, hv]; try rfl⟩
    | pi A B =>
      cases hf : step? (pi A B) with
      | some f' => exact ⟨_, by simp only [step?] at hf ⊢; rw [hf]; try rfl⟩
      | none => exact ⟨_, by simp only [step?] at hf ⊢; rw [hf, hv]; try rfl⟩
    | app g c =>
      cases hf : step? (app g c) with
      | some f' => exact ⟨_, by simp only [step?] at hf ⊢; rw [hf]; try rfl⟩
      | none => exact ⟨_, by simp only [step?] at hf ⊢; rw [hf, hv]; try rfl⟩

theorem step?_none {t : Tm} (h : step? t = none) : ∀ u, ¬ Step t u := by
  intro u hs
  obtain ⟨v, hv⟩ := step?_complete hs
  rw [h] at hv
  exact nomatch hv

theorem ty_isNf {m : Nat → Bool} {t : Tm} (h : TyM m t) : isNf t = true := by
  induction h with
  | var _ => rfl
  | arr _ _ ihA ihB => simp only [isNf, ihA, ihB, Bool.and_self]
  | all _ ihB => simp only [isNf, ihB, Bool.and_self]

theorem sh_isNf {m : Nat → Bool} {t : Tm} (h : Sh m t) : isNf t = true := by
  rcases h with rfl | rfl | h
  · rfl
  · rfl
  · exact ty_isNf h

/-- The type of a typed product or sort is not a product. -/
theorem sp_not_pi {Γ : List Tm} {t A B : Tm} (d : Der lam2 Γ t (pi A B)) (hs : isSP t = true) : False := by
  obtain ⟨s, hc⟩ := gen_sp d hs
  exact nomatch conv_sh_nf (sh_der d) rfl hc.symm

/-- **A typed term of System F with no β-step is β-normal.** -/
theorem typed_nf : ∀ {Γ : List Tm} {t T : Tm}, Der lam2 Γ t T → (∀ u, ¬ Step t u) → isNf t = true
  | _, srt _, _, _, _ => rfl
  | _, var _, _, _, _ => rfl
  | Γ, pi A B, T, d, _ => by
    obtain ⟨s, hc⟩ := gen_sp d rfl
    have e := conv_sh_nf (sh_der d) rfl hc.symm
    subst e
    exact sh_isNf (sh_ty d)
  | Γ, lam A b, T, d, hn => by
    obtain ⟨B, s, hb, hP, _⟩ := gen_lam d
    have h1 := sh_isNf (sh_ty hP)
    simp only [isNf, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, typed_nf hb (fun u h => hn _ (Step.lamR A h))⟩
  | Γ, app f a, T, d, hn => by
    obtain ⟨A, B, hf, ha, _⟩ := gen_app d
    have nf := typed_nf hf (fun u h => hn _ (Step.appL a h))
    have na := typed_nf ha (fun u h => hn _ (Step.appR f h))
    have hsp : isSP f = false := by
      cases hs : isSP f with
      | false => rfl
      | true => exact (sp_not_pi hf hs).elim
    have hl : ∀ A0 b0, f ≠ lam A0 b0 := by
      rintro A0 b0 rfl
      exact hn _ (Step.beta A0 b0 a)
    simp only [isNf, nf_ne nf hsp hl, na, Bool.and_self]

/-! ## Strong normalisation and canonicity -/

/-- **Strong normalisation**: every β-reduction sequence from `t` ends. -/
inductive SN : Tm → Prop where
  | intro {t : Tm} : (∀ u, Step t u → SN u) → SN t

/-- A strongly normalising term reduces to a term with no step. -/
theorem sn_nf {t : Tm} (h : SN t) : ∃ u, Star Step t u ∧ ∀ v, ¬ Step u v := by
  induction h with
  | @intro t _ ih =>
    cases hs : step? t with
    | none => exact ⟨t, .refl _, step?_none hs⟩
    | some u =>
      obtain ⟨w, hw, hn⟩ := ih u (step?_sound hs)
      exact ⟨w, (Star.single (step?_sound hs)).trans hw, hn⟩

/-- A strongly normalising typed term of System F reduces to a β-normal term of the same type. -/
theorem sn_typed_nf {Γ : List Tm} {t T : Tm} (hs : SN t) (d : Der lam2 Γ t T) :
    ∃ u, Star Step t u ∧ isNf u = true ∧ Der lam2 Γ u T := by
  obtain ⟨u, hu, hn⟩ := sn_nf hs
  have du := subred_star d hu
  exact ⟨u, hu, typed_nf du hn, du⟩

/-- **Canonicity for strongly normalising terms**: a closed term of type `Nat` that is strongly normalising is
β-convertible to a numeral or to `λX f. f`. -/
theorem nat_sn_canonical {t : Tm} (hs : SN t) (d : Der lam2 [] t NatT) :
    (∃ n, Conv t (num n)) ∨ Conv t etaOne := by
  obtain ⟨u, hu, hn, du⟩ := sn_typed_nf hs d
  rcases nat_canonical hn du with ⟨n, rfl⟩ | rfl
  · exact Or.inl ⟨n, star_conv hu⟩
  · exact Or.inr (star_conv hu)

/-- **Exact canonicity for strongly normalising terms**: βη-convertible to `n̄` for exactly one `n`. -/
theorem nat_sn_exact {t : Tm} (hs : SN t) (d : Der lam2 [] t NatT) :
    ∃ n, ConvE t (num n) ∧ ∀ m, ConvE t (num m) → m = n := by
  obtain ⟨u, hu, hn, du⟩ := sn_typed_nf hs d
  obtain ⟨n, h1, h2⟩ := nat_exact hn du
  have c := conv_convE (star_conv hu)
  exact ⟨n, c.trans h1, fun m h => h2 m ((ConvE.symm c).trans h)⟩

end TDLean.TypeSys
