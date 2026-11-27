/-
  TDLean.TypeSys.NatCanon -- **canonicity for `λP2` with `nat`**: every closed term of type `nat` reduces to a
  numeral `succⁿ zero`, for exactly one `n`.

  * `step?_none`: the normaliser of `NatTy.lean` finds a step whenever there is one;
  * `conv_srt_pi`, `conv_srt_nat`, `conv_pi_nat`: sorts, products and `nat` are pairwise not convertible
    (Church–Rosser);
  * closed generation lemmas (`gen0_srt`, `gen0_app`, `gen0_nat`, `gen0_zero`, `gen0_var`);
  * **`nf_closed`**: a closed term with no βι-step whose type converts to a product is an abstraction, and one whose
    type converts to `nat` is a numeral; so no closed normal term is an application, and a closed normal recursor
    `nrec P a f n` is impossible (its scrutinee would be a numeral, an ι-redex);
  * **`nat_canonical`**: `⊢ t : nat` gives `t →* succⁿ zero` (strong normalisation `lamPN_sn`, subject reduction
    `subred_pts`); **`nat_exact`**: the `n` is unique.

  Nothing here uses `Classical.choice`.
-/
import TDLean.TypeSys.NatSn
import TDLean.TypeSys.NatSubred

namespace TDLean.TypeSys.PN

open Tm

set_option linter.unusedSimpArgs false

/-! ## The normaliser is complete for one step -/

theorem appStep_none {f a : Tm} {of oa : Option Tm} (h : appStep f a of oa = none) :
    (∀ A b, f ≠ lam A b) ∧ of = none ∧ oa = none := by
  unfold appStep at h
  split at h
  · exact nomatch h
  · rename_i hf
    split at h
    · exact nomatch h
    · split at h
      · exact nomatch h
      · exact ⟨fun A b e => hf A b e, by assumption, by assumption⟩

theorem recStep_none {P a f n : Tm} {oP oa of on : Option Tm} (h : recStep P a f n oP oa of on = none) :
    n ≠ zero ∧ (∀ m, n ≠ succ m) ∧ oP = none ∧ oa = none ∧ of = none ∧ on = none := by
  unfold recStep at h
  split at h
  · exact nomatch h
  · exact nomatch h
  · rename_i h1 h2
    split at h
    · exact nomatch h
    · split at h
      · exact nomatch h
      · split at h
        · exact nomatch h
        · split at h
          · exact nomatch h
          · exact ⟨h1, h2, by assumption, by assumption, by assumption, by assumption⟩

/-- **No step when the normaliser finds none.** -/
theorem step?_none : ∀ {t : Tm}, step? t = none → ∀ u, ¬ Step t u
  | app f a, h, u, s => by
    obtain ⟨hl, hf, ha⟩ := appStep_none (show appStep f a (step? f) (step? a) = none from h)
    cases s with
    | beta A b _ => exact hl A b rfl
    | appL _ s => exact step?_none hf _ s
    | appR _ s => exact step?_none ha _ s
  | nrec P a f n, h, u, s => by
    obtain ⟨hz, hs, hP, ha, hf, hn⟩ :=
      recStep_none (show recStep P a f n (step? P) (step? a) (step? f) (step? n) = none from h)
    cases s with
    | iz => exact hz rfl
    | is _ _ _ m => exact hs m rfl
    | recP _ _ _ s => exact step?_none hP _ s
    | recA _ _ _ s => exact step?_none ha _ s
    | recF _ _ _ s => exact step?_none hf _ s
    | recN _ _ _ s => exact step?_none hn _ s
  | pi A B, h, u, s => by
    simp only [step?] at h
    cases hA : step? A with
    | some _ => rw [hA] at h; exact nomatch h
    | none =>
      rw [hA] at h
      cases hB : step? B with
      | some _ => rw [hB] at h; exact nomatch h
      | none =>
        cases s with
        | piL _ s => exact step?_none hA _ s
        | piR _ s => exact step?_none hB _ s
  | lam A b, h, u, s => by
    simp only [step?] at h
    cases hA : step? A with
    | some _ => rw [hA] at h; exact nomatch h
    | none =>
      rw [hA] at h
      cases hb : step? b with
      | some _ => rw [hb] at h; exact nomatch h
      | none =>
        cases s with
        | lamL _ s => exact step?_none hA _ s
        | lamR _ s => exact step?_none hb _ s
  | succ n, h, u, s => by
    simp only [step?] at h
    cases hn : step? n with
    | some _ => rw [hn] at h; exact nomatch h
    | none =>
      cases s with
      | succ s => exact step?_none hn _ s
  | srt _, _, _, s => nomatch s
  | var _, _, _, s => nomatch s
  | nat, _, _, s => nomatch s
  | zero, _, _, s => nomatch s

/-! ## Shapes that are not convertible -/

theorem star_srt {s : Nat} {w : Tm} (h : Star Par (srt s) w) : w = srt s := star_fix (fun hp => srt_par hp) h

theorem nat_par {u : Tm} (h : Par nat u) : u = nat := by cases h; rfl

theorem star_nat {w : Tm} (h : Star Par nat w) : w = nat := star_fix (fun hp => nat_par hp) h

theorem conv_srt_pi {s : Nat} {A B : Tm} (h : Conv (srt s) (pi A B)) : False := by
  obtain ⟨w, h1, h2⟩ := conv_join h
  obtain ⟨_, _, e, _, _⟩ := star_pi h2 rfl
  rw [star_srt h1] at e
  exact nomatch e

theorem conv_srt_nat {s : Nat} (h : Conv (srt s) nat) : False := by
  obtain ⟨w, h1, h2⟩ := conv_join h
  rw [star_srt h1] at h2
  exact nomatch star_nat h2

theorem conv_pi_nat {A B : Tm} (h : Conv (pi A B) nat) : False := by
  obtain ⟨w, h1, h2⟩ := conv_join h
  obtain ⟨_, _, e, _, _⟩ := star_pi h1 rfl
  rw [star_nat h2] at e
  exact nomatch e

/-! ## Closed generation -/

theorem gen0_var {sp : Spec} {Γ : List Tm} {t T : Tm} (h : Der sp Γ t T) :
    Γ = [] → ∀ i, t ≠ var i := by
  induction h with
  | start _ _ => intro e; exact nomatch e
  | weak _ _ _ _ => intro e; exact nomatch e
  | conv _ _ _ ih _ => exact ih
  | _ => intro _ i e; exact nomatch e

theorem gen0_srt {sp : Spec} {Γ : List Tm} {t T : Tm} (h : Der sp Γ t T) :
    Γ = [] → ∀ s, t = srt s → ∃ s', Conv (srt s') T := by
  induction h with
  | @ax s₁ s₂ _ => intro _ _ _; exact ⟨s₂, .refl _⟩
  | start _ _ => intro e; exact nomatch e
  | weak _ _ _ _ => intro e; exact nomatch e
  | conv _ hc _ ih _ =>
    intro e s et
    obtain ⟨s', h'⟩ := ih e s et
    exact ⟨s', h'.trans hc⟩
  | _ => intro _ _ e; exact nomatch e

theorem gen0_nat {sp : Spec} {Γ : List Tm} {t T : Tm} (h : Der sp Γ t T) :
    Γ = [] → t = nat → Conv (srt 0) T := by
  induction h with
  | nat => intro _ _; exact .refl _
  | start _ _ => intro e; exact nomatch e
  | weak _ _ _ _ => intro e; exact nomatch e
  | conv _ hc _ ih _ => intro e et; exact (ih e et).trans hc
  | _ => intro _ e; exact nomatch e

theorem gen0_zero {sp : Spec} {Γ : List Tm} {t T : Tm} (h : Der sp Γ t T) :
    Γ = [] → t = zero → Conv nat T := by
  induction h with
  | zero => intro _ _; exact .refl _
  | start _ _ => intro e; exact nomatch e
  | weak _ _ _ _ => intro e; exact nomatch e
  | conv _ hc _ ih _ => intro e et; exact (ih e et).trans hc
  | _ => intro _ e; exact nomatch e

theorem gen0_app {sp : Spec} {Γ : List Tm} {t T : Tm} (h : Der sp Γ t T) :
    Γ = [] → ∀ f a, t = app f a → ∃ A B, Der sp Γ f (pi A B) := by
  induction h with
  | @app _ f a A B hf _ _ _ => intro _ f' a' e; cases e; exact ⟨A, B, hf⟩
  | start _ _ => intro e; exact nomatch e
  | weak _ _ _ _ => intro e; exact nomatch e
  | conv _ _ _ ih _ => exact ih
  | _ => intro _ _ _ e; exact nomatch e

/-! ## Closed normal forms -/

theorem num_step : ∀ (k : Nat) (P a f : Tm), ∃ u, Step (nrec P a f (num k)) u
  | 0, P, a, f => ⟨_, Step.iz P a f⟩
  | k + 1, P, a, f => ⟨_, Step.is P a f (num k)⟩

/-- **Closed normal forms**: of a product type, an abstraction; of type `nat`, a numeral. -/
theorem nf_closed {sp : Spec} : ∀ (t : Tm), (∀ u, ¬ Step t u) → ∀ {T : Tm}, Der sp [] t T →
    (∀ A B, Conv T (pi A B) → ∃ A' b, t = lam A' b) ∧ (Conv T nat → ∃ k, t = num k)
  | srt s, _, T, d => by
    obtain ⟨s', h⟩ := gen0_srt d rfl s rfl
    exact ⟨fun A B c => (conv_srt_pi (h.trans c)).elim, fun c => (conv_srt_nat (h.trans c)).elim⟩
  | var i, _, _, d => (gen0_var d rfl i rfl).elim
  | pi A B, _, T, d => by
    obtain ⟨_, _, s3, _, _, _, h⟩ := gen_pi d
    exact ⟨fun A B c => (conv_srt_pi (h.trans c)).elim, fun c => (conv_srt_nat (h.trans c)).elim⟩
  | lam A b, _, T, d => by
    obtain ⟨B, _, _, _, h⟩ := gen_lam d
    exact ⟨fun _ _ _ => ⟨A, b, rfl⟩, fun c => (conv_pi_nat (h.trans c)).elim⟩
  | app f a, hn, T, d => by
    obtain ⟨A, B, df⟩ := gen0_app d rfl f a rfl
    obtain ⟨A', b, e⟩ := (nf_closed f (fun u s => hn _ (Step.appL a s)) df).1 A B (.refl _)
    subst e
    exact (hn _ (Step.beta A' b a)).elim
  | nat, _, T, d => by
    have h := gen0_nat d rfl rfl
    exact ⟨fun A B c => (conv_srt_pi (h.trans c)).elim, fun c => (conv_srt_nat (h.trans c)).elim⟩
  | zero, _, T, d => by
    have h := gen0_zero d rfl rfl
    exact ⟨fun A B c => (conv_pi_nat (c.symm.trans h.symm)).elim, fun _ => ⟨0, rfl⟩⟩
  | succ n, hn, T, d => by
    obtain ⟨dn, h⟩ := gen_succ d
    refine ⟨fun A B c => (conv_pi_nat (c.symm.trans h.symm)).elim, fun _ => ?_⟩
    obtain ⟨k, e⟩ := (nf_closed n (fun u s => hn _ (Step.succ s)) dn).2 (.refl _)
    exact ⟨k + 1, by rw [e]; rfl⟩
  | nrec P a f n, hn, T, d => by
    obtain ⟨_, _, _, dn, _⟩ := gen_nrec d
    obtain ⟨k, e⟩ := (nf_closed n (fun u s => hn _ (Step.recN P a f s)) dn).2 (.refl _)
    subst e
    obtain ⟨u, s⟩ := num_step k P a f
    exact (hn u s).elim

/-! ## Canonicity -/

theorem star_cons {t u v : Tm} (h1 : Step t u) (h2 : Star Step u v) : Star Step t v :=
  Star.trans (Star.single h1) h2

/-- **Canonicity**: every closed term of type `nat` reduces to a numeral. -/
theorem nat_canonical {t : Tm} (d : Der lamPN [] t nat) : ∃ k, Star Step t (num k) := by
  have hs := lamPN_sn d
  induction hs with
  | @intro t _ ih =>
    cases h : step? t with
    | some u =>
      have s := step?_sound h
      obtain ⟨k, hk⟩ := ih u s (subred_pts lamPN_rl00 d s)
      exact ⟨k, star_cons s hk⟩
    | none =>
      obtain ⟨k, e⟩ := (nf_closed t (step?_none h) d).2 (.refl _)
      exact ⟨k, e ▸ .refl _⟩

/-- **Exact canonicity**: the numeral is unique. -/
theorem nat_exact {t : Tm} (d : Der lamPN [] t nat) :
    ∃ k, Star Step t (num k) ∧ ∀ m, Conv t (num m) → m = k := by
  obtain ⟨k, hk⟩ := nat_canonical d
  exact ⟨k, hk, fun m hm => num_inj ((star_conv hk).symm.trans hm) |>.symm⟩

end TDLean.TypeSys.PN
