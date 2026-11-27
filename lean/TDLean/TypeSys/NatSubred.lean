/-
  TDLean.TypeSys.NatSubred -- **subject reduction for λP2 with nat**: a βι-step in the subject or in the context
  keeps the judgement, for every specification with the rule `(*, *, *)`.

  The proofs of `Canon.lean`, `Subred.lean` and `Leibniz.lean`, ported to the terms of `NatSyn.lean` and the
  typing of `NatTy.lean`, with the cases for `nat`, `zero`, `succ` and the recursor `nrec`.

  * `stepT_lift`, `stepT_inst`: the type of a step function commutes with lifting and instantiation;
  * **`thin`**: thinning at any depth; **`der_subst`**: the substitution lemma at any depth; `der_valid`: the
    context of a judgement is legal;
  * generation lemmas `gen_lam`, `gen_pi`, `gen_succ`, `gen_nrec`; `pi_inj`: `Π`-injectivity of βι-conversion
    (from Church–Rosser, `conv_join`);
  * **`der_ty`**: every type is a sort or has a sort;
  * **`subred_ctx`**: a βι-step in the subject or in one entry of the context keeps the judgement; `subred_pts`,
    `subred_pts_star`. The ι-steps: `nrec P a f zero → a` has the type `P zero` of `a`, and
    `nrec P a f (succ m) → f m (nrec P a f m)` has the type `P (succ m)` (`stepT_app`). A step inside the motive
    `P → P'` needs the type `Π m : nat. P' m → P' (succ m)` of the new step function to be a type, which takes the
    rule `(*, *, *)`: the hypothesis `sp.rl 0 0 = some 0` (it holds for `lamPN`, `lamPN_rl00`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.TypeSys.NatTy

namespace TDLean.TypeSys.PN

open Tm

set_option linter.unusedSimpArgs false

/-! ## De Bruijn facts -/

theorem inst0_lift (a t : Tm) : inst 0 a (lift 1 0 t) = t := by
  have := inst_lift_skip a 0 0 0 t (Nat.le_refl _) (Nat.le_refl _)
  rw [this, lift_zero]

theorem inst_var0 (a : Tm) : inst 0 a (var 0) = a := by simp [inst, lift_zero]

theorem stepT_lift (d c : Nat) (P : Tm) : lift d c (stepT P) = stepT (lift d c P) := by
  have e1 : lift d (c + 1) (lift 1 0 P) = lift 1 0 (lift d c P) := lift_comm d 1 c 0 P (Nat.zero_le _)
  have e2 : lift d (c + 2) (lift 2 0 P) = lift 2 0 (lift d c P) := lift_comm d 2 c 0 P (Nat.zero_le _)
  have v0 : lift d (c + 1) (var 0) = var 0 := by simp [lift]
  have v1 : lift d (c + 1 + 1) (var 1) = var 1 := by simp [lift]
  show pi nat (pi (app (lift d (c + 1) (lift 1 0 P)) (lift d (c + 1) (var 0)))
    (app (lift d (c + 1 + 1) (lift 2 0 P)) (succ (lift d (c + 1 + 1) (var 1))))) = _
  rw [e1, v0, v1, show c + 1 + 1 = c + 2 from rfl, e2]
  rfl

theorem stepT_inst (j : Nat) (s P : Tm) : inst j s (stepT P) = stepT (inst j s P) := by
  have e1 : inst (j + 1) s (lift 1 0 P) = lift 1 0 (inst j s P) := inst_lift_comm s 1 j 0 P (Nat.zero_le _)
  have e2 : inst (j + 2) s (lift 2 0 P) = lift 2 0 (inst j s P) := inst_lift_comm s 2 j 0 P (Nat.zero_le _)
  have v0 : inst (j + 1) s (var 0) = var 0 := by simp [inst]
  have v1 : inst (j + 1 + 1) s (var 1) = var 1 := by simp [inst]
  show pi nat (pi (app (inst (j + 1) s (lift 1 0 P)) (inst (j + 1) s (var 0)))
    (app (inst (j + 1 + 1) s (lift 2 0 P)) (succ (inst (j + 1 + 1) s (var 1))))) = _
  rw [e1, v0, v1, show j + 1 + 1 = j + 2 from rfl, e2]
  rfl

/-- The step function applied to `m`: `(Π m. P m → P (succ m)) m = P m → P (succ m)`. -/
theorem stepT_app (P m : Tm) :
    inst 0 m (pi (app (lift 1 0 P) (var 0)) (app (lift 2 0 P) (succ (var 1)))) =
      pi (app P m) (app (lift 1 0 P) (succ (lift 1 0 m))) := by
  show pi (app (inst 0 m (lift 1 0 P)) (inst 0 m (var 0))) (app (inst 1 m (lift 2 0 P)) (succ (inst 1 m (var 1))))
    = _
  rw [inst0_lift, inst_var0, inst_lift_skip m 1 0 1 P (by decide) (by decide)]
  simp [inst]

/-! ## Inversions of lifting -/

theorem lift_lam_inv {d c : Nat} {t A b : Tm} (h : lift d c t = lam A b) :
    ∃ A0 b0, t = lam A0 b0 ∧ A = lift d c A0 ∧ b = lift d (c + 1) b0 := by
  cases t with
  | lam A0 b0 => simp only [lift, lam.injEq] at h; exact ⟨A0, b0, rfl, h.1.symm, h.2.symm⟩
  | var i => simp only [lift] at h; split at h <;> exact nomatch h
  | _ => exact nomatch h

theorem lift_pi_inv {d c : Nat} {t A B : Tm} (h : lift d c t = pi A B) :
    ∃ A0 B0, t = pi A0 B0 ∧ A = lift d c A0 ∧ B = lift d (c + 1) B0 := by
  cases t with
  | pi A0 B0 => simp only [lift, pi.injEq] at h; exact ⟨A0, B0, rfl, h.1.symm, h.2.symm⟩
  | var i => simp only [lift] at h; split at h <;> exact nomatch h
  | _ => exact nomatch h

theorem lift_app_inv {d c : Nat} {t f a : Tm} (h : lift d c t = app f a) :
    ∃ f0 a0, t = app f0 a0 ∧ f = lift d c f0 ∧ a = lift d c a0 := by
  cases t with
  | app f0 a0 => simp only [lift, app.injEq] at h; exact ⟨f0, a0, rfl, h.1.symm, h.2.symm⟩
  | var i => simp only [lift] at h; split at h <;> exact nomatch h
  | _ => exact nomatch h

theorem lift_zero_inv {d c : Nat} {t : Tm} (h : lift d c t = zero) : t = zero := by
  cases t with
  | zero => rfl
  | var i => simp only [lift] at h; split at h <;> exact nomatch h
  | _ => exact nomatch h

theorem lift_succ_inv {d c : Nat} {t n : Tm} (h : lift d c t = succ n) : ∃ n0, t = succ n0 ∧ n = lift d c n0 := by
  cases t with
  | succ n0 => simp only [lift, succ.injEq] at h; exact ⟨n0, rfl, h.symm⟩
  | var i => simp only [lift] at h; split at h <;> exact nomatch h
  | _ => exact nomatch h

theorem lift_nrec_inv {d c : Nat} {t P a f n : Tm} (h : lift d c t = nrec P a f n) :
    ∃ P0 a0 f0 n0, t = nrec P0 a0 f0 n0 ∧ P = lift d c P0 ∧ a = lift d c a0 ∧ f = lift d c f0 ∧
      n = lift d c n0 := by
  cases t with
  | nrec P0 a0 f0 n0 =>
    simp only [lift, nrec.injEq] at h
    exact ⟨P0, a0, f0, n0, rfl, h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
  | var i => simp only [lift] at h; split at h <;> exact nomatch h
  | _ => exact nomatch h

/-- A βι-step from a lift is the lift of a βι-step. -/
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
  | iz P a f =>
    intro c t ht
    obtain ⟨P0, a0, f0, n0, rfl, _, ha, _, hn⟩ := lift_nrec_inv ht
    obtain rfl := lift_zero_inv hn.symm
    exact ⟨a0, ha, Step.iz _ _ _⟩
  | is P a f n =>
    intro c t ht
    obtain ⟨P0, a0, f0, n0, rfl, hP, ha, hf, hn⟩ := lift_nrec_inv ht
    obtain ⟨m0, rfl, hm⟩ := lift_succ_inv hn.symm
    exact ⟨app (app f0 m0) (nrec P0 a0 f0 m0), by simp only [lift, hP, ha, hf, hm], Step.is _ _ _ _⟩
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
  | succ _ ih =>
    intro c t ht
    obtain ⟨n0, rfl, hn⟩ := lift_succ_inv ht
    obtain ⟨t', rfl, hs⟩ := ih hn.symm
    exact ⟨succ t', rfl, Step.succ hs⟩
  | recP a f n _ ih =>
    intro c t ht
    obtain ⟨P0, a0, f0, n0, rfl, hP, ha, hf, hn⟩ := lift_nrec_inv ht
    obtain ⟨t', rfl, hs⟩ := ih hP.symm
    exact ⟨nrec t' a0 f0 n0, by simp only [lift, ha, hf, hn], Step.recP _ _ _ hs⟩
  | recA P f n _ ih =>
    intro c t ht
    obtain ⟨P0, a0, f0, n0, rfl, hP, ha, hf, hn⟩ := lift_nrec_inv ht
    obtain ⟨t', rfl, hs⟩ := ih ha.symm
    exact ⟨nrec P0 t' f0 n0, by simp only [lift, hP, hf, hn], Step.recA _ _ _ hs⟩
  | recF P a n _ ih =>
    intro c t ht
    obtain ⟨P0, a0, f0, n0, rfl, hP, ha, hf, hn⟩ := lift_nrec_inv ht
    obtain ⟨t', rfl, hs⟩ := ih hf.symm
    exact ⟨nrec P0 a0 t' n0, by simp only [lift, hP, ha, hn], Step.recF _ _ _ hs⟩
  | recN P a f _ ih =>
    intro c t ht
    obtain ⟨P0, a0, f0, n0, rfl, hP, ha, hf, hn⟩ := lift_nrec_inv ht
    obtain ⟨t', rfl, hs⟩ := ih hn.symm
    exact ⟨nrec P0 a0 f0 t', by simp only [lift, hP, ha, hf], Step.recN _ _ _ hs⟩

/-! ## Parallel reduction is many steps; `Π`-injectivity -/

theorem star_map (F : Tm → Tm) (hF : ∀ {x y : Tm}, Step x y → Step (F x) (F y)) {a b : Tm}
    (h : Star Step a b) : Star Step (F a) (F b) := by
  induction h with
  | refl => exact .refl _
  | tail _ s ih => exact ih.tail (hF s)

theorem par_star {t u : Tm} (h : Par t u) : Star Step t u := by
  induction h with
  | srt s => exact .refl _
  | var i => exact .refl _
  | @pi A A' B B' _ _ i1 i2 =>
    exact (star_map (fun x => pi x B) (Step.piL B) i1).trans (star_map (fun x => pi A' x) (Step.piR A') i2)
  | @lam A A' b b' _ _ i1 i2 =>
    exact (star_map (fun x => lam x b) (Step.lamL b) i1).trans (star_map (fun x => lam A' x) (Step.lamR A') i2)
  | @app f f' a a' _ _ i1 i2 =>
    exact (star_map (fun x => app x a) (Step.appL a) i1).trans (star_map (fun x => app f' x) (Step.appR f') i2)
  | @beta A b b' a a' _ _ i1 i2 =>
    exact ((star_map (fun x => app (lam A x) a) (fun h => Step.appL a (Step.lamR A h)) i1).trans
      (star_map (fun x => app (lam A b') x) (Step.appR _) i2)).tail (Step.beta _ _ _)
  | nat => exact .refl _
  | zero => exact .refl _
  | succ _ ih => exact star_map succ Step.succ ih
  | @nrec P P' a a' f f' n n' _ _ _ _ i1 i2 i3 i4 =>
    exact (((star_map (fun x => nrec x a f n) (Step.recP a f n) i1).trans
      (star_map (fun x => nrec P' x f n) (Step.recA P' f n) i2)).trans
      (star_map (fun x => nrec P' a' x n) (Step.recF P' a' n) i3)).trans
      (star_map (fun x => nrec P' a' f' x) (Step.recN P' a' f') i4)
  | iz P f _ ih => exact (Star.single (Step.iz P _ f)).trans ih
  | @is P P' a a' f f' n n' _ _ _ _ i1 i2 i3 i4 =>
    exact ((((star_map (fun x => nrec x a f (succ n)) (Step.recP a f _) i1).trans
      (star_map (fun x => nrec P' x f (succ n)) (Step.recA P' f _) i2)).trans
      (star_map (fun x => nrec P' a' x (succ n)) (Step.recF P' a' _) i3)).trans
      (star_map (fun x => nrec P' a' f' (succ x)) (fun h => Step.recN P' a' f' (Step.succ h)) i4)).tail
      (Step.is _ _ _ _)

theorem starpar_conv {t u : Tm} (h : Star Par t u) : Conv t u := by
  induction h with
  | refl => exact .refl _
  | tail _ p ih => exact ih.trans (star_conv (par_star p))

theorem star_pi {t w : Tm} (h : Star Par t w) : ∀ {A B : Tm}, t = pi A B →
    ∃ A' B', w = pi A' B' ∧ Star Par A A' ∧ Star Par B B' := by
  induction h with
  | refl => intro A B e; exact ⟨A, B, e, .refl _, .refl _⟩
  | tail _ p ih =>
    intro A B e
    obtain ⟨A', B', rfl, h1, h2⟩ := ih e
    cases p with
    | pi pA pB => exact ⟨_, _, rfl, h1.tail pA, h2.tail pB⟩

/-- **`Π`-injectivity** of βι-conversion. -/
theorem pi_inj {A B A' B' : Tm} (h : Conv (pi A B) (pi A' B')) : Conv A A' ∧ Conv B B' := by
  obtain ⟨w, h1, h2⟩ := conv_join h
  obtain ⟨A1, B1, rfl, a1, b1⟩ := star_pi h1 rfl
  obtain ⟨A2, B2, e, a2, b2⟩ := star_pi h2 rfl
  cases e
  exact ⟨(starpar_conv a1).trans (starpar_conv a2).symm, (starpar_conv b1).trans (starpar_conv b2).symm⟩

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
  | nat =>
    intro k C s hk hC
    cases k with
    | zero => exact .weak .nat hC
    | succ k => exact absurd hk (by simp)
  | zero =>
    intro k C s hk hC
    cases k with
    | zero => exact .weak .zero hC
    | succ k => exact absurd hk (by simp)
  | succ _ ih =>
    intro k C s hk hC
    exact .succ (ih k hk hC)
  | nrec _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro k C s hk hC
    have h3 := ih3 k hk hC
    rw [stepT_lift] at h3
    exact .nrec (ih1 k hk hC) (ih2 k hk hC) h3 (ih4 k hk hC)

/-! ## The substitution lemma -/

/-- Substitute `a` for the entry at depth `k` of a context: the entry goes, the entries above it are
instantiated. -/
def sbs : Nat → Tm → List Tm → List Tm
  | _, _, [] => []
  | 0, _, _ :: Γ => Γ
  | k + 1, a, B :: Γ => inst k a B :: sbs k a Γ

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
  | nat => intro k a A hn; exact nomatch hn
  | zero => intro k a A hn; exact nomatch hn
  | succ _ ih =>
    intro k a A hn ha
    exact .succ (ih k hn ha)
  | nrec _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro k a A hn ha
    have h3 := ih3 k hn ha
    rw [stepT_inst] at h3
    exact .nrec (ih1 k hn ha) (ih2 k hn ha) h3 (ih4 k hn ha)

/-- The context of a judgement is legal. -/
theorem der_valid {sp : Spec} {Γ : List Tm} {t T : Tm} (h : Der sp Γ t T) : Valid sp Γ := by
  induction h with
  | ax _ => exact .nil
  | start hA ih => exact .cons ih hA
  | weak _ hA ih _ => exact .cons ih hA
  | prod _ _ _ ih _ => exact ih
  | app _ _ ih _ => exact ih
  | abs _ _ _ ih => exact ih
  | conv _ _ _ ih _ => exact ih
  | nat => exact .nil
  | zero => exact .nil
  | succ _ ih => exact ih
  | nrec _ _ _ _ ih _ _ _ => exact ih

/-! ## Generation lemmas -/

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
  | nat => exact nomatch e
  | zero => exact nomatch e
  | succ _ => exact nomatch e
  | nrec _ _ _ _ => exact nomatch e

/-- The last rule for a product. -/
theorem gen_pi {sp : Spec} {Γ : List Tm} {A B T : Tm} (h : Der sp Γ (pi A B) T) :
    ∃ s1 s2 s3, sp.rl s1 s2 = some s3 ∧ Der sp Γ A (srt s1) ∧ Der sp (A :: Γ) B (srt s2) ∧ Conv (srt s3) T := by
  generalize e : pi A B = t at h
  induction h generalizing A B with
  | prod hA hB hr => cases e; exact ⟨_, _, _, hr, hA, hB, .refl _⟩
  | conv _ hc _ ih _ =>
    obtain ⟨s1, s2, s3, hr, h1, h2, h3⟩ := ih e
    exact ⟨s1, s2, s3, hr, h1, h2, h3.trans hc⟩
  | @weak Γ t0 T0 C s0 _ hC ih _ =>
    obtain ⟨A0, B0, rfl, rfl, rfl⟩ := lift_pi_inv e.symm
    obtain ⟨s1, s2, s3, hr, h1, h2, h3⟩ := ih rfl
    exact ⟨s1, s2, s3, hr, .weak h1 hC, thin h2 1 (by simp) hC, conv_lift h3 1 0⟩
  | ax _ => exact nomatch e
  | start _ => exact nomatch e
  | app _ _ => exact nomatch e
  | abs _ _ => exact nomatch e
  | nat => exact nomatch e
  | zero => exact nomatch e
  | succ _ => exact nomatch e
  | nrec _ _ _ _ => exact nomatch e

/-- The last rule for a successor. -/
theorem gen_succ {sp : Spec} {Γ : List Tm} {n T : Tm} (h : Der sp Γ (succ n) T) : Der sp Γ n nat ∧ Conv nat T := by
  generalize e : succ n = t at h
  induction h generalizing n with
  | succ hn => cases e; exact ⟨hn, .refl _⟩
  | conv _ hc _ ih _ => obtain ⟨h1, h2⟩ := ih e; exact ⟨h1, h2.trans hc⟩
  | @weak Γ t0 T0 C s0 _ hC ih _ =>
    obtain ⟨n0, rfl, rfl⟩ := lift_succ_inv e.symm
    obtain ⟨h1, h2⟩ := ih rfl
    exact ⟨.weak h1 hC, conv_lift h2 1 0⟩
  | ax _ => exact nomatch e
  | start _ => exact nomatch e
  | prod _ _ _ => exact nomatch e
  | app _ _ => exact nomatch e
  | abs _ _ => exact nomatch e
  | nat => exact nomatch e
  | zero => exact nomatch e
  | nrec _ _ _ _ => exact nomatch e

/-- The last rule for a recursor. -/
theorem gen_nrec {sp : Spec} {Γ : List Tm} {P a f n T : Tm} (h : Der sp Γ (nrec P a f n) T) :
    Der sp Γ P (pi nat (srt 0)) ∧ Der sp Γ a (app P zero) ∧ Der sp Γ f (stepT P) ∧ Der sp Γ n nat ∧
      Conv (app P n) T := by
  generalize e : nrec P a f n = t at h
  induction h generalizing P a f n with
  | nrec hP ha hf hn => cases e; exact ⟨hP, ha, hf, hn, .refl _⟩
  | conv _ hc _ ih _ => obtain ⟨h1, h2, h3, h4, h5⟩ := ih e; exact ⟨h1, h2, h3, h4, h5.trans hc⟩
  | @weak Γ t0 T0 C s0 _ hC ih _ =>
    obtain ⟨P0, a0, f0, n0, rfl, rfl, rfl, rfl, rfl⟩ := lift_nrec_inv e.symm
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih rfl
    have h3' := Der.weak h3 hC
    rw [stepT_lift] at h3'
    exact ⟨.weak h1 hC, .weak h2 hC, h3', .weak h4 hC, conv_lift h5 1 0⟩
  | ax _ => exact nomatch e
  | start _ => exact nomatch e
  | prod _ _ _ => exact nomatch e
  | app _ _ => exact nomatch e
  | abs _ _ => exact nomatch e
  | nat => exact nomatch e
  | zero => exact nomatch e
  | succ _ => exact nomatch e

/-! ## Correctness of types -/

/-- **Correctness of types**: a type is a sort or has a sort. -/
theorem der_ty {sp : Spec} {Γ : List Tm} {t T : Tm} (h : Der sp Γ t T) :
    (∃ s, T = srt s) ∨ ∃ s, Der sp Γ T (srt s) := by
  induction h with
  | ax _ => exact Or.inl ⟨_, rfl⟩
  | start hA => exact Or.inr ⟨_, .weak hA hA⟩
  | weak _ hC ih _ =>
    rcases ih with ⟨s, rfl⟩ | ⟨s, h⟩
    · exact Or.inl ⟨s, rfl⟩
    · exact Or.inr ⟨s, .weak h hC⟩
  | prod _ _ _ => exact Or.inl ⟨_, rfl⟩
  | @app Γ f a A B _ ha ih _ =>
    rcases ih with ⟨s, h⟩ | ⟨s, h⟩
    · exact nomatch h
    · obtain ⟨_, s2, _, _, _, hB, _⟩ := gen_pi h
      exact Or.inr ⟨s2, der_subst hB 0 rfl ha⟩
  | abs _ hP _ _ => exact Or.inr ⟨_, hP⟩
  | conv _ _ hB _ _ => exact Or.inr ⟨_, hB⟩
  | nat => exact Or.inl ⟨0, rfl⟩
  | zero => exact Or.inr ⟨0, .nat⟩
  | succ _ ih => exact ih
  | nrec hP _ _ hn _ _ _ _ => exact Or.inr ⟨0, Der.app hP hn⟩

/-! ## Subject reduction -/

/-- With the rule `(*, *, *)`, the type of a step function for a motive `P : nat → *` is a type. -/
theorem stepT_ok {sp : Spec} {Γ : List Tm} {P : Tm} (h00 : sp.rl 0 0 = some 0) (hv : Valid sp Γ)
    (hP : Der sp Γ P (pi nat (srt 0))) : Der sp Γ (stepT P) (srt 0) := by
  have hN : Der sp Γ nat (srt 0) := nat_ok hv
  have P1 : Der sp (nat :: Γ) (lift 1 0 P) (pi nat (srt 0)) := Der.weak hP hN
  have v0 : Der sp (nat :: Γ) (var 0) nat := Der.start hN
  have X : Der sp (nat :: Γ) (app (lift 1 0 P) (var 0)) (srt 0) := Der.app P1 v0
  have P2 : Der sp (app (lift 1 0 P) (var 0) :: nat :: Γ) (lift 2 0 P) (pi nat (srt 0)) := by
    have := Der.weak P1 X
    rw [lift_lift] at this
    exact this
  have v1 : Der sp (app (lift 1 0 P) (var 0) :: nat :: Γ) (var 1) nat := Der.weak v0 X
  have Y : Der sp (app (lift 1 0 P) (var 0) :: nat :: Γ) (app (lift 2 0 P) (succ (var 1))) (srt 0) :=
    Der.app P2 (Der.succ v1)
  exact Der.prod hN (Der.prod X Y h00) h00

theorem conv_stepT {P P' : Tm} (st : Step P P') : Conv (stepT P) (stepT P') :=
  (Conv.step (Step.piR nat (Step.piL _ (Step.appL _ (step_lift st 1 0))))).trans
    (Conv.step (Step.piR nat (Step.piR _ (Step.appL _ (step_lift st 2 0)))))

/-- One βι-step in one entry of a context. -/
inductive CStep : List Tm → List Tm → Prop where
  | head {A A' : Tm} (Γ : List Tm) : Step A A' → CStep (A :: Γ) (A' :: Γ)
  | tail (A : Tm) {Γ Γ' : List Tm} : CStep Γ Γ' → CStep (A :: Γ) (A :: Γ')

/-- **Subject reduction**, in the subject and in the context, for every specification with the rule
`(*, *, *)`. -/
theorem subred_ctx {sp : Spec} (h00 : sp.rl 0 0 = some 0) {Γ : List Tm} {t T : Tm} (d : Der sp Γ t T) :
    (∀ {u : Tm}, Step t u → Der sp Γ u T) ∧ (∀ {Γ' : List Tm}, CStep Γ Γ' → Der sp Γ' t T) := by
  induction d with
  | ax _ => exact ⟨fun hs => (nomatch hs), fun hc => (nomatch hc)⟩
  | @start Γ A s hA ih =>
    refine ⟨fun hs => (nomatch hs), fun hc => ?_⟩
    cases hc with
    | head _ st =>
      have hA' := ih.1 st
      exact .conv (.start hA') (conv_lift (.symm (.step st)) 1 0) (.weak hA hA')
    | tail _ hc => exact .start (ih.2 hc)
  | @weak Γ t0 T0 A s ht hA ih1 ih2 =>
    refine ⟨fun hs => ?_, fun hc => ?_⟩
    · obtain ⟨t', rfl, st⟩ := step_lift_inv hs rfl
      exact .weak (ih1.1 st) hA
    · cases hc with
      | head _ st => exact .weak ht (ih2.1 st)
      | tail _ hc => exact .weak (ih1.2 hc) (ih2.2 hc)
  | prod hA hB hr ih1 ih2 =>
    refine ⟨fun hs => ?_, fun hc => .prod (ih1.2 hc) (ih2.2 (.tail _ hc)) hr⟩
    cases hs with
    | piL _ st => exact .prod (ih1.1 st) (ih2.2 (.head _ st)) hr
    | piR _ st => exact .prod hA (ih2.1 st) hr
  | @app Γ f a A B hf ha ih1 ih2 =>
    refine ⟨fun hs => ?_, fun hc => .app (ih1.2 hc) (ih2.2 hc)⟩
    have hBs : ∃ s, Der sp Γ (inst 0 a B) (srt s) := by
      rcases der_ty hf with ⟨s, h⟩ | ⟨s, h⟩
      · exact nomatch h
      · obtain ⟨_, s2, _, _, _, hB, _⟩ := gen_pi h
        exact ⟨s2, der_subst hB 0 rfl ha⟩
    obtain ⟨sB, hBs⟩ := hBs
    cases hs with
    | beta A0 b _ =>
      obtain ⟨B0, s, hb, hP, hc⟩ := gen_lam hf
      obtain ⟨cA, cB⟩ := pi_inj hc
      obtain ⟨s1, _, _, _, hA0, _, _⟩ := gen_pi hP
      have ha0 : Der sp Γ a A0 := .conv ha cA.symm hA0
      exact .conv (der_subst hb 0 rfl ha0) (conv_inst cB 0 a) hBs
    | appL _ st => exact .app (ih1.1 st) ha
    | @appR _ _ a' st =>
      exact .conv (.app hf (ih2.1 st))
        (.symm (star_conv (par_star (par_inst (par_rfl B) (par_of_step st) 0)))) hBs
  | @abs Γ A b B s hb hP ih1 ih2 =>
    refine ⟨fun hs => ?_, fun hc => .abs (ih1.2 (.tail _ hc)) (ih2.2 hc)⟩
    cases hs with
    | lamL _ st =>
      have hP' := ih2.1 (Step.piL B st)
      exact .conv (.abs (ih1.2 (.head _ st)) hP') (.symm (.step (Step.piL B st))) hP
    | lamR _ st => exact .abs (ih1.1 st) hP
  | conv _ hc hB ih1 ih2 =>
    exact ⟨fun hs => .conv (ih1.1 hs) hc hB, fun hcs => .conv (ih1.2 hcs) hc (ih2.2 hcs)⟩
  | nat => exact ⟨fun hs => (nomatch hs), fun hc => (nomatch hc)⟩
  | zero => exact ⟨fun hs => (nomatch hs), fun hc => (nomatch hc)⟩
  | succ _ ih =>
    refine ⟨fun hs => ?_, fun hc => .succ (ih.2 hc)⟩
    cases hs with
    | succ st => exact .succ (ih.1 st)
  | @nrec Γ P a f n hP ha hf hn ih1 ih2 ih3 ih4 =>
    have hv := der_valid hP
    have hPn : Der sp Γ (app P n) (srt 0) := Der.app hP hn
    refine ⟨fun hs => ?_, fun hc => .nrec (ih1.2 hc) (ih2.2 hc) (ih3.2 hc) (ih4.2 hc)⟩
    cases hs with
    | iz => exact ha
    | is _ _ _ m =>
      have hm := (gen_succ hn).1
      have h1 : Der sp Γ (app f m) (pi (app P m) (app (lift 1 0 P) (succ (lift 1 0 m)))) := by
        have := Der.app hf hm
        rw [stepT_app] at this
        exact this
      have h2 := Der.app h1 (Der.nrec hP ha hf hm)
      have e : inst 0 (nrec P a f m) (app (lift 1 0 P) (succ (lift 1 0 m))) = app P (succ m) := by
        show app (inst 0 _ (lift 1 0 P)) (succ (inst 0 _ (lift 1 0 m))) = _
        rw [inst0_lift, inst0_lift]
      rw [e] at h2
      exact h2
    | @recP _ P' _ _ _ st =>
      have hP' := ih1.1 st
      have ha' : Der sp Γ a (app P' zero) := .conv ha (.step (Step.appL _ st)) (Der.app hP' (zero_ok hv))
      have hf' : Der sp Γ f (stepT P') := .conv hf (conv_stepT st) (stepT_ok h00 hv hP')
      exact .conv (.nrec hP' ha' hf' hn) (.symm (.step (Step.appL _ st))) hPn
    | recA _ _ _ st => exact .nrec hP (ih2.1 st) hf hn
    | recF _ _ _ st => exact .nrec hP ha (ih3.1 st) hn
    | recN _ _ _ st => exact .conv (.nrec hP ha hf (ih4.1 st)) (.symm (.step (Step.appR _ st))) hPn

theorem subred_pts {sp : Spec} (h00 : sp.rl 0 0 = some 0) {Γ : List Tm} {t u T : Tm} (d : Der sp Γ t T)
    (h : Step t u) : Der sp Γ u T :=
  (subred_ctx h00 d).1 h

theorem subred_pts_star {sp : Spec} (h00 : sp.rl 0 0 = some 0) {Γ : List Tm} {t u T : Tm}
    (d : Der sp Γ t T) (h : Star Step t u) : Der sp Γ u T := by
  induction h with
  | refl => exact d
  | tail _ s ih => exact subred_pts h00 ih s

/-- `lamPN` has the rule `(*, *, *)`. -/
theorem lamPN_rl00 : lamPN.rl 0 0 = some 0 := rfl

end TDLean.TypeSys.PN
