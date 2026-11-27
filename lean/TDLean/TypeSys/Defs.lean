/-
  TDLean.TypeSys.Defs -- **definitions change cost, not truth**: a definitional extension of a PTS is
  conservative, and what a definition buys is size.

  A definition environment `Δ` is a list of pairs `(b, B)` of base terms. The extended language `TmD` has one more
  constructor, the constant `dc k`; the extended system `DerD sp Δ` has Barendregt's rules, a rule
  `⊢ dc k : B` for each `(b, B) = Δ[k]`, and conversion `ConvD` with δ-steps `dc k ⟶ b` beside β.
  * **`der_scoped`**: a derivable judgement `Γ ⊢ t : T` mentions only the variables of `Γ`; so the bodies of a
    typed environment are closed, and lifting and substitution leave them alone;
  * `unf_lift`, `unf_inst`, **`conv_unf`**: unfolding the constants (`unf`) commutes with `lift` and `inst`, sends a
    β-step to a β-step and a δ-step to an equality;
  * **`der_unf`**: every derivation of the extended system unfolds to a derivation of the base system, when every
    definition is typed in the base system (`EnvOK`);
  * **`conservative`**: a judgement of the old language derivable with the definitions is derivable without them
    (the paper's Corollary 8.10, for pure type systems). Compare `one_axiom` (Hurkens): changing an axiom changes
    what is provable;
  * **`size_unf`**: `|unf t| = |t| + Σ_{uses of dc k} (|b_k| − 1)`; **`promote_pays`**: for one definition used
    `n` times, the definition plus the short term is smaller than the unfolded term exactly when
    `|b| < n·(|b| − 1)` (Proposition 7.4, with size as the cost).

  Nothing here uses `Classical.choice`.
-/
import TDLean.TypeSys.Hurkens

namespace TDLean.TypeSys

open Tm

/-! ## Well-scp terms -/

/-- `t` mentions only the variables `0 … n − 1`. -/
def scp : Nat → Tm → Prop
  | _, srt _ => True
  | n, var i => i < n
  | n, pi A B => scp n A ∧ scp (n + 1) B
  | n, lam A b => scp n A ∧ scp (n + 1) b
  | n, app f a => scp n f ∧ scp n a

theorem scoped_mono : ∀ {n m : Nat} (t : Tm), n ≤ m → scp n t → scp m t
  | _, _, srt _, _, _ => trivial
  | _, _, var _, h, hs => Nat.lt_of_lt_of_le hs h
  | _, _, pi A B, h, hs => ⟨scoped_mono A h hs.1, scoped_mono B (Nat.succ_le_succ h) hs.2⟩
  | _, _, lam A b, h, hs => ⟨scoped_mono A h hs.1, scoped_mono b (Nat.succ_le_succ h) hs.2⟩
  | _, _, app f a, h, hs => ⟨scoped_mono f h hs.1, scoped_mono a h hs.2⟩

/-- Lifting above the scope does nothing. -/
theorem lift_scoped (d : Nat) : ∀ {c : Nat} (t : Tm), scp c t → lift d c t = t
  | _, srt _, _ => rfl
  | c, var i, h => by simp only [lift, show i < c from h, if_true]
  | _, pi A B, h => by simp only [lift, lift_scoped d A h.1, lift_scoped d B h.2]
  | _, lam A b, h => by simp only [lift, lift_scoped d A h.1, lift_scoped d b h.2]
  | _, app f a, h => by simp only [lift, lift_scoped d f h.1, lift_scoped d a h.2]

/-- Substituting above the scope does nothing. -/
theorem inst_scoped (s : Tm) : ∀ {j : Nat} (t : Tm), scp j t → inst j s t = t
  | _, srt _, _ => rfl
  | j, var i, h => by simp only [inst, show i < j from h, if_true]
  | _, pi A B, h => by simp only [inst, inst_scoped s A h.1, inst_scoped s B h.2]
  | _, lam A b, h => by simp only [inst, inst_scoped s A h.1, inst_scoped s b h.2]
  | _, app f a, h => by simp only [inst, inst_scoped s f h.1, inst_scoped s a h.2]

theorem scoped_lift (d : Nat) : ∀ {n c : Nat} (t : Tm), c ≤ n → scp n t → scp (n + d) (lift d c t)
  | _, _, srt _, _, _ => trivial
  | n, c, var i, hc, h => by
    simp only [lift]
    split
    · exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_right h d
  | n, c, pi A B, hc, h => ⟨scoped_lift d A hc h.1, by
      have := scoped_lift d (n := n + 1) (c := c + 1) B (Nat.succ_le_succ hc) h.2
      rwa [Nat.add_right_comm] at this⟩
  | n, c, lam A b, hc, h => ⟨scoped_lift d A hc h.1, by
      have := scoped_lift d (n := n + 1) (c := c + 1) b (Nat.succ_le_succ hc) h.2
      rwa [Nat.add_right_comm] at this⟩
  | _, _, app f a, hc, h => ⟨scoped_lift d f hc h.1, scoped_lift d a hc h.2⟩

theorem scoped_inst {s : Tm} : ∀ {n j : Nat} (t : Tm), j ≤ n → scp (n - j) s → scp (n + 1) t →
    scp n (inst j s t)
  | _, _, srt _, _, _, _ => trivial
  | n, j, var i, hj, hs, h => by
    simp only [inst]
    split
    · exact Nat.lt_of_lt_of_le (by assumption) hj
    · split
      · have := scoped_lift j (c := 0) s (Nat.zero_le _) hs
        rwa [Nat.sub_add_cancel hj] at this
      · show i - 1 < n
        have : i < n + 1 := h
        omega
  | n, j, pi A B, hj, hs, h => ⟨scoped_inst A hj hs h.1,
      scoped_inst (n := n + 1) (j := j + 1) B (Nat.succ_le_succ hj) (by rwa [Nat.add_sub_add_right]) h.2⟩
  | n, j, lam A b, hj, hs, h => ⟨scoped_inst A hj hs h.1,
      scoped_inst (n := n + 1) (j := j + 1) b (Nat.succ_le_succ hj) (by rwa [Nat.add_sub_add_right]) h.2⟩
  | _, _, app f a, hj, hs, h => ⟨scoped_inst f hj hs h.1, scoped_inst a hj hs h.2⟩

theorem scoped_step : ∀ {n : Nat} {t u : Tm}, Step t u → scp n t → scp n u
  | n, _, _, .beta A b a, h => scoped_inst (j := 0) b (Nat.zero_le _) (by rw [Nat.sub_zero]; exact h.2) h.1.2
  | _, _, _, .piL B s, h => ⟨scoped_step s h.1, h.2⟩
  | _, _, _, .piR A s, h => ⟨h.1, scoped_step s h.2⟩
  | _, _, _, .lamL b s, h => ⟨scoped_step s h.1, h.2⟩
  | _, _, _, .lamR A s, h => ⟨h.1, scoped_step s h.2⟩
  | _, _, _, .appL a s, h => ⟨scoped_step s h.1, h.2⟩
  | _, _, _, .appR f s, h => ⟨h.1, scoped_step s h.2⟩

/-- **Derivable judgements are well scp**: in `Γ ⊢ t : T`, `t` and `T` mention only the variables of `Γ`. -/
theorem der_scoped {sp : Spec} : ∀ {Γ : List Tm} {t T : Tm}, Der sp Γ t T →
    scp Γ.length t ∧ scp Γ.length T
  | _, _, _, .ax _ => ⟨trivial, trivial⟩
  | _ :: Γ, _, _, .start hA => ⟨Nat.succ_pos _, by
      have := scoped_lift 1 (c := 0) _ (Nat.zero_le _) (der_scoped hA).1
      simpa only [List.length_cons] using this⟩
  | _ :: Γ, _, _, .weak ht _ => by
      have h := der_scoped ht
      exact ⟨by simpa only [List.length_cons] using scoped_lift 1 (c := 0) _ (Nat.zero_le _) h.1,
        by simpa only [List.length_cons] using scoped_lift 1 (c := 0) _ (Nat.zero_le _) h.2⟩
  | _, _, _, .prod hA hB _ => ⟨⟨(der_scoped hA).1, by simpa only [List.length_cons] using (der_scoped hB).1⟩, trivial⟩
  | Γ, _, _, .app hf ha => by
      have h1 := der_scoped hf
      have h2 := der_scoped ha
      exact ⟨⟨h1.1, h2.1⟩, scoped_inst (j := 0) _ (Nat.zero_le _) (by rw [Nat.sub_zero]; exact h2.1) h1.2.2⟩
  | _, _, _, .abs hb hP => by
      have h1 := der_scoped hb
      have h2 := der_scoped hP
      exact ⟨⟨h2.1.1, by simpa only [List.length_cons] using h1.1⟩, h2.1⟩
  | _, _, _, .conv ht _ hB => ⟨(der_scoped ht).1, (der_scoped hB).1⟩

/-! ## The extended language -/

/-- Terms with definition constants `dc k`. -/
inductive TmD where
  | srt (s : Nat)
  | var (i : Nat)
  | pi (A B : TmD)
  | lam (A b : TmD)
  | app (f a : TmD)
  | dc (k : Nat)

namespace TmD

/-- The old language inside the new one. -/
def emb : Tm → TmD
  | .srt s => srt s
  | .var i => var i
  | .pi A B => pi (emb A) (emb B)
  | .lam A b => lam (emb A) (emb b)
  | .app f a => app (emb f) (emb a)

def lift (d c : Nat) : TmD → TmD
  | srt s => srt s
  | var i => if i < c then var i else var (i + d)
  | pi A B => pi (lift d c A) (lift d (c + 1) B)
  | lam A b => lam (lift d c A) (lift d (c + 1) b)
  | app f a => app (lift d c f) (lift d c a)
  | dc k => dc k

def inst (j : Nat) (s : TmD) : TmD → TmD
  | srt n => srt n
  | var i => if i < j then var i else if i = j then lift j 0 s else var (i - 1)
  | pi A B => pi (inst j s A) (inst (j + 1) s B)
  | lam A b => lam (inst j s A) (inst (j + 1) s b)
  | app f a => app (inst j s f) (inst j s a)
  | dc k => dc k

end TmD

open TmD (emb)

/-- A definition environment: `Δ[k] = (b, B)` defines `dc k := b : B`. -/
abbrev Env := List (Tm × Tm)

/-- One β- or δ-step anywhere. -/
inductive StepD (Δ : Env) : TmD → TmD → Prop where
  | beta (A b a : TmD) : StepD Δ (.app (.lam A b) a) (TmD.inst 0 a b)
  | delta {k : Nat} {b B : Tm} : Δ[k]? = some (b, B) → StepD Δ (.dc k) (emb b)
  | piL {A A' : TmD} (B : TmD) : StepD Δ A A' → StepD Δ (.pi A B) (.pi A' B)
  | piR (A : TmD) {B B' : TmD} : StepD Δ B B' → StepD Δ (.pi A B) (.pi A B')
  | lamL {A A' : TmD} (b : TmD) : StepD Δ A A' → StepD Δ (.lam A b) (.lam A' b)
  | lamR (A : TmD) {b b' : TmD} : StepD Δ b b' → StepD Δ (.lam A b) (.lam A b')
  | appL {f f' : TmD} (a : TmD) : StepD Δ f f' → StepD Δ (.app f a) (.app f' a)
  | appR (f : TmD) {a a' : TmD} : StepD Δ a a' → StepD Δ (.app f a) (.app f a')

/-- βδ-conversion. -/
inductive ConvD (Δ : Env) : TmD → TmD → Prop where
  | refl (t : TmD) : ConvD Δ t t
  | step {t u : TmD} : StepD Δ t u → ConvD Δ t u
  | symm {t u : TmD} : ConvD Δ t u → ConvD Δ u t
  | trans {t u v : TmD} : ConvD Δ t u → ConvD Δ u v → ConvD Δ t v

/-- The typing rules of `sp` with the definitions `Δ`: Barendregt's rules, `⊢ dc k : B` for `Δ[k] = (b, B)`, and
conversion up to β and δ. -/
inductive DerD (sp : Spec) (Δ : Env) : List TmD → TmD → TmD → Prop where
  | ax {s₁ s₂ : Nat} : sp.ax s₁ = some s₂ → DerD sp Δ [] (.srt s₁) (.srt s₂)
  | dcst {k : Nat} {b B : Tm} : Δ[k]? = some (b, B) → DerD sp Δ [] (.dc k) (emb B)
  | start {Γ : List TmD} {A : TmD} {s : Nat} : DerD sp Δ Γ A (.srt s) → DerD sp Δ (A :: Γ) (.var 0) (TmD.lift 1 0 A)
  | weak {Γ : List TmD} {t T A : TmD} {s : Nat} :
      DerD sp Δ Γ t T → DerD sp Δ Γ A (.srt s) → DerD sp Δ (A :: Γ) (TmD.lift 1 0 t) (TmD.lift 1 0 T)
  | prod {Γ : List TmD} {A B : TmD} {s₁ s₂ s₃ : Nat} :
      DerD sp Δ Γ A (.srt s₁) → DerD sp Δ (A :: Γ) B (.srt s₂) → sp.rl s₁ s₂ = some s₃ →
        DerD sp Δ Γ (.pi A B) (.srt s₃)
  | app {Γ : List TmD} {f a A B : TmD} :
      DerD sp Δ Γ f (.pi A B) → DerD sp Δ Γ a A → DerD sp Δ Γ (.app f a) (TmD.inst 0 a B)
  | abs {Γ : List TmD} {A b B : TmD} {s : Nat} :
      DerD sp Δ (A :: Γ) b B → DerD sp Δ Γ (.pi A B) (.srt s) → DerD sp Δ Γ (.lam A b) (.pi A B)
  | conv {Γ : List TmD} {t A B : TmD} {s : Nat} :
      DerD sp Δ Γ t A → ConvD Δ A B → DerD sp Δ Γ B (.srt s) → DerD sp Δ Γ t B

/-! ## Unfolding -/

/-- Replace every constant by its body. -/
def unf (Δ : Env) : TmD → Tm
  | .srt s => srt s
  | .var i => var i
  | .pi A B => pi (unf Δ A) (unf Δ B)
  | .lam A b => lam (unf Δ A) (unf Δ b)
  | .app f a => app (unf Δ f) (unf Δ a)
  | .dc k => match Δ[k]? with
    | some (b, _) => b
    | none => srt 0

theorem unf_emb (Δ : Env) : ∀ t : Tm, unf Δ (emb t) = t
  | .srt _ => rfl
  | .var _ => rfl
  | .pi A B => by simp only [emb, unf, unf_emb Δ A, unf_emb Δ B]
  | .lam A b => by simp only [emb, unf, unf_emb Δ A, unf_emb Δ b]
  | .app f a => by simp only [emb, unf, unf_emb Δ f, unf_emb Δ a]

/-- Every body of `Δ` is closed. -/
def Closed (Δ : Env) : Prop := ∀ (k : Nat) (b B : Tm), Δ[k]? = some (b, B) → scp 0 b

theorem unf_dc_scoped {Δ : Env} (hΔ : Closed Δ) (k : Nat) : scp 0 (unf Δ (.dc k)) := by
  simp only [unf]
  split
  · next b B h => exact hΔ k b B h
  · trivial

theorem unf_lift {Δ : Env} (hΔ : Closed Δ) (d : Nat) : ∀ (c : Nat) (t : TmD),
    unf Δ (TmD.lift d c t) = lift d c (unf Δ t)
  | _, .srt _ => rfl
  | c, .var i => by
    by_cases h : i < c <;> simp only [TmD.lift, lift, unf, h, if_true, if_false]
  | c, .pi A B => by simp only [TmD.lift, unf, lift, unf_lift hΔ d c A, unf_lift hΔ d (c + 1) B]
  | c, .lam A b => by simp only [TmD.lift, unf, lift, unf_lift hΔ d c A, unf_lift hΔ d (c + 1) b]
  | c, .app f a => by simp only [TmD.lift, unf, lift, unf_lift hΔ d c f, unf_lift hΔ d c a]
  | c, .dc k => by
    simp only [TmD.lift]
    exact (lift_scoped d _ (scoped_mono _ (Nat.zero_le c) (unf_dc_scoped hΔ k))).symm

theorem unf_inst {Δ : Env} (hΔ : Closed Δ) (s : TmD) : ∀ (j : Nat) (t : TmD),
    unf Δ (TmD.inst j s t) = inst j (unf Δ s) (unf Δ t)
  | _, .srt _ => rfl
  | j, .var i => by
    by_cases h1 : i < j
    · simp only [TmD.inst, inst, unf, h1, if_true]
    · by_cases h2 : i = j
      · subst h2
        simp [TmD.inst, inst, unf, unf_lift hΔ]
      · simp only [TmD.inst, inst, unf, h1, h2, if_false]
  | j, .pi A B => by simp only [TmD.inst, unf, inst, unf_inst hΔ s j A, unf_inst hΔ s (j + 1) B]
  | j, .lam A b => by simp only [TmD.inst, unf, inst, unf_inst hΔ s j A, unf_inst hΔ s (j + 1) b]
  | j, .app f a => by simp only [TmD.inst, unf, inst, unf_inst hΔ s j f, unf_inst hΔ s j a]
  | j, .dc k => by
    simp only [TmD.inst]
    exact (inst_scoped _ _ (scoped_mono _ (Nat.zero_le j) (unf_dc_scoped hΔ k))).symm

/-! ## Conversion is preserved -/

theorem conv_piL {A A' : Tm} (B : Tm) (h : Conv A A') : Conv (pi A B) (pi A' B) := by
  induction h with
  | refl t => exact .refl _
  | step s => exact .step (.piL B s)
  | symm _ ih => exact .symm ih
  | trans _ _ i1 i2 => exact .trans i1 i2

theorem conv_piR (A : Tm) {B B' : Tm} (h : Conv B B') : Conv (pi A B) (pi A B') := by
  induction h with
  | refl t => exact .refl _
  | step s => exact .step (.piR A s)
  | symm _ ih => exact .symm ih
  | trans _ _ i1 i2 => exact .trans i1 i2

theorem conv_lamL {A A' : Tm} (b : Tm) (h : Conv A A') : Conv (lam A b) (lam A' b) := by
  induction h with
  | refl t => exact .refl _
  | step s => exact .step (.lamL b s)
  | symm _ ih => exact .symm ih
  | trans _ _ i1 i2 => exact .trans i1 i2

theorem conv_lamR (A : Tm) {b b' : Tm} (h : Conv b b') : Conv (lam A b) (lam A b') := by
  induction h with
  | refl t => exact .refl _
  | step s => exact .step (.lamR A s)
  | symm _ ih => exact .symm ih
  | trans _ _ i1 i2 => exact .trans i1 i2

theorem conv_appL {f f' : Tm} (a : Tm) (h : Conv f f') : Conv (app f a) (app f' a) := by
  induction h with
  | refl t => exact .refl _
  | step s => exact .step (.appL a s)
  | symm _ ih => exact .symm ih
  | trans _ _ i1 i2 => exact .trans i1 i2

theorem conv_appR (f : Tm) {a a' : Tm} (h : Conv a a') : Conv (app f a) (app f a') := by
  induction h with
  | refl t => exact .refl _
  | step s => exact .step (.appR f s)
  | symm _ ih => exact .symm ih
  | trans _ _ i1 i2 => exact .trans i1 i2

/-- A β-step unfolds to a β-step, a δ-step to an equality. -/
theorem step_unf {Δ : Env} (hΔ : Closed Δ) {t u : TmD} (h : StepD Δ t u) : Conv (unf Δ t) (unf Δ u) := by
  induction h with
  | beta A b a =>
    rw [unf_inst hΔ]
    exact .step (.beta _ _ _)
  | delta hk =>
    rw [unf_emb]
    simp only [unf, hk]
    exact .refl _
  | piL B _ ih => exact conv_piL _ ih
  | piR A _ ih => exact conv_piR _ ih
  | lamL b _ ih => exact conv_lamL _ ih
  | lamR A _ ih => exact conv_lamR _ ih
  | appL a _ ih => exact conv_appL _ ih
  | appR f _ ih => exact conv_appR _ ih

/-- **βδ-conversion unfolds to β-conversion.** -/
theorem conv_unf {Δ : Env} (hΔ : Closed Δ) {t u : TmD} (h : ConvD Δ t u) : Conv (unf Δ t) (unf Δ u) := by
  induction h with
  | refl t => exact .refl _
  | step s => exact step_unf hΔ s
  | symm _ ih => exact .symm ih
  | trans _ _ i1 i2 => exact .trans i1 i2

/-! ## Derivations are preserved -/

/-- Every definition is typed in the base system, in the empty context. -/
def EnvOK (sp : Spec) (Δ : Env) : Prop := ∀ (k : Nat) (b B : Tm), Δ[k]? = some (b, B) → Der sp [] b B

theorem EnvOK.closed {sp : Spec} {Δ : Env} (h : EnvOK sp Δ) : Closed Δ := fun k b B hk =>
  (der_scoped (h k b B hk)).1

/-- **Every derivation with definitions unfolds to a derivation without them.** -/
theorem der_unf {sp : Spec} {Δ : Env} (hE : EnvOK sp Δ) {Γ : List TmD} {t T : TmD} (h : DerD sp Δ Γ t T) :
    Der sp (Γ.map (unf Δ)) (unf Δ t) (unf Δ T) := by
  have hΔ := hE.closed
  induction h with
  | ax h => exact .ax h
  | dcst hk =>
    rw [unf_emb]
    simp only [List.map_nil, unf, hk]
    exact hE _ _ _ hk
  | start _ ih =>
    rw [unf_lift hΔ]
    exact .start ih
  | weak _ _ i1 i2 =>
    rw [unf_lift hΔ, unf_lift hΔ]
    exact .weak i1 i2
  | prod _ _ hr i1 i2 => exact .prod i1 i2 hr
  | app _ _ i1 i2 =>
    rw [unf_inst hΔ]
    exact .app i1 i2
  | abs _ _ i1 i2 => exact .abs i1 i2
  | conv _ hc _ i1 i2 => exact .conv i1 (conv_unf hΔ hc) i2

/-- **Definitions are conservative** (Corollary 8.10 of the theory of definition, for pure type systems): a
judgement of the old language that is derivable with typed definitions is derivable without them. -/
theorem conservative {sp : Spec} {Δ : Env} (hE : EnvOK sp Δ) {Γ : List Tm} {t T : Tm}
    (h : DerD sp Δ (Γ.map emb) (emb t) (emb T)) : Der sp Γ t T := by
  have d := der_unf hE h
  rwa [List.map_map, show unf Δ ∘ emb = id from funext (unf_emb Δ), List.map_id, unf_emb, unf_emb] at d

/-- In particular a consistent system stays consistent: definitions add no closed term of `⊥`. -/
theorem lam2_defs_consistent {Δ : Env} (hE : EnvOK lam2 Δ) (t : Tm) : ¬ DerD lam2 Δ [] (emb t) (emb botT) :=
  fun h => lam2_consistent t (conservative (Γ := []) hE h)

/-! ## What a definition buys: size -/

def tsize : Tm → Nat
  | .srt _ | .var _ => 1
  | .pi A B | .lam A B | .app A B => tsize A + tsize B + 1

def tsizeD : TmD → Nat
  | .srt _ | .var _ | .dc _ => 1
  | .pi A B | .lam A B | .app A B => tsizeD A + tsizeD B + 1

theorem tsize_pos : ∀ t : Tm, 1 ≤ tsize t
  | .srt _ | .var _ => Nat.le_refl _
  | .pi _ _ | .lam _ _ | .app _ _ => Nat.le_add_left _ _

/-- The size added by unfolding: `|b_k| − 1` for each use of `dc k`. -/
def extra (Δ : Env) : TmD → Nat
  | .srt _ | .var _ => 0
  | .dc k => tsize (unf Δ (.dc k)) - 1
  | .pi A B | .lam A B | .app A B => extra Δ A + extra Δ B

/-- **`|unf t| = |t| + Σ_{uses of dc k} (|b_k| − 1)`.** -/
theorem size_unf (Δ : Env) : ∀ t : TmD, tsize (unf Δ t) = tsizeD t + extra Δ t
  | .srt _ | .var _ => rfl
  | .dc k => by
    simp only [tsizeD, extra]
    have := tsize_pos (unf Δ (.dc k))
    omega
  | .pi A B | .lam A B | .app A B => by
    simp only [unf, tsize, tsizeD, extra, size_unf Δ A, size_unf Δ B]
    omega

/-- The uses of `dc 0`. -/
def uses0 : TmD → Nat
  | .srt _ | .var _ => 0
  | .dc k => if k = 0 then 1 else 0
  | .pi A B | .lam A B | .app A B => uses0 A + uses0 B

theorem extra_one (b B : Tm) : ∀ t : TmD, extra [(b, B)] t = uses0 t * (tsize b - 1)
  | .srt _ | .var _ => by simp only [extra, uses0, Nat.zero_mul]
  | .dc k => by
    cases k with
    | zero => simp only [extra, uses0, unf, if_true, Nat.one_mul]; rfl
    | succ k =>
      simp only [extra, uses0, unf, Nat.add_one_ne_zero, if_false, Nat.zero_mul]
      rfl
  | .pi A B' | .lam A B' | .app A B' => by
    simp only [extra, uses0, extra_one b B A, extra_one b B B', Nat.add_mul]

/-- **A definition pays exactly when it is used often enough** (Proposition 7.4, with size as the cost): writing
the body `b` once and the short term `t` is smaller than the unfolded term iff `|b| < n·(|b| − 1)`, `n` the
number of uses. -/
theorem promote_pays (b B : Tm) (t : TmD) :
    tsize b + tsizeD t < tsize (unf [(b, B)] t) ↔ tsize b < uses0 t * (tsize b - 1) := by
  rw [size_unf, extra_one, Nat.add_comm (tsizeD t)]
  exact Nat.add_lt_add_iff_right

end TDLean.TypeSys
