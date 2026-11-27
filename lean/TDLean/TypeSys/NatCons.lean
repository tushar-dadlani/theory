/-
  TDLean.TypeSys.NatCons -- **`λP2` with a primitive `nat` and its recursor is consistent**, so the internal
  induction of `NatInd.lean` is not vacuous.

  The model of `LamP2.lean`, extended: `nat` is a constructor (`CK.nat`) whose value is `true`; `zero`, `succ n`
  and `nrec P a f n` are terms, which the model forgets. The ι-steps act on terms only, so `ck_par` keeps class
  and value as before; the recursor rule is sound because its type `P n` has the value of `P`, which is the value
  of the type `P zero` of its base case.

  * **`lamPN_main`**: every judgement has a shape, and a type of a term is true under every valuation satisfying
    the context; **`lamPN_consistent`**: no closed term has type `⊥ = Π P : *. P`.
  Limit, as for `λP2`: the model forgets terms, so it cannot refute `0 = 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.TypeSys.NatInd

namespace TDLean.TypeSys.PN

open Tm

set_option linter.unusedSimpArgs false

/-- Push a value for the new innermost variable. -/
def bc (b : Bool) (m : Nat → Bool) : Nat → Bool
  | 0 => b
  | i + 1 => m i

/-- `ρ` with the value `v` inserted at `j`. -/
def subV (j : Nat) (ρ : Nat → Bool) (v : Bool) (i : Nat) : Bool :=
  if i < j then ρ i else if i = j then v else ρ (i - 1)

theorem srt_par {s : Nat} {u : Tm} (h : Par (srt s) u) : u = srt s := by cases h; rfl

theorem star_fix {t : Tm} (hf : ∀ {u : Tm}, Par t u → u = t) : ∀ {w : Tm}, Star Par t w → w = t := by
  intro w h
  induction h with
  | refl => rfl
  | tail _ hp ih => subst ih; exact hf hp

/-- `⊥ = Π P : *. P`. -/
def botT : Tm := pi (srt 0) (var 0)

theorem lamPN_ax {s₁ s₂ : Nat} (h : lamPN.ax s₁ = some s₂) : s₁ = 0 ∧ s₂ = 1 := by
  simp only [lamPN] at h
  by_cases h0 : s₁ = 0
  · simp only [h0, if_true, Option.some.injEq] at h; exact ⟨h0, h.symm⟩
  · simp only [h0, if_false] at h; exact nomatch h

theorem lamPN_rl {a b c : Nat} (h : lamPN.rl a b = some c) :
    (b = 0 ∧ a ≤ 1 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 1) := by
  simp only [lamPN] at h
  by_cases h0 : b = 0 ∧ a ≤ 1
  · simp only [h0, and_self, if_true, Option.some.injEq] at h; exact Or.inl ⟨h0.1, h0.2, h.symm⟩
  · by_cases h1 : a = 0 ∧ b = 1
    · obtain ⟨rfl, rfl⟩ := h1
      exact Or.inr ⟨rfl, rfl, by simp at h; omega⟩
    · simp only [h0, h1, if_false] at h; exact nomatch h

/-! ## Constructors and kinds -/

/-- `isKind t`: `t` is `*` or `Π x : A. K` with `K` a kind. -/
def isKind : Tm → Bool
  | srt 0 => true
  | pi _ K => isKind K
  | _ => false

/-- `CK false m t`: a constructor over the constructor variables `m`; `CK true m t`: a kind. -/
inductive CK : Bool → (Nat → Bool) → Tm → Prop where
  | var {m : Nat → Bool} {i : Nat} : m i = true → CK false m (var i)
  | all {m : Nat → Bool} {A B : Tm} : CK true m A → CK false (bc true m) B → CK false m (pi A B)
  | arr {m : Nat → Bool} {A B : Tm} : CK false m A → CK false (bc false m) B → CK false m (pi A B)
  | lam {m : Nat → Bool} {A b : Tm} : CK false (bc false m) b → CK false m (lam A b)
  | app {m : Nat → Bool} {f a : Tm} : CK false m f → CK false m (app f a)
  | star {m : Nat → Bool} : CK true m (srt 0)
  | kpi {m : Nat → Bool} {A K : Tm} : CK false m A → CK true (bc false m) K → CK true m (pi A K)
  | nat {m : Nat → Bool} : CK false m nat

theorem ck_kind {k : Bool} {m : Nat → Bool} {t : Tm} (h : CK k m t) : isKind t = k := by
  induction h with
  | var _ => rfl
  | all _ _ _ ih => exact ih
  | arr _ _ _ ih => exact ih
  | lam _ => rfl
  | app _ => rfl
  | star => rfl
  | kpi _ _ _ ih => exact ih
  | nat => rfl

theorem ck_tag {k k' : Bool} {m m' : Nat → Bool} {t : Tm} (h : CK k m t) (h' : CK k' m' t) : k = k' :=
  (ck_kind h).symm.trans (ck_kind h')

theorem isKind_lift (j : Nat) : ∀ (c : Nat) (t : Tm), isKind (lift j c t) = isKind t
  | _, srt _ => rfl
  | c, var i => by by_cases h : i < c <;> simp [lift, h, isKind]
  | c, pi _ K => by simp only [lift, isKind, isKind_lift j (c + 1) K]
  | _, lam _ _ => rfl
  | _, app _ _ => rfl
  | _, nat => rfl
  | _, zero => rfl
  | _, succ _ => rfl
  | _, nrec _ _ _ _ => rfl

/-! ## The model -/

/-- The truth value of a constructor: terms are forgotten. -/
def evP (ρ : Nat → Bool) : Tm → Bool
  | var i => ρ i
  | pi A B => if isKind A then evP (bc false ρ) B && evP (bc true ρ) B else (!evP ρ A || evP (bc false ρ) B)
  | lam _ b => evP (bc false ρ) b
  | app f _ => evP ρ f
  | _ => true

theorem bc_ext {ρ ρ' : Nat → Bool} (h : ∀ i, ρ i = ρ' i) (b : Bool) : ∀ i, bc b ρ i = bc b ρ' i
  | 0 => rfl
  | i + 1 => h i

theorem evP_ext : ∀ (t : Tm) {ρ ρ' : Nat → Bool}, (∀ i, ρ i = ρ' i) → evP ρ t = evP ρ' t
  | srt _, _, _, _ => rfl
  | var i, _, _, h => h i
  | pi A B, ρ, ρ', h => by
    simp only [evP, evP_ext A h, evP_ext B (bc_ext h false), evP_ext B (bc_ext h true)]
  | lam _ b, _, _, h => evP_ext b (bc_ext h false)
  | app f _, _, _, h => evP_ext f h
  | nat, _, _, _ => rfl
  | zero, _, _, _ => rfl
  | succ _, _, _, _ => rfl
  | nrec _ _ _ _, _, _, _ => rfl

theorem bc_mask {m : Nat → Bool} {ρ ρ' : Nat → Bool} (h : ∀ i, m i = true → ρ i = ρ' i) (b c : Bool)
    (_hc : b = true → c = c) : ∀ i, bc b m i = true → bc c ρ i = bc c ρ' i
  | 0, _ => rfl
  | i + 1, hi => h i hi

theorem evP_mask {k : Bool} {m : Nat → Bool} {t : Tm} (h : CK k m t) :
    ∀ {ρ ρ' : Nat → Bool}, (∀ i, m i = true → ρ i = ρ' i) → evP ρ t = evP ρ' t := by
  induction h with
  | var hi => intro ρ ρ' h; exact h _ hi
  | all hA _ ihA ihB =>
    intro ρ ρ' h
    simp only [evP, ck_kind hA, if_true, ihB (bc_mask h true false (fun _ => rfl)),
      ihB (bc_mask h true true (fun _ => rfl))]
  | arr hA _ ihA ihB =>
    intro ρ ρ' h
    simp only [evP, ck_kind hA, Bool.false_eq_true, if_false, ihA h, ihB (bc_mask h false false (fun _ => rfl))]
  | lam _ ih => intro ρ ρ' h; exact ih (bc_mask h false false (fun _ => rfl))
  | app _ ih => intro ρ ρ' h; exact ih h
  | star => intro _ _ _; rfl
  | kpi hA _ ihA ihK =>
    intro ρ ρ' h
    simp only [evP, ck_kind hA, Bool.false_eq_true, if_false, ihA h, ihK (bc_mask h false false (fun _ => rfl))]
  | nat => intro _ _ _; rfl

theorem bc_lift {ρ ρ' : Nat → Bool} {c j : Nat} (h : ∀ i, ρ' i = if i < c then ρ i else ρ (i + j)) (b : Bool) :
    ∀ i, bc b ρ' i = if i < c + 1 then bc b ρ i else bc b ρ (i + j)
  | 0 => by simp only [bc, Nat.zero_lt_succ, if_true]
  | i + 1 => by
    rw [show i + 1 + j = (i + j) + 1 by omega]
    simp only [bc, h i, Nat.add_lt_add_iff_right]

theorem evP_lift : ∀ (t : Tm) (ρ ρ' : Nat → Bool) (c j : Nat),
    (∀ i, ρ' i = if i < c then ρ i else ρ (i + j)) → evP ρ (lift j c t) = evP ρ' t
  | srt _, _, _, _, _, _ => rfl
  | var i, ρ, ρ', c, j, h => by
    show evP ρ (lift j c (var i)) = ρ' i
    rw [h i]
    by_cases hi : i < c
    · simp only [lift, hi, if_true, evP]
    · simp only [lift, hi, if_false, evP]
  | pi A B, ρ, ρ', c, j, h => by
    simp only [lift, evP, isKind_lift, evP_lift A ρ ρ' c j h, evP_lift B _ _ (c + 1) j (bc_lift h false),
      evP_lift B _ _ (c + 1) j (bc_lift h true)]
  | lam _ b, ρ, ρ', c, j, h => evP_lift b _ _ (c + 1) j (bc_lift h false)
  | app f _, ρ, ρ', c, j, h => evP_lift f ρ ρ' c j h
  | nat, _, _, _, _, _ => rfl
  | zero, _, _, _, _, _ => rfl
  | succ _, _, _, _, _, _ => rfl
  | nrec _ _ _ _, _, _, _, _, _ => rfl

/-! ## Lifting and instantiation preserve the classes -/

theorem mlo {m M : Nat → Bool} {c : Nat} (h : ∀ i, i < c → m i = true → M i = true) (b : Bool) :
    ∀ i, i < c + 1 → bc b m i = true → bc b M i = true
  | 0, _, hi => hi
  | i + 1, hc, hi => h i (by omega) hi

theorem mhi {m M : Nat → Bool} {c j : Nat} (h : ∀ i, c ≤ i → m i = true → M (i + j) = true) (b : Bool) :
    ∀ i, c + 1 ≤ i → bc b m i = true → bc b M (i + j) = true
  | 0, hc, _ => by omega
  | i + 1, hc, hi => by rw [show i + 1 + j = (i + j) + 1 by omega]; exact h i (by omega) hi

theorem ck_lift {k : Bool} {m : Nat → Bool} {a : Tm} (h : CK k m a) : ∀ (M : Nat → Bool) (c j : Nat),
    (∀ i, i < c → m i = true → M i = true) → (∀ i, c ≤ i → m i = true → M (i + j) = true) →
    CK k M (lift j c a) := by
  induction h with
  | @var m i hi =>
    intro M c j hlo hhi
    by_cases h : i < c
    · simp only [lift, h, if_true]; exact CK.var (hlo i h hi)
    · simp only [lift, h, if_false]; exact CK.var (hhi i (by omega) hi)
  | all _ _ ihA ihB => intro M c j hlo hhi; exact CK.all (ihA M c j hlo hhi) (ihB _ _ j (mlo hlo true) (mhi hhi true))
  | arr _ _ ihA ihB => intro M c j hlo hhi; exact CK.arr (ihA M c j hlo hhi) (ihB _ _ j (mlo hlo false) (mhi hhi false))
  | lam _ ih => intro M c j hlo hhi; exact CK.lam (ih _ _ j (mlo hlo false) (mhi hhi false))
  | app _ ih => intro M c j hlo hhi; exact CK.app (ih M c j hlo hhi)
  | star => intro _ _ _ _ _; exact CK.star
  | kpi _ _ ihA ihK => intro M c j hlo hhi; exact CK.kpi (ihA M c j hlo hhi) (ihK _ _ j (mlo hlo false) (mhi hhi false))
  | nat => intro _ _ _ _ _; exact CK.nat

theorem ilo {M' M : Nat → Bool} {j : Nat} (h : ∀ i, i < j → M' i = true → M i = true) (b : Bool) :
    ∀ i, i < j + 1 → bc b M' i = true → bc b M i = true := mlo h b

theorem ihi {M' M : Nat → Bool} {j : Nat} (h : ∀ i, j < i → M' i = true → M (i - 1) = true) (b : Bool) :
    ∀ i, j + 1 < i → bc b M' i = true → bc b M (i - 1) = true
  | 0, hc, _ => by omega
  | 1, hc, _ => by omega
  | i + 2, hc, hi => h (i + 1) (by omega) hi

theorem ihm {m M : Nat → Bool} {j : Nat} (h : ∀ i, m i = true → M (i + j) = true) (b : Bool) :
    ∀ i, m i = true → bc b M (i + (j + 1)) = true := fun i hi => by
  rw [show i + (j + 1) = (i + j) + 1 by omega]; exact h i hi

theorem ck_inst {k : Bool} {M' : Nat → Bool} {B : Tm} (h : CK k M' B) : ∀ (m M : Nat → Bool) (j : Nat) (a : Tm),
    (∀ i, i < j → M' i = true → M i = true) → (∀ i, j < i → M' i = true → M (i - 1) = true) →
    (M' j = true → CK false m a) → (∀ i, m i = true → M (i + j) = true) → CK k M (inst j a B) := by
  induction h with
  | @var M' i hi =>
    intro m M j a hlo hhi ha hm
    by_cases h1 : i < j
    · simp only [inst, h1, if_true]; exact CK.var (hlo i h1 hi)
    · by_cases h2 : i = j
      · subst h2; simp only [inst, Nat.lt_irrefl, ↓reduceIte]
        exact ck_lift (ha hi) M 0 i (fun _ h => absurd h (Nat.not_lt_zero _)) (fun k _ hk => hm k hk)
      · simp only [inst, h1, h2, if_false]; exact CK.var (hhi i (by omega) hi)
  | all _ _ ihA ihB =>
    intro m M j a hlo hhi ha hm
    exact CK.all (ihA m M j a hlo hhi ha hm) (ihB m _ (j + 1) a (ilo hlo true) (ihi hhi true) ha (ihm hm true))
  | arr _ _ ihA ihB =>
    intro m M j a hlo hhi ha hm
    exact CK.arr (ihA m M j a hlo hhi ha hm) (ihB m _ (j + 1) a (ilo hlo false) (ihi hhi false) ha (ihm hm false))
  | lam _ ih =>
    intro m M j a hlo hhi ha hm
    exact CK.lam (ih m _ (j + 1) a (ilo hlo false) (ihi hhi false) ha (ihm hm false))
  | app _ ih => intro m M j a hlo hhi ha hm; exact CK.app (ih m M j a hlo hhi ha hm)
  | star => intro _ _ _ _ _ _ _ _; exact CK.star
  | kpi _ _ ihA ihK =>
    intro m M j a hlo hhi ha hm
    exact CK.kpi (ihA m M j a hlo hhi ha hm) (ihK m _ (j + 1) a (ilo hlo false) (ihi hhi false) ha (ihm hm false))
  | nat => intro _ _ _ _ _ _ _ _; exact CK.nat

theorem isKind_inst {k : Bool} {M' : Nat → Bool} {A : Tm} (h : CK k M' A) :
    ∀ (j : Nat) (a : Tm), (M' j = true → isKind a = false) → isKind (inst j a A) = isKind A := by
  induction h with
  | @var M' i hi =>
    intro j a ha
    by_cases h1 : i < j
    · simp only [inst, h1, if_true]
    · by_cases h2 : i = j
      · subst h2; simp only [inst, Nat.lt_irrefl, ↓reduceIte, isKind_lift]; exact ha hi
      · simp only [inst, h1, h2, if_false]; rfl
  | all _ _ _ ihB => intro j a ha; exact ihB (j + 1) a ha
  | arr _ _ _ ihB => intro j a ha; exact ihB (j + 1) a ha
  | lam _ _ => intro _ _ _; rfl
  | app _ _ => intro _ _ _; rfl
  | star => intro _ _ _; rfl
  | kpi _ _ _ ihK => intro j a ha; exact ihK (j + 1) a ha
  | nat => intro _ _ _; rfl

theorem subV_bc (a : Tm) (b : Bool) (j : Nat) (ρ : Nat → Bool) : ∀ i,
    subV (j + 1) (bc b ρ) (evP (fun k => bc b ρ (k + (j + 1))) a) i =
      bc b (subV j ρ (evP (fun k => ρ (k + j)) a)) i
  | 0 => by simp only [subV, Nat.zero_lt_succ, if_true, bc]
  | i + 1 => by
    simp only [subV, bc, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
    by_cases h1 : i < j
    · simp only [h1, if_true]
    · by_cases h2 : i = j
      · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
        exact evP_ext a (fun k => rfl)
      · simp only [h1, h2, if_false]
        cases i with
        | zero => omega
        | succ i => simp only [Nat.add_sub_cancel]

/-- **The substitution lemma of the model.** -/
theorem evP_inst {k : Bool} {M' : Nat → Bool} {B : Tm} (h : CK k M' B) : ∀ (j : Nat) (a : Tm) (ρ : Nat → Bool),
    (M' j = true → isKind a = false) →
      evP ρ (inst j a B) = evP (subV j ρ (evP (fun k => ρ (k + j)) a)) B := by
  induction h with
  | @var M' i hi =>
    intro j a ρ _
    by_cases h1 : i < j
    · simp only [inst, h1, if_true, evP, subV]
    · by_cases h2 : i = j
      · subst h2; simp only [inst, Nat.lt_irrefl, ↓reduceIte, evP, subV]
        exact evP_lift a ρ _ 0 i (fun k => by simp only [Nat.not_lt_zero, if_false])
      · simp only [inst, h1, h2, if_false, evP, subV]
  | all hA _ _ ihB =>
    intro j a ρ ha
    simp only [inst, evP, isKind_inst hA j a ha, ck_kind hA, if_true, ihB (j + 1) a (bc false ρ) ha,
      ihB (j + 1) a (bc true ρ) ha, evP_ext _ (subV_bc a false j ρ), evP_ext _ (subV_bc a true j ρ)]
  | arr hA _ ihA ihB =>
    intro j a ρ ha
    simp only [inst, evP, isKind_inst hA j a ha, ck_kind hA, Bool.false_eq_true, if_false, ihA j a ρ ha,
      ihB (j + 1) a (bc false ρ) ha, evP_ext _ (subV_bc a false j ρ)]
  | @lam M' A b _ ih =>
    intro j a ρ ha
    show evP (bc false ρ) (inst (j + 1) a b) = evP (bc false _) b
    rw [ih (j + 1) a (bc false ρ) ha, evP_ext b (subV_bc a false j ρ)]
  | app _ ih => intro j a ρ ha; exact ih j a ρ ha
  | star => intro _ _ _ _; rfl
  | kpi hA _ ihA ihK =>
    intro j a ρ ha
    simp only [inst, evP, isKind_inst hA j a ha, ck_kind hA, Bool.false_eq_true, if_false, ihA j a ρ ha,
      ihK (j + 1) a (bc false ρ) ha, evP_ext _ (subV_bc a false j ρ)]
  | nat => intro _ _ _ _; rfl

/-! ## Conversion -/

/-- **A parallel step keeps the class and the truth value.** -/
theorem ck_par {t u : Tm} (hp : Par t u) : ∀ {k : Bool} {m : Nat → Bool}, CK k m t →
    CK k m u ∧ ∀ ρ, evP ρ t = evP ρ u := by
  induction hp with
  | srt s => intro k m h; exact ⟨h, fun _ => rfl⟩
  | var i => intro k m h; exact ⟨h, fun _ => rfl⟩
  | pi _ _ ihA ihB =>
    intro k m h
    cases h with
    | all hA hB =>
      obtain ⟨hA', eA⟩ := ihA hA
      obtain ⟨hB', eB⟩ := ihB hB
      exact ⟨CK.all hA' hB', fun ρ => by simp only [evP, ck_kind hA, ck_kind hA', if_true, eB]⟩
    | arr hA hB =>
      obtain ⟨hA', eA⟩ := ihA hA
      obtain ⟨hB', eB⟩ := ihB hB
      exact ⟨CK.arr hA' hB', fun ρ => by simp only [evP, ck_kind hA, ck_kind hA', Bool.false_eq_true, if_false, eA, eB]⟩
    | kpi hA hB =>
      obtain ⟨hA', eA⟩ := ihA hA
      obtain ⟨hB', eB⟩ := ihB hB
      exact ⟨CK.kpi hA' hB', fun ρ => by simp only [evP, ck_kind hA, ck_kind hA', Bool.false_eq_true, if_false, eA, eB]⟩
  | lam _ _ _ ihb =>
    intro k m h
    cases h with
    | lam hb =>
      obtain ⟨hb', eb⟩ := ihb hb
      exact ⟨CK.lam hb', fun ρ => eb _⟩
  | app _ _ ihf _ =>
    intro k m h
    cases h with
    | app hf =>
      obtain ⟨hf', ef⟩ := ihf hf
      exact ⟨CK.app hf', fun ρ => ef ρ⟩
  | @beta A b b' a a' _ _ ihb _ =>
    intro k m h
    cases h with
    | app hl =>
      cases hl with
      | lam hb =>
        obtain ⟨hb', eb⟩ := ihb hb
        refine ⟨ck_inst hb' m m 0 a' (fun _ h => absurd h (Nat.not_lt_zero _))
          (fun i hi h => by cases i with | zero => omega | succ i => exact h) (fun h => nomatch h)
          (fun i h => h), fun ρ => ?_⟩
        show evP (bc false ρ) b = _
        rw [eb, evP_inst hb' 0 a' ρ (fun h => nomatch h)]
        refine evP_mask hb' (fun i hi => ?_)
        cases i with
        | zero => exact nomatch hi
        | succ i => simp only [subV, Nat.not_lt_zero, Nat.succ_ne_zero, if_false, bc, Nat.add_sub_cancel]
  | nat => intro k m h; exact ⟨h, fun _ => rfl⟩
  | zero => intro k m h; cases h
  | succ _ _ => intro k m h; cases h
  | nrec _ _ _ _ _ _ _ _ => intro k m h; cases h
  | iz _ _ _ _ => intro k m h; cases h
  | is _ _ _ _ _ _ _ _ => intro k m h; cases h

theorem ck_star {t u : Tm} (hp : Star Par t u) {k : Bool} {m : Nat → Bool} (h : CK k m t) :
    CK k m u ∧ ∀ ρ, evP ρ t = evP ρ u := by
  induction hp with
  | refl => exact ⟨h, fun _ => rfl⟩
  | tail _ p ih =>
    obtain ⟨h1, e1⟩ := ih
    obtain ⟨h2, e2⟩ := ck_par p h1
    exact ⟨h2, fun ρ => (e1 ρ).trans (e2 ρ)⟩

/-- **Convertible classified terms have the same tag and the same value.** -/
theorem ck_conv {k k' : Bool} {m : Nat → Bool} {X Y : Tm} (hX : CK k m X) (hY : CK k' m Y) (h : Conv X Y) :
    k = k' ∧ ∀ ρ, evP ρ X = evP ρ Y := by
  obtain ⟨w, h1, h2⟩ := conv_join h
  obtain ⟨w1, e1⟩ := ck_star h1 hX
  obtain ⟨w2, e2⟩ := ck_star h2 hY
  exact ⟨ck_tag w1 w2, fun ρ => (e1 ρ).trans (e2 ρ).symm⟩

theorem srt1_conv {k : Bool} {m : Nat → Bool} {Y : Tm} (hY : CK k m Y) (h : Conv (srt 1) Y) : False := by
  obtain ⟨w, h1, h2⟩ := conv_join h
  have e := star_fix (fun hp => srt_par hp) h1
  subst e
  exact nomatch (ck_star h2 hY).1

/-! ## The invariant -/

/-- `true` at the constructor variables of `Γ` (entries that are kinds). -/
def maskP : List Tm → Nat → Bool
  | [] => fun _ => false
  | A :: Γ => bc (isKind A) (maskP Γ)

/-- A valuation satisfies a context: every hypothesis that is not a constructor variable is true. -/
def SatP : List Tm → (Nat → Bool) → Prop
  | [], _ => True
  | A :: Γ, ρ => SatP Γ (fun i => ρ (i + 1)) ∧ (isKind A = true ∨ evP (fun i => ρ (i + 1)) A = true)

/-- A judgement of `λP2`: a kind of `□`, a constructor of a kind, or a term of a type. -/
def ShapeP (m : Nat → Bool) (t T : Tm) : Prop :=
  (T = srt 1 ∧ CK true m t) ∨ (CK true m T ∧ CK false m t) ∨ CK false m T

theorem shapeP_sort {m : Nat → Bool} {t : Tm} {s : Nat} (h : ShapeP m t (srt s)) :
    (s = 1 ∧ CK true m t) ∨ (s = 0 ∧ CK false m t) := by
  rcases h with ⟨h, e⟩ | ⟨h, e⟩ | h
  · exact Or.inl ⟨by cases h; rfl, e⟩
  · exact Or.inr ⟨by cases h; rfl, e⟩
  · exact nomatch h

theorem ck_sort {m : Nat → Bool} {t : Tm} {s : Nat} (h : ShapeP m t (srt s)) : ∃ k, CK k m t := by
  rcases shapeP_sort h with ⟨_, h⟩ | ⟨_, h⟩
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

theorem maskP_cons {Γ : List Tm} {A : Tm} {k : Bool} {m : Nat → Bool} (h : CK k m A) :
    maskP (A :: Γ) = bc k (maskP Γ) := by simp only [maskP, ck_kind h]

theorem lift1 {k : Bool} {m M : Nat → Bool} {X : Tm} (hm : ∀ i, m i = true → M (i + 1) = true) (h : CK k m X) :
    CK k M (lift 1 0 X) := ck_lift h M 0 1 (fun _ h => absurd h (Nat.not_lt_zero _)) (fun i _ h => hm i h)

theorem evP_lift1 (X : Tm) (ρ : Nat → Bool) : evP ρ (lift 1 0 X) = evP (fun i => ρ (i + 1)) X :=
  evP_lift X ρ _ 0 1 (fun i => by simp only [Nat.not_lt_zero, if_false])

theorem subV0 (ρ : Nat → Bool) (v : Bool) : ∀ i, subV 0 ρ v i = bc v ρ i
  | 0 => by simp only [subV, Nat.lt_irrefl, if_true, if_false, bc]
  | i + 1 => by simp only [subV, Nat.not_lt_zero, Nat.succ_ne_zero, if_false, bc, Nat.add_sub_cancel]

/-- **The main induction** for `λP2`. -/
theorem lamPN_main {Γ : List Tm} {t T : Tm} (d : Der lamPN Γ t T) :
    ShapeP (maskP Γ) t T ∧ (CK false (maskP Γ) T → ∀ ρ, SatP Γ ρ → evP ρ T = true) := by
  induction d with
  | ax h =>
    obtain ⟨rfl, rfl⟩ := lamPN_ax h
    exact ⟨Or.inl ⟨rfl, CK.star⟩, fun hT => nomatch hT⟩
  | @start Γ A s _ ih =>
    have hm : ∀ i, maskP Γ i = true → maskP (A :: Γ) (i + 1) = true := fun i h => h
    rcases shapeP_sort ih.1 with ⟨_, hA⟩ | ⟨_, hA⟩
    · have hl := lift1 hm hA
      refine ⟨Or.inr (Or.inl ⟨hl, CK.var ?_⟩), fun hT => nomatch ck_tag hl hT⟩
      simp only [maskP, ck_kind hA, bc]
    · refine ⟨Or.inr (Or.inr (lift1 hm hA)), fun _ ρ hs => ?_⟩
      rcases hs.2 with h | h
      · rw [ck_kind hA] at h; exact nomatch h
      · rw [evP_lift1]; exact h
  | @weak Γ t T A s _ _ ih1 _ =>
    have hm : ∀ i, maskP Γ i = true → maskP (A :: Γ) (i + 1) = true := fun i h => h
    refine ⟨?_, fun hT ρ hs => ?_⟩
    · rcases ih1.1 with ⟨rfl, ht⟩ | ⟨hT, ht⟩ | hT
      · exact Or.inl ⟨rfl, lift1 hm ht⟩
      · exact Or.inr (Or.inl ⟨lift1 hm hT, lift1 hm ht⟩)
      · exact Or.inr (Or.inr (lift1 hm hT))
    · rcases ih1.1 with ⟨rfl, _⟩ | ⟨hT', _⟩ | hT'
      · exact nomatch hT
      · exact nomatch ck_tag (lift1 hm hT') hT
      · rw [evP_lift1]; exact ih1.2 hT' _ hs.1
  | @prod Γ A B s₁ s₂ s₃ _ _ hr ih1 ih2 =>
    rcases lamPN_rl hr with ⟨rfl, ha, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨Or.inr (Or.inl ⟨CK.star, ?_⟩), fun hT => nomatch hT⟩
      rcases shapeP_sort ih1.1 with ⟨_, hA⟩ | ⟨_, hA⟩
      · rcases shapeP_sort ih2.1 with ⟨h, _⟩ | ⟨_, hB⟩
        · exact nomatch h
        · rw [maskP_cons hA] at hB; exact CK.all hA hB
      · rcases shapeP_sort ih2.1 with ⟨h, _⟩ | ⟨_, hB⟩
        · exact nomatch h
        · rw [maskP_cons hA] at hB; exact CK.arr hA hB
    · refine ⟨Or.inl ⟨rfl, ?_⟩, fun hT => nomatch hT⟩
      rcases shapeP_sort ih1.1 with ⟨h, _⟩ | ⟨_, hA⟩
      · exact nomatch h
      · rcases shapeP_sort ih2.1 with ⟨_, hB⟩ | ⟨h, _⟩
        · rw [maskP_cons hA] at hB; exact CK.kpi hA hB
        · exact nomatch h
  | @app Γ f a A B _ _ ih1 ih2 =>
    rcases ih1.1 with ⟨h, _⟩ | ⟨hP, hf⟩ | hP
    · exact nomatch h
    · cases hP with
      | kpi hA hK =>
        have hr : CK true (maskP Γ) (inst 0 a B) :=
          ck_inst hK (maskP Γ) (maskP Γ) 0 a (fun _ h => absurd h (Nat.not_lt_zero _))
            (fun i hi h => by cases i with | zero => omega | succ i => exact h) (fun h => nomatch h) (fun i h => h)
        exact ⟨Or.inr (Or.inl ⟨hr, CK.app hf⟩), fun hT => nomatch ck_tag hr hT⟩
    · have hsem := ih1.2 hP
      cases hP with
      | all hA hB =>
        have ha : CK false (maskP Γ) a := by
          rcases ih2.1 with ⟨rfl, _⟩ | ⟨_, h⟩ | h
          · exact nomatch hA
          · exact h
          · exact nomatch ck_tag hA h
        have hr : CK false (maskP Γ) (inst 0 a B) :=
          ck_inst hB (maskP Γ) (maskP Γ) 0 a (fun _ h => absurd h (Nat.not_lt_zero _))
            (fun i hi h => by cases i with | zero => omega | succ i => exact h) (fun _ => ha) (fun i h => h)
        refine ⟨Or.inr (Or.inr hr), fun _ ρ hs => ?_⟩
        rw [evP_inst hB 0 a ρ (fun _ => ck_kind ha)]
        have h1 := hsem ρ hs
        simp only [evP, ck_kind hA, if_true, Bool.and_eq_true] at h1
        rw [evP_ext B (subV0 ρ _)]
        have e : evP (fun k => ρ (k + 0)) a = evP ρ a := evP_ext a (fun _ => rfl)
        rw [e]
        cases evP ρ a
        · exact h1.1
        · exact h1.2
      | arr hA hB =>
        have hr : CK false (maskP Γ) (inst 0 a B) :=
          ck_inst hB (maskP Γ) (maskP Γ) 0 a (fun _ h => absurd h (Nat.not_lt_zero _))
            (fun i hi h => by cases i with | zero => omega | succ i => exact h) (fun h => nomatch h) (fun i h => h)
        refine ⟨Or.inr (Or.inr hr), fun _ ρ hs => ?_⟩
        rw [evP_inst hB 0 a ρ (fun h => nomatch h)]
        have h1 := hsem ρ hs
        simp only [evP, ck_kind hA, if_false, Bool.false_eq_true, ih2.2 hA ρ hs, Bool.not_true,
          Bool.false_or] at h1
        refine Eq.trans (evP_mask hB (fun i hi => ?_)) h1
        cases i with
        | zero => exact nomatch hi
        | succ i => simp only [subV, Nat.not_lt_zero, Nat.succ_ne_zero, if_false, bc, Nat.add_sub_cancel]
  | @abs Γ A b B s _ _ ih1 ih2 =>
    rcases shapeP_sort ih2.1 with ⟨_, hP⟩ | ⟨_, hP⟩
    · cases hP with
      | kpi hA hK =>
        have hb : CK false (maskP (A :: Γ)) b := by
          rcases ih1.1 with ⟨rfl, _⟩ | ⟨_, h⟩ | h
          · exact nomatch hK
          · exact h
          · rw [maskP_cons hA] at h; exact nomatch ck_tag hK h
        rw [maskP_cons hA] at hb
        exact ⟨Or.inr (Or.inl ⟨CK.kpi hA hK, CK.lam hb⟩), fun hT => nomatch ck_tag (CK.kpi hA hK) hT⟩
    · refine ⟨Or.inr (Or.inr hP), fun _ ρ hs => ?_⟩
      cases hP with
      | all hA hB =>
        have hB' : CK false (maskP (A :: Γ)) B := by rw [maskP_cons hA]; exact hB
        simp only [evP, ck_kind hA, if_true, Bool.and_eq_true]
        exact ⟨ih1.2 hB' (bc false ρ) ⟨hs, Or.inl (ck_kind hA)⟩, ih1.2 hB' (bc true ρ) ⟨hs, Or.inl (ck_kind hA)⟩⟩
      | arr hA hB =>
        have hB' : CK false (maskP (A :: Γ)) B := by rw [maskP_cons hA]; exact hB
        simp only [evP, ck_kind hA, if_false, Bool.false_eq_true, Bool.or_eq_true, Bool.not_eq_true']
        cases hv : evP ρ A
        · exact Or.inl rfl
        · exact Or.inr (ih1.2 hB' (bc false ρ) ⟨hs, Or.inr hv⟩)
  | @conv Γ t A B s _ hc _ ih1 ih2 =>
    obtain ⟨kB, hB⟩ := ck_sort ih2.1
    rcases ih1.1 with ⟨rfl, _⟩ | ⟨hA, ht⟩ | hA
    · exact (srt1_conv hB hc).elim
    · obtain ⟨e, _⟩ := ck_conv hA hB hc
      subst e
      exact ⟨Or.inr (Or.inl ⟨hB, ht⟩), fun hT => nomatch ck_tag hB hT⟩
    · obtain ⟨e, he⟩ := ck_conv hA hB hc
      subst e
      exact ⟨Or.inr (Or.inr hB), fun _ ρ hs => (he ρ).symm.trans (ih1.2 hA ρ hs)⟩
  | nat => exact ⟨Or.inr (Or.inl ⟨CK.star, CK.nat⟩), fun hT => nomatch hT⟩
  | zero => exact ⟨Or.inr (Or.inr CK.nat), fun _ _ _ => rfl⟩
  | succ _ _ => exact ⟨Or.inr (Or.inr CK.nat), fun _ _ _ => rfl⟩
  | @nrec Γ P a f n _ _ _ _ ihP iha _ _ =>
    have hP : CK false (maskP Γ) P := by
      rcases ihP.1 with ⟨h, _⟩ | ⟨_, h⟩ | h
      · exact nomatch h
      · exact h
      · cases h with
        | all _ h2 => cases h2
        | arr _ h2 => cases h2
    exact ⟨Or.inr (Or.inr (CK.app hP)), fun _ ρ hs => iha.2 (CK.app hP) ρ hs⟩

/-- **`λP2` is consistent**: no closed term has type `⊥ = Π P : *. P`. -/
theorem lamPN_consistent (t : Tm) : ¬ Der lamPN [] t botT := by
  intro d
  have h := (lamPN_main d).2 (CK.all CK.star (CK.var rfl)) (fun _ => false) trivial
  exact nomatch h

/-- **Induction is internal and not vacuous**: `λP2` with `nat` proves the induction principle and
`Π n : nat. Ind n`, and it does not prove `⊥`. -/
theorem internal_induction : Der lamPN [] (Ni.ind.db []) (Ni.indT.db []) ∧
    Der lamPN [] (Ni.indAll.db []) (Ni.indAllT.db []) ∧ ∀ t, ¬ Der lamPN [] t botT :=
  ⟨ind_der, indAll_der, lamPN_consistent⟩

end TDLean.TypeSys.PN
