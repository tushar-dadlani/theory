/-
  TDLean.TypeSys.SystemF -- **System F is consistent**, in the typing rules of `TDLean.TypeSys.Pts`.

  * `lam2`: sorts `*`, `□`; axiom `* : □`; rules `(*, *)`, `(□, *)`. `lamStar`: the same `Spec` with the axiom
    `* : *` in its place (the only change);
  * `TyM m`: the types of System F (variables, arrows, `Π X : *. B`); they are β-normal, so convertible shapes
    are equal (**`sh_conv`**, from Church–Rosser);
  * the truth-value model `ev` (`Π X : *. B` is `B[false] ∧ B[true]`, an arrow is an implication), with its
    substitution lemma `ev_inst`;
  * **`lam2_main`**: by induction on derivations, every judgement of `lam2` has one of three shapes, and a type
    of a term is true under every valuation satisfying the context; the conversion rule is the case that needs
    Church–Rosser;
  * **`lam2_consistent`**: no closed term has type `⊥ = Π P : *. P`.
-/
import TDLean.TypeSys.Church

namespace TDLean.TypeSys

open Tm

/-! ## System F as a PTS, and its types -/

/-- `λ2` (System F): sorts `* = 0`, `□ = 1`; axiom `* : □`; rules `(*, *)` and `(□, *)`. -/
def lam2 : Spec := ⟨fun s => if s = 0 then some 1 else none, fun a b => if b = 0 ∧ a ≤ 1 then some 0 else none⟩

/-- `λ*`: the same rules, with the axiom `* : *` in place of `* : □`. -/
def lamStar : Spec := { lam2 with ax := fun s => if s = 0 then some 0 else none }

theorem lam2_ax {s₁ s₂ : Nat} (h : lam2.ax s₁ = some s₂) : s₁ = 0 ∧ s₂ = 1 := by
  simp only [lam2] at h
  by_cases h0 : s₁ = 0
  · simp only [h0, if_true, Option.some.injEq] at h; exact ⟨h0, h.symm⟩
  · simp only [h0, if_false] at h; exact nomatch h

theorem lam2_rl {a b c : Nat} (h : lam2.rl a b = some c) : b = 0 ∧ a ≤ 1 ∧ c = 0 := by
  simp only [lam2] at h
  by_cases h0 : b = 0 ∧ a ≤ 1
  · simp only [h0, and_self, if_true, Option.some.injEq] at h; exact ⟨h0.1, h0.2, h.symm⟩
  · simp only [h0, if_false] at h; exact nomatch h

/-- Extend a mask (or a valuation) by one innermost entry. -/
def bc (b : Bool) (m : Nat → Bool) : Nat → Bool
  | 0 => b
  | i + 1 => m i

/-- `true` at the type variables of `Γ` (entries literally `*`). -/
def mask : List Tm → Nat → Bool
  | [] => fun _ => false
  | A :: Γ => bc (beq A (srt 0)) (mask Γ)

/-- The types of System F over the type variables marked by `m`: variables, arrows, `Π X : *. B`. -/
inductive TyM : (Nat → Bool) → Tm → Prop where
  | var {m : Nat → Bool} {i : Nat} : m i = true → TyM m (var i)
  | arr {m : Nat → Bool} {A B : Tm} : TyM m A → TyM (bc false m) B → TyM m (pi A B)
  | all {m : Nat → Bool} {B : Tm} : TyM (bc true m) B → TyM m (pi (srt 0) B)

theorem ty_ne_srt {m : Nat → Bool} {t : Tm} {s : Nat} (h : TyM m t) : t ≠ srt s := by
  cases h <;> exact fun e => nomatch e

theorem ty_beq {m : Nat → Bool} {t : Tm} (h : TyM m t) : beq t (srt 0) = false := by
  cases h <;> rfl

/-- `isStar t`: `t` is literally `*`. -/
def isStar : Tm → Bool
  | srt 0 => true
  | _ => false

theorem ty_isStar {m : Nat → Bool} {t : Tm} (h : TyM m t) : isStar t = false := by
  cases h <;> rfl

theorem isStar_lift (j c : Nat) : ∀ t : Tm, isStar (lift j c t) = isStar t
  | srt _ => rfl
  | var i => by by_cases h : i < c <;> simp [lift, h, isStar]
  | pi _ _ | lam _ _ | app _ _ => rfl

/-- Types are preserved by lifting. -/
theorem ty_lift {m : Nat → Bool} {a : Tm} (h : TyM m a) : ∀ (M : Nat → Bool) (c j : Nat),
    (∀ i, i < c → m i = true → M i = true) → (∀ i, c ≤ i → m i = true → M (i + j) = true) →
    TyM M (lift j c a) := by
  induction h with
  | @var m i hi =>
    intro M c j hlo hhi
    by_cases h : i < c
    · simp only [lift, h, if_true]; exact TyM.var (hlo i h hi)
    · simp only [lift, h, if_false]; exact TyM.var (hhi i (by omega) hi)
  | @arr m A B _ _ ihA ihB =>
    intro M c j hlo hhi
    refine TyM.arr (ihA M c j hlo hhi) (ihB (bc false M) (c + 1) j ?_ ?_)
    · intro i hi h
      cases i with
      | zero => exact nomatch h
      | succ i => exact hlo i (by omega) h
    · intro i hi h
      cases i with
      | zero => omega
      | succ i =>
        rw [show i + 1 + j = (i + j) + 1 by omega]
        exact hhi i (by omega) h
  | @all m B _ ihB =>
    intro M c j hlo hhi
    refine TyM.all (ihB (bc true M) (c + 1) j ?_ ?_)
    · intro i hi h
      cases i with
      | zero => rfl
      | succ i => exact hlo i (by omega) h
    · intro i hi h
      cases i with
      | zero => omega
      | succ i =>
        rw [show i + 1 + j = (i + j) + 1 by omega]
        exact hhi i (by omega) h

/-- Types are preserved by instantiation (of a type variable by a type, or of a variable that does not occur). -/
theorem ty_inst {M' : Nat → Bool} {B : Tm} (h : TyM M' B) : ∀ (m M : Nat → Bool) (j : Nat) (a : Tm),
    (∀ i, i < j → M' i = true → M i = true) → (∀ i, j < i → M' i = true → M (i - 1) = true) →
    (M' j = true → TyM m a) → (∀ i, m i = true → M (i + j) = true) → TyM M (inst j a B) := by
  induction h with
  | @var M' i hi =>
    intro m M j a hlo hhi ha hm
    by_cases h1 : i < j
    · simp only [inst, h1, if_true]; exact TyM.var (hlo i h1 hi)
    · by_cases h2 : i = j
      · subst h2; simp only [inst, Nat.lt_irrefl, ↓reduceIte]
        exact ty_lift (ha hi) M 0 i (fun _ h => absurd h (Nat.not_lt_zero _)) (fun k _ hk => hm k hk)
      · simp only [inst, h1, h2, if_false]; exact TyM.var (hhi i (by omega) hi)
  | @arr M' A B _ _ ihA ihB =>
    intro m M j a hlo hhi ha hm
    refine TyM.arr (ihA m M j a hlo hhi ha hm) (ihB m (bc false M) (j + 1) a ?_ ?_ ha ?_)
    · intro i hi h
      cases i with
      | zero => exact nomatch h
      | succ i => exact hlo i (by omega) h
    · intro i hi h
      cases i with
      | zero => omega
      | succ i =>
        cases i with
        | zero => omega
        | succ i => exact hhi (i + 1) (by omega) h
    · intro i h; rw [show i + (j + 1) = (i + j) + 1 by omega]; exact hm i h
  | @all M' B _ ihB =>
    intro m M j a hlo hhi ha hm
    refine TyM.all (ihB m (bc true M) (j + 1) a ?_ ?_ ha ?_)
    · intro i hi h
      cases i with
      | zero => rfl
      | succ i => exact hlo i (by omega) h
    · intro i hi h
      cases i with
      | zero => omega
      | succ i =>
        cases i with
        | zero => omega
        | succ i => exact hhi (i + 1) (by omega) h
    · intro i h; rw [show i + (j + 1) = (i + j) + 1 by omega]; exact hm i h

/-! ## Types are normal -/

theorem srt_par {s : Nat} {u : Tm} (h : Par (srt s) u) : u = srt s := by cases h; rfl

theorem ty_par {m : Nat → Bool} {t : Tm} (h : TyM m t) : ∀ {u : Tm}, Par t u → u = t := by
  induction h with
  | var _ => intro u hp; cases hp; rfl
  | arr _ _ ihA ihB => intro u hp; cases hp with | pi h1 h2 => rw [ihA h1, ihB h2]
  | all _ ihB => intro u hp; cases hp with | pi h1 h2 => rw [srt_par h1, ihB h2]

theorem star_fix {t : Tm} (hf : ∀ {u : Tm}, Par t u → u = t) : ∀ {w : Tm}, Star Par t w → w = t := by
  intro w h
  induction h with
  | refl => rfl
  | tail _ hp ih => subst ih; exact hf hp

/-- The shapes a type of λ2 can have: `*`, `□`, or a type. -/
def Sh (m : Nat → Bool) (X : Tm) : Prop := X = srt 0 ∨ X = srt 1 ∨ TyM m X

theorem sh_fix {m : Nat → Bool} {X : Tm} (h : Sh m X) : ∀ {u : Tm}, Par X u → u = X := by
  intro u hp
  rcases h with h | h | h
  · subst h; exact srt_par hp
  · subst h; exact srt_par hp
  · exact ty_par h hp

/-- **Convertible shapes are equal** (Church–Rosser). -/
theorem sh_conv {m m' : Nat → Bool} {X Y : Tm} (hX : Sh m X) (hY : Sh m' Y) (h : Conv X Y) : X = Y := by
  obtain ⟨w, h1, h2⟩ := conv_join h
  rw [← star_fix (sh_fix hX) h1, ← star_fix (sh_fix hY) h2]

/-! ## The truth-value model -/

/-- The truth value of a type under a valuation of its variables: `Π X : *. B` is `B[false] ∧ B[true]`, an arrow
is an implication. -/
def ev (ρ : Nat → Bool) : Tm → Bool
  | var i => ρ i
  | pi A B => if isStar A then ev (bc false ρ) B && ev (bc true ρ) B else (!ev ρ A || ev (bc false ρ) B)
  | _ => true

theorem ev_ext : ∀ (t : Tm) {ρ ρ' : Nat → Bool}, (∀ i, ρ i = ρ' i) → ev ρ t = ev ρ' t
  | srt _, _, _, _ => rfl
  | var i, _, _, h => h i
  | pi A B, ρ, ρ', h => by
    have hb : ∀ b : Bool, ∀ i, bc b ρ i = bc b ρ' i := fun b i => by cases i <;> simp only [bc, h]
    simp only [ev, ev_ext A h, ev_ext B (hb false), ev_ext B (hb true)]
  | lam _ _, _, _, _ => rfl
  | app _ _, _, _, _ => rfl

theorem ev_mask {m : Nat → Bool} {t : Tm} (h : TyM m t) :
    ∀ {ρ ρ' : Nat → Bool}, (∀ i, m i = true → ρ i = ρ' i) → ev ρ t = ev ρ' t := by
  induction h with
  | @var m i hi => intro ρ ρ' h; exact h i hi
  | @arr m A B hA _ ihA ihB =>
    intro ρ ρ' h
    have hb : ∀ i, bc false m i = true → bc false ρ i = bc false ρ' i := fun i hi => by
      cases i with
      | zero => exact nomatch hi
      | succ i => exact h i hi
    simp only [ev, ty_isStar hA, Bool.false_eq_true, ↓reduceIte, ihA h, ihB hb]
  | @all m B _ ihB =>
    intro ρ ρ' h
    have hb : ∀ (b : Bool) i, bc true m i = true → bc b ρ i = bc b ρ' i := fun b i hi => by
      cases i with
      | zero => rfl
      | succ i => exact h i hi
    simp only [ev, isStar, ihB (hb false), ihB (hb true), if_true]

theorem ev_lift : ∀ (t : Tm) (ρ ρ' : Nat → Bool) (c j : Nat),
    (∀ i, ρ' i = if i < c then ρ i else ρ (i + j)) → ev ρ (lift j c t) = ev ρ' t
  | srt _, _, _, _, _, _ => rfl
  | var i, ρ, ρ', c, j, h => by
    show ev ρ (lift j c (var i)) = ρ' i
    rw [h i]
    by_cases hi : i < c
    · simp only [lift, hi, if_true, ev]
    · simp only [lift, hi, if_false, ev]
  | pi A B, ρ, ρ', c, j, h => by
    have hb : ∀ b : Bool, ∀ i, bc b ρ' i = if i < c + 1 then bc b ρ i else bc b ρ (i + j) := fun b i => by
      cases i with
      | zero => simp only [bc, Nat.zero_lt_succ, if_true]
      | succ i =>
        rw [show i + 1 + j = (i + j) + 1 by omega]
        simp only [bc, h i, Nat.add_lt_add_iff_right]
    simp only [lift, ev, isStar_lift, ev_lift A ρ ρ' c j h, ev_lift B _ _ (c + 1) j (hb false),
      ev_lift B _ _ (c + 1) j (hb true)]
  | lam _ _, _, _, _, _, _ => rfl
  | app _ _, _, _, _, _, _ => rfl

/-- The valuation after instantiating variable `j` by a value `v`. -/
def subV (j : Nat) (ρ : Nat → Bool) (v : Bool) (i : Nat) : Bool :=
  if i < j then ρ i else if i = j then v else ρ (i - 1)

/-- **The substitution lemma of the model.** -/
theorem ev_inst {M' : Nat → Bool} {B : Tm} (h : TyM M' B) : ∀ (j : Nat) (a : Tm) (ρ : Nat → Bool),
    (M' j = true → isStar a = false) → ev ρ (inst j a B) = ev (subV j ρ (ev (fun k => ρ (k + j)) a)) B := by
  induction h with
  | @var M' i hi =>
    intro j a ρ _
    by_cases h1 : i < j
    · simp only [inst, h1, if_true, ev, subV]
    · by_cases h2 : i = j
      · subst h2; simp only [inst, Nat.lt_irrefl, ↓reduceIte, ev, subV]
        exact ev_lift a ρ _ 0 i (fun k => by simp only [Nat.not_lt_zero, if_false])
      · simp only [inst, h1, h2, if_false, ev, subV]
  | @arr M' A B hA _ ihA ihB =>
    intro j a ρ ha
    have hs : isStar (inst j a A) = false := by
      cases hA with
      | @var _ i hi =>
        by_cases h1 : i < j
        · simp only [inst, h1, if_true]; rfl
        · by_cases h2 : i = j
          · subst h2; simp only [inst, Nat.lt_irrefl, ↓reduceIte, isStar_lift]; exact ha hi
          · simp only [inst, h1, h2, if_false]; rfl
      | arr _ _ => rfl
      | all _ => rfl
    have e : ∀ i, subV (j + 1) (bc false ρ) (ev (fun k => bc false ρ (k + (j + 1))) a) i =
        bc false (subV j ρ (ev (fun k => ρ (k + j)) a)) i := fun i => by
      cases i with
      | zero => simp only [subV, Nat.zero_lt_succ, if_true, bc]
      | succ i =>
        simp only [subV, bc, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
        by_cases h1 : i < j
        · simp only [h1, if_true]
        · by_cases h2 : i = j
          · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
            exact ev_ext a (fun k => rfl)
          · have h3 : i - 1 + 1 = i := by omega
            simp only [h1, h2, if_false]
            cases i with
            | zero => omega
            | succ i => simp only [Nat.add_sub_cancel]
    simp only [inst, ev, hs, ty_isStar hA, if_false, Bool.false_eq_true, ihA j a ρ ha,
      ihB (j + 1) a (bc false ρ) ha, ev_ext B e]
  | @all M' B _ ihB =>
    intro j a ρ ha
    have e : ∀ (b : Bool) i, subV (j + 1) (bc b ρ) (ev (fun k => bc b ρ (k + (j + 1))) a) i =
        bc b (subV j ρ (ev (fun k => ρ (k + j)) a)) i := fun b i => by
      cases i with
      | zero => simp only [subV, Nat.zero_lt_succ, if_true, bc]
      | succ i =>
        simp only [subV, bc, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
        by_cases h1 : i < j
        · simp only [h1, if_true]
        · by_cases h2 : i = j
          · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
            exact ev_ext a (fun k => rfl)
          · simp only [h1, h2, if_false]
            cases i with
            | zero => omega
            | succ i => simp only [Nat.add_sub_cancel]
    simp only [inst, ev, isStar, if_true, ihB (j + 1) a (bc false ρ) ha, ihB (j + 1) a (bc true ρ) ha,
      ev_ext B (e false), ev_ext B (e true)]

/-- A valuation satisfies a context: every hypothesis that is not a type variable is true. -/
def Sat : List Tm → (Nat → Bool) → Prop
  | [], _ => True
  | A :: Γ, ρ => Sat Γ (fun i => ρ (i + 1)) ∧ (isStar A = true ∨ ev (fun i => ρ (i + 1)) A = true)

/-! ## The invariant -/

/-- The shape of a judgement of λ2: `* : □`, a type `: *`, or a term whose type is a type. -/
def Shape (m : Nat → Bool) (t T : Tm) : Prop :=
  (T = srt 1 ∧ t = srt 0) ∨ (T = srt 0 ∧ TyM m t) ∨ TyM m T

theorem shape_sh {m : Nat → Bool} {t T : Tm} (h : Shape m t T) : Sh m T := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

/-- A term of a sort is `*` (of `□`) or a type (of `*`). -/
theorem shape_sort {m : Nat → Bool} {t : Tm} {s : Nat} (h : Shape m t (srt s)) :
    (s = 1 ∧ t = srt 0) ∨ (s = 0 ∧ TyM m t) := by
  rcases h with ⟨h, e⟩ | ⟨h, e⟩ | h
  · exact Or.inl ⟨by cases h; rfl, e⟩
  · exact Or.inr ⟨by cases h; rfl, e⟩
  · exact absurd rfl (ty_ne_srt h)

theorem lift_srt (j c s : Nat) : lift j c (srt s) = srt s := rfl

/-- **The main induction**: every judgement of λ2 has a shape, and its type, when a type, is true in every
valuation that satisfies the context. -/
theorem lam2_main {Γ : List Tm} {t T : Tm} (d : Der lam2 Γ t T) :
    Shape (mask Γ) t T ∧ (TyM (mask Γ) T → ∀ ρ, Sat Γ ρ → ev ρ T = true) := by
  induction d with
  | ax h =>
    obtain ⟨rfl, rfl⟩ := lam2_ax h
    exact ⟨Or.inl ⟨rfl, rfl⟩, fun hT => absurd rfl (ty_ne_srt hT)⟩
  | @start Γ A s _ ih =>
    rcases shape_sort ih.1 with ⟨_, rfl⟩ | ⟨_, hA⟩
    · refine ⟨Or.inr (Or.inl ⟨rfl, TyM.var rfl⟩), fun hT => absurd rfl (ty_ne_srt hT)⟩
    · have hl : TyM (mask (A :: Γ)) (lift 1 0 A) :=
        ty_lift hA _ 0 1 (fun _ h => absurd h (Nat.not_lt_zero _)) (fun i _ h => h)
      refine ⟨Or.inr (Or.inr hl), fun _ ρ hs => ?_⟩
      rcases hs.2 with h | h
      · rw [ty_isStar hA] at h; exact nomatch h
      · rw [ev_lift A ρ (fun i => ρ (i + 1)) 0 1 (fun i => by simp only [Nat.not_lt_zero, if_false])]
        exact h
  | @weak Γ t T A s _ _ ih1 ih2 =>
    have hm : ∀ i, mask Γ i = true → mask (A :: Γ) (i + 1) = true := fun i h => h
    have hl : ∀ {X : Tm}, TyM (mask Γ) X → TyM (mask (A :: Γ)) (lift 1 0 X) := fun hX =>
      ty_lift hX _ 0 1 (fun _ h => absurd h (Nat.not_lt_zero _)) (fun i _ h => hm i h)
    refine ⟨?_, fun hT ρ hs => ?_⟩
    · rcases ih1.1 with ⟨rfl, rfl⟩ | ⟨rfl, ht⟩ | hT
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, hl ht⟩)
      · exact Or.inr (Or.inr (hl hT))
    · rcases ih1.1 with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | hT'
      · exact absurd rfl (ty_ne_srt hT)
      · exact absurd rfl (ty_ne_srt hT)
      · rw [ev_lift T ρ (fun i => ρ (i + 1)) 0 1 (fun i => by simp only [Nat.not_lt_zero, if_false])]
        exact ih1.2 hT' _ hs.1
  | @prod Γ A B s₁ s₂ s₃ _ _ hr ih1 ih2 =>
    obtain ⟨rfl, _, rfl⟩ := lam2_rl hr
    refine ⟨Or.inr (Or.inl ⟨rfl, ?_⟩), fun hT => absurd rfl (ty_ne_srt hT)⟩
    rcases shape_sort ih1.1 with ⟨_, rfl⟩ | ⟨_, hA⟩
    · rcases shape_sort ih2.1 with ⟨h, _⟩ | ⟨_, hB⟩
      · exact nomatch h
      · exact TyM.all hB
    · rcases shape_sort ih2.1 with ⟨h, _⟩ | ⟨_, hB⟩
      · exact nomatch h
      · have e : mask (A :: Γ) = bc false (mask Γ) := by simp only [mask, ty_beq hA]
        rw [e] at hB
        exact TyM.arr hA hB
  | @app Γ f a A B _ _ ih1 ih2 =>
    have hP : TyM (mask Γ) (pi A B) := by
      rcases ih1.1 with ⟨h, _⟩ | ⟨h, _⟩ | h
      · exact nomatch h
      · exact nomatch h
      · exact h
    have hsem := ih1.2 hP
    cases hP with
    | all hB =>
      have ha : TyM (mask Γ) a := by
        rcases shape_sort ih2.1 with ⟨h, _⟩ | ⟨_, h⟩
        · exact nomatch h
        · exact h
      have hr : TyM (mask Γ) (inst 0 a B) :=
        ty_inst hB (mask Γ) (mask Γ) 0 a (fun _ h => absurd h (Nat.not_lt_zero _))
          (fun i hi h => by cases i with | zero => omega | succ i => exact h) (fun _ => ha) (fun i h => h)
      refine ⟨Or.inr (Or.inr hr), fun _ ρ hs => ?_⟩
      rw [ev_inst hB 0 a ρ (fun _ => ty_isStar ha)]
      have h1 := hsem ρ hs
      simp only [ev, isStar, if_true, Bool.and_eq_true] at h1
      have e : ∀ i, subV 0 ρ (ev (fun k => ρ (k + 0)) a) i = bc (ev ρ a) ρ i := fun i => by
        cases i with
        | zero => simp only [subV, Nat.lt_irrefl, if_true, if_false, bc]; rfl
        | succ i => simp only [subV, Nat.not_lt_zero, Nat.succ_ne_zero, if_false, bc, Nat.add_sub_cancel]
      rw [ev_ext B e]
      cases ev ρ a
      · exact h1.1
      · exact h1.2
    | arr hA hB =>
      have hr : TyM (mask Γ) (inst 0 a B) :=
        ty_inst hB (mask Γ) (mask Γ) 0 a (fun _ h => absurd h (Nat.not_lt_zero _))
          (fun i hi h => by cases i with | zero => omega | succ i => exact h) (fun h => nomatch h) (fun i h => h)
      refine ⟨Or.inr (Or.inr hr), fun _ ρ hs => ?_⟩
      rw [ev_inst hB 0 a ρ (fun h => nomatch h)]
      have h1 := hsem ρ hs
      simp only [ev, ty_isStar hA, if_false, Bool.false_eq_true, ih2.2 hA ρ hs, Bool.not_true,
        Bool.false_or] at h1
      refine Eq.trans (ev_mask hB (fun i hi => ?_)) h1
      cases i with
      | zero => exact nomatch hi
      | succ i => simp only [subV, Nat.not_lt_zero, Nat.succ_ne_zero, if_false, bc, Nat.add_sub_cancel]
  | @abs Γ A b B s _ _ ih1 ih2 =>
    have hP : TyM (mask Γ) (pi A B) := by
      rcases shape_sort ih2.1 with ⟨_, h⟩ | ⟨_, h⟩
      · exact nomatch h
      · exact h
    refine ⟨Or.inr (Or.inr hP), fun _ ρ hs => ?_⟩
    cases hP with
    | all hB =>
      simp only [ev, isStar, if_true, Bool.and_eq_true]
      exact ⟨ih1.2 hB (bc false ρ) ⟨hs, Or.inl rfl⟩, ih1.2 hB (bc true ρ) ⟨hs, Or.inl rfl⟩⟩
    | arr hA hB =>
      have e : mask (A :: Γ) = bc false (mask Γ) := by simp only [mask, ty_beq hA]
      simp only [ev, ty_isStar hA, if_false, Bool.false_eq_true, Bool.or_eq_true, Bool.not_eq_true']
      cases hv : ev ρ A
      · exact Or.inl rfl
      · exact Or.inr (ih1.2 (e ▸ hB) (bc false ρ) ⟨hs, Or.inr hv⟩)
  | @conv Γ t A B s _ hc _ ih1 ih2 =>
    have hB : Sh (mask Γ) B := by
      rcases shape_sort ih2.1 with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have e := sh_conv (shape_sh ih1.1) hB hc
    subst e
    exact ih1

/-- `⊥ = Π P : *. P`. -/
def botT : Tm := pi (srt 0) (var 0)

/-- **System F is consistent**: no closed term has type `⊥`. -/
theorem lam2_consistent (t : Tm) : ¬ Der lam2 [] t botT := by
  intro d
  have h := (lam2_main d).2 (TyM.all (TyM.var rfl)) (fun _ => false) trivial
  exact nomatch h

end TDLean.TypeSys

