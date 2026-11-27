/-
  TDLean.TypeSys.LargeModel -- **`λP2` with `nat`, its recursor and large elimination is consistent**, by a
  realizability model in which types are sets of terms closed under conversion.

  With large elimination a type can depend on a number (`ncase A B n` is `A` at `zero` and `B m` at `succ m`), so
  the truth-value model of `LamP2.lean`, which forgets terms, no longer works. Here a type denotes a set of terms
  closed under βι-conversion, and a family of kind `nat → *` a function from terms to such sets:
  * `ip T η σ args`: the set of `T` under the valuation `η` of its constructor variables (families `Val`), the
    substitution `σ` of its variables (term arguments of types are evaluated by `sub σ 0`), applied to `args`;
    `nat` denotes the terms convertible to a numeral; `ncase A B n` denotes `⟦A⟧` if `n[σ]` converts to `zero`
    and `⟦B⟧ m` if `n[σ]` converts to `succ m`;
  * `ip_closed`: closure under conversion; `ip_eq`: invariance under convertible substitutions and arguments;
    `ip_mask`, `ip_lift`, **`ip_inst`** (the substitution lemma); `ip_par`, **`ip_conv`**: convertible
    classified types denote the same set (the ι-steps of `ncase` use `conv_zero_succ` and `succ_conv_inj`);
  * **`fundL`**: `Γ ⊢ t : T` gives `t[σ] ∈ ⟦T⟧ η σ` for every adequate `σ`; the recursor case is an induction on the
    numeral its scrutinee converts to;
  * **`lamPL_consistent`**: no closed term of `⊥ = Π P : *. P` (take the empty set for `P`).

  No strong normalisation is needed: the sets are not required to be candidates.
  Nothing here uses `Classical.choice`.
-/
import TDLean.TypeSys.LargeShape

namespace TDLean.TypeSys.PL

open Tm

set_option linter.unusedSimpArgs false

/-! ## Values -/

/-- A family: a set of terms for each list of term arguments. -/
abbrev Val := List Tm → Tm → Prop

def top : Val := fun _ _ => True

/-- Pointwise convertible argument lists. -/
inductive LC : List Tm → List Tm → Prop where
  | nil : LC [] []
  | cons {a a' : Tm} {l l' : List Tm} : Conv a a' → LC l l' → LC (a :: l) (a' :: l')

theorem LC.rfl' : ∀ l : List Tm, LC l l
  | [] => .nil
  | _ :: l => .cons (.refl _) (LC.rfl' l)

/-- A legal family: closed under conversion, and invariant under convertible arguments. -/
def VOK (g : Val) : Prop :=
  (∀ args t t', Conv t t' → g args t → g args t') ∧ (∀ args args', LC args args' → g args = g args')

theorem vok_top : VOK top := ⟨fun _ _ _ _ h => h, fun _ _ _ => rfl⟩

def pcons (g : Val) (η : Nat → Val) : Nat → Val
  | 0 => g
  | i + 1 => η i

/-- Every valuation entry is legal. -/
def CE (η : Nat → Val) : Prop := ∀ i, VOK (η i)

theorem CE.cons {g : Val} {η : Nat → Val} (hg : VOK g) (h : CE η) : CE (pcons g η)
  | 0 => hg
  | i + 1 => h i

/-! ## The interpretation -/

/-- **The set denoted by a type** (or the family denoted by a constructor, or the set of witnesses of a kind). -/
def ip : Tm → (Nat → Val) → (Nat → Tm) → Val
  | var i, η, _ => η i
  | pi A B, η, σ => fun _ t =>
      if isKind A = true then ∀ S, ip A η σ [] S → ∀ g, VOK g → ip B (pcons g η) (scons S σ) [] (app t S)
      else ∀ u, ip A η σ [] u → ip B (pcons top η) (scons u σ) [] (app t u)
  | lam _ b, η, σ => fun args => match args with
    | [] => fun _ => True
    | u :: r => ip b (pcons top η) (scons u σ) r
  | app f a, η, σ => fun args => ip f η σ (sub σ 0 a :: args)
  | nat, _, _ => fun _ t => ∃ k, Conv t (num k)
  | ncase A B n, η, σ => fun args t =>
      (Conv (sub σ 0 n) zero → ip A η σ args t) ∧ (∀ m, Conv (sub σ 0 n) (succ m) → ip B η σ (m :: args) t)
  | _, _, _ => fun _ _ => True

theorem ip_pi_k {A B : Tm} {η : Nat → Val} {σ : Nat → Tm} {args : List Tm} {t : Tm} (h : isKind A = true) :
    ip (pi A B) η σ args t ↔
      ∀ S, ip A η σ [] S → ∀ g, VOK g → ip B (pcons g η) (scons S σ) [] (app t S) := by
  show (if isKind A = true then _ else _) ↔ _
  rw [if_pos h]

theorem ip_pi_t {A B : Tm} {η : Nat → Val} {σ : Nat → Tm} {args : List Tm} {t : Tm} (h : isKind A = false) :
    ip (pi A B) η σ args t ↔ ∀ u, ip A η σ [] u → ip B (pcons top η) (scons u σ) [] (app t u) := by
  show (if isKind A = true then _ else _) ↔ _
  rw [if_neg (by rw [h]; exact Bool.false_ne_true)]

/-- **Closure under conversion.** -/
theorem ip_closed : ∀ (T : Tm) {η : Nat → Val} (σ : Nat → Tm) (args : List Tm) {t t' : Tm}, CE η →
    Conv t t' → ip T η σ args t → ip T η σ args t'
  | var i, _, _, args, _, _, hη, hc, h => (hη i).1 args _ _ hc h
  | pi A B, η, σ, args, t, t', hη, hc, h => by
    cases hk : isKind A with
    | true =>
      rw [ip_pi_k hk] at h ⊢
      exact fun S hS g hg => ip_closed B _ _ (hη.cons hg)
        (conv_map (F := fun x => app x S) (fun s => Step.appL _ s) hc) (h S hS g hg)
    | false =>
      rw [ip_pi_t hk] at h ⊢
      exact fun u hu => ip_closed B _ _ (hη.cons vok_top)
        (conv_map (F := fun x => app x u) (fun s => Step.appL _ s) hc) (h u hu)
  | lam _ b, η, σ, args, t, t', hη, hc, h => by
    cases args with
    | nil => trivial
    | cons u r => exact ip_closed b _ r (hη.cons vok_top) hc h
  | app f a, η, σ, args, t, t', hη, hc, h => ip_closed f σ _ hη hc h
  | nat, _, _, _, _, _, _, hc, h => by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, hc.symm.trans hk⟩
  | ncase A B n, η, σ, args, t, t', hη, hc, h =>
    ⟨fun hz => ip_closed A σ args hη hc (h.1 hz), fun m hm => ip_closed B σ _ hη hc (h.2 m hm)⟩
  | srt _, _, _, _, _, _, _, _, _ => trivial
  | zero, _, _, _, _, _, _, _, _ => trivial
  | succ _, _, _, _, _, _, _, _, _ => trivial
  | nrec _ _ _ _, _, _, _, _, _, _, _, _ => trivial

theorem scons_pt {σ σ' : Nat → Tm} (h : ∀ i, Conv (σ i) (σ' i)) {u u' : Tm} (hu : Conv u u') :
    ∀ i, Conv (scons u σ i) (scons u' σ' i)
  | 0 => hu
  | i + 1 => h i

/-- **Invariance under convertible substitutions and arguments.** -/
theorem ip_eq : ∀ (T : Tm) {η : Nat → Val} {σ σ' : Nat → Tm} {args args' : List Tm}, CE η →
    (∀ i, Conv (σ i) (σ' i)) → LC args args' → ip T η σ args = ip T η σ' args'
  | var i, _, _, _, _, _, hη, _, hl => (hη i).2 _ _ hl
  | pi A B, η, σ, σ', args, args', hη, hs, _ => by
    have eA : ip A η σ [] = ip A η σ' [] := ip_eq A hη hs .nil
    have eB : ∀ g S, VOK g → ip B (pcons g η) (scons S σ) [] = ip B (pcons g η) (scons S σ') [] :=
      fun g S hg => ip_eq B (hη.cons hg) (scons_pt hs (.refl S)) .nil
    funext t
    cases hk : isKind A with
    | true =>
      apply propext
      rw [ip_pi_k hk, ip_pi_k hk, eA]
      exact forall_congr' fun S => imp_congr_right fun _ => forall_congr' fun g => imp_congr_right fun hg => by
        rw [eB g S hg]
    | false =>
      apply propext
      rw [ip_pi_t hk, ip_pi_t hk, eA]
      exact forall_congr' fun u => imp_congr_right fun _ => by rw [eB top u vok_top]
  | lam _ b, η, σ, σ', args, args', hη, hs, hl => by
    cases hl with
    | nil => rfl
    | cons hu hr => exact ip_eq b (hη.cons vok_top) (scons_pt hs hu) hr
  | app f a, η, σ, σ', args, args', hη, hs, hl => ip_eq f hη hs (.cons (conv_sub_pt hs a 0) hl)
  | nat, _, _, _, _, _, _, _, _ => rfl
  | ncase A B n, η, σ, σ', args, args', hη, hs, hl => by
    have cn := conv_sub_pt hs n 0
    have eA := ip_eq A hη hs hl
    have eB : ∀ m, ip B η σ (m :: args) = ip B η σ' (m :: args') := fun m => ip_eq B hη hs (.cons (.refl m) hl)
    funext t
    apply propext
    show ((Conv (sub σ 0 n) zero → _) ∧ ∀ m, Conv (sub σ 0 n) (succ m) → _) ↔
      ((Conv (sub σ' 0 n) zero → _) ∧ ∀ m, Conv (sub σ' 0 n) (succ m) → _)
    rw [eA]
    simp only [eB]
    exact and_congr (imp_congr ⟨fun h => cn.symm.trans h, fun h => cn.trans h⟩ Iff.rfl)
      (forall_congr' fun m => imp_congr ⟨fun h => cn.symm.trans h, fun h => cn.trans h⟩ Iff.rfl)
  | srt _, _, _, _, _, _, _, _, _ => rfl
  | zero, _, _, _, _, _, _, _, _ => rfl
  | succ _, _, _, _, _, _, _, _, _ => rfl
  | nrec _ _ _ _, _, _, _, _, _, _, _, _ => rfl

theorem ip_vok (T : Tm) {η : Nat → Val} (σ : Nat → Tm) (hη : CE η) : VOK (ip T η σ) :=
  ⟨fun args _ _ hc h => ip_closed T σ args hη hc h, fun _ _ hl => ip_eq T hη (fun _ => .refl _) hl⟩

/-! ## Masking, weakening and substitution -/

theorem pcons_mask {m : Nat → Bool} {η η' : Nat → Val} (h : ∀ i, m i = true → η i = η' i)
    (g : Val) (b : Bool) : ∀ i, bc b m i = true → pcons g η i = pcons g η' i
  | 0, _ => rfl
  | i + 1, hi => h i hi

/-- The denotation of a classified expression depends only on its constructor variables. -/
theorem ip_mask {k : Bool} {m : Nat → Bool} {t : Tm} (h : CK k m t) :
    ∀ {η η' : Nat → Val}, (∀ i, m i = true → η i = η' i) → ∀ σ, ip t η σ = ip t η' σ := by
  induction h with
  | var hi => intro η η' h σ; exact h _ hi
  | all hA _ ihA ihB =>
    intro η η' h σ
    have eB : ∀ g S, ip _ (pcons g η) (scons S σ) = ip _ (pcons g η') (scons S σ) :=
      fun g S => ihB (pcons_mask h g true) _
    simp only [ip, ihA h σ, eB]
  | arr hA _ ihA ihB =>
    intro η η' h σ
    have eB : ∀ g S, ip _ (pcons g η) (scons S σ) = ip _ (pcons g η') (scons S σ) :=
      fun g S => ihB (pcons_mask h g false) _
    simp only [ip, ihA h σ, eB]
  | lam _ ih =>
    intro η η' h σ
    funext args
    cases args with
    | nil => rfl
    | cons u r => exact congrFun (ih (pcons_mask h top false) (scons u σ)) r
  | app _ ih => intro η η' h σ; funext args; exact congrFun (ih h σ) _
  | star => intro _ _ _ _; rfl
  | kpi hA _ ihA ihK =>
    intro η η' h σ
    have eK : ∀ g S, ip _ (pcons g η) (scons S σ) = ip _ (pcons g η') (scons S σ) :=
      fun g S => ihK (pcons_mask h g false) _
    simp only [ip, ihA h σ, eK]
  | nat => intro _ _ _ _; rfl
  | ncase _ _ ihA ihB => intro η η' h σ; simp only [ip, ihA h σ, ihB h σ]

/-- Delete `d` valuation entries at depth `c`. -/
def dropE (d c : Nat) (η : Nat → Val) : Nat → Val := fun i => if i < c then η i else η (i + d)

theorem dropE_pcons (d c : Nat) (g : Val) (η : Nat → Val) :
    dropE d (c + 1) (pcons g η) = pcons g (dropE d c η) := by
  funext i
  cases i with
  | zero => simp [dropE, pcons]
  | succ i =>
    by_cases h : i < c
    · have h' : i + 1 < c + 1 := Nat.succ_lt_succ h
      simp only [dropE, h, h', if_true, pcons]
    · have h' : ¬ i + 1 < c + 1 := fun e => h (Nat.lt_of_succ_lt_succ e)
      simp only [dropE, h, h', if_false, pcons, Nat.add_right_comm i 1 d]

theorem dropS_scons (d c : Nat) (u : Tm) (σ : Nat → Tm) :
    dropS d (c + 1) (scons u σ) = scons u (dropS d c σ) := by
  funext i
  cases i with
  | zero => simp [dropS, scons]
  | succ i =>
    by_cases h : i < c
    · have h' : i + 1 < c + 1 := Nat.succ_lt_succ h
      simp only [dropS, h, h', if_true, scons]
    · have h' : ¬ i + 1 < c + 1 := fun e => h (Nat.lt_of_succ_lt_succ e)
      simp only [dropS, h, h', if_false, scons, Nat.add_right_comm i 1 d]

theorem sub_lift_c (σ : Nat → Tm) (d c : Nat) (a : Tm) : sub σ 0 (lift d c a) = sub (dropS d c σ) 0 a := by
  have := sub_lift_high σ d c a 0
  simp only [Nat.add_zero] at this
  exact this

/-- **Weakening for the interpretation.** -/
theorem ip_lift (d : Nat) : ∀ (T : Tm) (c : Nat) (η : Nat → Val) (σ : Nat → Tm),
    ip (lift d c T) η σ = ip T (dropE d c η) (dropS d c σ)
  | var i, c, η, σ => by
    by_cases h : i < c
    · simp only [lift, h, if_true, ip, dropE]
    · simp only [lift, h, if_false, ip, dropE]
  | pi A B, c, η, σ => by
    have eB : ∀ g S, ip (lift d (c + 1) B) (pcons g η) (scons S σ) =
        ip B (pcons g (dropE d c η)) (scons S (dropS d c σ)) := fun g S => by
      rw [ip_lift d B (c + 1), dropE_pcons, dropS_scons]
    simp only [lift, ip, isKind_lift, ip_lift d A c η σ, eB]
  | lam _ b, c, η, σ => by
    funext args
    cases args with
    | nil => rfl
    | cons u r =>
      show ip (lift d (c + 1) b) (pcons top η) (scons u σ) r = _
      rw [ip_lift d b (c + 1), dropE_pcons, dropS_scons]
      rfl
  | app f a, c, η, σ => by
    funext args
    show ip (lift d c f) η σ (sub σ 0 (lift d c a) :: args) = _
    rw [ip_lift d f c η σ, sub_lift_c]
    rfl
  | nat, _, _, _ => rfl
  | ncase A B n, c, η, σ => by
    funext args t
    show ((Conv (sub σ 0 (lift d c n)) zero → _) ∧ _) = _
    rw [sub_lift_c]
    simp only [ip_lift d A c η σ, ip_lift d B c η σ]
    rfl
  | srt _, _, _, _ => rfl
  | zero, _, _, _ => rfl
  | succ _, _, _, _ => rfl
  | nrec _ _ _ _, _, _, _ => rfl

theorem dropE_10 (g : Val) (η : Nat → Val) : dropE 1 0 (pcons g η) = η := by
  funext i; simp [dropE, pcons]

theorem dropS_10 (u : Tm) (σ : Nat → Tm) : dropS 1 0 (scons u σ) = σ := by
  funext i; simp [dropS, scons]

theorem ip_lift1 (T : Tm) (η : Nat → Val) (σ : Nat → Tm) :
    ip (lift 1 0 T) η σ = ip T (fun i => η (i + 1)) (fun i => σ (i + 1)) := by
  rw [ip_lift]
  congr 1 <;> funext i <;> simp [dropE, dropS]

/-- Substitute the family `g` at depth `j`. -/
def subE (j : Nat) (g : Val) (η : Nat → Val) : Nat → Val :=
  fun i => if i < j then η i else if i = j then g else η (i - 1)

theorem subE_pcons (j : Nat) (P g : Val) (η : Nat → Val) :
    subE (j + 1) P (pcons g η) = pcons g (subE j P η) := by
  funext i
  cases i with
  | zero => simp [subE, pcons]
  | succ i =>
    by_cases h1 : i < j
    · have h1' : i + 1 < j + 1 := Nat.succ_lt_succ h1
      simp only [pcons, subE, h1, h1', if_true]
    · have h1' : ¬ i + 1 < j + 1 := fun e => h1 (Nat.lt_of_succ_lt_succ e)
      by_cases h2 : i = j
      · subst h2
        simp only [pcons, subE, h1, h1', if_true, if_false]
      · have h2' : ¬ i + 1 = j + 1 := fun e => h2 (Nat.succ.inj e)
        simp only [pcons, subE, h1, h1', h2, h2', if_false, Nat.add_sub_cancel]
        cases i with
        | zero => exact absurd (Nat.eq_zero_of_not_pos h1).symm h2
        | succ i => rfl

theorem insS_scons (j : Nat) (v u : Tm) (σ : Nat → Tm) :
    insS (j + 1) v (scons u σ) = scons u (insS j v σ) := by
  funext i
  cases i with
  | zero => simp [insS, scons]
  | succ i =>
    by_cases h1 : i < j
    · have h1' : i + 1 < j + 1 := Nat.succ_lt_succ h1
      simp only [scons, insS, h1, h1', if_true]
    · have h1' : ¬ i + 1 < j + 1 := fun e => h1 (Nat.lt_of_succ_lt_succ e)
      by_cases h2 : i = j
      · subst h2
        simp only [scons, insS, h1, h1', if_true, if_false]
      · have h2' : ¬ i + 1 = j + 1 := fun e => h2 (Nat.succ.inj e)
        simp only [scons, insS, h1, h1', h2, h2', if_false, Nat.add_sub_cancel]
        cases i with
        | zero => exact absurd (Nat.eq_zero_of_not_pos h1).symm h2
        | succ i => rfl

theorem sub_inst_j (σ : Nat → Tm) (j : Nat) (a x : Tm) :
    sub σ 0 (inst j a x) = sub (insS j (sub (fun i => σ (i + j)) 0 a) σ) 0 x := by
  have := sub_inst_g σ j a x 0
  simp only [Nat.add_zero] at this
  exact this

/-- **The substitution lemma of the interpretation.** -/
theorem ip_inst {k : Bool} {M' : Nat → Bool} {B : Tm} (h : CK k M' B) :
    ∀ (j : Nat) (a : Tm) (η : Nat → Val) (σ : Nat → Tm), (M' j = true → isKind a = false) →
      ip (inst j a B) η σ =
        ip B (subE j (ip a (fun i => η (i + j)) (fun i => σ (i + j))) η) (insS j (sub (fun i => σ (i + j)) 0 a) σ) := by
  induction h with
  | @var M' i hi =>
    intro j a η σ _
    by_cases h1 : i < j
    · simp only [inst, h1, if_true, ip, subE]
    · by_cases h2 : i = j
      · subst h2
        simp only [inst, Nat.lt_irrefl, ↓reduceIte, ip, subE, ip_lift]
        congr 1 <;> funext k <;> simp [dropE, dropS]
      · simp only [inst, h1, h2, if_false, ip, subE]
  | all hA _ ihA ihB =>
    intro j a η σ ha
    have eB : ∀ g S, ip (inst (j + 1) a _) (pcons g η) (scons S σ) =
        ip _ (pcons g (subE j (ip a (fun i => η (i + j)) (fun i => σ (i + j))) η))
          (scons S (insS j (sub (fun i => σ (i + j)) 0 a) σ)) :=
      fun g S => by rw [ihB (j + 1) a (pcons g η) (scons S σ) ha, ← subE_pcons, ← insS_scons]; rfl
    simp only [inst, ip, isKind_inst hA j a ha, ihA j a η σ ha, eB]
  | arr hA _ ihA ihB =>
    intro j a η σ ha
    have eB : ∀ g S, ip (inst (j + 1) a _) (pcons g η) (scons S σ) =
        ip _ (pcons g (subE j (ip a (fun i => η (i + j)) (fun i => σ (i + j))) η))
          (scons S (insS j (sub (fun i => σ (i + j)) 0 a) σ)) :=
      fun g S => by rw [ihB (j + 1) a (pcons g η) (scons S σ) ha, ← subE_pcons, ← insS_scons]; rfl
    simp only [inst, ip, isKind_inst hA j a ha, ihA j a η σ ha, eB]
  | lam _ ih =>
    intro j a η σ ha
    funext args
    cases args with
    | nil => rfl
    | cons u r =>
      show ip (inst (j + 1) a _) (pcons top η) (scons u σ) r = _
      rw [ih (j + 1) a (pcons top η) (scons u σ) ha, subE_pcons, insS_scons]
      rfl
  | app _ ih =>
    intro j a η σ ha
    funext args
    show ip (inst j a _) η σ (sub σ 0 (inst j a _) :: args) = _
    rw [ih j a η σ ha, sub_inst_j]
    rfl
  | star => intro _ _ _ _ _; rfl
  | kpi hA _ ihA ihK =>
    intro j a η σ ha
    have eK : ∀ g S, ip (inst (j + 1) a _) (pcons g η) (scons S σ) =
        ip _ (pcons g (subE j (ip a (fun i => η (i + j)) (fun i => σ (i + j))) η))
          (scons S (insS j (sub (fun i => σ (i + j)) 0 a) σ)) :=
      fun g S => by rw [ihK (j + 1) a (pcons g η) (scons S σ) ha, ← subE_pcons, ← insS_scons]; rfl
    simp only [inst, ip, isKind_inst hA j a ha, ihA j a η σ ha, eK]
  | nat => intro _ _ _ _ _; rfl
  | @ncase M' A B n _ _ ihA ihB =>
    intro j a η σ ha
    funext args t
    show ((Conv (sub σ 0 (inst j a n)) zero → _) ∧ _) = _
    rw [sub_inst_j]
    simp only [ihA j a η σ ha, ihB j a η σ ha]
    rfl

theorem subE_pcons0 (g : Val) (η : Nat → Val) : subE 0 g η = pcons g η := by
  funext i
  cases i with
  | zero => simp [subE, pcons]
  | succ i => simp [subE, pcons]

theorem insS_scons0 (v : Tm) (σ : Nat → Tm) : insS 0 v σ = scons v σ := by
  funext i
  cases i with
  | zero => simp [insS, scons]
  | succ i => simp [insS, scons]

/-- Instantiating the innermost variable. -/
theorem ip_inst0 {k : Bool} {M' : Nat → Bool} {B : Tm} (h : CK k M' B) (a : Tm) (η : Nat → Val) (σ : Nat → Tm)
    (ha : M' 0 = true → isKind a = false) : ip (inst 0 a B) η σ = ip B (pcons (ip a η σ) η) (scons (sub σ 0 a) σ) := by
  rw [ip_inst h 0 a η σ ha, subE_pcons0, insS_scons0]
  rfl

/-- Instantiating a term variable: its valuation entry is irrelevant. -/
theorem ip_inst_term {k : Bool} {m : Nat → Bool} {B : Tm} (h : CK k (bc false m) B) (a : Tm) (η : Nat → Val)
    (σ : Nat → Tm) (g : Val) : ip (inst 0 a B) η σ = ip B (pcons g η) (scons (sub σ 0 a) σ) := by
  rw [ip_inst0 h a η σ (fun h => nomatch h)]
  refine ip_mask h (fun i hi => ?_) _
  cases i with
  | zero => exact nomatch hi
  | succ i => rfl

/-! ## Conversion -/

theorem ip_par {t u : Tm} (hp : Par t u) : ∀ {k : Bool} {m : Nat → Bool}, CK k m t →
    ∀ {η : Nat → Val} (σ : Nat → Tm), CE η → ip t η σ = ip u η σ := by
  induction hp with
  | srt s => intro _ _ _ _ _ _; rfl
  | var i => intro _ _ _ _ _ _; rfl
  | pi pA _ ihA ihB =>
    intro k m h η σ hη
    cases h with
    | all hA hB =>
      have eB : ∀ g S, VOK g → ip _ (pcons g η) (scons S σ) = ip _ (pcons g η) (scons S σ) :=
        fun g S hg => ihB hB (scons S σ) (hη.cons hg)
      funext args t
      apply propext
      rw [ip_pi_k (ck_kind hA), ip_pi_k (ck_kind (ck_par pA hA)), ihA hA σ hη]
      exact forall_congr' fun S => imp_congr_right fun _ => forall_congr' fun g => imp_congr_right fun hg => by
        rw [eB g S hg]
    | arr hA hB =>
      have eB : ∀ S, ip _ (pcons top η) (scons S σ) = ip _ (pcons top η) (scons S σ) :=
        fun S => ihB hB (scons S σ) (hη.cons vok_top)
      funext args t
      apply propext
      rw [ip_pi_t (ck_kind hA), ip_pi_t (ck_kind (ck_par pA hA)), ihA hA σ hη]
      exact forall_congr' fun u => imp_congr_right fun _ => by rw [eB u]
    | kpi hA hB =>
      have eB : ∀ S, ip _ (pcons top η) (scons S σ) = ip _ (pcons top η) (scons S σ) :=
        fun S => ihB hB (scons S σ) (hη.cons vok_top)
      funext args t
      apply propext
      rw [ip_pi_t (ck_kind hA), ip_pi_t (ck_kind (ck_par pA hA)), ihA hA σ hη]
      exact forall_congr' fun u => imp_congr_right fun _ => by rw [eB u]
  | lam _ _ _ ihb =>
    intro k m h η σ hη
    cases h with
    | lam hb =>
      funext args
      cases args with
      | nil => rfl
      | cons u r => exact congrFun (ihb hb (scons u σ) (hη.cons vok_top)) r
  | app _ pa ihf _ =>
    intro k m h η σ hη
    cases h with
    | app hf =>
      funext args
      show ip _ η σ (sub σ 0 _ :: args) = ip _ η σ (sub σ 0 _ :: args)
      rw [ihf hf σ hη]
      exact ip_eq _ hη (fun _ => .refl _) (.cons (conv_sub (par_conv pa) σ 0) (LC.rfl' args))
  | @beta A b b' a a' pb pa ihb _ =>
    intro k m h η σ hη
    cases h with
    | app hl =>
      cases hl with
      | lam hb =>
        funext args
        show ip b (pcons top η) (scons (sub σ 0 a) σ) args = _
        rw [ihb hb (scons (sub σ 0 a) σ) (hη.cons vok_top), ip_inst_term (ck_par pb hb) a' η σ top]
        exact ip_eq _ (hη.cons vok_top) (scons_pt (fun _ => .refl _) (conv_sub (par_conv pa) σ 0)) (LC.rfl' args)
  | nat => intro _ _ _ _ _ _; rfl
  | zero => intro _ _ h; cases h
  | succ _ _ => intro _ _ h; cases h
  | nrec _ _ _ _ _ _ _ _ => intro _ _ h; cases h
  | iz _ _ _ _ => intro _ _ h; cases h
  | is _ _ _ _ _ _ _ _ => intro _ _ h; cases h
  | ncase _ _ pn ihA ihB _ =>
    intro k m h η σ hη
    cases h with
    | ncase hA hB =>
      have cn := conv_sub (par_conv pn) σ 0
      funext args t
      apply propext
      show ((Conv (sub σ 0 _) zero → _) ∧ ∀ m, Conv (sub σ 0 _) (succ m) → _) ↔
        ((Conv (sub σ 0 _) zero → _) ∧ ∀ m, Conv (sub σ 0 _) (succ m) → _)
      rw [ihA hA σ hη, ihB hB σ hη]
      exact and_congr (imp_congr ⟨fun h => cn.symm.trans h, fun h => cn.trans h⟩ Iff.rfl)
        (forall_congr' fun m => imp_congr ⟨fun h => cn.symm.trans h, fun h => cn.trans h⟩ Iff.rfl)
  | cz _ _ ih =>
    intro k m h η σ hη
    cases h with
    | ncase hA _ =>
      funext args t
      apply propext
      show ((Conv zero zero → _) ∧ ∀ m, Conv zero (succ m) → _) ↔ _
      rw [← ih hA σ hη]
      exact ⟨fun h => h.1 (.refl _), fun h => ⟨fun _ => h, fun m hm => (conv_zero_succ hm).elim⟩⟩
  | @cs A B B' n n' _ pn ihB _ =>
    intro k m h η σ hη
    cases h with
    | ncase _ hB =>
      have cn := conv_sub (par_conv pn) σ 0
      funext args t
      apply propext
      show ((Conv (succ (sub σ 0 n)) zero → _) ∧ ∀ m, Conv (succ (sub σ 0 n)) (succ m) → _) ↔
        ip B' η σ (sub σ 0 n' :: args) t
      rw [← ihB hB σ hη]
      constructor
      · intro h
        have := h.2 _ (.refl _)
        rwa [ip_eq B hη (fun _ => .refl _) (.cons cn (LC.rfl' args))] at this
      · intro h
        refine ⟨fun hz => (conv_zero_succ hz.symm).elim, fun m' hm => ?_⟩
        rwa [ip_eq B hη (fun _ => .refl _) (.cons ((succ_conv_inj hm).symm.trans cn) (LC.rfl' args))]

theorem ip_star {t u : Tm} (hp : Star Par t u) {k : Bool} {m : Nat → Bool} (h : CK k m t) {η : Nat → Val}
    (σ : Nat → Tm) (hη : CE η) : ip t η σ = ip u η σ := by
  induction hp with
  | refl => rfl
  | tail p1 p ih => exact ih.trans (ip_par p (ck_star p1 h) σ hη)

/-- **Convertible classified expressions denote the same.** -/
theorem ip_conv {k k' : Bool} {m : Nat → Bool} {X Y : Tm} (hX : CK k m X) (hY : CK k' m Y) (h : Conv X Y)
    {η : Nat → Val} (σ : Nat → Tm) (hη : CE η) : ip X η σ = ip Y η σ := by
  obtain ⟨w, h1, h2⟩ := conv_join h
  exact (ip_star h1 hX σ hη).trans (ip_star h2 hY σ hη).symm

/-! ## The fundamental theorem -/

/-- An adequate substitution: each entry lies in the set of its type (or kind). -/
def Adeq : List Tm → (Nat → Val) → (Nat → Tm) → Prop
  | [], _, _ => True
  | A :: Γ, η, σ => Adeq Γ (fun i => η (i + 1)) (fun i => σ (i + 1)) ∧
      ip A (fun i => η (i + 1)) (fun i => σ (i + 1)) [] (σ 0)

/-- The recursor on a numeral lies in the family of its motive. -/
theorem rec_num {P : Tm} {η : Nat → Val} {σ : Nat → Tm} (hη : CE η) {sP a f : Tm}
    (ha : ip P η σ [zero] a)
    (hf : ∀ u, (∃ k, Conv u (num k)) → ∀ v, ip P η σ [u] v → ip P η σ [succ u] (app (app f u) v)) :
    ∀ k, ip P η σ [num k] (nrec sP a f (num k))
  | 0 => ip_closed P σ _ hη (Conv.symm (.step (Step.iz _ _ _))) ha
  | k + 1 => ip_closed P σ _ hη (Conv.symm (.step (Step.is _ _ _ _)))
      (hf (num k) ⟨k, .refl _⟩ _ (rec_num hη ha hf k))

/-- **The fundamental theorem of the model.** -/
theorem fundL {Γ : List Tm} {t T : Tm} (d : Der lamPL Γ t T) :
    ∀ (η : Nat → Val) (σ : Nat → Tm), CE η → Adeq Γ η σ → ip T η σ [] (sub σ 0 t) := by
  induction d with
  | ax _ => intro _ _ _ _; trivial
  | @start Γ A s _ _ =>
    intro η σ _ hσ
    rw [sub_var0, ip_lift1]
    exact hσ.2
  | @weak Γ t0 T0 C s _ _ ih1 _ =>
    intro η σ hη hσ
    rw [sub_lift0, ip_lift1]
    exact ih1 _ _ (fun i => hη (i + 1)) hσ.1
  | prod _ _ _ _ _ => intro _ _ _ _; trivial
  | @abs Γ A b B s _ _ ih1 _ =>
    intro η σ hη hσ
    show ip (pi A B) η σ [] (lam (sub σ 0 A) (sub σ (0 + 1) b))
    cases hk : isKind A with
    | true =>
      rw [ip_pi_k hk]
      intro S hS g hg
      have h1 := ih1 (pcons g η) (scons S σ) (hη.cons hg) ⟨hσ, hS⟩
      refine ip_closed B _ _ (hη.cons hg) (Conv.symm ?_) h1
      rw [← sub_inst σ S 0 b]
      exact .step (Step.beta _ _ _)
    | false =>
      rw [ip_pi_t hk]
      intro u hu
      have h1 := ih1 (pcons top η) (scons u σ) (hη.cons vok_top) ⟨hσ, hu⟩
      refine ip_closed B _ _ (hη.cons vok_top) (Conv.symm ?_) h1
      rw [← sub_inst σ u 0 b]
      exact .step (Step.beta _ _ _)
  | @app Γ f a A B hf ha ih1 ih2 =>
    intro η σ hη hσ
    have IF := ih1 η σ hη hσ
    have IA := ih2 η σ hη hσ
    show ip (inst 0 a B) η σ [] (app (sub σ 0 f) (sub σ 0 a))
    rcases lamPL_shape hf with ⟨h, _⟩ | ⟨hP, _⟩ | hP
    · exact nomatch h
    · cases hP with
      | kpi hA hK =>
        rw [ip_pi_t (ck_kind hA)] at IF
        rw [ip_inst_term hK a η σ top]
        exact IF _ IA
    · cases hP with
      | all hA hB =>
        rw [ip_pi_k (ck_kind hA)] at IF
        have hak := ck_kind (shapeP_kind (lamPL_shape ha) hA)
        rw [ip_inst0 hB a η σ (fun _ => hak)]
        exact IF _ IA _ (ip_vok a σ hη)
      | arr hA hB =>
        rw [ip_pi_t (ck_kind hA)] at IF
        rw [ip_inst_term hB a η σ top]
        exact IF _ IA
  | @conv Γ t A B s ht hc hB ih1 _ =>
    intro η σ hη hσ
    obtain ⟨kB, hB'⟩ := ck_sort (lamPL_shape hB)
    rcases lamPL_shape ht with ⟨rfl, _⟩ | ⟨hA, _⟩ | hA
    · exact (srt1_conv hB' hc).elim
    · rw [← ip_conv hA hB' hc σ hη]; exact ih1 η σ hη hσ
    · rw [← ip_conv hA hB' hc σ hη]; exact ih1 η σ hη hσ
  | nat => intro _ _ _ _; trivial
  | zero => intro _ _ _ _; exact ⟨0, .refl _⟩
  | succ _ ih =>
    intro η σ hη hσ
    obtain ⟨k, hk⟩ := ih η σ hη hσ
    exact ⟨k + 1, conv_map (F := succ) (fun s => Step.succ s) hk⟩
  | @nrec Γ P a f n _ _ _ _ _ iha ihf ihn =>
    intro η σ hη hσ
    show ip P η σ [sub σ 0 n] (nrec (sub σ 0 P) (sub σ 0 a) (sub σ 0 f) (sub σ 0 n))
    have hA0 : ip P η σ [zero] (sub σ 0 a) := iha η σ hη hσ
    have hF := ihf η σ hη hσ
    have hstep : ∀ u, (∃ k, Conv u (num k)) → ∀ v, ip P η σ [u] v →
        ip P η σ [succ u] (app (app (sub σ 0 f) u) v) := by
      intro u hu v hv
      simp only [stepT] at hF
      rw [ip_pi_t rfl] at hF
      have h2 := hF u hu
      rw [ip_pi_t rfl] at h2
      have e1 : ip (app (lift 1 0 P) (var 0)) (pcons top η) (scons u σ) [] = ip P η σ [u] := by
        show ip (lift 1 0 P) (pcons top η) (scons u σ) [sub (scons u σ) 0 (var 0)] = _
        rw [sub_var0, ip_lift, dropE_10, dropS_10]
        rfl
      have e2 : ip (app (lift 2 0 P) (succ (var 1))) (pcons top (pcons top η)) (scons v (scons u σ)) [] =
          ip P η σ [succ u] := by
        show ip (lift 2 0 P) _ _ [succ (sub (scons v (scons u σ)) 0 (var 1))] = _
        have ed : dropE 2 0 (pcons top (pcons top η)) = η := by funext i; simp [dropE, pcons]
        have es : dropS 2 0 (scons v (scons u σ)) = σ := by funext i; simp [dropS, scons]
        rw [ip_lift, ed, es]
        simp [sub, scons, lift_zero]
      have h3 := h2 v (by rw [e1]; exact hv)
      rw [e2] at h3
      exact h3
    obtain ⟨k, hk⟩ := ihn η σ hη hσ
    have hrec := rec_num (sP := sub σ 0 P) hη hA0 hstep k
    rw [ip_eq P hη (fun _ => .refl _) (.cons hk .nil)]
    exact ip_closed P σ _ hη
      (Conv.symm (conv_map (F := fun x => nrec (sub σ 0 P) (sub σ 0 a) (sub σ 0 f) x)
        (fun s => Step.recN _ _ _ s) hk)) hrec
  | ncase _ _ _ _ _ _ => intro _ _ _ _; trivial

/-! ## Consistency -/

/-- `⊥ = Π P : *. P`. -/
def botT : Tm := pi (srt 0) (var 0)

/-- **`λP2` with `nat`, its recursor and large elimination is consistent.** -/
theorem lamPL_consistent (t : Tm) : ¬ Der lamPL [] t botT := by
  intro d
  have h := fundL d (fun _ => top) var (fun _ => vok_top) trivial
  unfold botT at h
  rw [ip_pi_k rfl] at h
  exact h (srt 0) trivial (fun _ _ => False) ⟨fun _ _ _ _ h => h, fun _ _ _ => rfl⟩

end TDLean.TypeSys.PL
