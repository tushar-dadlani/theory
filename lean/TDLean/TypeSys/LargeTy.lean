/-
  TDLean.TypeSys.LargeTy -- **typing with `nat`, its recursor and large elimination (`ncase`)**, and a checker
  proved sound.

  `Der sp Γ t T`: the rules of `NatTy.lean` for the terms of `LargeSyn.lean`, with βι-conversion: those of
  `Pts.lean`, `⊢ nat : *`, `⊢ zero : nat`, `succ n : nat` for `n : nat`, and the dependent recursor
  ```
  Γ ⊢ P : nat → *    Γ ⊢ a : P zero    Γ ⊢ f : Π m : nat. P m → P (succ m)    Γ ⊢ n : nat
  ──────────────────────────────────────────────────────────────────────────────────────────
  Γ ⊢ nrec P a f n : P n
  ```
  (`*` is the sort `0`; the motive ranges over families `nat → *`, a small elimination), and one more, a
  type-level case analysis on numbers (a large elimination: the result is a type, chosen by a number)
  ```
  Γ ⊢ A : *    Γ ⊢ B : nat → *    Γ ⊢ n : nat
  ────────────────────────────────────────────
  Γ ⊢ ncase A B n : *
  ```
  computing by `ncase A B zero → A` and `ncase A B (succ n) → B n`.

  * `infer`: type inference with fuel and a bounded βι-normaliser; **`infer_sound`**, **`checks_sound`**: a
    kernel-evaluated check gives a derivation;
  * `lamPL`: `λP2` (axiom `* : □`; rules `(*, *)`, `(□, *)`, `(*, □)`) with this `nat` and `ncase`.
-/
import TDLean.TypeSys.LargeSyn

namespace TDLean.TypeSys.PL

open Tm

namespace Tm

/-- Boolean equality of terms. -/
def beq : Tm → Tm → Bool
  | srt s, srt s' => s == s'
  | var i, var i' => i == i'
  | pi A B, pi A' B' => beq A A' && beq B B'
  | lam A b, lam A' b' => beq A A' && beq b b'
  | app f a, app f' a' => beq f f' && beq a a'
  | nat, nat => true
  | zero, zero => true
  | succ n, succ n' => beq n n'
  | nrec P a f n, nrec P' a' f' n' => beq P P' && beq a a' && beq f f' && beq n n'
  | ncase A B n, ncase A' B' n' => beq A A' && beq B B' && beq n n'
  | _, _ => false

theorem beq_sound : ∀ {t u : Tm}, beq t u = true → t = u := by
  intro t
  induction t with
  | srt s => intro u h; cases u <;> simp_all [beq]
  | var i => intro u h; cases u <;> simp_all [beq]
  | pi A B ih1 ih2 => intro u h; cases u <;> simp only [beq, Bool.and_eq_true, reduceCtorEq, pi.injEq] at h ⊢
                      <;> exact ⟨ih1 h.1, ih2 h.2⟩
  | lam A B ih1 ih2 => intro u h; cases u <;> simp only [beq, Bool.and_eq_true, reduceCtorEq, lam.injEq] at h ⊢
                       <;> exact ⟨ih1 h.1, ih2 h.2⟩
  | app f a ih1 ih2 => intro u h; cases u <;> simp only [beq, Bool.and_eq_true, reduceCtorEq, app.injEq] at h ⊢
                       <;> exact ⟨ih1 h.1, ih2 h.2⟩
  | nat => intro u h; cases u <;> simp_all [beq]
  | zero => intro u h; cases u <;> simp_all [beq]
  | succ n ih => intro u h; cases u <;> simp only [beq, reduceCtorEq, succ.injEq] at h ⊢; exact ih h
  | nrec P a f n ih1 ih2 ih3 ih4 =>
    intro u h; cases u <;> simp only [beq, Bool.and_eq_true, reduceCtorEq, nrec.injEq] at h ⊢
    exact ⟨ih1 h.1.1.1, ih2 h.1.1.2, ih3 h.1.2, ih4 h.2⟩
  | ncase A B n ih1 ih2 ih3 =>
    intro u h; cases u <;> simp only [beq, Bool.and_eq_true, reduceCtorEq, ncase.injEq] at h ⊢
    exact ⟨ih1 h.1.1, ih2 h.1.2, ih3 h.2⟩

end Tm

/-! ## Typing -/

/-- A functional PTS: the axiom `s : ax s` and the rule `(s₁, s₂, rl s₁ s₂)`, where defined. -/
structure Spec where
  ax : Nat → Option Nat
  rl : Nat → Nat → Option Nat

/-- The type of the step of `nrec P`: `Π m : nat. P m → P (succ m)`. -/
def stepT (P : Tm) : Tm := pi nat (pi (app (lift 1 0 P) (var 0)) (app (lift 2 0 P) (succ (var 1))))

/-- The typing judgement `Γ ⊢ t : T`, with `nat`, its recursor and `ncase`. -/
inductive Der (sp : Spec) : List Tm → Tm → Tm → Prop where
  | ax {s₁ s₂ : Nat} : sp.ax s₁ = some s₂ → Der sp [] (srt s₁) (srt s₂)
  | start {Γ : List Tm} {A : Tm} {s : Nat} : Der sp Γ A (srt s) → Der sp (A :: Γ) (var 0) (lift 1 0 A)
  | weak {Γ : List Tm} {t T A : Tm} {s : Nat} :
      Der sp Γ t T → Der sp Γ A (srt s) → Der sp (A :: Γ) (lift 1 0 t) (lift 1 0 T)
  | prod {Γ : List Tm} {A B : Tm} {s₁ s₂ s₃ : Nat} :
      Der sp Γ A (srt s₁) → Der sp (A :: Γ) B (srt s₂) → sp.rl s₁ s₂ = some s₃ → Der sp Γ (pi A B) (srt s₃)
  | app {Γ : List Tm} {f a A B : Tm} : Der sp Γ f (pi A B) → Der sp Γ a A → Der sp Γ (app f a) (inst 0 a B)
  | abs {Γ : List Tm} {A b B : Tm} {s : Nat} :
      Der sp (A :: Γ) b B → Der sp Γ (pi A B) (srt s) → Der sp Γ (lam A b) (pi A B)
  | conv {Γ : List Tm} {t A B : Tm} {s : Nat} : Der sp Γ t A → Conv A B → Der sp Γ B (srt s) → Der sp Γ t B
  | nat : Der sp [] nat (srt 0)
  | zero : Der sp [] zero nat
  | succ {Γ : List Tm} {n : Tm} : Der sp Γ n nat → Der sp Γ (succ n) nat
  | nrec {Γ : List Tm} {P a f n : Tm} : Der sp Γ P (pi nat (srt 0)) → Der sp Γ a (app P zero) →
      Der sp Γ f (stepT P) → Der sp Γ n nat → Der sp Γ (nrec P a f n) (app P n)
  | ncase {Γ : List Tm} {A B n : Tm} : Der sp Γ A (srt 0) → Der sp Γ B (pi nat (srt 0)) → Der sp Γ n nat →
      Der sp Γ (ncase A B n) (srt 0)

/-- A legal context: every entry is a type in the context below it. -/
inductive Valid (sp : Spec) : List Tm → Prop where
  | nil : Valid sp []
  | cons {Γ : List Tm} {A : Tm} {s : Nat} : Valid sp Γ → Der sp Γ A (srt s) → Valid sp (A :: Γ)

/-- A closed judgement holds in every legal context. -/
theorem closed_ok {sp : Spec} {t T : Tm} (ht : lift 1 0 t = t) (hT : lift 1 0 T = T) (d : Der sp [] t T) :
    ∀ {Γ : List Tm}, Valid sp Γ → Der sp Γ t T
  | _, .nil => d
  | _, .cons hv hA => by
    have := Der.weak (closed_ok ht hT d hv) hA
    rw [ht, hT] at this; exact this

theorem sort_ok {sp : Spec} {s₁ s₂ : Nat} (h : sp.ax s₁ = some s₂) {Γ : List Tm} (hv : Valid sp Γ) :
    Der sp Γ (srt s₁) (srt s₂) := closed_ok rfl rfl (Der.ax h) hv

theorem nat_ok {sp : Spec} {Γ : List Tm} (hv : Valid sp Γ) : Der sp Γ nat (srt 0) := closed_ok rfl rfl Der.nat hv

theorem zero_ok {sp : Spec} {Γ : List Tm} (hv : Valid sp Γ) : Der sp Γ zero nat := closed_ok rfl rfl Der.zero hv

/-- The `i`-th entry of a context. -/
def nth : List Tm → Nat → Option Tm
  | [], _ => none
  | A :: _, 0 => some A
  | _ :: Γ, i + 1 => nth Γ i

theorem var_ok {sp : Spec} : ∀ {Γ : List Tm} {i : Nat} {A : Tm}, Valid sp Γ → nth Γ i = some A →
    Der sp Γ (var i) (lift (i + 1) 0 A)
  | [], _, _, _, h => nomatch h
  | B :: Γ, 0, A, .cons _ hB, h => by
    simp only [nth, Option.some.injEq] at h; subst h; exact Der.start hB
  | B :: Γ, i + 1, A, .cons hv hB, h => by
    have d := Der.weak (var_ok hv h) hB
    have e1 : lift 1 0 (var i) = var (i + 1) := by simp only [lift, Nat.not_lt_zero, if_false]
    rw [e1, lift_lift, Nat.add_comm 1 (i + 1)] at d
    exact d

/-! ## A normaliser -/

/-- One step at an application, given the steps of its parts. -/
def appStep (f a : Tm) (of oa : Option Tm) : Option Tm :=
  match f with
  | lam _ b => some (inst 0 a b)
  | _ => match of with
    | some f' => some (app f' a)
    | none => match oa with
      | some a' => some (app f a')
      | none => none

/-- One step at a recursor, given the steps of its parts. -/
def recStep (P a f n : Tm) (oP oa of on : Option Tm) : Option Tm :=
  match n with
  | zero => some a
  | succ m => some (app (app f m) (nrec P a f m))
  | _ => match oP with
    | some P' => some (nrec P' a f n)
    | none => match oa with
      | some a' => some (nrec P a' f n)
      | none => match of with
        | some f' => some (nrec P a f' n)
        | none => match on with
          | some n' => some (nrec P a f n')
          | none => none

/-- One step at a case analysis, given the steps of its parts. -/
def caseStep (A B n : Tm) (oA oB on : Option Tm) : Option Tm :=
  match n with
  | zero => some A
  | succ m => some (app B m)
  | _ => match oA with
    | some A' => some (ncase A' B n)
    | none => match oB with
      | some B' => some (ncase A B' n)
      | none => match on with
        | some n' => some (ncase A B n')
        | none => none

/-- One leftmost-outermost step, if there is a redex. -/
def step? : Tm → Option Tm
  | app f a => appStep f a (step? f) (step? a)
  | nrec P a f n => recStep P a f n (step? P) (step? a) (step? f) (step? n)
  | ncase A B n => caseStep A B n (step? A) (step? B) (step? n)
  | pi A B => match step? A with
    | some A' => some (pi A' B)
    | none => match step? B with
      | some B' => some (pi A B')
      | none => none
  | lam A b => match step? A with
    | some A' => some (lam A' b)
    | none => match step? b with
      | some b' => some (lam A b')
      | none => none
  | succ n => match step? n with
    | some n' => some (succ n')
    | none => none
  | _ => none

theorem appStep_sound {f a u : Tm} {of oa : Option Tm} (hf : ∀ {v}, of = some v → Step f v)
    (ha : ∀ {v}, oa = some v → Step a v) (h : appStep f a of oa = some u) : Step (app f a) u := by
  unfold appStep at h
  split at h
  · cases h; exact Step.beta _ _ _
  · split at h
    · cases h; exact Step.appL _ (hf rfl)
    · split at h
      · cases h; exact Step.appR _ (ha rfl)
      · exact nomatch h

theorem recStep_sound {P a f n u : Tm} {oP oa of on : Option Tm} (hP : ∀ {v}, oP = some v → Step P v)
    (ha : ∀ {v}, oa = some v → Step a v) (hf : ∀ {v}, of = some v → Step f v)
    (hn : ∀ {v}, on = some v → Step n v) (h : recStep P a f n oP oa of on = some u) : Step (nrec P a f n) u := by
  unfold recStep at h
  split at h
  · cases h; exact Step.iz _ _ _
  · cases h; exact Step.is _ _ _ _
  · split at h
    · cases h; exact Step.recP _ _ _ (hP rfl)
    · split at h
      · cases h; exact Step.recA _ _ _ (ha rfl)
      · split at h
        · cases h; exact Step.recF _ _ _ (hf rfl)
        · split at h
          · cases h; exact Step.recN _ _ _ (hn rfl)
          · exact nomatch h

theorem caseStep_sound {A B n u : Tm} {oA oB on : Option Tm} (hA : ∀ {v}, oA = some v → Step A v)
    (hB : ∀ {v}, oB = some v → Step B v) (hn : ∀ {v}, on = some v → Step n v)
    (h : caseStep A B n oA oB on = some u) : Step (ncase A B n) u := by
  unfold caseStep at h
  split at h
  · cases h; exact Step.cz _ _
  · cases h; exact Step.cs _ _ _
  · split at h
    · cases h; exact Step.caseA _ _ (hA rfl)
    · split at h
      · cases h; exact Step.caseB _ _ (hB rfl)
      · split at h
        · cases h; exact Step.caseN _ _ (hn rfl)
        · exact nomatch h

theorem step?_sound : ∀ {t u : Tm}, step? t = some u → Step t u
  | app f a, u, h => appStep_sound (fun h => step?_sound h) (fun h => step?_sound h) h
  | nrec P a f n, u, h =>
    recStep_sound (fun h => step?_sound h) (fun h => step?_sound h) (fun h => step?_sound h)
      (fun h => step?_sound h) h
  | ncase A B n, u, h =>
    caseStep_sound (fun h => step?_sound h) (fun h => step?_sound h) (fun h => step?_sound h) h
  | pi A B, u, h => by
    simp only [step?] at h
    cases hA : step? A with
    | some A' => rw [hA] at h; simp only [Option.some.injEq] at h; subst h; exact Step.piL _ (step?_sound hA)
    | none =>
      rw [hA] at h
      cases hB : step? B with
      | none => rw [hB] at h; exact nomatch h
      | some B' => rw [hB] at h; simp only [Option.some.injEq] at h; subst h; exact Step.piR _ (step?_sound hB)
  | lam A b, u, h => by
    simp only [step?] at h
    cases hA : step? A with
    | some A' => rw [hA] at h; simp only [Option.some.injEq] at h; subst h; exact Step.lamL _ (step?_sound hA)
    | none =>
      rw [hA] at h
      cases hb : step? b with
      | none => rw [hb] at h; exact nomatch h
      | some b' => rw [hb] at h; simp only [Option.some.injEq] at h; subst h; exact Step.lamR _ (step?_sound hb)
  | succ n, u, h => by
    simp only [step?] at h
    cases hn : step? n with
    | none => rw [hn] at h; exact nomatch h
    | some n' => rw [hn] at h; simp only [Option.some.injEq] at h; subst h; exact Step.succ (step?_sound hn)
  | srt _, _, h => nomatch h
  | var _, _, h => nomatch h
  | nat, _, h => nomatch h
  | zero, _, h => nomatch h

/-- At most `n` leftmost-outermost steps. -/
def nf : Nat → Tm → Tm
  | 0, t => t
  | n + 1, t => match step? t with
    | some t' => nf n t'
    | none => t

theorem nf_conv : ∀ (n : Nat) (t : Tm), Conv t (nf n t)
  | 0, t => Conv.refl t
  | n + 1, t => by
    unfold nf
    cases h : step? t with
    | none => exact Conv.refl t
    | some t' => exact Conv.trans (Conv.step (step?_sound h)) (nf_conv n t')

/-- Two terms with the same `n`-step reduct are convertible. -/
theorem conv_of_nf {n : Nat} {t u : Tm} (h : beq (nf n t) (nf n u) = true) : Conv t u := by
  have e := beq_sound h
  exact Conv.trans (nf_conv n t) (e ▸ Conv.symm (nf_conv n u))

/-! ## A checker -/

/-- `T` as a sort: literally, or after `n` steps when that sort has a type (so the conversion rule applies). -/
def getSort (sp : Spec) (n : Nat) (T : Tm) : Option Nat :=
  match T with
  | srt s => some s
  | _ => match nf n T with
    | srt s => match sp.ax s with
      | some _ => some s
      | none => none
    | _ => none

/-- `T` as a product after `n` steps. -/
def getPi (n : Nat) (T : Tm) : Option (Tm × Tm) :=
  match nf n T with
  | pi A B => some (A, B)
  | _ => none

/-- `t : T` checked with the inference function `inf`: the inferred type converts to `T`, which has a sort. -/
def chkWith (sp : Spec) (n : Nat) (inf : List Tm → Tm → Option Tm) (Γ : List Tm) (t T : Tm) : Bool :=
  match inf Γ t with
  | none => false
  | some T' => match inf Γ T with
    | none => false
    | some TT => match getSort sp n TT with
      | none => false
      | some _ => beq (nf n T') (nf n T)

/-- Type inference with fuel `k` and `n` reduction steps per conversion test. -/
def infer (sp : Spec) (n : Nat) : Nat → List Tm → Tm → Option Tm
  | 0, _, _ => none
  | _ + 1, _, srt s => match sp.ax s with
    | some s' => some (srt s')
    | none => none
  | _ + 1, Γ, var i => match nth Γ i with
    | some A => some (lift (i + 1) 0 A)
    | none => none
  | k + 1, Γ, pi A B =>
    match infer sp n k Γ A with
    | none => none
    | some TA => match getSort sp n TA with
      | none => none
      | some s₁ => match infer sp n k (A :: Γ) B with
        | none => none
        | some TB => match getSort sp n TB with
          | none => none
          | some s₂ => match sp.rl s₁ s₂ with
            | none => none
            | some s₃ => some (srt s₃)
  | k + 1, Γ, lam A b =>
    match infer sp n k Γ A with
    | none => none
    | some TA => match getSort sp n TA with
      | none => none
      | some _ => match infer sp n k (A :: Γ) b with
        | none => none
        | some B => match infer sp n k Γ (pi A B) with
          | none => none
          | some TP => match getSort sp n TP with
            | none => none
            | some _ => some (pi A B)
  | k + 1, Γ, app f a =>
    match infer sp n k Γ f with
    | none => none
    | some F => match getPi n F with
      | none => none
      | some (A, B) => match chkWith sp n (infer sp n k) Γ a A with
        | false => none
        | true => match infer sp n k Γ (pi A B) with
          | none => none
          | some TP => match getSort sp n TP with
            | none => none
            | some _ => some (inst 0 a B)
  | _ + 1, _, nat => some (srt 0)
  | _ + 1, _, zero => some nat
  | k + 1, Γ, succ m => match chkWith sp n (infer sp n k) Γ m nat with
    | false => none
    | true => some nat
  | k + 1, Γ, nrec P a f m =>
    match chkWith sp n (infer sp n k) Γ P (pi nat (srt 0)) && chkWith sp n (infer sp n k) Γ a (app P zero) &&
      chkWith sp n (infer sp n k) Γ f (stepT P) && chkWith sp n (infer sp n k) Γ m nat with
    | false => none
    | true => some (app P m)
  | k + 1, Γ, ncase A B m =>
    match chkWith sp n (infer sp n k) Γ A (srt 0) && chkWith sp n (infer sp n k) Γ B (pi nat (srt 0)) &&
      chkWith sp n (infer sp n k) Γ m nat with
    | false => none
    | true => some (srt 0)

theorem getSort_ok {sp : Spec} {n : Nat} {Γ : List Tm} {t T : Tm} {s : Nat} (hv : Valid sp Γ)
    (d : Der sp Γ t T) (h : getSort sp n T = some s) : Der sp Γ t (srt s) := by
  unfold getSort at h
  split at h
  · cases h; exact d
  · revert h
    generalize hT : nf n T = N
    intro h
    split at h
    · split at h
      · cases h
        rename_i s' heq _ _ hax
        exact Der.conv d (hT ▸ nf_conv n _) (sort_ok hax hv)
      · exact nomatch h
    · exact nomatch h

theorem getPi_ok {sp : Spec} {n : Nat} {Γ : List Tm} {t T A B : Tm} {s : Nat}
    (d : Der sp Γ t T) (h : getPi n T = some (A, B)) (hP : Der sp Γ (pi A B) (srt s)) : Der sp Γ t (pi A B) := by
  unfold getPi at h
  revert h
  generalize hT : nf n T = N
  intro h
  split at h
  · cases h; exact Der.conv d (hT ▸ nf_conv n T) hP
  · exact nomatch h

theorem chkWith_ok {sp : Spec} {n : Nat} {inf : List Tm → Tm → Option Tm}
    (hinf : ∀ {Γ t T}, Valid sp Γ → inf Γ t = some T → Der sp Γ t T) {Γ : List Tm} {t T : Tm}
    (hv : Valid sp Γ) (h : chkWith sp n inf Γ t T = true) : Der sp Γ t T := by
  unfold chkWith at h
  cases h1 : inf Γ t with
  | none => rw [h1] at h; exact nomatch h
  | some T' =>
    rw [h1] at h; dsimp only at h
    cases h2 : inf Γ T with
    | none => rw [h2] at h; exact nomatch h
    | some TT =>
      rw [h2] at h; dsimp only at h
      cases h3 : getSort sp n TT with
      | none => rw [h3] at h; exact nomatch h
      | some s =>
        rw [h3] at h; dsimp only at h
        exact Der.conv (hinf hv h1) (conv_of_nf h) (getSort_ok hv (hinf hv h2) h3)

/-- **The checker is sound**: in a legal context, an inferred type is a derivable type. -/
theorem infer_sound {sp : Spec} {n : Nat} :
    ∀ (k : Nat) {Γ : List Tm} {t T : Tm}, Valid sp Γ → infer sp n k Γ t = some T → Der sp Γ t T
  | 0, _, _, _, _, h => nomatch h
  | k + 1, Γ, srt s, T, hv, h => by
    simp only [infer] at h
    cases ha : sp.ax s with
    | none => rw [ha] at h; exact nomatch h
    | some s' => rw [ha] at h; simp only [Option.some.injEq] at h; subst h; exact sort_ok ha hv
  | k + 1, Γ, var i, T, hv, h => by
    simp only [infer] at h
    cases hn : nth Γ i with
    | none => rw [hn] at h; exact nomatch h
    | some A => rw [hn] at h; simp only [Option.some.injEq] at h; subst h; exact var_ok hv hn
  | k + 1, Γ, pi A B, T, hv, h => by
    simp only [infer] at h
    cases h1 : infer sp n k Γ A with
    | none => rw [h1] at h; exact nomatch h
    | some TA =>
      rw [h1] at h; simp only at h
      cases h2 : getSort sp n TA with
      | none => rw [h2] at h; exact nomatch h
      | some s₁ =>
        rw [h2] at h; simp only at h
        have dA := getSort_ok hv (infer_sound k hv h1) h2
        have hv' : Valid sp (A :: Γ) := Valid.cons hv dA
        cases h3 : infer sp n k (A :: Γ) B with
        | none => rw [h3] at h; exact nomatch h
        | some TB =>
          rw [h3] at h; simp only at h
          cases h4 : getSort sp n TB with
          | none => rw [h4] at h; exact nomatch h
          | some s₂ =>
            rw [h4] at h; simp only at h
            cases h5 : sp.rl s₁ s₂ with
            | none => rw [h5] at h; exact nomatch h
            | some s₃ =>
              rw [h5] at h; simp only [Option.some.injEq] at h; subst h
              exact Der.prod dA (getSort_ok hv' (infer_sound k hv' h3) h4) h5
  | k + 1, Γ, lam A b, T, hv, h => by
    simp only [infer] at h
    cases h1 : infer sp n k Γ A with
    | none => rw [h1] at h; exact nomatch h
    | some TA =>
      rw [h1] at h; simp only at h
      cases h2 : getSort sp n TA with
      | none => rw [h2] at h; exact nomatch h
      | some s₁ =>
        rw [h2] at h; simp only at h
        have hv' : Valid sp (A :: Γ) := Valid.cons hv (getSort_ok hv (infer_sound k hv h1) h2)
        cases h3 : infer sp n k (A :: Γ) b with
        | none => rw [h3] at h; exact nomatch h
        | some B =>
          rw [h3] at h; simp only at h
          cases h4 : infer sp n k Γ (pi A B) with
          | none => rw [h4] at h; exact nomatch h
          | some TP =>
            rw [h4] at h; simp only at h
            cases h5 : getSort sp n TP with
            | none => rw [h5] at h; exact nomatch h
            | some s =>
              rw [h5] at h; simp only [Option.some.injEq] at h; subst h
              exact Der.abs (infer_sound k hv' h3) (getSort_ok hv (infer_sound k hv h4) h5)
  | k + 1, Γ, app f a, T, hv, h => by
    simp only [infer] at h
    cases h1 : infer sp n k Γ f with
    | none => rw [h1] at h; exact nomatch h
    | some F =>
      rw [h1] at h; simp only at h
      cases h2 : getPi n F with
      | none => rw [h2] at h; exact nomatch h
      | some AB =>
        obtain ⟨A, B⟩ := AB
        rw [h2] at h; simp only at h
        cases h5 : chkWith sp n (infer sp n k) Γ a A with
        | false => rw [h5] at h; exact nomatch h
        | true =>
          rw [h5] at h; simp only at h
          cases h3 : infer sp n k Γ (pi A B) with
          | none => rw [h3] at h; exact nomatch h
          | some TP =>
            rw [h3] at h; simp only at h
            cases h4 : getSort sp n TP with
            | none => rw [h4] at h; exact nomatch h
            | some s =>
              rw [h4] at h; simp only [Option.some.injEq] at h; subst h
              have dF := getPi_ok (infer_sound k hv h1) h2 (getSort_ok hv (infer_sound k hv h3) h4)
              exact Der.app dF (chkWith_ok (fun hv h => infer_sound k hv h) hv h5)
  | k + 1, Γ, nat, T, hv, h => by
    simp only [infer, Option.some.injEq] at h; subst h; exact nat_ok hv
  | k + 1, Γ, zero, T, hv, h => by
    simp only [infer, Option.some.injEq] at h; subst h; exact zero_ok hv
  | k + 1, Γ, succ m, T, hv, h => by
    simp only [infer] at h
    cases h1 : chkWith sp n (infer sp n k) Γ m nat with
    | false => rw [h1] at h; exact nomatch h
    | true =>
      rw [h1] at h; simp only [Option.some.injEq] at h; subst h
      exact Der.succ (chkWith_ok (fun hv h => infer_sound k hv h) hv h1)
  | k + 1, Γ, nrec P a f m, T, hv, h => by
    simp only [infer] at h
    have ih : ∀ {Γ t T}, Valid sp Γ → infer sp n k Γ t = some T → Der sp Γ t T := fun hv h => infer_sound k hv h
    cases h1 : (chkWith sp n (infer sp n k) Γ P (pi nat (srt 0)) && chkWith sp n (infer sp n k) Γ a (app P zero) &&
      chkWith sp n (infer sp n k) Γ f (stepT P) && chkWith sp n (infer sp n k) Γ m nat) with
    | false => rw [h1] at h; exact nomatch h
    | true =>
      rw [h1] at h; simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true] at h1
      exact Der.nrec (chkWith_ok ih hv h1.1.1.1) (chkWith_ok ih hv h1.1.1.2) (chkWith_ok ih hv h1.1.2)
        (chkWith_ok ih hv h1.2)
  | k + 1, Γ, ncase A B m, T, hv, h => by
    simp only [infer] at h
    have ih : ∀ {Γ t T}, Valid sp Γ → infer sp n k Γ t = some T → Der sp Γ t T := fun hv h => infer_sound k hv h
    cases h1 : (chkWith sp n (infer sp n k) Γ A (srt 0) && chkWith sp n (infer sp n k) Γ B (pi nat (srt 0)) &&
      chkWith sp n (infer sp n k) Γ m nat) with
    | false => rw [h1] at h; exact nomatch h
    | true =>
      rw [h1] at h; simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true] at h1
      exact Der.ncase (chkWith_ok ih hv h1.1.1) (chkWith_ok ih hv h1.1.2) (chkWith_ok ih hv h1.2)

/-- A checked closed typing `⊢ t : T`. -/
def checks (sp : Spec) (n k : Nat) (t T : Tm) : Bool := chkWith sp n (infer sp n k) [] t T

theorem checks_sound {sp : Spec} {n k : Nat} {t T : Tm} (h : checks sp n k t T = true) : Der sp [] t T :=
  chkWith_ok (fun hv h => infer_sound k hv h) Valid.nil h

/-! ## λP2 with `nat` and large elimination -/

/-- `λP2` with a primitive `nat` and `ncase`: axiom `* : □`; rules `(*, *)`, `(□, *)`, `(*, □)`. -/
def lamPL : Spec :=
  ⟨fun s => if s = 0 then some 1 else none,
   fun a b => if b = 0 ∧ a ≤ 1 then some 0 else if a = 0 ∧ b = 1 then some 1 else none⟩

end TDLean.TypeSys.PL
