/-
  TDLean.TypeSys.SnP2 -- **strong normalisation of `λP2`**: every typed term, type, family and kind of `λP2`, in
  any context, is strongly normalising.

  The reducibility candidates of `Sn.lean` carry over once the interpretation forgets term dependencies, as the
  truth-value model of `LamP2.lean` does:
  * `ip T η`: a type variable is its candidate in `η`, `T a` is `T`, `λx:A. T` is `T` (the term variable gets the
    dummy candidate `SN`), an arrow is a function space, and `Π X : K. B` sends every `S` in the candidate of the
    kind `K` and *every* candidate for `X` into `B` (kinds have candidates too: `Nat → *` is the set of terms that
    send each element of `⟦Nat⟧` to a strongly normalising term); anything else is `SN`;
  * `ip_cand`: each `ip T η` is a candidate; `ip_lift`, `ip_inst`, `ip_mask`: weakening, substitution, and
    independence from the term variables of a constructor or kind;
  * `ip_par`, **`ip_conv`**: convertible classified types have the same candidate (types of `λP2` are not normal;
    the β-case `(λx:A. T) a ↦ T[a]` substitutes a term for a variable the interpretation ignores);
  * **`fundP`**: `Γ ⊢ t : T` gives `t[σ] ∈ ⟦T⟧η` for every candidate valuation `η` and every `σ` adequate for `Γ`;
  * **`lamP2_sn`**: every typed expression of `λP2` is strongly normalising.

  Nothing here uses `Classical.choice`.
-/
import TDLean.TypeSys.LamP2

namespace TDLean.TypeSys

open Tm

set_option linter.unusedSimpArgs false

/-! ## The interpretation -/

/-- **The candidate of a constructor or kind**, forgetting term dependencies. -/
def ip : Tm → (Nat → Tm → Prop) → Tm → Prop
  | var i, η => η i
  | pi A B, η => fun t =>
      if isKind A = true then ∀ S, ip A η S → ∀ R : Tm → Prop, Cand R → ip B (pcons R η) (app t S)
      else ∀ u, ip A η u → ip B (pcons SN η) (app t u)
  | lam _ b, η => ip b (pcons SN η)
  | app f _, η => ip f η
  | srt _, _ => SN

theorem ip_kind {A B : Tm} {η : Nat → Tm → Prop} {t : Tm} (h : isKind A = true) :
    ip (pi A B) η t ↔ ∀ S, ip A η S → ∀ R : Tm → Prop, Cand R → ip B (pcons R η) (app t S) := by
  show (if isKind A = true then _ else _) ↔ _
  rw [if_pos h]

theorem ip_arr {A B : Tm} {η : Nat → Tm → Prop} {t : Tm} (h : isKind A = false) :
    ip (pi A B) η t ↔ ∀ u, ip A η u → ip B (pcons SN η) (app t u) := by
  show (if isKind A = true then _ else _) ↔ _
  rw [if_neg (by rw [h]; exact Bool.false_ne_true)]

/-- **Each constructor and kind denotes a candidate.** -/
theorem ip_cand : ∀ (T : Tm) {η : Nat → Tm → Prop}, CE η → Cand (ip T η)
  | var i, _, h => h i
  | srt _, _, _ => cand_SN
  | lam _ b, η, h => ip_cand b (h.cons cand_SN)
  | app f _, _, h => ip_cand f h
  | pi A B, η, h => by
    cases hs : isKind A with
    | true =>
      refine cand_ext (fun t => (ip_kind hs).symm) ⟨?_, ?_, ?_⟩
      · intro t ht
        have := ht (var 0) (cand_var (ip_cand A h) 0) SN cand_SN
        exact sn_app_l ((ip_cand B (h.cons cand_SN)).sn _ this) rfl
      · intro t u ht s S hS R hR
        exact (ip_cand B (h.cons hR)).red _ _ (ht S hS R hR) (Step.appL S s)
      · intro t ht hu S hS R hR
        have hsn := (ip_cand A h).sn S hS
        induction hsn with
        | @intro S hS' ih =>
          refine (ip_cand B (h.cons hR)).neu _ (fun _ _ e => nomatch e) fun u s => ?_
          cases s with
          | beta A0 b0 _ => exact (ht A0 b0 rfl).elim
          | appL _ s => exact hu _ s S hS R hR
          | appR _ s => exact ih _ s ((ip_cand A h).red _ _ hS s)
    | false =>
      refine cand_ext (fun t => (ip_arr hs).symm) ⟨?_, ?_, ?_⟩
      · intro t ht
        have := ht (var 0) (cand_var (ip_cand A h) 0)
        exact sn_app_l ((ip_cand B (h.cons cand_SN)).sn _ this) rfl
      · intro t u ht s v hv
        exact (ip_cand B (h.cons cand_SN)).red _ _ (ht v hv) (Step.appL v s)
      · intro t ht hu v hv
        have hsn := (ip_cand A h).sn v hv
        induction hsn with
        | @intro v hv' ih =>
          refine (ip_cand B (h.cons cand_SN)).neu _ (fun _ _ e => nomatch e) fun u s => ?_
          cases s with
          | beta A0 b0 _ => exact (ht A0 b0 rfl).elim
          | appL _ s => exact hu _ s v hv
          | appR _ s => exact ih _ s ((ip_cand A h).red _ _ hv s)

/-! ## Weakening, masking and substitution -/

theorem dropE_pcons (d c : Nat) (R : Tm → Prop) (η : Nat → Tm → Prop) :
    dropE d (c + 1) (pcons R η) = pcons R (dropE d c η) := by
  funext i
  cases i with
  | zero => simp [dropE, pcons]
  | succ i =>
    by_cases h : i < c
    · have h' : i + 1 < c + 1 := Nat.succ_lt_succ h
      simp only [dropE, h, h', if_true, pcons]
    · have h' : ¬ i + 1 < c + 1 := fun e => h (Nat.lt_of_succ_lt_succ e)
      simp only [dropE, h, h', if_false, pcons, Nat.add_right_comm i 1 d]

theorem ip_lift (d : Nat) : ∀ (T : Tm) (c : Nat) (η : Nat → Tm → Prop), ip (lift d c T) η = ip T (dropE d c η)
  | var i, c, η => by
    by_cases h : i < c
    · simp only [lift, h, if_true, ip, dropE]
    · simp only [lift, h, if_false, ip, dropE]
  | pi A B, c, η => by
    simp only [lift, ip, isKind_lift, ip_lift d A c η, ip_lift d B (c + 1), dropE_pcons]
  | lam _ b, c, η => by simp only [lift, ip, ip_lift d b (c + 1), dropE_pcons]
  | app f _, c, η => by simp only [lift, ip, ip_lift d f c η]
  | srt _, _, _ => rfl

theorem ip_lift1 (T : Tm) (η : Nat → Tm → Prop) : ip (lift 1 0 T) η = ip T (fun i => η (i + 1)) := by
  rw [ip_lift]
  congr 1

theorem pcons_mask {m : Nat → Bool} {η η' : Nat → Tm → Prop} (h : ∀ i, m i = true → η i = η' i)
    (R : Tm → Prop) (b : Bool) : ∀ i, bc b m i = true → pcons R η i = pcons R η' i
  | 0, _ => rfl
  | i + 1, hi => h i hi

/-- The candidate of a classified expression depends only on its constructor variables. -/
theorem ip_mask {k : Bool} {m : Nat → Bool} {t : Tm} (h : CK k m t) :
    ∀ {η η' : Nat → Tm → Prop}, (∀ i, m i = true → η i = η' i) → ip t η = ip t η' := by
  induction h with
  | var hi => intro η η' h; exact h _ hi
  | all hA _ ihA ihB =>
    intro η η' h
    have eB : ∀ R, ip _ (pcons R η) = ip _ (pcons R η') := fun R => ihB (pcons_mask h R true)
    simp only [ip, ihA h, eB]
  | arr hA _ ihA ihB =>
    intro η η' h
    have eB : ∀ R, ip _ (pcons R η) = ip _ (pcons R η') := fun R => ihB (pcons_mask h R false)
    simp only [ip, ihA h, eB]
  | lam _ ih => intro η η' h; exact ih (pcons_mask h SN false)
  | app _ ih => intro η η' h; exact ih h
  | star => intro _ _ _; rfl
  | kpi hA _ ihA ihK =>
    intro η η' h
    have eK : ∀ R, ip _ (pcons R η) = ip _ (pcons R η') := fun R => ihK (pcons_mask h R false)
    simp only [ip, ihA h, eK]

theorem subE_pcons (j : Nat) (P R : Tm → Prop) (η : Nat → Tm → Prop) :
    subE (j + 1) P (pcons R η) = pcons R (subE j P η) := by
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

/-- **The substitution lemma of the interpretation.** -/
theorem ip_inst {k : Bool} {M' : Nat → Bool} {B : Tm} (h : CK k M' B) :
    ∀ (j : Nat) (a : Tm) (η : Nat → Tm → Prop), (M' j = true → isKind a = false) →
      ip (inst j a B) η = ip B (subE j (ip a (fun k => η (k + j))) η) := by
  induction h with
  | @var M' i hi =>
    intro j a η _
    by_cases h1 : i < j
    · simp only [inst, h1, if_true, ip, subE]
    · by_cases h2 : i = j
      · subst h2
        simp only [inst, Nat.lt_irrefl, ↓reduceIte, ip, subE, ip_lift]
        congr 1
      · simp only [inst, h1, h2, if_false, ip, subE]
  | all hA _ ihA ihB =>
    intro j a η ha
    have eB : ∀ R, ip (inst (j + 1) a _) (pcons R η) = ip _ (pcons R (subE j (ip a (fun k => η (k + j))) η)) :=
      fun R => by rw [ihB (j + 1) a (pcons R η) ha, ← subE_pcons]; rfl
    simp only [inst, ip, isKind_inst hA j a ha, ihA j a η ha, eB]
  | arr hA _ ihA ihB =>
    intro j a η ha
    have eB : ∀ R, ip (inst (j + 1) a _) (pcons R η) = ip _ (pcons R (subE j (ip a (fun k => η (k + j))) η)) :=
      fun R => by rw [ihB (j + 1) a (pcons R η) ha, ← subE_pcons]; rfl
    simp only [inst, ip, isKind_inst hA j a ha, ihA j a η ha, eB]
  | lam _ ih =>
    intro j a η ha
    show ip (inst (j + 1) a _) (pcons SN η) = _
    rw [ih (j + 1) a (pcons SN η) ha, subE_pcons]
    rfl
  | app _ ih => intro j a η ha; exact ih j a η ha
  | star => intro _ _ _ _; rfl
  | kpi hA _ ihA ihK =>
    intro j a η ha
    have eK : ∀ R, ip (inst (j + 1) a _) (pcons R η) = ip _ (pcons R (subE j (ip a (fun k => η (k + j))) η)) :=
      fun R => by rw [ihK (j + 1) a (pcons R η) ha, ← subE_pcons]; rfl
    simp only [inst, ip, isKind_inst hA j a ha, ihA j a η ha, eK]

theorem subE_pcons0 (P : Tm → Prop) (η : Nat → Tm → Prop) : subE 0 P η = pcons P η := by
  funext i
  cases i with
  | zero => simp [subE, pcons]
  | succ i => simp [subE, pcons]

/-- Substituting a term for a term variable leaves the candidate unchanged. -/
theorem ip_inst_term {k : Bool} {m : Nat → Bool} {B : Tm} (h : CK k (bc false m) B) (a : Tm)
    (η : Nat → Tm → Prop) (R : Tm → Prop) : ip (inst 0 a B) η = ip B (pcons R η) := by
  rw [ip_inst h 0 a η (fun h => nomatch h)]
  refine ip_mask h (fun i hi => ?_)
  cases i with
  | zero => exact nomatch hi
  | succ i => simp [subE, pcons]

/-! ## Conversion -/

theorem ip_par {t u : Tm} (hp : Par t u) : ∀ {k : Bool} {m : Nat → Bool}, CK k m t → ∀ η, ip t η = ip u η := by
  induction hp with
  | srt s => intro _ _ _ _; rfl
  | var i => intro _ _ _ _; rfl
  | pi pA _ ihA ihB =>
    intro k m h η
    cases h with
    | all hA hB =>
      have eB := ihB hB
      simp only [ip, ck_kind hA, ck_kind (ck_par pA hA).1, ihA hA, eB]
    | arr hA hB =>
      have eB := ihB hB
      simp only [ip, ck_kind hA, ck_kind (ck_par pA hA).1, ihA hA, eB]
    | kpi hA hB =>
      have eB := ihB hB
      simp only [ip, ck_kind hA, ck_kind (ck_par pA hA).1, ihA hA, eB]
  | lam _ _ _ ihb =>
    intro k m h η
    cases h with
    | lam hb => exact ihb hb _
  | app _ _ ihf _ =>
    intro k m h η
    cases h with
    | app hf => exact ihf hf η
  | @beta A b b' a a' pb _ ihb _ =>
    intro k m h η
    cases h with
    | app hl =>
      cases hl with
      | lam hb =>
        show ip b (pcons SN η) = _
        rw [ihb hb, ip_inst_term (ck_par pb hb).1 a' η SN]

theorem ip_star {t u : Tm} (hp : Star Par t u) {k : Bool} {m : Nat → Bool} (h : CK k m t) :
    ∀ η, ip t η = ip u η := by
  induction hp with
  | refl => exact fun _ => rfl
  | tail p1 p ih => exact fun η => (ih η).trans (ip_par p (ck_star p1 h).1 η)

/-- **Convertible classified expressions have the same candidate.** -/
theorem ip_conv {k k' : Bool} {m : Nat → Bool} {X Y : Tm} (hX : CK k m X) (hY : CK k' m Y) (h : Conv X Y) :
    ∀ η, ip X η = ip Y η := by
  obtain ⟨w, h1, h2⟩ := conv_join h
  exact fun η => (ip_star h1 hX η).trans (ip_star h2 hY η).symm

/-! ## The fundamental theorem -/

/-- A substitution adequate for a context: each entry lies in the candidate of its type or kind. -/
def AdeqP : List Tm → (Nat → Tm → Prop) → (Nat → Tm) → Prop
  | [], _, _ => True
  | A :: Γ, η, σ => AdeqP Γ (fun i => η (i + 1)) (fun i => σ (i + 1)) ∧ ip A (fun i => η (i + 1)) (σ 0)

theorem shapeP_kind {m : Nat → Bool} {a A : Tm} (h : ShapeP m a A) (hA : CK true m A) : CK false m a := by
  rcases h with ⟨rfl, _⟩ | ⟨_, h⟩ | h
  · exact nomatch hA
  · exact h
  · exact nomatch ck_tag hA h

/-- **The fundamental theorem for `λP2`.** -/
theorem fundP {Γ : List Tm} {t T : Tm} (d : Der lamP2 Γ t T) :
    ∀ (η : Nat → Tm → Prop) (σ : Nat → Tm), CE η → AdeqP Γ η σ → ip T η (sub σ 0 t) := by
  induction d with
  | ax _ => intro η σ _ _; exact sn_srt _
  | @start Γ A s _ _ =>
    intro η σ _ hσ
    rw [sub_var0, ip_lift1]
    exact hσ.2
  | @weak Γ t0 T0 C s _ _ ih1 _ =>
    intro η σ hη hσ
    rw [sub_lift σ 0 t0, ip_lift1]
    exact ih1 _ _ (fun i => hη (i + 1)) hσ.1
  | @prod Γ A B s1 s2 s3 _ _ _ ih1 ih2 =>
    intro η σ hη hσ
    have hA : SN (sub σ 0 A) := ih1 η σ hη hσ
    have hB := ih2 (pcons SN η) (scons (var 0) σ) (hη.cons cand_SN) ⟨hσ, cand_var (ip_cand A hη) 0⟩
    have hB' : SN (inst 0 (var 0) (sub σ (0 + 1) B)) := by rw [sub_inst]; exact hB
    exact sn_pi hA (sn_of_inst hB' rfl)
  | @abs Γ A b B s _ _ ih1 ih2 =>
    intro η σ hη hσ
    have hP : SN (pi (sub σ 0 A) (sub σ (0 + 1) B)) := ih2 η σ hη hσ
    have hA := sn_pi_l hP rfl
    have hb0 := ih1 (pcons SN η) (scons (var 0) σ) (hη.cons cand_SN) ⟨hσ, cand_var (ip_cand A hη) 0⟩
    have hb1 : SN (inst 0 (var 0) (sub σ (0 + 1) b)) := by
      rw [sub_inst]; exact (ip_cand B (hη.cons cand_SN)).sn _ hb0
    have hb := sn_of_inst hb1 rfl
    show ip (pi A B) η (lam (sub σ 0 A) (sub σ (0 + 1) b))
    cases hs : isKind A with
    | true =>
      rw [ip_kind hs]
      intro S hS R hR
      refine abs_lemma (ip_cand B (hη.cons hR)) (ip_cand A hη).sn (ip_cand A hη).red hA hb
        (fun u hu => ?_) S hS
      rw [sub_inst]
      exact ih1 (pcons R η) (scons u σ) (hη.cons hR) ⟨hσ, hu⟩
    | false =>
      rw [ip_arr hs]
      intro u hu
      refine abs_lemma (ip_cand B (hη.cons cand_SN)) (ip_cand A hη).sn (ip_cand A hη).red hA hb
        (fun v hv => ?_) u hu
      rw [sub_inst]
      exact ih1 (pcons SN η) (scons v σ) (hη.cons cand_SN) ⟨hσ, hv⟩
  | @app Γ f a A B hf ha ih1 ih2 =>
    intro η σ hη hσ
    have IF := ih1 η σ hη hσ
    have IA := ih2 η σ hη hσ
    show ip (inst 0 a B) η (app (sub σ 0 f) (sub σ 0 a))
    rcases (lamP2_main hf).1 with ⟨h, _⟩ | ⟨hP, _⟩ | hP
    · exact nomatch h
    · cases hP with
      | kpi hA hK =>
        rw [ip_arr (ck_kind hA)] at IF
        rw [ip_inst_term hK a η SN]
        exact IF _ IA
    · cases hP with
      | all hA hB =>
        rw [ip_kind (ck_kind hA)] at IF
        have hak := ck_kind (shapeP_kind (lamP2_main ha).1 hA)
        rw [ip_inst hB 0 a η (fun _ => hak), subE_pcons0]
        exact IF _ IA _ (ip_cand a hη)
      | arr hA hB =>
        rw [ip_arr (ck_kind hA)] at IF
        rw [ip_inst_term hB a η SN]
        exact IF _ IA
  | @conv Γ t A B s ht hc hB ih1 _ =>
    intro η σ hη hσ
    obtain ⟨kB, hB'⟩ := ck_sort (lamP2_main hB).1
    rcases (lamP2_main ht).1 with ⟨rfl, _⟩ | ⟨hA, _⟩ | hA
    · exact (srt1_conv hB' hc).elim
    · rw [← ip_conv hA hB' hc η]; exact ih1 η σ hη hσ
    · rw [← ip_conv hA hB' hc η]; exact ih1 η σ hη hσ

/-! ## Strong normalisation -/

theorem adeqP_var : ∀ (Γ : List Tm) {η : Nat → Tm → Prop} {σ : Nat → Tm}, CE η → (∀ i, ∃ j, σ i = var j) →
    AdeqP Γ η σ
  | [], _, _, _, _ => trivial
  | A :: Γ, η, σ, hη, hσ => by
    obtain ⟨j, hj⟩ := hσ 0
    refine ⟨adeqP_var Γ (fun i => hη (i + 1)) (fun i => hσ (i + 1)), ?_⟩
    rw [hj]
    exact cand_var (ip_cand A (fun i => hη (i + 1))) j

/-- **Strong normalisation of `λP2`**: every typed expression (term, type, family or kind), in any context, is
strongly normalising. -/
theorem lamP2_sn {Γ : List Tm} {t T : Tm} (d : Der lamP2 Γ t T) : SN t := by
  have h := fundP d (fun _ => SN) var (fun _ => cand_SN) (adeqP_var Γ (fun _ => cand_SN) fun i => ⟨i, rfl⟩)
  rw [sub_id] at h
  exact (ip_cand T fun _ => cand_SN).sn _ h

end TDLean.TypeSys
