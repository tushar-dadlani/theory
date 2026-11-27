/-
  TDLean.TypeSys.Sn -- **strong normalisation of System F** (Girard), by reducibility candidates, and canonicity
  for every closed term of type `Nat`.

  * `SN` facts: closure under steps, subterms of applications and instantiations, products and abstractions of
    strongly normalising terms;
  * `Cand P`: a reducibility candidate (Girard's CR1–CR3: strongly normalising, closed under steps, containing a
    neutral term whose one-step reducts it contains); `SN` is one (`cand_SN`), and each contains every variable;
  * `interp T η`: the candidate of a type under candidates `η` for its variables; an arrow is the set of terms that
    send arguments in the domain into the codomain, `Π X : *. B` the intersection over *all* candidates of the
    instances of `B` (impredicative: the quantifier ranges over `Tm → Prop`, a `Prop` in Lean);
    `interp_cand`: it is a candidate; `interp_lift`, `interp_inst`, `interp_mask`: weakening and substitution
    lemmas for it;
  * `sub σ`: parallel substitution, with `sub_id`, `sub_lift`, `sub_inst`;
  * `abs_lemma`: an abstraction whose instances lie in a candidate maps arguments into it;
  * **`fund`**: the fundamental theorem, `Γ ⊢ t : T` gives `t[σ] ∈ ⟦T⟧η` for every candidate valuation `η` and
    every substitution `σ` adequate for `Γ`;
  * **`lam2_sn`**: every typed term of System F, in any context, is strongly normalising;
    `lam2_wn`: it reduces to a β-normal term of the same type;
  * **`nat_all_canonical`**, **`nat_all_exact`**: every closed term of type `Nat` is β-convertible to a numeral or
    `λX f. f`, and βη-convertible to `n̄` for exactly one `n`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.TypeSys.Subred

namespace TDLean.TypeSys

open Tm

set_option linter.unusedSimpArgs false

/-! ## Strong normalisation: closure facts -/

theorem SN.step {t u : Tm} (h : SN t) (hs : Step t u) : SN u := by
  cases h with
  | intro h => exact h u hs

theorem sn_nostep {t : Tm} (h : ∀ u, ¬ Step t u) : SN t := SN.intro fun u hs => (h u hs).elim

theorem sn_var (i : Nat) : SN (var i) := sn_nostep fun _ h => nomatch h

theorem sn_srt (s : Nat) : SN (srt s) := sn_nostep fun _ h => nomatch h

theorem sn_app_l {M : Tm} (h : SN M) : ∀ {f a : Tm}, M = app f a → SN f := by
  induction h with
  | @intro M _ ih =>
    intro f a e
    subst e
    exact SN.intro fun f' hf => ih _ (Step.appL a hf) rfl

theorem sn_pi_l {M : Tm} (h : SN M) : ∀ {A B : Tm}, M = pi A B → SN A := by
  induction h with
  | @intro M _ ih =>
    intro A B e
    subst e
    exact SN.intro fun A' hA => ih _ (Step.piL B hA) rfl

theorem sn_of_inst {M : Tm} (h : SN M) : ∀ {j : Nat} {s t : Tm}, M = inst j s t → SN t := by
  induction h with
  | @intro M _ ih =>
    intro j s t e
    subst e
    exact SN.intro fun t' ht => ih _ (step_inst ht j s) rfl

theorem sn_pi {A : Tm} (hA : SN A) : ∀ {B : Tm}, SN B → SN (pi A B) := by
  induction hA with
  | @intro A hA' ihA =>
    intro B hB
    induction hB with
    | @intro B hB' ihB =>
      exact SN.intro fun u hu => by
        cases hu with
        | piL _ h => exact ihA _ h (SN.intro hB')
        | piR _ h => exact ihB _ h

/-! ## Reducibility candidates -/

/-- Neutral terms: not abstractions. -/
def Neu (t : Tm) : Prop := ∀ A b, t ≠ lam A b

/-- **A reducibility candidate** (CR1–CR3). -/
structure Cand (P : Tm → Prop) : Prop where
  sn : ∀ t, P t → SN t
  red : ∀ t u, P t → Step t u → P u
  neu : ∀ t, Neu t → (∀ u, Step t u → P u) → P t

theorem cand_SN : Cand SN := ⟨fun _ h => h, fun _ _ h s => h.step s, fun _ _ h => SN.intro h⟩

theorem cand_var {P : Tm → Prop} (h : Cand P) (i : Nat) : P (var i) :=
  h.neu _ (fun _ _ e => nomatch e) (fun _ s => nomatch s)

theorem cand_ext {P Q : Tm → Prop} (h : ∀ t, P t ↔ Q t) (hP : Cand P) : Cand Q :=
  ⟨fun t q => hP.sn t ((h t).mpr q), fun t u q s => (h u).mp (hP.red t u ((h t).mpr q) s),
   fun t n hu => (h t).mp (hP.neu t n fun u s => (h u).mpr (hu u s))⟩

/-- Extend a valuation by an innermost candidate. -/
def pcons (R : Tm → Prop) (η : Nat → Tm → Prop) : Nat → Tm → Prop
  | 0 => R
  | i + 1 => η i

/-- **The interpretation of a type**: an arrow is a function space, `Π X : *. B` an intersection over all
candidates; anything else is `SN`. -/
def interp : Tm → (Nat → Tm → Prop) → Tm → Prop
  | var i, η => η i
  | pi A B, η => fun t =>
      if isStar A = true then ∀ S, SN S → ∀ R : Tm → Prop, Cand R → interp B (pcons R η) (app t S)
      else ∀ u, interp A η u → interp B (pcons SN η) (app t u)
  | _, _ => SN

theorem interp_star {A B : Tm} {η : Nat → Tm → Prop} {t : Tm} (h : isStar A = true) :
    interp (pi A B) η t ↔ ∀ S, SN S → ∀ R : Tm → Prop, Cand R → interp B (pcons R η) (app t S) := by
  show (if isStar A = true then _ else _) ↔ _
  rw [if_pos h]

theorem interp_arr {A B : Tm} {η : Nat → Tm → Prop} {t : Tm} (h : isStar A = false) :
    interp (pi A B) η t ↔ ∀ u, interp A η u → interp B (pcons SN η) (app t u) := by
  show (if isStar A = true then _ else _) ↔ _
  rw [if_neg (by rw [h]; exact Bool.false_ne_true)]

/-- Every valuation entry is a candidate. -/
def CE (η : Nat → Tm → Prop) : Prop := ∀ i, Cand (η i)

theorem CE.cons {R : Tm → Prop} {η : Nat → Tm → Prop} (hR : Cand R) (h : CE η) : CE (pcons R η)
  | 0 => hR
  | i + 1 => h i

theorem interp_ext : ∀ (T : Tm) {η η' : Nat → Tm → Prop}, (∀ i t, η i t ↔ η' i t) →
    ∀ t, interp T η t ↔ interp T η' t
  | var i, _, _, h, t => h i t
  | pi A B, η, η', h, t => by
    have hc : ∀ R : Tm → Prop, ∀ i t, pcons R η i t ↔ pcons R η' i t := by
      intro R i t
      cases i with
      | zero => exact Iff.rfl
      | succ i => exact h i t
    cases hs : isStar A with
    | true =>
      rw [interp_star hs, interp_star hs]
      exact forall_congr' fun S => imp_congr_right fun _ => forall_congr' fun R =>
        imp_congr_right fun _ => interp_ext B (hc R) _
    | false =>
      rw [interp_arr hs, interp_arr hs]
      exact forall_congr' fun u => imp_congr (interp_ext A h u) (interp_ext B (hc SN) _)
  | srt _, _, _, _, _ => Iff.rfl
  | lam _ _, _, _, _, _ => Iff.rfl
  | app _ _, _, _, _, _ => Iff.rfl

/-- **Each type denotes a candidate.** -/
theorem interp_cand : ∀ (T : Tm) {η : Nat → Tm → Prop}, CE η → Cand (interp T η)
  | var i, _, h => h i
  | srt _, _, _ => cand_SN
  | lam _ _, _, _ => cand_SN
  | app _ _, _, _ => cand_SN
  | pi A B, η, h => by
    cases hs : isStar A with
    | true =>
      refine cand_ext (fun t => (interp_star hs).symm) ⟨?_, ?_, ?_⟩
      · intro t ht
        have := ht (srt 0) (sn_srt 0) SN cand_SN
        exact sn_app_l ((interp_cand B (h.cons cand_SN)).sn _ this) rfl
      · intro t u ht s S hS R hR
        exact (interp_cand B (h.cons hR)).red _ _ (ht S hS R hR) (Step.appL S s)
      · intro t ht hu S hS R hR
        induction hS with
        | @intro S hS' ih =>
          refine (interp_cand B (h.cons hR)).neu _ (fun _ _ e => nomatch e) fun u s => ?_
          cases s with
          | beta A0 b0 _ => exact (ht A0 b0 rfl).elim
          | appL _ s => exact hu _ s S (SN.intro hS') R hR
          | appR _ s => exact ih _ s
    | false =>
      refine cand_ext (fun t => (interp_arr hs).symm) ⟨?_, ?_, ?_⟩
      · intro t ht
        have := ht (var 0) (cand_var (interp_cand A h) 0)
        exact sn_app_l ((interp_cand B (h.cons cand_SN)).sn _ this) rfl
      · intro t u ht s v hv
        exact (interp_cand B (h.cons cand_SN)).red _ _ (ht v hv) (Step.appL v s)
      · intro t ht hu v hv
        have hsn := (interp_cand A h).sn v hv
        induction hsn with
        | @intro v hv' ih =>
          refine (interp_cand B (h.cons cand_SN)).neu _ (fun _ _ e => nomatch e) fun u s => ?_
          cases s with
          | beta A0 b0 _ => exact (ht A0 b0 rfl).elim
          | appL _ s => exact hu _ s v hv
          | appR _ s => exact ih _ s ((interp_cand A h).red _ _ hv s)

/-! ## Weakening and substitution for the interpretation -/

/-- Delete `d` entries at depth `c`. -/
def dropE (d c : Nat) (η : Nat → Tm → Prop) : Nat → Tm → Prop := fun i => if i < c then η i else η (i + d)

theorem interp_lift (d : Nat) : ∀ (T : Tm) (c : Nat) (η : Nat → Tm → Prop) (t : Tm),
    interp (lift d c T) η t ↔ interp T (dropE d c η) t
  | var i, c, η, t => by
    by_cases h : i < c
    · simp only [lift, h, if_true, interp, dropE]
    · simp only [lift, h, if_false, interp, dropE]
  | pi A B, c, η, t => by
    have hc : ∀ R : Tm → Prop, ∀ i t, dropE d (c + 1) (pcons R η) i t ↔ pcons R (dropE d c η) i t := by
      intro R i t
      cases i with
      | zero => simp [dropE, pcons]
      | succ i =>
        by_cases h : i < c
        · have h' : i + 1 < c + 1 := Nat.succ_lt_succ h
          simp only [dropE, h, h', if_true, pcons]
        · have h' : ¬ i + 1 < c + 1 := fun e => h (Nat.lt_of_succ_lt_succ e)
          simp only [dropE, h, h', if_false, pcons, Nat.add_right_comm i 1 d]
    have hs' := isStar_lift d c A
    show interp (pi (lift d c A) (lift d (c + 1) B)) η t ↔ _
    cases hs : isStar A with
    | true =>
      rw [interp_star (hs' ▸ hs), interp_star hs]
      exact forall_congr' fun S => imp_congr_right fun _ => forall_congr' fun R => imp_congr_right fun _ =>
        (interp_lift d B (c + 1) _ _).trans (interp_ext B (hc R) _)
    | false =>
      rw [interp_arr (hs' ▸ hs), interp_arr hs]
      exact forall_congr' fun u => imp_congr (interp_lift d A c η u)
        ((interp_lift d B (c + 1) _ _).trans (interp_ext B (hc SN) _))
  | srt _, _, _, _ => Iff.rfl
  | lam _ _, _, _, _ => Iff.rfl
  | app _ _, _, _, _ => Iff.rfl

theorem interp_lift1 (T : Tm) (η : Nat → Tm → Prop) (t : Tm) :
    interp (lift 1 0 T) η t ↔ interp T (fun i => η (i + 1)) t :=
  (interp_lift 1 T 0 η t).trans (interp_ext T (fun i t => by simp [dropE]) t)

theorem isStar_inst {a : Tm} (ha : isStar a = false) (j : Nat) : ∀ A : Tm, isStar (inst j a A) = isStar A
  | var i => by
    simp only [inst]
    split
    · rfl
    · split
      · rw [isStar_lift]; exact ha
      · rfl
  | srt _ => rfl
  | pi _ _ => rfl
  | lam _ _ => rfl
  | app _ _ => rfl

/-- Substitute the candidate `P` at depth `j`. -/
def subE (j : Nat) (P : Tm → Prop) (η : Nat → Tm → Prop) : Nat → Tm → Prop :=
  fun i => if i < j then η i else if i = j then P else η (i - 1)

theorem interp_inst {a : Tm} (ha : isStar a = false) : ∀ (B : Tm) (j : Nat) (η : Nat → Tm → Prop) (t : Tm),
    interp (inst j a B) η t ↔ interp B (subE j (interp a (fun k => η (k + j))) η) t
  | var i, j, η, t => by
    by_cases h1 : i < j
    · simp only [inst, h1, if_true, interp, subE]
    · by_cases h2 : i = j
      · subst h2
        simp only [inst, h1, if_false, if_true, interp, subE]
        exact (interp_lift i a 0 η t).trans (interp_ext a (fun k t => by simp [dropE]) t)
      · simp only [inst, h1, h2, if_false, interp, subE]
  | pi A B, j, η, t => by
    have hc : ∀ R : Tm → Prop, ∀ i t,
        pcons R (subE j (interp a (fun k => η (k + j))) η) i t ↔
          subE (j + 1) (interp a (fun k => pcons R η (k + (j + 1)))) (pcons R η) i t := by
      intro R i t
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
            exact Iff.rfl
          · have h2' : ¬ i + 1 = j + 1 := fun e => h2 (Nat.succ.inj e)
            simp only [pcons, subE, h1, h1', h2, h2', if_false, Nat.add_sub_cancel]
            cases i with
            | zero => exact absurd (Nat.eq_zero_of_not_pos h1).symm h2
            | succ i => exact Iff.rfl
    have hs' := isStar_inst ha j A
    show interp (pi (inst j a A) (inst (j + 1) a B)) η t ↔ _
    cases hs : isStar A with
    | true =>
      rw [interp_star (hs' ▸ hs), interp_star hs]
      exact forall_congr' fun S => imp_congr_right fun _ => forall_congr' fun R => imp_congr_right fun _ =>
        (interp_inst ha B (j + 1) _ _).trans (interp_ext B (fun i t => (hc R i t).symm) _)
    | false =>
      rw [interp_arr (hs' ▸ hs), interp_arr hs]
      exact forall_congr' fun u => imp_congr (interp_inst ha A j η u)
        ((interp_inst ha B (j + 1) _ _).trans (interp_ext B (fun i t => (hc SN i t).symm) _))
  | srt _, _, _, _ => Iff.rfl
  | lam _ _, _, _, _ => Iff.rfl
  | app _ _, _, _, _ => Iff.rfl

/-- The interpretation of a type depends only on the valuation of its type variables. -/
theorem interp_mask {M : Nat → Bool} {B : Tm} (h : TyM M B) : ∀ {η η' : Nat → Tm → Prop},
    (∀ i, M i = true → ∀ t, η i t ↔ η' i t) → ∀ t, interp B η t ↔ interp B η' t := by
  induction h with
  | var hi => intro η η' h t; exact h _ hi t
  | @arr M A B hA _ ihA ihB =>
    intro η η' h t
    rw [interp_arr (ty_isStar hA), interp_arr (ty_isStar hA)]
    refine forall_congr' fun u => imp_congr (ihA h u) (ihB (fun i hi t => ?_) _)
    cases i with
    | zero => exact Iff.rfl
    | succ i => exact h i hi t
  | @all M B _ ihB =>
    intro η η' h t
    rw [interp_star rfl, interp_star rfl]
    refine forall_congr' fun S => imp_congr_right fun _ => forall_congr' fun R => imp_congr_right fun _ =>
      ihB (fun i hi t => ?_) _
    cases i with
    | zero => exact Iff.rfl
    | succ i => exact h i hi t

/-! ## Parallel substitution -/

/-- `sub σ k t`: replace the variables `≥ k` by `σ`, lifted over `k` binders. -/
def sub (σ : Nat → Tm) : Nat → Tm → Tm
  | _, srt s => srt s
  | k, var i => if i < k then var i else lift k 0 (σ (i - k))
  | k, pi A B => pi (sub σ k A) (sub σ (k + 1) B)
  | k, lam A b => lam (sub σ k A) (sub σ (k + 1) b)
  | k, app f a => app (sub σ k f) (sub σ k a)

def scons (u : Tm) (σ : Nat → Tm) : Nat → Tm
  | 0 => u
  | i + 1 => σ i

theorem sub_id : ∀ (k : Nat) (t : Tm), sub var k t = t
  | _, srt _ => rfl
  | k, var i => by
    by_cases h : i < k
    · simp only [sub, h, if_true]
    · simp only [sub, h, if_false, lift, Nat.not_lt_zero]
      congr 1; omega
  | k, pi A B => by simp only [sub, sub_id k A, sub_id (k + 1) B]
  | k, lam A B => by simp only [sub, sub_id k A, sub_id (k + 1) B]
  | k, app f a => by simp only [sub, sub_id k f, sub_id k a]

theorem sub_lift (σ : Nat → Tm) : ∀ (k : Nat) (t : Tm), sub σ k (lift 1 k t) = sub (fun i => σ (i + 1)) k t
  | _, srt _ => rfl
  | k, var i => by
    by_cases h : i < k
    · simp only [lift, sub, h, if_true]
    · have h' : ¬ i + 1 < k := by omega
      simp only [lift, sub, h, h', if_false]
      congr 2; omega
  | k, pi A B => by simp only [lift, sub, sub_lift σ k A, sub_lift σ (k + 1) B]
  | k, lam A B => by simp only [lift, sub, sub_lift σ k A, sub_lift σ (k + 1) B]
  | k, app f a => by simp only [lift, sub, sub_lift σ k f, sub_lift σ k a]

theorem sub_inst (σ : Nat → Tm) (u : Tm) : ∀ (k : Nat) (b : Tm),
    inst k u (sub σ (k + 1) b) = sub (scons u σ) k b
  | _, srt _ => rfl
  | k, var i => by
    by_cases h1 : i < k
    · have h1' : i < k + 1 := by omega
      simp only [sub, h1, h1', if_true, inst]
    · by_cases h2 : i = k
      · subst h2
        have h1' : i < i + 1 := Nat.lt_succ_self i
        simp only [sub, h1', h1, if_true, if_false, inst, Nat.sub_self, scons]
      · have h1' : ¬ i < k + 1 := by omega
        simp only [sub, h1, h1', if_false]
        rw [inst_lift_skip u k 0 k _ (Nat.zero_le _) (by omega)]
        obtain ⟨m, hm⟩ : ∃ m, i - k = m + 1 := ⟨i - k - 1, by omega⟩
        rw [hm, show i - (k + 1) = m by omega]
        rfl
  | k, pi A B => by simp only [sub, inst, sub_inst σ u k A, sub_inst σ u (k + 1) B]
  | k, lam A B => by simp only [sub, inst, sub_inst σ u k A, sub_inst σ u (k + 1) B]
  | k, app f a => by simp only [sub, inst, sub_inst σ u k f, sub_inst σ u k a]

/-! ## Abstractions -/

theorem abs_lemma {C P : Tm → Prop} (hC : Cand C) (hP : ∀ u, P u → SN u)
    (hPr : ∀ u u', P u → Step u u' → P u') {A : Tm} (hA : SN A) :
    ∀ {b : Tm}, SN b → (∀ u, P u → C (inst 0 u b)) → ∀ u, P u → C (app (lam A b) u) := by
  induction hA with
  | @intro A hA' ihA =>
    intro b hb
    induction hb with
    | @intro b hb' ihb =>
      intro H u hu
      have hsu := hP u hu
      induction hsu with
      | @intro u hu' ihu =>
        refine hC.neu _ (fun _ _ e => nomatch e) fun v s => ?_
        cases s with
        | beta => exact H u hu
        | appL _ s =>
          cases s with
          | lamL _ s => exact ihA _ s (SN.intro hb') H u hu
          | lamR _ s => exact ihb _ s (fun w hw => hC.red _ _ (H w hw) (step_inst s 0 w)) u hu
        | appR _ s => exact ihu _ s (hPr _ _ hu s)

/-! ## The fundamental theorem -/

/-- A substitution adequate for a context: strongly normalising, and in the candidate of each term variable's
type. -/
def Adeq : List Tm → (Nat → Tm → Prop) → (Nat → Tm) → Prop
  | [], _, _ => True
  | A :: Γ, η, σ => Adeq Γ (fun i => η (i + 1)) (fun i => σ (i + 1)) ∧ SN (σ 0) ∧
      (isStar A = false → interp A (fun i => η (i + 1)) (σ 0))

theorem isStar_eq {A : Tm} (h : isStar A = true) : A = srt 0 := by
  cases A with
  | srt s => cases s with
    | zero => rfl
    | succ _ => exact nomatch h
  | var _ => exact nomatch h
  | pi _ _ => exact nomatch h
  | lam _ _ => exact nomatch h
  | app _ _ => exact nomatch h

theorem sub_var0 (σ : Nat → Tm) : sub σ 0 (var 0) = σ 0 := by simp [sub, lift_zero]

/-- **The fundamental theorem of reducibility.** -/
theorem fund {Γ : List Tm} {t T : Tm} (d : Der lam2 Γ t T) :
    ∀ (η : Nat → Tm → Prop) (σ : Nat → Tm), CE η → Adeq Γ η σ → interp T η (sub σ 0 t) := by
  induction d with
  | ax _ => intro η σ _ _; exact sn_srt _
  | @start Γ A s _ _ =>
    intro η σ hη hσ
    rw [sub_var0]
    cases hs : isStar A with
    | true =>
      rw [isStar_eq hs]
      exact hσ.2.1
    | false => exact (interp_lift1 A η _).mpr (hσ.2.2 hs)
  | @weak Γ t0 T0 C s _ _ ih1 _ =>
    intro η σ hη hσ
    rw [sub_lift σ 0 t0]
    exact (interp_lift1 T0 η _).mpr (ih1 _ _ (fun i => hη (i + 1)) hσ.1)
  | @prod Γ A B s1 s2 s3 _ _ _ ih1 ih2 =>
    intro η σ hη hσ
    have hA : SN (sub σ 0 A) := ih1 η σ hη hσ
    have hB := ih2 (pcons SN η) (scons (var 0) σ) (hη.cons cand_SN)
      ⟨hσ, sn_var 0, fun _ => cand_var (interp_cand A hη) 0⟩
    have hB' : SN (inst 0 (var 0) (sub σ (0 + 1) B)) := by rw [sub_inst]; exact hB
    exact sn_pi hA (sn_of_inst hB' rfl)
  | @abs Γ A b B s _ _ ih1 ih2 =>
    intro η σ hη hσ
    have hP : SN (pi (sub σ 0 A) (sub σ (0 + 1) B)) := ih2 η σ hη hσ
    have hA := sn_pi_l hP rfl
    have hb0 := ih1 (pcons SN η) (scons (var 0) σ) (hη.cons cand_SN)
      ⟨hσ, sn_var 0, fun _ => cand_var (interp_cand A hη) 0⟩
    have hb1 : SN (inst 0 (var 0) (sub σ (0 + 1) b)) := by
      rw [sub_inst]; exact (interp_cand B (hη.cons cand_SN)).sn _ hb0
    have hb := sn_of_inst hb1 rfl
    show interp (pi A B) η (lam (sub σ 0 A) (sub σ (0 + 1) b))
    cases hs : isStar A with
    | true =>
      rw [interp_star hs]
      intro S hS R hR
      refine abs_lemma (interp_cand B (hη.cons hR)) (fun u h => h) (fun _ _ h s => h.step s) hA hb
        (fun u hu => ?_) S hS
      rw [sub_inst]
      exact ih1 (pcons R η) (scons u σ) (hη.cons hR) ⟨hσ, hu, fun h => nomatch hs.symm.trans h⟩
    | false =>
      rw [interp_arr hs]
      intro u hu
      refine abs_lemma (interp_cand B (hη.cons cand_SN)) (interp_cand A hη).sn (interp_cand A hη).red hA hb
        (fun v hv => ?_) u hu
      rw [sub_inst]
      exact ih1 (pcons SN η) (scons v σ) (hη.cons cand_SN) ⟨hσ, (interp_cand A hη).sn v hv, fun _ => hv⟩
  | @app Γ f a A B hf ha ih1 ih2 =>
    intro η σ hη hσ
    have IF := ih1 η σ hη hσ
    have IA := ih2 η σ hη hσ
    show interp (inst 0 a B) η (app (sub σ 0 f) (sub σ 0 a))
    rcases sh_der hf with h | h | h
    · exact nomatch h
    · exact nomatch h
    · cases h with
      | all hB =>
        rw [interp_star rfl] at IF
        have hta : isStar a = false := by
          rcases shape_sort (lam2_main ha).1 with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact nomatch h1
          · exact ty_isStar h2
        have key : ∀ t, interp (inst 0 a B) η t ↔ interp B (pcons (interp a η) η) t := fun t =>
          (interp_inst hta B 0 η t).trans (interp_ext B (fun i t => by
            cases i with
            | zero => simp [subE, pcons]
            | succ i => simp [subE, pcons]) t)
        exact (key _).mpr (IF _ IA _ (interp_cand a hη))
      | arr hA hB =>
        rw [interp_arr (ty_isStar hA)] at IF
        have key : ∀ t, interp (inst 0 a B) η t ↔ interp B (pcons SN η) t := fun t => by
          rw [inst_free hB 0 a (var 0) rfl]
          refine (interp_inst rfl B 0 η t).trans (interp_mask hB (fun i hi t => ?_) t)
          cases i with
          | zero => exact nomatch hi
          | succ i => simp [subE, pcons]
        exact (key _).mpr (IF _ IA)
  | conv ht hc hB ih1 _ =>
    intro η σ hη hσ
    rw [← sh_conv (sh_der ht) (sh_ty hB) hc]
    exact ih1 η σ hη hσ

/-! ## Strong normalisation -/

theorem adeq_var : ∀ (Γ : List Tm) {η : Nat → Tm → Prop} {σ : Nat → Tm}, CE η → (∀ i, ∃ j, σ i = var j) →
    Adeq Γ η σ
  | [], _, _, _, _ => trivial
  | A :: Γ, η, σ, hη, hσ => by
    obtain ⟨j, hj⟩ := hσ 0
    refine ⟨adeq_var Γ (fun i => hη (i + 1)) (fun i => hσ (i + 1)), hj ▸ sn_var j, fun _ => ?_⟩
    rw [hj]
    exact cand_var (interp_cand A (fun i => hη (i + 1))) j

/-- **Strong normalisation of System F** (Girard): every typed term, in any context, is strongly normalising. -/
theorem lam2_sn {Γ : List Tm} {t T : Tm} (d : Der lam2 Γ t T) : SN t := by
  have h := fund d (fun _ => SN) var (fun _ => cand_SN) (adeq_var Γ (fun _ => cand_SN) fun i => ⟨i, rfl⟩)
  rw [sub_id] at h
  exact (interp_cand T fun _ => cand_SN).sn _ h

/-- **Weak normalisation**, with subject reduction: every typed term reduces to a β-normal term of its type. -/
theorem lam2_wn {Γ : List Tm} {t T : Tm} (d : Der lam2 Γ t T) :
    ∃ u, Star Step t u ∧ isNf u = true ∧ Der lam2 Γ u T :=
  sn_typed_nf (lam2_sn d) d

/-- **Canonicity for every closed term of type `Nat`**: β-convertible to a numeral or to `λX f. f`. -/
theorem nat_all_canonical {t : Tm} (d : Der lam2 [] t NatT) : (∃ n, Conv t (num n)) ∨ Conv t etaOne :=
  nat_sn_canonical (lam2_sn d) d

/-- **Exact canonicity for every closed term of type `Nat`**: βη-convertible to `n̄` for exactly one `n`. -/
theorem nat_all_exact {t : Tm} (d : Der lam2 [] t NatT) : ∃ n, ConvE t (num n) ∧ ∀ m, ConvE t (num m) → m = n :=
  nat_sn_exact (lam2_sn d) d

end TDLean.TypeSys
