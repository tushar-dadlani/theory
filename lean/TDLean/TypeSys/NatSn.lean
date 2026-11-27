/-
  TDLean.TypeSys.NatSn -- **strong normalisation of `λP2` with `nat` and its recursor** (β and ι).

  The candidates of `Sn.lean` and the interpretation `ip` of `SnP2.lean` (term dependencies forgotten), on the
  terms of `NatSyn.lean`. `nat` denotes `SN`; the motive `P` of a recursor denotes a candidate `R`, and the new
  case of the fundamental theorem is
  * **`rec_cand`**: if `a ∈ R`, `f` sends every strongly normalising `u` and every `v ∈ R` to `f u v ∈ R`, and
    `n` is strongly normalising, then `nrec P a f n ∈ R`; by induction on `n` for steps and predecessors together
    (`SR`, accessible for strongly normalising terms: **`sn_acc`**), then on `P`, `a`, `f`; the ι-step
    `nrec P a f (succ m) → f m (nrec P a f m)` uses the hypothesis for the predecessor `m`;
  * `ip_conv`, **`fundP`**, and **`lamPN_sn`**: every typed expression of `lamPN`, in any context, is strongly
    normalising.

  Nothing here uses `Classical.choice`.
-/
import TDLean.TypeSys.NatCons

namespace TDLean.TypeSys.PN

open Tm

set_option linter.unusedSimpArgs false

/-- Strong normalisation for βι, as an inductive predicate. -/
inductive SN : Tm → Prop where
  | intro {t : Tm} : (∀ u, Step t u → SN u) → SN t

/-! ## Strong normalisation: closure facts -/

theorem SN.step {t u : Tm} (h : SN t) (hs : Step t u) : SN u := by
  cases h with
  | intro h => exact h u hs

theorem sn_nostep {t : Tm} (h : ∀ u, ¬ Step t u) : SN t := SN.intro fun u hs => (h u hs).elim

theorem sn_var (i : Nat) : SN (var i) := sn_nostep fun _ h => nomatch h

theorem sn_srt (s : Nat) : SN (srt s) := sn_nostep fun _ h => nomatch h

theorem sn_nat : SN nat := sn_nostep fun _ h => nomatch h

theorem sn_zero : SN zero := sn_nostep fun _ h => nomatch h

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

/-- Every valuation entry is a candidate. -/
def CE (η : Nat → Tm → Prop) : Prop := ∀ i, Cand (η i)

theorem CE.cons {R : Tm → Prop} {η : Nat → Tm → Prop} (hR : Cand R) (h : CE η) : CE (pcons R η)
  | 0 => hR
  | i + 1 => h i

/-- Delete `d` entries at depth `c`. -/
def dropE (d c : Nat) (η : Nat → Tm → Prop) : Nat → Tm → Prop := fun i => if i < c then η i else η (i + d)

/-- Substitute the candidate `P` at depth `j`. -/
def subE (j : Nat) (P : Tm → Prop) (η : Nat → Tm → Prop) : Nat → Tm → Prop :=
  fun i => if i < j then η i else if i = j then P else η (i - 1)

/-! ## Parallel substitution -/

/-- `sub σ k t`: replace the variables `≥ k` by `σ`, lifted over `k` binders. -/
def sub (σ : Nat → Tm) : Nat → Tm → Tm
  | _, srt s => srt s
  | k, var i => if i < k then var i else lift k 0 (σ (i - k))
  | k, pi A B => pi (sub σ k A) (sub σ (k + 1) B)
  | k, lam A b => lam (sub σ k A) (sub σ (k + 1) b)
  | k, app f a => app (sub σ k f) (sub σ k a)
  | _, nat => nat
  | _, zero => zero
  | k, succ n => succ (sub σ k n)
  | k, nrec P a f n => nrec (sub σ k P) (sub σ k a) (sub σ k f) (sub σ k n)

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
  | _, nat => rfl
  | _, zero => rfl
  | k, succ n => by simp only [sub, sub_id k n]
  | k, nrec P a f n => by simp only [sub, sub_id k P, sub_id k a, sub_id k f, sub_id k n]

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
  | _, nat => rfl
  | _, zero => rfl
  | k, succ n => by simp only [lift, sub, sub_lift σ k n]
  | k, nrec P a f n => by simp only [lift, sub, sub_lift σ k P, sub_lift σ k a, sub_lift σ k f, sub_lift σ k n]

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
  | _, nat => rfl
  | _, zero => rfl
  | k, succ n => by simp only [sub, inst, sub_inst σ u k n]
  | k, nrec P a f n => by
    simp only [sub, inst, sub_inst σ u k P, sub_inst σ u k a, sub_inst σ u k f, sub_inst σ u k n]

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

theorem sub_var0 (σ : Nat → Tm) : sub σ 0 (var 0) = σ 0 := by simp [sub, lift_zero]

/-! ## The recursor -/

theorem sn_succ {n : Tm} (h : SN n) : SN (succ n) := by
  induction h with
  | @intro n _ ih =>
    exact SN.intro fun u hu => by
      cases hu with
      | succ h => exact ih _ h

theorem sn_succ_inv {M : Tm} (h : SN M) : ∀ {n : Tm}, M = succ n → SN n := by
  induction h with
  | @intro M _ ih =>
    intro n e
    subst e
    exact SN.intro fun n' hn => ih _ (Step.succ hn) rfl

/-- One step, or the predecessor of a `succ`. -/
def SR (u t : Tm) : Prop := Step t u ∨ t = succ u

theorem iterS_succ' : ∀ (k : Nat) (w : Tm), iterS k (succ w) = iterS (k + 1) w
  | 0, _ => rfl
  | k + 1, w => by simp only [iterS, iterS_succ' k w]

theorem step_iterS {u u' : Tm} (h : Step u u') : ∀ k, Step (iterS k u) (iterS k u')
  | 0 => h
  | k + 1 => Step.succ (step_iterS h k)

theorem acc_iterS_down : ∀ (k : Nat) {u : Tm}, Acc SR (iterS k u) → Acc SR u
  | 0, _, h => h
  | k + 1, _, h => acc_iterS_down k (h.inv (Or.inr rfl))

/-- **A strongly normalising term is accessible for steps and predecessors together.** -/
theorem sn_acc {t : Tm} (h : SN t) : Acc SR t := by
  induction h with
  | @intro t _ ih =>
    have key : ∀ (u : Tm) (k : Nat), t = iterS k u → Acc SR u := by
      have helper : ∀ (u : Tm) (k : Nat), t = iterS k u → (∀ w, u = succ w → Acc SR w) → Acc SR u :=
        fun u k ht hsub => Acc.intro u fun w hw => hw.elim
          (fun s => acc_iterS_down k (ih _ (by rw [ht]; exact step_iterS s k)))
          (fun e => hsub w e)
      intro u
      induction u with
      | succ w ihw =>
        intro k ht
        exact helper _ k ht fun w' e => by
          cases e
          exact ihw (k + 1) (by rw [ht, iterS_succ'])
      | srt _ => intro k ht; exact helper _ k ht fun _ e => nomatch e
      | var _ => intro k ht; exact helper _ k ht fun _ e => nomatch e
      | pi _ _ _ _ => intro k ht; exact helper _ k ht fun _ e => nomatch e
      | lam _ _ _ _ => intro k ht; exact helper _ k ht fun _ e => nomatch e
      | app _ _ _ _ => intro k ht; exact helper _ k ht fun _ e => nomatch e
      | nat => intro k ht; exact helper _ k ht fun _ e => nomatch e
      | zero => intro k ht; exact helper _ k ht fun _ e => nomatch e
      | nrec _ _ _ _ _ _ _ _ => intro k ht; exact helper _ k ht fun _ e => nomatch e
    exact key t 0 rfl

/-- A step function for the candidate `R`: it sends a number and an element of `R` into `R`. -/
def Good (R : Tm → Prop) (f : Tm) : Prop := ∀ u v, SN u → R v → R (app (app f u) v)

theorem good_red {R : Tm → Prop} (hR : Cand R) {f f' : Tm} (h : Good R f) (s : Step f f') : Good R f' :=
  fun u v hu hv => hR.red _ _ (h u v hu hv) (Step.appL _ (Step.appL _ s))

theorem good_sn {R : Tm → Prop} (hR : Cand R) {f : Tm} (h : Good R f) : SN f :=
  sn_app_l (sn_app_l (hR.sn _ (h (var 0) (var 0) (sn_var 0) (cand_var hR 0))) rfl) rfl

/-- **The recursor maps into the candidate of its motive.** -/
theorem rec_cand {R : Tm → Prop} (hR : Cand R) {n : Tm} (hn : Acc SR n) :
    SN n → ∀ {P : Tm}, SN P → ∀ {a : Tm}, R a → ∀ {f : Tm}, Good R f → R (nrec P a f n) := by
  induction hn with
  | @intro n _ ihn =>
    intro hsn P hP
    induction hP with
    | @intro P hP' ihP =>
      intro a ha
      have hsa := hR.sn a ha
      revert ha
      induction hsa with
      | @intro a ha' iha =>
        intro ha f hf
        have hsf := good_sn hR hf
        revert hf
        induction hsf with
        | @intro f hf' ihf =>
          intro hf
          refine hR.neu _ (fun _ _ e => nomatch e) fun u s => ?_
          cases s with
          | iz => exact ha
          | @is _ _ _ m =>
            have hm := sn_succ_inv hsn rfl
            exact hf m _ hm (ihn m (Or.inr rfl) hm (SN.intro hP') ha hf)
          | recP _ _ _ s => exact ihP _ s ha hf
          | recA _ _ _ s => exact iha _ s (hR.red _ _ ha s) hf
          | recF _ _ _ s => exact ihf _ s (good_red hR hf s)
          | recN _ _ _ s => exact ihn _ (Or.inl s) (hsn.step s) (SN.intro hP') ha hf

/-! ## The interpretation -/

/-- **The candidate of a constructor or kind**, forgetting term dependencies. -/
def ip : Tm → (Nat → Tm → Prop) → Tm → Prop
  | var i, η => η i
  | pi A B, η => fun t =>
      if isKind A = true then ∀ S, ip A η S → ∀ R : Tm → Prop, Cand R → ip B (pcons R η) (app t S)
      else ∀ u, ip A η u → ip B (pcons SN η) (app t u)
  | lam _ b, η => ip b (pcons SN η)
  | app f _, η => ip f η
  | _, _ => SN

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
  | nat, _, _ => cand_SN
  | zero, _, _ => cand_SN
  | succ _, _, _ => cand_SN
  | nrec _ _ _ _, _, _ => cand_SN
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
  | nat, _, _ => rfl
  | zero, _, _ => rfl
  | succ _, _, _ => rfl
  | nrec _ _ _ _, _, _ => rfl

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
  | nat => intro _ _ _; rfl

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
  | nat => intro _ _ _ _; rfl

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
  | nat => intro _ _ _ _; rfl
  | zero => intro _ _ h; cases h
  | succ _ _ => intro _ _ h; cases h
  | nrec _ _ _ _ _ _ _ _ => intro _ _ h; cases h
  | iz _ _ _ _ => intro _ _ h; cases h
  | is _ _ _ _ _ _ _ _ => intro _ _ h; cases h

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
theorem fundP {Γ : List Tm} {t T : Tm} (d : Der lamPN Γ t T) :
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
    rcases (lamPN_main hf).1 with ⟨h, _⟩ | ⟨hP, _⟩ | hP
    · exact nomatch h
    · cases hP with
      | kpi hA hK =>
        rw [ip_arr (ck_kind hA)] at IF
        rw [ip_inst_term hK a η SN]
        exact IF _ IA
    · cases hP with
      | all hA hB =>
        rw [ip_kind (ck_kind hA)] at IF
        have hak := ck_kind (shapeP_kind (lamPN_main ha).1 hA)
        rw [ip_inst hB 0 a η (fun _ => hak), subE_pcons0]
        exact IF _ IA _ (ip_cand a hη)
      | arr hA hB =>
        rw [ip_arr (ck_kind hA)] at IF
        rw [ip_inst_term hB a η SN]
        exact IF _ IA
  | @conv Γ t A B s ht hc hB ih1 _ =>
    intro η σ hη hσ
    obtain ⟨kB, hB'⟩ := ck_sort (lamPN_main hB).1
    rcases (lamPN_main ht).1 with ⟨rfl, _⟩ | ⟨hA, _⟩ | hA
    · exact (srt1_conv hB' hc).elim
    · rw [← ip_conv hA hB' hc η]; exact ih1 η σ hη hσ
    · rw [← ip_conv hA hB' hc η]; exact ih1 η σ hη hσ
  | nat => intro _ _ _ _; exact sn_nat
  | zero => intro _ _ _ _; exact sn_zero
  | succ _ ih => intro η σ hη hσ; exact sn_succ (ih η σ hη hσ)
  | @nrec Γ P a f n _ _ _ _ ihP iha ihf ihn =>
    intro η σ hη hσ
    show ip P η (nrec (sub σ 0 P) (sub σ 0 a) (sub σ 0 f) (sub σ 0 n))
    have hP := ihP η σ hη hσ
    rw [ip_arr rfl] at hP
    have hPs : SN (sub σ 0 P) := sn_app_l (hP (var 0) (sn_var 0)) rfl
    have hf := ihf η σ hη hσ
    have hgood : Good (ip P η) (sub σ 0 f) := by
      intro u v hu hv
      have h1 := hf
      simp only [stepT] at h1
      rw [ip_arr rfl] at h1
      have h2 := h1 u hu
      rw [ip_arr rfl] at h2
      have e1 : ip (app (lift 1 0 P) (var 0)) (pcons SN η) = ip P η := by
        show ip (lift 1 0 P) (pcons SN η) = _
        rw [ip_lift1]; rfl
      have e2 : ip (app (lift 2 0 P) (succ (var 1))) (pcons SN (pcons SN η)) = ip P η := by
        show ip (lift 2 0 P) (pcons SN (pcons SN η)) = _
        rw [ip_lift]; congr 1
      have h3 := h2 v (e1 ▸ hv)
      rw [e2] at h3
      exact h3
    exact rec_cand (ip_cand P hη) (sn_acc (ihn η σ hη hσ)) (ihn η σ hη hσ) hPs (iha η σ hη hσ) hgood

/-! ## Strong normalisation -/

theorem adeqP_var : ∀ (Γ : List Tm) {η : Nat → Tm → Prop} {σ : Nat → Tm}, CE η → (∀ i, ∃ j, σ i = var j) →
    AdeqP Γ η σ
  | [], _, _, _, _ => trivial
  | A :: Γ, η, σ, hη, hσ => by
    obtain ⟨j, hj⟩ := hσ 0
    refine ⟨adeqP_var Γ (fun i => hη (i + 1)) (fun i => hσ (i + 1)), ?_⟩
    rw [hj]
    exact cand_var (ip_cand A (fun i => hη (i + 1))) j

/-- **Strong normalisation of `λP2` with `nat`**: every typed expression, in any context, is strongly
normalising for β and ι. -/
theorem lamPN_sn {Γ : List Tm} {t T : Tm} (d : Der lamPN Γ t T) : SN t := by
  have h := fundP d (fun _ => SN) var (fun _ => cand_SN) (adeqP_var Γ (fun _ => cand_SN) fun i => ⟨i, rfl⟩)
  rw [sub_id] at h
  exact (ip_cand T fun _ => cand_SN).sn _ h

end TDLean.TypeSys.PN
