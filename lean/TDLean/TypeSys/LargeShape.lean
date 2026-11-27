/-
  TDLean.TypeSys.LargeShape -- **shapes and substitutions for `λP2` with `nat` and large elimination** (`lamPL`).

  * conversion facts: `conv_map` (a congruence for any step-preserving context), `par_conv`, `conv_zero_succ`,
    `succ_conv_inj` (by Church–Rosser);
  * parallel substitution `sub σ k` with its laws: `sub_lift_low`, `sub_lift_high`, `sub_inst_g` (a substitution
    after an instantiation is one substitution), `sub_inst0` (it commutes with a β-contraction), `sub_inst`
    (`inst k u (sub σ (k+1) b) = sub (scons u σ) k b`), `step_sub`, `conv_sub`, `conv_sub_pt` (pointwise
    convertible substitutions give convertible results);
  * the classes `CK` of `LamP2.lean` with the type-level case `ncase A B n` a constructor; `ck_lift`, `ck_inst`,
    `ck_par` (a parallel step keeps the class: the ι-steps `ncase A B zero → A`, `ncase A B (succ m) → B m` included);
  * **`lamPL_shape`**: every judgement of `lamPL` is a kind of `□`, a constructor of a kind, or a term of a type.

  Nothing here uses `Classical.choice`.
-/
import TDLean.TypeSys.LargeTy

namespace TDLean.TypeSys.PL

open Tm

set_option linter.unusedSimpArgs false

/-! ## Conversion -/

theorem conv_map {F : Tm → Tm} (hF : ∀ {x y : Tm}, Step x y → Step (F x) (F y)) {x y : Tm} (h : Conv x y) :
    Conv (F x) (F y) := by
  induction h with
  | refl => exact .refl _
  | step s => exact .step (hF s)
  | symm _ ih => exact .symm ih
  | trans _ _ i1 i2 => exact .trans i1 i2

theorem par_conv {t u : Tm} (h : Par t u) : Conv t u := by
  induction h with
  | srt s => exact .refl _
  | var i => exact .refl _
  | @pi A A' B B' _ _ ih1 ih2 =>
    exact (conv_map (F := fun x => pi x B) (fun s => Step.piL _ s) ih1).trans
      (conv_map (F := fun x => pi A' x) (fun s => Step.piR _ s) ih2)
  | @lam A A' b b' _ _ ih1 ih2 =>
    exact (conv_map (F := fun x => lam x b) (fun s => Step.lamL _ s) ih1).trans
      (conv_map (F := fun x => lam A' x) (fun s => Step.lamR _ s) ih2)
  | @app f f' a a' _ _ ih1 ih2 =>
    exact (conv_map (F := fun x => app x a) (fun s => Step.appL _ s) ih1).trans
      (conv_map (F := fun x => app f' x) (fun s => Step.appR _ s) ih2)
  | @beta A b b' a a' _ _ ih1 ih2 =>
    have h1 := conv_map (F := fun x => app (lam A x) a) (fun s => Step.appL _ (Step.lamR _ s)) ih1
    have h2 := conv_map (F := fun x => app (lam A b') x) (fun s => Step.appR _ s) ih2
    exact (h1.trans h2).trans (.step (Step.beta _ _ _))
  | nat => exact .refl _
  | zero => exact .refl _
  | succ _ ih => exact conv_map (F := succ) (fun s => Step.succ s) ih
  | @nrec P P' a a' f f' n n' _ _ _ _ ih1 ih2 ih3 ih4 =>
    exact (((conv_map (F := fun x => nrec x a f n) (fun s => Step.recP _ _ _ s) ih1).trans
      (conv_map (F := fun x => nrec P' x f n) (fun s => Step.recA _ _ _ s) ih2)).trans
      (conv_map (F := fun x => nrec P' a' x n) (fun s => Step.recF _ _ _ s) ih3)).trans
      (conv_map (F := fun x => nrec P' a' f' x) (fun s => Step.recN _ _ _ s) ih4)
  | iz P f _ ih => exact (Conv.step (Step.iz _ _ _)).trans ih
  | @is P P' a a' f f' n n' _ _ _ _ ih1 ih2 ih3 ih4 =>
    refine (Conv.step (Step.is _ _ _ _)).trans ?_
    have hr : Conv (nrec P a f n) (nrec P' a' f' n') :=
      (((conv_map (F := fun x => nrec x a f n) (fun s => Step.recP _ _ _ s) ih1).trans
      (conv_map (F := fun x => nrec P' x f n) (fun s => Step.recA _ _ _ s) ih2)).trans
      (conv_map (F := fun x => nrec P' a' x n) (fun s => Step.recF _ _ _ s) ih3)).trans
      (conv_map (F := fun x => nrec P' a' f' x) (fun s => Step.recN _ _ _ s) ih4)
    exact (((conv_map (F := fun x => app (app x n) (nrec P a f n)) (fun s => Step.appL _ (Step.appL _ s)) ih3).trans
      (conv_map (F := fun x => app (app f' x) (nrec P a f n)) (fun s => Step.appL _ (Step.appR _ s)) ih4)).trans
      (conv_map (F := fun x => app (app f' n') x) (fun s => Step.appR _ s) hr))
  | @ncase A A' B B' n n' _ _ _ ih1 ih2 ih3 =>
    exact ((conv_map (F := fun x => ncase x B n) (fun s => Step.caseA _ _ s) ih1).trans
      (conv_map (F := fun x => ncase A' x n) (fun s => Step.caseB _ _ s) ih2)).trans
      (conv_map (F := fun x => ncase A' B' x) (fun s => Step.caseN _ _ s) ih3)
  | cz B _ ih => exact (Conv.step (Step.cz _ _)).trans ih
  | @cs A B B' n n' _ _ ih1 ih2 =>
    exact (Conv.step (Step.cs _ _ _)).trans ((conv_map (F := fun x => app x n) (fun s => Step.appL _ s) ih1).trans
      (conv_map (F := fun x => app B' x) (fun s => Step.appR _ s) ih2))

theorem starpar_conv {t u : Tm} (h : Star Par t u) : Conv t u := by
  induction h with
  | refl => exact .refl _
  | tail _ p ih => exact ih.trans (par_conv p)

theorem star_zero {w : Tm} (h : Star Par zero w) : w = zero := by
  induction h with
  | refl => rfl
  | tail _ p ih => subst ih; cases p; rfl

theorem star_succ {x w : Tm} (h : Star Par (succ x) w) : ∃ x', w = succ x' ∧ Star Par x x' := by
  induction h with
  | refl => exact ⟨x, rfl, .refl _⟩
  | tail _ p ih =>
    obtain ⟨x', e, hx⟩ := ih
    subst e
    cases p with
    | succ p => exact ⟨_, rfl, hx.tail p⟩

theorem conv_zero_succ {m : Tm} (h : Conv zero (succ m)) : False := by
  obtain ⟨w, h1, h2⟩ := conv_join h
  obtain ⟨_, e, _⟩ := star_succ h2
  rw [star_zero h1] at e
  exact nomatch e

theorem succ_conv_inj {x y : Tm} (h : Conv (succ x) (succ y)) : Conv x y := by
  obtain ⟨w, h1, h2⟩ := conv_join h
  obtain ⟨x', e1, hx⟩ := star_succ h1
  obtain ⟨y', e2, hy⟩ := star_succ h2
  rw [e1] at e2
  cases e2
  exact (starpar_conv hx).trans (starpar_conv hy).symm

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
  | k, ncase A B n => ncase (sub σ k A) (sub σ k B) (sub σ k n)

def scons (u : Tm) (σ : Nat → Tm) : Nat → Tm
  | 0 => u
  | i + 1 => σ i

/-- Delete `d` entries at depth `c`. -/
def dropS (d c : Nat) (σ : Nat → Tm) : Nat → Tm := fun i => if i < c then σ i else σ (i + d)

/-- Insert `v` at depth `j`. -/
def insS (j : Nat) (v : Tm) (σ : Nat → Tm) : Nat → Tm :=
  fun i => if i < j then σ i else if i = j then v else σ (i - 1)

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
  | k, ncase A B n => by simp only [sub, sub_id k A, sub_id k B, sub_id k n]

theorem sub_var0 (σ : Nat → Tm) : sub σ 0 (var 0) = σ 0 := by simp [sub, lift_zero]

/-- A lift below the substituted variables: `c ≤ k`. -/
theorem sub_lift_low (σ : Nat → Tm) (j : Nat) : ∀ (t : Tm) (c k : Nat), c ≤ k →
    sub σ (k + j) (lift j c t) = lift j c (sub σ k t)
  | srt _, _, _, _ => rfl
  | var i, c, k, h => by
    by_cases h1 : i < c
    · have h2 : i < k + j := by omega
      have h3 : i < k := by omega
      simp only [lift, h1, if_true, sub, h2, h3]
    · by_cases h2 : i < k
      · have h3 : i + j < k + j := by omega
        simp only [lift, h1, if_false, sub, h2, h3, if_true]
      · have h3 : ¬ i + j < k + j := by omega
        simp only [lift, h1, if_false, sub, h2, h3]
        rw [lift_fuse k j 0 c _ (Nat.zero_le _) (by omega), show i + j - (k + j) = i - k by omega]
  | pi A B, c, k, h => by
    have := sub_lift_low σ j B (c + 1) (k + 1) (by omega)
    rw [show k + 1 + j = k + j + 1 by omega] at this
    simp only [lift, sub, sub_lift_low σ j A c k h, this]
  | lam A B, c, k, h => by
    have := sub_lift_low σ j B (c + 1) (k + 1) (by omega)
    rw [show k + 1 + j = k + j + 1 by omega] at this
    simp only [lift, sub, sub_lift_low σ j A c k h, this]
  | app f a, c, k, h => by simp only [lift, sub, sub_lift_low σ j f c k h, sub_lift_low σ j a c k h]
  | nat, _, _, _ => rfl
  | zero, _, _, _ => rfl
  | succ n, c, k, h => by simp only [lift, sub, sub_lift_low σ j n c k h]
  | nrec P a f n, c, k, h => by
    simp only [lift, sub, sub_lift_low σ j P c k h, sub_lift_low σ j a c k h, sub_lift_low σ j f c k h,
      sub_lift_low σ j n c k h]
  | ncase A B n, c, k, h => by
    simp only [lift, sub, sub_lift_low σ j A c k h, sub_lift_low σ j B c k h, sub_lift_low σ j n c k h]

/-- A lift among the substituted variables. -/
theorem sub_lift_high (σ : Nat → Tm) (d c : Nat) : ∀ (t : Tm) (k : Nat),
    sub σ k (lift d (c + k) t) = sub (dropS d c σ) k t
  | srt _, _ => rfl
  | var i, k => by
    by_cases h1 : i < k
    · have h2 : i < c + k := by omega
      simp only [lift, h2, if_true, sub, h1]
    · by_cases h2 : i < c + k
      · have h3 : i - k < c := by omega
        simp only [lift, h2, if_true, sub, h1, if_false, dropS, h3]
      · have h3 : ¬ i - k < c := by omega
        have h4 : ¬ i + d < k := by omega
        simp only [lift, h2, if_false, sub, h1, h4, dropS, h3]
        rw [show i + d - k = i - k + d by omega]
  | pi A B, k => by
    have := sub_lift_high σ d c B (k + 1)
    rw [show c + (k + 1) = c + k + 1 by omega] at this
    simp only [lift, sub, sub_lift_high σ d c A k, this]
  | lam A B, k => by
    have := sub_lift_high σ d c B (k + 1)
    rw [show c + (k + 1) = c + k + 1 by omega] at this
    simp only [lift, sub, sub_lift_high σ d c A k, this]
  | app f a, k => by simp only [lift, sub, sub_lift_high σ d c f k, sub_lift_high σ d c a k]
  | nat, _ => rfl
  | zero, _ => rfl
  | succ n, k => by simp only [lift, sub, sub_lift_high σ d c n k]
  | nrec P a f n, k => by
    simp only [lift, sub, sub_lift_high σ d c P k, sub_lift_high σ d c a k, sub_lift_high σ d c f k,
      sub_lift_high σ d c n k]
  | ncase A B n, k => by
    simp only [lift, sub, sub_lift_high σ d c A k, sub_lift_high σ d c B k, sub_lift_high σ d c n k]

theorem dropS_zero (j : Nat) (σ : Nat → Tm) : dropS j 0 σ = fun i => σ (i + j) := by
  funext i; simp [dropS]

theorem sub_lift0 (σ : Nat → Tm) (j : Nat) (a : Tm) : sub σ 0 (lift j 0 a) = sub (fun i => σ (i + j)) 0 a := by
  have := sub_lift_high σ j 0 a 0
  rw [dropS_zero] at this
  exact this

/-- **A substitution after an instantiation is one substitution.** -/
theorem sub_inst_g (σ : Nat → Tm) (j : Nat) (a : Tm) : ∀ (t : Tm) (k : Nat),
    sub σ k (inst (j + k) a t) = sub (insS j (sub (fun i => σ (i + j)) 0 a) σ) k t
  | srt _, _ => rfl
  | var i, k => by
    by_cases h1 : i < k
    · have h2 : i < j + k := by omega
      simp only [inst, h2, if_true, sub, h1]
    · by_cases h2 : i < j + k
      · have h3 : i - k < j := by omega
        simp only [inst, h2, if_true, sub, h1, if_false, insS, h3]
      · by_cases h3 : i = j + k
        · subst h3
          have h4 : ¬ j + k - k < j := by omega
          have h5 : j + k - k = j := by omega
          simp only [inst, h2, if_true, if_false, sub, h1, insS, h4, h5]
          have e1 : lift (j + k) 0 a = lift k 0 (lift j 0 a) := by rw [lift_lift, Nat.add_comm]
          rw [e1]
          have := sub_lift_low σ k (lift j 0 a) 0 0 (Nat.le_refl _)
          rw [Nat.zero_add] at this
          rw [this, sub_lift0, if_neg (Nat.lt_irrefl j)]
        · have h4 : ¬ i - 1 < k := by omega
          have h5 : ¬ i - k < j := by omega
          have h6 : ¬ i - k = j := by omega
          simp only [inst, h2, h3, if_false, sub, h1, h4, insS, h5, h6]
          rw [show i - 1 - k = i - k - 1 by omega]
  | pi A B, k => by
    have := sub_inst_g σ j a B (k + 1)
    rw [show j + (k + 1) = j + k + 1 by omega] at this
    simp only [inst, sub, sub_inst_g σ j a A k, this]
  | lam A B, k => by
    have := sub_inst_g σ j a B (k + 1)
    rw [show j + (k + 1) = j + k + 1 by omega] at this
    simp only [inst, sub, sub_inst_g σ j a A k, this]
  | app f x, k => by simp only [inst, sub, sub_inst_g σ j a f k, sub_inst_g σ j a x k]
  | nat, _ => rfl
  | zero, _ => rfl
  | succ n, k => by simp only [inst, sub, sub_inst_g σ j a n k]
  | nrec P x f n, k => by
    simp only [inst, sub, sub_inst_g σ j a P k, sub_inst_g σ j a x k, sub_inst_g σ j a f k, sub_inst_g σ j a n k]
  | ncase A B n, k => by
    simp only [inst, sub, sub_inst_g σ j a A k, sub_inst_g σ j a B k, sub_inst_g σ j a n k]

/-- A substitution commutes with an instantiation below it. -/
theorem sub_inst_comm (σ : Nat → Tm) (k : Nat) (a : Tm) : ∀ (b : Tm) (j : Nat),
    sub σ (k + j) (inst j a b) = inst j (sub σ k a) (sub σ (k + j + 1) b)
  | srt _, _ => rfl
  | var i, j => by
    by_cases h1 : i < j
    · have h2 : i < k + j := by omega
      have h3 : i < k + j + 1 := by omega
      simp only [inst, h1, if_true, sub, h2, h3]
    · by_cases h2 : i = j
      · subst h2
        have h3 : i < k + i + 1 := by omega
        simp only [inst, h1, if_true, if_false, sub, h3]
        rw [Nat.add_comm k i]
        have := sub_lift_low σ i a 0 k (Nat.zero_le _)
        rw [Nat.add_comm k i] at this
        exact this
      · by_cases h3 : i < k + j + 1
        · have h4 : i - 1 < k + j := by omega
          simp only [inst, h1, h2, if_false, sub, h4, h3, if_true]
        · have h4 : ¬ i - 1 < k + j := by omega
          simp only [inst, h1, h2, if_false, sub, h4, h3]
          rw [inst_lift_skip _ (k + j) 0 j _ (Nat.zero_le _) (by omega), show i - 1 - (k + j) = i - (k + j + 1) by omega]
  | pi A B, j => by
    have := sub_inst_comm σ k a B (j + 1)
    rw [show k + (j + 1) = k + j + 1 by omega] at this
    simp only [inst, sub, sub_inst_comm σ k a A j, this]
  | lam A B, j => by
    have := sub_inst_comm σ k a B (j + 1)
    rw [show k + (j + 1) = k + j + 1 by omega] at this
    simp only [inst, sub, sub_inst_comm σ k a A j, this]
  | app f x, j => by simp only [inst, sub, sub_inst_comm σ k a f j, sub_inst_comm σ k a x j]
  | nat, _ => rfl
  | zero, _ => rfl
  | succ n, j => by simp only [inst, sub, sub_inst_comm σ k a n j]
  | nrec P x f n, j => by
    simp only [inst, sub, sub_inst_comm σ k a P j, sub_inst_comm σ k a x j, sub_inst_comm σ k a f j,
      sub_inst_comm σ k a n j]
  | ncase A B n, j => by
    simp only [inst, sub, sub_inst_comm σ k a A j, sub_inst_comm σ k a B j, sub_inst_comm σ k a n j]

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
  | k, ncase A B n => by simp only [sub, inst, sub_inst σ u k A, sub_inst σ u k B, sub_inst σ u k n]

theorem step_sub {t u : Tm} (h : Step t u) : ∀ (σ : Nat → Tm) (k : Nat), Step (sub σ k t) (sub σ k u) := by
  induction h with
  | beta A b a =>
    intro σ k
    have := sub_inst_comm σ k a b 0
    simp only [Nat.add_zero] at this
    show Step (app (lam (sub σ k A) (sub σ (k + 1) b)) (sub σ k a)) _
    rw [this]
    exact Step.beta _ _ _
  | iz => intro σ k; exact Step.iz _ _ _
  | is => intro σ k; exact Step.is _ _ _ _
  | cz => intro σ k; exact Step.cz _ _
  | cs => intro σ k; exact Step.cs _ _ _
  | piL B _ ih => intro σ k; exact Step.piL _ (ih σ k)
  | piR A _ ih => intro σ k; exact Step.piR _ (ih σ (k + 1))
  | lamL b _ ih => intro σ k; exact Step.lamL _ (ih σ k)
  | lamR A _ ih => intro σ k; exact Step.lamR _ (ih σ (k + 1))
  | appL a _ ih => intro σ k; exact Step.appL _ (ih σ k)
  | appR f _ ih => intro σ k; exact Step.appR _ (ih σ k)
  | succ _ ih => intro σ k; exact Step.succ (ih σ k)
  | recP _ _ _ _ ih => intro σ k; exact Step.recP _ _ _ (ih σ k)
  | recA _ _ _ _ ih => intro σ k; exact Step.recA _ _ _ (ih σ k)
  | recF _ _ _ _ ih => intro σ k; exact Step.recF _ _ _ (ih σ k)
  | recN _ _ _ _ ih => intro σ k; exact Step.recN _ _ _ (ih σ k)
  | caseA _ _ _ ih => intro σ k; exact Step.caseA _ _ (ih σ k)
  | caseB _ _ _ ih => intro σ k; exact Step.caseB _ _ (ih σ k)
  | caseN _ _ _ ih => intro σ k; exact Step.caseN _ _ (ih σ k)

theorem conv_sub {t u : Tm} (h : Conv t u) (σ : Nat → Tm) (k : Nat) : Conv (sub σ k t) (sub σ k u) :=
  conv_map (F := sub σ k) (fun s => step_sub s σ k) h

/-- Pointwise convertible substitutions give convertible results. -/
theorem conv_sub_pt {σ σ' : Nat → Tm} (h : ∀ i, Conv (σ i) (σ' i)) : ∀ (t : Tm) (k : Nat),
    Conv (sub σ k t) (sub σ' k t)
  | srt _, _ => .refl _
  | var i, k => by
    by_cases h1 : i < k
    · simp only [sub, h1, if_true]; exact .refl _
    · simp only [sub, h1, if_false]; exact conv_lift (h _) k 0
  | pi A B, k => (conv_map (F := fun x => pi x (sub σ (k + 1) B)) (fun s => Step.piL _ s) (conv_sub_pt h A k)).trans
      (conv_map (F := fun x => pi (sub σ' k A) x) (fun s => Step.piR _ s) (conv_sub_pt h B (k + 1)))
  | lam A B, k => (conv_map (F := fun x => lam x (sub σ (k + 1) B)) (fun s => Step.lamL _ s) (conv_sub_pt h A k)).trans
      (conv_map (F := fun x => lam (sub σ' k A) x) (fun s => Step.lamR _ s) (conv_sub_pt h B (k + 1)))
  | app f a, k => (conv_map (F := fun x => app x (sub σ k a)) (fun s => Step.appL _ s) (conv_sub_pt h f k)).trans
      (conv_map (F := fun x => app (sub σ' k f) x) (fun s => Step.appR _ s) (conv_sub_pt h a k))
  | nat, _ => .refl _
  | zero, _ => .refl _
  | succ n, k => conv_map (F := succ) (fun s => Step.succ s) (conv_sub_pt h n k)
  | nrec P a f n, k =>
    (((conv_map (F := fun x => nrec x (sub σ k a) (sub σ k f) (sub σ k n)) (fun s => Step.recP _ _ _ s)
      (conv_sub_pt h P k)).trans
      (conv_map (F := fun x => nrec (sub σ' k P) x (sub σ k f) (sub σ k n)) (fun s => Step.recA _ _ _ s)
        (conv_sub_pt h a k))).trans
      (conv_map (F := fun x => nrec (sub σ' k P) (sub σ' k a) x (sub σ k n)) (fun s => Step.recF _ _ _ s)
        (conv_sub_pt h f k))).trans
      (conv_map (F := fun x => nrec (sub σ' k P) (sub σ' k a) (sub σ' k f) x) (fun s => Step.recN _ _ _ s)
        (conv_sub_pt h n k))
  | ncase A B n, k =>
    ((conv_map (F := fun x => ncase x (sub σ k B) (sub σ k n)) (fun s => Step.caseA _ _ s) (conv_sub_pt h A k)).trans
      (conv_map (F := fun x => ncase (sub σ' k A) x (sub σ k n)) (fun s => Step.caseB _ _ s)
        (conv_sub_pt h B k))).trans
      (conv_map (F := fun x => ncase (sub σ' k A) (sub σ' k B) x) (fun s => Step.caseN _ _ s) (conv_sub_pt h n k))

/-! ## Classes -/

theorem lamPL_ax {s₁ s₂ : Nat} (h : lamPL.ax s₁ = some s₂) : s₁ = 0 ∧ s₂ = 1 := by
  simp only [lamPL] at h
  by_cases h0 : s₁ = 0
  · simp only [h0, if_true, Option.some.injEq] at h; exact ⟨h0, h.symm⟩
  · simp only [h0, if_false] at h; exact nomatch h

theorem lamPL_rl {a b c : Nat} (h : lamPL.rl a b = some c) :
    (b = 0 ∧ a ≤ 1 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 1) := by
  simp only [lamPL] at h
  by_cases h0 : b = 0 ∧ a ≤ 1
  · simp only [h0, and_self, if_true, Option.some.injEq] at h; exact Or.inl ⟨h0.1, h0.2, h.symm⟩
  · by_cases h1 : a = 0 ∧ b = 1
    · obtain ⟨rfl, rfl⟩ := h1
      exact Or.inr ⟨rfl, rfl, by simp at h; omega⟩
    · simp only [h0, h1, if_false] at h; exact nomatch h

/-- Push a value for the new innermost variable. -/
def bc (b : Bool) (m : Nat → Bool) : Nat → Bool
  | 0 => b
  | i + 1 => m i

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
  | ncase {m : Nat → Bool} {A B n : Tm} : CK false m A → CK false m B → CK false m (ncase A B n)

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
  | ncase _ _ _ _ => rfl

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
  | _, ncase _ _ _ => rfl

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
  | ncase _ _ ihA ihB => intro M c j hlo hhi; exact CK.ncase (ihA M c j hlo hhi) (ihB M c j hlo hhi)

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
  | ncase _ _ ihA ihB =>
    intro m M j a hlo hhi ha hm
    exact CK.ncase (ihA m M j a hlo hhi ha hm) (ihB m M j a hlo hhi ha hm)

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
  | ncase _ _ _ _ => intro _ _ _; rfl

theorem ck_inst0 {k : Bool} {m : Nat → Bool} {B : Tm} (h : CK k (bc false m) B) (a : Tm) : CK k m (inst 0 a B) :=
  ck_inst h m m 0 a (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun i hi h => by cases i with | zero => omega | succ i => exact h) (fun h => nomatch h) (fun i h => h)

/-- **A parallel step keeps the class.** -/
theorem ck_par {t u : Tm} (hp : Par t u) : ∀ {k : Bool} {m : Nat → Bool}, CK k m t → CK k m u := by
  induction hp with
  | srt s => intro k m h; exact h
  | var i => intro k m h; exact h
  | pi _ _ ihA ihB =>
    intro k m h
    cases h with
    | all hA hB => exact CK.all (ihA hA) (ihB hB)
    | arr hA hB => exact CK.arr (ihA hA) (ihB hB)
    | kpi hA hB => exact CK.kpi (ihA hA) (ihB hB)
  | lam _ _ _ ihb => intro k m h; cases h with | lam hb => exact CK.lam (ihb hb)
  | app _ _ ihf _ => intro k m h; cases h with | app hf => exact CK.app (ihf hf)
  | beta A _ _ ihb _ =>
    intro k m h
    cases h with
    | app hl => cases hl with | lam hb => exact ck_inst0 (ihb hb) _
  | nat => intro _ _ h; exact h
  | zero => intro _ _ h; cases h
  | succ _ _ => intro _ _ h; cases h
  | nrec _ _ _ _ _ _ _ _ => intro _ _ h; cases h
  | iz _ _ _ _ => intro _ _ h; cases h
  | is _ _ _ _ _ _ _ _ => intro _ _ h; cases h
  | ncase _ _ _ ihA ihB _ => intro k m h; cases h with | ncase hA hB => exact CK.ncase (ihA hA) (ihB hB)
  | cz _ _ ih => intro k m h; cases h with | ncase hA _ => exact ih hA
  | cs _ _ _ ihB _ => intro k m h; cases h with | ncase _ hB => exact CK.app (ihB hB)

theorem ck_star {t u : Tm} (hp : Star Par t u) {k : Bool} {m : Nat → Bool} (h : CK k m t) : CK k m u := by
  induction hp with
  | refl => exact h
  | tail _ p ih => exact ck_par p ih

theorem ck_conv {k k' : Bool} {m : Nat → Bool} {X Y : Tm} (hX : CK k m X) (hY : CK k' m Y) (h : Conv X Y) :
    k = k' := by
  obtain ⟨w, h1, h2⟩ := conv_join h
  exact ck_tag (ck_star h1 hX) (ck_star h2 hY)

theorem srt_par {s : Nat} {u : Tm} (h : Par (srt s) u) : u = srt s := by cases h; rfl

theorem star_srt {s : Nat} {w : Tm} (h : Star Par (srt s) w) : w = srt s := by
  induction h with
  | refl => rfl
  | tail _ p ih => subst ih; exact srt_par p

theorem srt1_conv {k : Bool} {m : Nat → Bool} {Y : Tm} (hY : CK k m Y) (h : Conv (srt 1) Y) : False := by
  obtain ⟨w, h1, h2⟩ := conv_join h
  have e := star_srt h1
  subst e
  exact nomatch ck_star h2 hY

/-! ## Shapes of judgements -/

/-- `true` at the constructor variables of `Γ` (entries that are kinds). -/
def maskP : List Tm → Nat → Bool
  | [] => fun _ => false
  | A :: Γ => bc (isKind A) (maskP Γ)

/-- A judgement: a kind of `□`, a constructor of a kind, or a term of a type. -/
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

theorem shapeP_kind {m : Nat → Bool} {a A : Tm} (h : ShapeP m a A) (hA : CK true m A) : CK false m a := by
  rcases h with ⟨rfl, _⟩ | ⟨_, h⟩ | h
  · exact nomatch hA
  · exact h
  · exact nomatch ck_tag hA h

/-- **Every judgement of `lamPL` has a shape.** -/
theorem lamPL_shape {Γ : List Tm} {t T : Tm} (d : Der lamPL Γ t T) : ShapeP (maskP Γ) t T := by
  induction d with
  | ax h =>
    obtain ⟨rfl, rfl⟩ := lamPL_ax h
    exact Or.inl ⟨rfl, CK.star⟩
  | @start Γ A s _ ih =>
    have hm : ∀ i, maskP Γ i = true → maskP (A :: Γ) (i + 1) = true := fun i h => h
    rcases shapeP_sort ih with ⟨_, hA⟩ | ⟨_, hA⟩
    · refine Or.inr (Or.inl ⟨lift1 hm hA, CK.var ?_⟩)
      simp only [maskP, ck_kind hA, bc]
    · exact Or.inr (Or.inr (lift1 hm hA))
  | @weak Γ t T A s _ _ ih1 _ =>
    have hm : ∀ i, maskP Γ i = true → maskP (A :: Γ) (i + 1) = true := fun i h => h
    rcases ih1 with ⟨rfl, ht⟩ | ⟨hT, ht⟩ | hT
    · exact Or.inl ⟨rfl, lift1 hm ht⟩
    · exact Or.inr (Or.inl ⟨lift1 hm hT, lift1 hm ht⟩)
    · exact Or.inr (Or.inr (lift1 hm hT))
  | @prod Γ A B s₁ s₂ s₃ _ _ hr ih1 ih2 =>
    rcases lamPL_rl hr with ⟨rfl, ha, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine Or.inr (Or.inl ⟨CK.star, ?_⟩)
      rcases shapeP_sort ih1 with ⟨_, hA⟩ | ⟨_, hA⟩
      · rcases shapeP_sort ih2 with ⟨h, _⟩ | ⟨_, hB⟩
        · exact nomatch h
        · rw [maskP_cons hA] at hB; exact CK.all hA hB
      · rcases shapeP_sort ih2 with ⟨h, _⟩ | ⟨_, hB⟩
        · exact nomatch h
        · rw [maskP_cons hA] at hB; exact CK.arr hA hB
    · refine Or.inl ⟨rfl, ?_⟩
      rcases shapeP_sort ih1 with ⟨h, _⟩ | ⟨_, hA⟩
      · exact nomatch h
      · rcases shapeP_sort ih2 with ⟨_, hB⟩ | ⟨h, _⟩
        · rw [maskP_cons hA] at hB; exact CK.kpi hA hB
        · exact nomatch h
  | @app Γ f a A B _ _ ih1 ih2 =>
    rcases ih1 with ⟨h, _⟩ | ⟨hP, hf⟩ | hP
    · exact nomatch h
    · cases hP with
      | kpi hA hK => exact Or.inr (Or.inl ⟨ck_inst0 hK a, CK.app hf⟩)
    · cases hP with
      | all hA hB =>
        have ha := shapeP_kind ih2 hA
        refine Or.inr (Or.inr ?_)
        exact ck_inst hB (maskP Γ) (maskP Γ) 0 a (fun _ h => absurd h (Nat.not_lt_zero _))
          (fun i hi h => by cases i with | zero => omega | succ i => exact h) (fun _ => ha) (fun i h => h)
      | arr hA hB => exact Or.inr (Or.inr (ck_inst0 hB a))
  | @abs Γ A b B s _ _ ih1 ih2 =>
    rcases shapeP_sort ih2 with ⟨_, hP⟩ | ⟨_, hP⟩
    · cases hP with
      | kpi hA hK =>
        have hb : CK false (maskP (A :: Γ)) b := by
          rw [maskP_cons hA] at ih1 ⊢
          exact shapeP_kind ih1 hK
        rw [maskP_cons hA] at hb
        exact Or.inr (Or.inl ⟨CK.kpi hA hK, CK.lam hb⟩)
    · exact Or.inr (Or.inr hP)
  | @conv Γ t A B s _ hc _ ih1 ih2 =>
    obtain ⟨kB, hB⟩ := ck_sort ih2
    rcases ih1 with ⟨rfl, _⟩ | ⟨hA, ht⟩ | hA
    · exact (srt1_conv hB hc).elim
    · have e := ck_conv hA hB hc
      subst e
      exact Or.inr (Or.inl ⟨hB, ht⟩)
    · have e := ck_conv hA hB hc
      subst e
      exact Or.inr (Or.inr hB)
  | nat => exact Or.inr (Or.inl ⟨CK.star, CK.nat⟩)
  | zero => exact Or.inr (Or.inr CK.nat)
  | succ _ _ => exact Or.inr (Or.inr CK.nat)
  | @nrec Γ P a f n _ _ _ _ ihP _ _ _ =>
    have hP : CK false (maskP Γ) P := by
      rcases ihP with ⟨h, _⟩ | ⟨_, h⟩ | h
      · exact nomatch h
      · exact h
      · cases h with
        | all _ h2 => cases h2
        | arr _ h2 => cases h2
    exact Or.inr (Or.inr (CK.app hP))
  | @ncase Γ A B n _ _ _ ihA ihB _ =>
    have hA : CK false (maskP Γ) A := by
      rcases shapeP_sort ihA with ⟨h, _⟩ | ⟨_, h⟩
      · exact nomatch h
      · exact h
    have hB : CK false (maskP Γ) B := by
      rcases ihB with ⟨h, _⟩ | ⟨_, h⟩ | h
      · exact nomatch h
      · exact h
      · cases h with
        | all _ h2 => cases h2
        | arr _ h2 => cases h2
    exact Or.inr (Or.inl ⟨CK.star, CK.ncase hA hB⟩)

end TDLean.TypeSys.PL
