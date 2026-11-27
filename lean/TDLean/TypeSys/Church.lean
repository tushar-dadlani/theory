/-
  TDLean.TypeSys.Church -- **Church–Rosser for β-reduction on raw terms** (Tait–Martin-Löf, Takahashi).

  * the de Bruijn lemmas: `lift_fuse`, `lift_comm`, `inst_lift_skip`, `lift_inst`, `inst_lift_comm`, and the
    substitution lemma **`inst_inst`**;
  * parallel reduction `Par`, stable under lifting and instantiation (`par_lift`, `par_inst`);
  * the complete development `dev` and the triangle `par_triangle`, hence confluence of `Par*` (`par_confl`);
  * **`conv_join`**: β-convertible terms have a common reduct.
-/
import TDLean.TypeSys.Pts

namespace TDLean.TypeSys

open Tm

/-! ## Lifting and instantiation lemmas -/

namespace Tm

theorem lift_zero : ∀ (c : Nat) (t : Tm), lift 0 c t = t
  | _, srt _ => rfl
  | c, var i => by by_cases h : i < c <;> simp [lift, h]
  | c, pi A B => by simp only [lift, lift_zero c A, lift_zero (c + 1) B]
  | c, lam A B => by simp only [lift, lift_zero c A, lift_zero (c + 1) B]
  | c, app f a => by simp only [lift, lift_zero c f, lift_zero c a]

/-- Fusion: `c ≤ c' ≤ c + d`. -/
theorem lift_fuse (d d' : Nat) : ∀ (c c' : Nat) (t : Tm), c ≤ c' → c' ≤ c + d →
    lift d' c' (lift d c t) = lift (d + d') c t
  | _, _, srt _, _, _ => rfl
  | c, c', var i, h1, h2 => by
    by_cases h : i < c
    · have h' : i < c' := by omega
      simp only [lift, h, h', if_true]
    · have h' : ¬ i + d < c' := by omega
      simp only [lift, h, h', if_false]; congr 1; omega
  | c, c', pi A B, h1, h2 => by
    simp only [lift, lift_fuse d d' c c' A h1 h2, lift_fuse d d' (c + 1) (c' + 1) B (by omega) (by omega)]
  | c, c', lam A B, h1, h2 => by
    simp only [lift, lift_fuse d d' c c' A h1 h2, lift_fuse d d' (c + 1) (c' + 1) B (by omega) (by omega)]
  | c, c', app f a, h1, h2 => by simp only [lift, lift_fuse d d' c c' f h1 h2, lift_fuse d d' c c' a h1 h2]

/-- Commutation: `c' ≤ c`. -/
theorem lift_comm (d d' : Nat) : ∀ (c c' : Nat) (t : Tm), c' ≤ c →
    lift d (c + d') (lift d' c' t) = lift d' c' (lift d c t)
  | _, _, srt _, _ => rfl
  | c, c', var i, h1 => by
    by_cases ha : i < c'
    · have hb : i < c := by omega
      have hc : i < c + d' := by omega
      simp only [lift, ha, hb, hc, if_true]
    · by_cases hb : i < c
      · have hc : i + d' < c + d' := by omega
        simp only [lift, ha, hb, hc, if_true, if_false]
      · have hc : ¬ i + d' < c + d' := by omega
        have hd : ¬ i + d < c' := by omega
        simp only [lift, ha, hb, hc, hd, if_false]; congr 1; omega
  | c, c', pi A B, h1 => by
    have := lift_comm d d' (c + 1) (c' + 1) B (by omega)
    rw [show c + 1 + d' = c + d' + 1 by omega] at this
    simp only [lift, lift_comm d d' c c' A h1, this]
  | c, c', lam A B, h1 => by
    have := lift_comm d d' (c + 1) (c' + 1) B (by omega)
    rw [show c + 1 + d' = c + d' + 1 by omega] at this
    simp only [lift, lift_comm d d' c c' A h1, this]
  | c, c', app f a, h1 => by simp only [lift, lift_comm d d' c c' f h1, lift_comm d d' c c' a h1]

/-- Instantiating a variable that the lift skipped: `c ≤ j ≤ c + d`. -/
theorem inst_lift_skip (s : Tm) (d : Nat) : ∀ (c j : Nat) (t : Tm), c ≤ j → j ≤ c + d →
    inst j s (lift (d + 1) c t) = lift d c t
  | _, _, srt _, _, _ => rfl
  | c, j, var i, h1, h2 => by
    by_cases h : i < c
    · have h' : i < j := by omega
      simp only [lift, inst, h, h', if_true]
    · have h' : ¬ i + (d + 1) < j := by omega
      have h'' : ¬ i + (d + 1) = j := by omega
      simp only [lift, inst, h, h', h'', if_false]; congr 1
  | c, j, pi A B, h1, h2 => by
    simp only [lift, inst, inst_lift_skip s d c j A h1 h2,
      inst_lift_skip s d (c + 1) (j + 1) B (by omega) (by omega)]
  | c, j, lam A B, h1, h2 => by
    simp only [lift, inst, inst_lift_skip s d c j A h1 h2,
      inst_lift_skip s d (c + 1) (j + 1) B (by omega) (by omega)]
  | c, j, app f a, h1, h2 => by
    simp only [lift, inst, inst_lift_skip s d c j f h1 h2, inst_lift_skip s d c j a h1 h2]

/-- Lifting past an instantiation: `j ≤ c`. -/
theorem lift_inst (d : Nat) : ∀ (c j : Nat) (s t : Tm), j ≤ c →
    lift d c (inst j s t) = inst j (lift d (c - j) s) (lift d (c + 1) t)
  | _, _, _, srt _, _ => rfl
  | c, j, s, var i, h1 => by
    by_cases ha : i < j
    · have hb : i < c := by omega
      have hc : i < c + 1 := by omega
      simp only [inst, lift, ha, hb, hc, if_true]
    · by_cases hb : i = j
      · subst hb
        have hc : i < c + 1 := by omega
        simp only [inst, lift, ha, hc, if_true, if_false]
        have := lift_comm d i (c - i) 0 s (Nat.zero_le _)
        rw [show c - i + i = c by omega] at this
        exact this
      · by_cases hc : i < c + 1
        · have hd : i - 1 < c := by omega
          simp only [inst, lift, ha, hb, hc, hd, if_true, if_false]
        · have hd : ¬ i - 1 < c := by omega
          have he : ¬ i + d < j := by omega
          have hf : ¬ i + d = j := by omega
          simp only [inst, lift, ha, hb, hc, hd, he, hf, if_false]; congr 1; omega
  | c, j, s, pi A B, h1 => by
    have := lift_inst d (c + 1) (j + 1) s B (by omega)
    rw [show c + 1 - (j + 1) = c - j by omega] at this
    simp only [inst, lift, lift_inst d c j s A h1, this]
  | c, j, s, lam A B, h1 => by
    have := lift_inst d (c + 1) (j + 1) s B (by omega)
    rw [show c + 1 - (j + 1) = c - j by omega] at this
    simp only [inst, lift, lift_inst d c j s A h1, this]
  | c, j, s, app f a, h1 => by simp only [inst, lift, lift_inst d c j s f h1, lift_inst d c j s a h1]

/-- Instantiating through a lift: `c ≤ k`. -/
theorem inst_lift_comm (s : Tm) (j : Nat) : ∀ (k c : Nat) (a : Tm), c ≤ k →
    inst (k + j) s (lift j c a) = lift j c (inst k s a)
  | _, _, srt _, _ => rfl
  | k, c, var i, h1 => by
    by_cases ha : i < c
    · have hb : i < k + j := by omega
      have hc : i < k := by omega
      simp only [lift, inst, ha, hb, hc, if_true]
    · by_cases hb : i < k
      · have hc : i + j < k + j := by omega
        simp only [lift, inst, ha, hb, hc, if_true, if_false]
      · by_cases hc : i = k
        · subst hc
          have hd : ¬ i + j < i + j := Nat.lt_irrefl _
          simp only [lift, inst, ha, hb, hd, if_true, if_false]
          rw [lift_fuse i j 0 c s (Nat.zero_le _) (by omega), Nat.add_comm i j]
        · have hd : ¬ i + j < k + j := by omega
          have he : ¬ i + j = k + j := by omega
          have hf : ¬ i - 1 < c := by omega
          simp only [lift, inst, ha, hb, hc, hd, he, hf, if_false]; congr 1; omega
  | k, c, pi A B, h1 => by
    have := inst_lift_comm s j (k + 1) (c + 1) B (by omega)
    rw [show k + 1 + j = k + j + 1 by omega] at this
    simp only [lift, inst, inst_lift_comm s j k c A h1, this]
  | k, c, lam A B, h1 => by
    have := inst_lift_comm s j (k + 1) (c + 1) B (by omega)
    rw [show k + 1 + j = k + j + 1 by omega] at this
    simp only [lift, inst, inst_lift_comm s j k c A h1, this]
  | k, c, app f a, h1 => by simp only [lift, inst, inst_lift_comm s j k c f h1, inst_lift_comm s j k c a h1]

/-- **The substitution lemma**: `j ≤ k`. -/
theorem inst_inst (s : Tm) : ∀ (k j : Nat) (a b : Tm), j ≤ k →
    inst k s (inst j a b) = inst j (inst (k - j) s a) (inst (k + 1) s b)
  | _, _, _, srt _, _ => rfl
  | k, j, a, var i, h1 => by
    by_cases ha : i < j
    · have hb : i < k := by omega
      have hc : i < k + 1 := by omega
      simp only [inst, ha, hb, hc, if_true]
    · by_cases hb : i = j
      · subst hb
        have hc : i < k + 1 := by omega
        simp only [inst, ha, hc, if_true, if_false]
        have := inst_lift_comm s i (k - i) 0 a (Nat.zero_le _)
        rw [show k - i + i = k by omega] at this
        exact this
      · by_cases hc : i < k + 1
        · have hd : i - 1 < k := by omega
          simp only [inst, ha, hb, hc, hd, if_true, if_false]
        · by_cases hd : i = k + 1
          · subst hd
            have he : ¬ k + 1 - 1 < k := by omega
            simp only [inst, ha, hb, hc, Nat.lt_irrefl, if_true, if_false, Nat.add_sub_cancel]
            exact (inst_lift_skip (inst (k - j) s a) k 0 j s (Nat.zero_le _) (by omega)).symm
          · have he : ¬ i - 1 < k := by omega
            have hf : ¬ i - 1 = k := by omega
            have hg : ¬ i - 1 < j := by omega
            have hh : ¬ i - 1 = j := by omega
            simp only [inst, ha, hb, hc, hd, he, hf, hg, hh, if_false]
  | k, j, a, pi A B, h1 => by
    have := inst_inst s (k + 1) (j + 1) a B (by omega)
    rw [show k + 1 - (j + 1) = k - j by omega] at this
    simp only [inst, inst_inst s k j a A h1, this]
  | k, j, a, lam A B, h1 => by
    have := inst_inst s (k + 1) (j + 1) a B (by omega)
    rw [show k + 1 - (j + 1) = k - j by omega] at this
    simp only [inst, inst_inst s k j a A h1, this]
  | k, j, a, app f x, h1 => by simp only [inst, inst_inst s k j a f h1, inst_inst s k j a x h1]

end Tm

/-! ## Parallel reduction and Church–Rosser -/

/-- Parallel reduction. -/
inductive Par : Tm → Tm → Prop where
  | srt (s : Nat) : Par (srt s) (srt s)
  | var (i : Nat) : Par (var i) (var i)
  | pi {A A' B B' : Tm} : Par A A' → Par B B' → Par (pi A B) (pi A' B')
  | lam {A A' b b' : Tm} : Par A A' → Par b b' → Par (lam A b) (lam A' b')
  | app {f f' a a' : Tm} : Par f f' → Par a a' → Par (app f a) (app f' a')
  | beta (A : Tm) {b b' a a' : Tm} : Par b b' → Par a a' → Par (app (lam A b) a) (inst 0 a' b')

theorem par_rfl : ∀ t : Tm, Par t t
  | .srt s => Par.srt s
  | .var i => Par.var i
  | .pi A B => Par.pi (par_rfl A) (par_rfl B)
  | .lam A b => Par.lam (par_rfl A) (par_rfl b)
  | .app f a => Par.app (par_rfl f) (par_rfl a)

theorem par_of_step {t u : Tm} (h : Step t u) : Par t u := by
  induction h with
  | beta A b a => exact Par.beta A (par_rfl b) (par_rfl a)
  | piL B _ ih => exact Par.pi ih (par_rfl B)
  | piR A _ ih => exact Par.pi (par_rfl A) ih
  | lamL b _ ih => exact Par.lam ih (par_rfl b)
  | lamR A _ ih => exact Par.lam (par_rfl A) ih
  | appL a _ ih => exact Par.app ih (par_rfl a)
  | appR f _ ih => exact Par.app (par_rfl f) ih

theorem par_lift {t t' : Tm} (h : Par t t') : ∀ (d c : Nat), Par (lift d c t) (lift d c t') := by
  induction h with
  | srt s => intro d c; exact Par.srt s
  | var i => intro d c; exact par_rfl _
  | pi _ _ ih1 ih2 => intro d c; exact Par.pi (ih1 d c) (ih2 d (c + 1))
  | lam _ _ ih1 ih2 => intro d c; exact Par.lam (ih1 d c) (ih2 d (c + 1))
  | app _ _ ih1 ih2 => intro d c; exact Par.app (ih1 d c) (ih2 d c)
  | @beta A b b' a a' _ _ ih1 ih2 =>
    intro d c
    have e := lift_inst d c 0 a' b' (Nat.zero_le _)
    rw [Nat.sub_zero] at e
    show Par (Tm.app (Tm.lam (Tm.lift d c A) (Tm.lift d (c + 1) b)) (Tm.lift d c a)) _
    rw [e]
    exact Par.beta _ (ih1 d (c + 1)) (ih2 d c)

theorem par_inst {t t' : Tm} (h : Par t t') : ∀ {s s' : Tm}, Par s s' → ∀ (j : Nat),
    Par (inst j s t) (inst j s' t') := by
  induction h with
  | srt n => intro s s' _ j; exact Par.srt n
  | var i =>
    intro s s' hs j
    by_cases ha : i < j
    · simp only [Tm.inst, ha, if_true]; exact Par.var i
    · by_cases hb : i = j
      · subst hb; simp only [Tm.inst, Nat.lt_irrefl, ↓reduceIte]; exact par_lift hs i 0
      · simp only [Tm.inst, ha, hb, if_false]; exact Par.var _
  | pi _ _ ih1 ih2 => intro s s' hs j; exact Par.pi (ih1 hs j) (ih2 hs (j + 1))
  | lam _ _ ih1 ih2 => intro s s' hs j; exact Par.lam (ih1 hs j) (ih2 hs (j + 1))
  | app _ _ ih1 ih2 => intro s s' hs j; exact Par.app (ih1 hs j) (ih2 hs j)
  | @beta A b b' a a' _ _ ih1 ih2 =>
    intro s s' hs j
    have e := inst_inst s' j 0 a' b' (Nat.zero_le _)
    rw [Nat.sub_zero] at e
    show Par (Tm.app (Tm.lam (Tm.inst j s A) (Tm.inst (j + 1) s b)) (Tm.inst j s a)) _
    rw [e]
    exact Par.beta _ (ih1 hs (j + 1)) (ih2 hs j)

/-- The complete development: contract every redex present in `t`. -/
def dev : Tm → Tm
  | srt s => srt s
  | var i => var i
  | pi A B => pi (dev A) (dev B)
  | lam A b => lam (dev A) (dev b)
  | app (lam _ b) a => inst 0 (dev a) (dev b)
  | app f a => app (dev f) (dev a)

theorem par_triangle {t t' : Tm} (h : Par t t') : Par t' (dev t) := by
  induction h with
  | srt s => exact Par.srt s
  | var i => exact Par.var i
  | pi _ _ ih1 ih2 => exact Par.pi ih1 ih2
  | lam _ _ ih1 ih2 => exact Par.lam ih1 ih2
  | @app f f' a a' hf _ ih1 ih2 =>
    cases f with
    | lam A b =>
      cases hf with
      | lam _ _ =>
        cases ih1 with
        | lam _ hb => exact Par.beta _ hb ih2
    | srt _ => exact Par.app ih1 ih2
    | var _ => exact Par.app ih1 ih2
    | pi _ _ => exact Par.app ih1 ih2
    | app _ _ => exact Par.app ih1 ih2
  | beta A _ _ ih1 ih2 => exact par_inst ih1 ih2 0

/-- Reflexive-transitive closure. -/
inductive Star (R : Tm → Tm → Prop) : Tm → Tm → Prop where
  | refl (t : Tm) : Star R t t
  | tail {t u v : Tm} : Star R t u → R u v → Star R t v

theorem Star.trans {R : Tm → Tm → Prop} {t u v : Tm} (h1 : Star R t u) (h2 : Star R u v) : Star R t v := by
  induction h2 with
  | refl => exact h1
  | tail _ h ih => exact Star.tail ih h

theorem Star.single {R : Tm → Tm → Prop} {t u : Tm} (h : R t u) : Star R t u := Star.tail (Star.refl t) h

/-- One parallel step against many: the strip lemma. -/
theorem par_strip {t u v : Tm} (h1 : Par t u) (h2 : Star Par t v) : ∃ w, Star Par u w ∧ Par v w := by
  induction h2 generalizing u with
  | refl => exact ⟨u, Star.refl u, h1⟩
  | @tail y z _ hyz ih =>
    obtain ⟨w, hw1, hw2⟩ := ih h1
    exact ⟨dev y, Star.tail hw1 (par_triangle hw2), par_triangle hyz⟩

theorem par_confl {t u v : Tm} (h1 : Star Par t u) (h2 : Star Par t v) : ∃ w, Star Par u w ∧ Star Par v w := by
  induction h1 generalizing v with
  | refl => exact ⟨v, h2, Star.refl v⟩
  | @tail y z _ hyz ih =>
    obtain ⟨w, hw1, hw2⟩ := ih h2
    obtain ⟨w', hw1', hw2'⟩ := par_strip hyz hw1
    exact ⟨w', hw1', Star.tail hw2 hw2'⟩

/-- Joinability. -/
def Join (t u : Tm) : Prop := ∃ w, Star Par t w ∧ Star Par u w

/-- **Church–Rosser**: convertible terms have a common parallel reduct. -/
theorem conv_join {t u : Tm} (h : Conv t u) : Join t u := by
  induction h with
  | refl t => exact ⟨t, Star.refl t, Star.refl t⟩
  | step h => exact ⟨_, Star.single (par_of_step h), Star.refl _⟩
  | symm _ ih => obtain ⟨w, h1, h2⟩ := ih; exact ⟨w, h2, h1⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨w1, a1, b1⟩ := ih1
    obtain ⟨w2, a2, b2⟩ := ih2
    obtain ⟨w, c1, c2⟩ := par_confl b1 a2
    exact ⟨w, Star.trans a1 c1, Star.trans b2 c2⟩

end TDLean.TypeSys
