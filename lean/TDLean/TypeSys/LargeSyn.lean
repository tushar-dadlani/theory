/-
  TDLean.TypeSys.LargeSyn -- **terms with `nat`, its recursor and a type-level case analysis (large elimination);
  Church–Rosser for β and ι**.

  The syntax of `NatSyn.lean` (the type `nat`, the constructors `zero` and `succ n`, the dependent recursor
  `nrec P a f n`) extended by one former: the case analysis `ncase A B n` (zero case `A`, successor case `B`,
  scrutinee `n`), meant to compute a *type* from a number. Besides β there are four ι-rules:
  `nrec P a f zero → a`, `nrec P a f (succ n) → f n (nrec P a f n)`, `ncase A B zero → A` and
  `ncase A B (succ n) → B n`.

  * the de Bruijn lemmas (`lift_fuse`, `lift_comm`, `inst_lift_skip`, `lift_inst`, `inst_lift_comm`, `inst_inst`),
    as in `Church.lean` with the new cases;
  * parallel βι-reduction `Par`, stable under lifting and instantiation;
  * the complete development `dev` (β- and ι-redexes) and the triangle `par_triangle`; **`conv_join`**:
    βι-convertible terms have a common reduct;
  * **`num_inj`**: the numerals `succⁿ zero` are pairwise not convertible.

  A separate namespace `PL`, so the names of `Pts.lean` and `NatSyn.lean` are free.
-/
namespace TDLean.TypeSys.PL

/-- Terms of `λP2` with a primitive `Nat` and a type-level case analysis, de Bruijn indices. -/
inductive Tm where
  | srt (s : Nat)
  | var (i : Nat)
  | pi (A B : Tm)
  | lam (A b : Tm)
  | app (f a : Tm)
  | nat
  | zero
  | succ (n : Tm)
  | nrec (P a f n : Tm)
  | ncase (A B n : Tm)

namespace Tm

/-- `lift d c t`: add `d` to every variable of `t` at or above `c`. -/
def lift (d c : Nat) : Tm → Tm
  | srt s => srt s
  | var i => if i < c then var i else var (i + d)
  | pi A B => pi (lift d c A) (lift d (c + 1) B)
  | lam A b => lam (lift d c A) (lift d (c + 1) b)
  | app f a => app (lift d c f) (lift d c a)
  | nat => nat
  | zero => zero
  | succ n => succ (lift d c n)
  | nrec P a f n => nrec (lift d c P) (lift d c a) (lift d c f) (lift d c n)
  | ncase A B n => ncase (lift d c A) (lift d c B) (lift d c n)

/-- `inst j s t`: replace variable `j` of `t` by `s` (lifted under the `j` binders), lower the variables above `j`. -/
def inst (j : Nat) (s : Tm) : Tm → Tm
  | srt n => srt n
  | var i => if i < j then var i else if i = j then lift j 0 s else var (i - 1)
  | pi A B => pi (inst j s A) (inst (j + 1) s B)
  | lam A b => lam (inst j s A) (inst (j + 1) s b)
  | app f a => app (inst j s f) (inst j s a)
  | nat => nat
  | zero => zero
  | succ n => succ (inst j s n)
  | nrec P a f n => nrec (inst j s P) (inst j s a) (inst j s f) (inst j s n)
  | ncase A B n => ncase (inst j s A) (inst j s B) (inst j s n)

theorem lift_lift (a b : Nat) : ∀ (c : Nat) (t : Tm), lift a c (lift b c t) = lift (a + b) c t
  | _, srt _ => rfl
  | c, var i => by
    by_cases h : i < c
    · simp only [lift, h, if_true]
    · have h' : ¬ i + b < c := by omega
      simp only [lift, h, h', if_false]; congr 1; omega
  | c, pi A B => by simp only [lift, lift_lift a b c A, lift_lift a b (c + 1) B]
  | c, lam A B => by simp only [lift, lift_lift a b c A, lift_lift a b (c + 1) B]
  | c, app f x => by simp only [lift, lift_lift a b c f, lift_lift a b c x]
  | _, nat => rfl
  | _, zero => rfl
  | c, succ n => by simp only [lift, lift_lift a b c n]
  | c, nrec P x f n => by
    simp only [lift, lift_lift a b c P, lift_lift a b c x, lift_lift a b c f, lift_lift a b c n]
  | c, ncase A B n => by simp only [lift, lift_lift a b c A, lift_lift a b c B, lift_lift a b c n]

theorem lift_zero : ∀ (c : Nat) (t : Tm), lift 0 c t = t
  | _, srt _ => rfl
  | c, var i => by by_cases h : i < c <;> simp [lift, h]
  | c, pi A B => by simp only [lift, lift_zero c A, lift_zero (c + 1) B]
  | c, lam A B => by simp only [lift, lift_zero c A, lift_zero (c + 1) B]
  | c, app f a => by simp only [lift, lift_zero c f, lift_zero c a]
  | _, nat => rfl
  | _, zero => rfl
  | c, succ n => by simp only [lift, lift_zero c n]
  | c, nrec P a f n => by simp only [lift, lift_zero c P, lift_zero c a, lift_zero c f, lift_zero c n]
  | c, ncase A B n => by simp only [lift, lift_zero c A, lift_zero c B, lift_zero c n]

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
  | _, _, nat, _, _ => rfl
  | _, _, zero, _, _ => rfl
  | c, c', succ n, h1, h2 => by simp only [lift, lift_fuse d d' c c' n h1 h2]
  | c, c', nrec P a f n, h1, h2 => by
    simp only [lift, lift_fuse d d' c c' P h1 h2, lift_fuse d d' c c' a h1 h2, lift_fuse d d' c c' f h1 h2,
      lift_fuse d d' c c' n h1 h2]
  | c, c', ncase A B n, h1, h2 => by
    simp only [lift, lift_fuse d d' c c' A h1 h2, lift_fuse d d' c c' B h1 h2, lift_fuse d d' c c' n h1 h2]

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
  | _, _, nat, _ => rfl
  | _, _, zero, _ => rfl
  | c, c', succ n, h1 => by simp only [lift, lift_comm d d' c c' n h1]
  | c, c', nrec P a f n, h1 => by
    simp only [lift, lift_comm d d' c c' P h1, lift_comm d d' c c' a h1, lift_comm d d' c c' f h1,
      lift_comm d d' c c' n h1]
  | c, c', ncase A B n, h1 => by
    simp only [lift, lift_comm d d' c c' A h1, lift_comm d d' c c' B h1, lift_comm d d' c c' n h1]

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
  | _, _, nat, _, _ => rfl
  | _, _, zero, _, _ => rfl
  | c, j, succ n, h1, h2 => by simp only [lift, inst, inst_lift_skip s d c j n h1 h2]
  | c, j, nrec P a f n, h1, h2 => by
    simp only [lift, inst, inst_lift_skip s d c j P h1 h2, inst_lift_skip s d c j a h1 h2,
      inst_lift_skip s d c j f h1 h2, inst_lift_skip s d c j n h1 h2]
  | c, j, ncase A B n, h1, h2 => by
    simp only [lift, inst, inst_lift_skip s d c j A h1 h2, inst_lift_skip s d c j B h1 h2,
      inst_lift_skip s d c j n h1 h2]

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
  | _, _, _, nat, _ => rfl
  | _, _, _, zero, _ => rfl
  | c, j, s, succ n, h1 => by simp only [inst, lift, lift_inst d c j s n h1]
  | c, j, s, nrec P a f n, h1 => by
    simp only [inst, lift, lift_inst d c j s P h1, lift_inst d c j s a h1, lift_inst d c j s f h1,
      lift_inst d c j s n h1]
  | c, j, s, ncase A B n, h1 => by
    simp only [inst, lift, lift_inst d c j s A h1, lift_inst d c j s B h1, lift_inst d c j s n h1]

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
  | _, _, nat, _ => rfl
  | _, _, zero, _ => rfl
  | k, c, succ n, h1 => by simp only [lift, inst, inst_lift_comm s j k c n h1]
  | k, c, nrec P a f n, h1 => by
    simp only [lift, inst, inst_lift_comm s j k c P h1, inst_lift_comm s j k c a h1,
      inst_lift_comm s j k c f h1, inst_lift_comm s j k c n h1]
  | k, c, ncase A B n, h1 => by
    simp only [lift, inst, inst_lift_comm s j k c A h1, inst_lift_comm s j k c B h1,
      inst_lift_comm s j k c n h1]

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
  | _, _, _, nat, _ => rfl
  | _, _, _, zero, _ => rfl
  | k, j, a, succ n, h1 => by simp only [inst, inst_inst s k j a n h1]
  | k, j, a, nrec P x f n, h1 => by
    simp only [inst, inst_inst s k j a P h1, inst_inst s k j a x h1, inst_inst s k j a f h1,
      inst_inst s k j a n h1]
  | k, j, a, ncase A B n, h1 => by
    simp only [inst, inst_inst s k j a A h1, inst_inst s k j a B h1, inst_inst s k j a n h1]

end Tm

open Tm

/-! ## Reduction and conversion -/

/-- One βι-step, anywhere in a term. -/
inductive Step : Tm → Tm → Prop where
  | beta (A b a : Tm) : Step (app (lam A b) a) (inst 0 a b)
  | iz (P a f : Tm) : Step (nrec P a f zero) a
  | is (P a f n : Tm) : Step (nrec P a f (succ n)) (app (app f n) (nrec P a f n))
  | piL {A A' : Tm} (B : Tm) : Step A A' → Step (pi A B) (pi A' B)
  | piR (A : Tm) {B B' : Tm} : Step B B' → Step (pi A B) (pi A B')
  | lamL {A A' : Tm} (b : Tm) : Step A A' → Step (lam A b) (lam A' b)
  | lamR (A : Tm) {b b' : Tm} : Step b b' → Step (lam A b) (lam A b')
  | appL {f f' : Tm} (a : Tm) : Step f f' → Step (app f a) (app f' a)
  | appR (f : Tm) {a a' : Tm} : Step a a' → Step (app f a) (app f a')
  | succ {n n' : Tm} : Step n n' → Step (succ n) (succ n')
  | recP {P P' : Tm} (a f n : Tm) : Step P P' → Step (nrec P a f n) (nrec P' a f n)
  | recA (P : Tm) {a a' : Tm} (f n : Tm) : Step a a' → Step (nrec P a f n) (nrec P a' f n)
  | recF (P a : Tm) {f f' : Tm} (n : Tm) : Step f f' → Step (nrec P a f n) (nrec P a f' n)
  | recN (P a f : Tm) {n n' : Tm} : Step n n' → Step (nrec P a f n) (nrec P a f n')
  | cz (A B : Tm) : Step (ncase A B zero) A
  | cs (A B n : Tm) : Step (ncase A B (succ n)) (app B n)
  | caseA {A A' : Tm} (B n : Tm) : Step A A' → Step (ncase A B n) (ncase A' B n)
  | caseB (A : Tm) {B B' : Tm} (n : Tm) : Step B B' → Step (ncase A B n) (ncase A B' n)
  | caseN (A B : Tm) {n n' : Tm} : Step n n' → Step (ncase A B n) (ncase A B n')

/-- βι-conversion: the equivalence relation generated by `Step`. -/
inductive Conv : Tm → Tm → Prop where
  | refl (t : Tm) : Conv t t
  | step {t u : Tm} : Step t u → Conv t u
  | symm {t u : Tm} : Conv t u → Conv u t
  | trans {t u v : Tm} : Conv t u → Conv u v → Conv t v

/-! ## Parallel reduction and Church–Rosser -/

/-- Parallel βι-reduction. -/
inductive Par : Tm → Tm → Prop where
  | srt (s : Nat) : Par (srt s) (srt s)
  | var (i : Nat) : Par (var i) (var i)
  | pi {A A' B B' : Tm} : Par A A' → Par B B' → Par (pi A B) (pi A' B')
  | lam {A A' b b' : Tm} : Par A A' → Par b b' → Par (lam A b) (lam A' b')
  | app {f f' a a' : Tm} : Par f f' → Par a a' → Par (app f a) (app f' a')
  | beta (A : Tm) {b b' a a' : Tm} : Par b b' → Par a a' → Par (app (lam A b) a) (inst 0 a' b')
  | nat : Par nat nat
  | zero : Par zero zero
  | succ {n n' : Tm} : Par n n' → Par (succ n) (succ n')
  | nrec {P P' a a' f f' n n' : Tm} : Par P P' → Par a a' → Par f f' → Par n n' →
      Par (nrec P a f n) (nrec P' a' f' n')
  | iz (P : Tm) {a a' : Tm} (f : Tm) : Par a a' → Par (nrec P a f zero) a'
  | is {P P' a a' f f' n n' : Tm} : Par P P' → Par a a' → Par f f' → Par n n' →
      Par (nrec P a f (succ n)) (app (app f' n') (nrec P' a' f' n'))
  | ncase {A A' B B' n n' : Tm} : Par A A' → Par B B' → Par n n' → Par (ncase A B n) (ncase A' B' n')
  | cz {A A' : Tm} (B : Tm) : Par A A' → Par (ncase A B zero) A'
  | cs (A : Tm) {B B' n n' : Tm} : Par B B' → Par n n' → Par (ncase A B (succ n)) (app B' n')

theorem par_rfl : ∀ t : Tm, Par t t
  | .srt s => Par.srt s
  | .var i => Par.var i
  | .pi A B => Par.pi (par_rfl A) (par_rfl B)
  | .lam A b => Par.lam (par_rfl A) (par_rfl b)
  | .app f a => Par.app (par_rfl f) (par_rfl a)
  | .nat => Par.nat
  | .zero => Par.zero
  | .succ n => Par.succ (par_rfl n)
  | .nrec P a f n => Par.nrec (par_rfl P) (par_rfl a) (par_rfl f) (par_rfl n)
  | .ncase A B n => Par.ncase (par_rfl A) (par_rfl B) (par_rfl n)

theorem par_of_step {t u : Tm} (h : Step t u) : Par t u := by
  induction h with
  | beta A b a => exact Par.beta A (par_rfl b) (par_rfl a)
  | iz P a f => exact Par.iz P f (par_rfl a)
  | is P a f n => exact Par.is (par_rfl P) (par_rfl a) (par_rfl f) (par_rfl n)
  | piL B _ ih => exact Par.pi ih (par_rfl B)
  | piR A _ ih => exact Par.pi (par_rfl A) ih
  | lamL b _ ih => exact Par.lam ih (par_rfl b)
  | lamR A _ ih => exact Par.lam (par_rfl A) ih
  | appL a _ ih => exact Par.app ih (par_rfl a)
  | appR f _ ih => exact Par.app (par_rfl f) ih
  | succ _ ih => exact Par.succ ih
  | recP a f n _ ih => exact Par.nrec ih (par_rfl a) (par_rfl f) (par_rfl n)
  | recA P f n _ ih => exact Par.nrec (par_rfl P) ih (par_rfl f) (par_rfl n)
  | recF P a n _ ih => exact Par.nrec (par_rfl P) (par_rfl a) ih (par_rfl n)
  | recN P a f _ ih => exact Par.nrec (par_rfl P) (par_rfl a) (par_rfl f) ih
  | cz A B => exact Par.cz B (par_rfl A)
  | cs A B n => exact Par.cs A (par_rfl B) (par_rfl n)
  | caseA B n _ ih => exact Par.ncase ih (par_rfl B) (par_rfl n)
  | caseB A n _ ih => exact Par.ncase (par_rfl A) ih (par_rfl n)
  | caseN A B _ ih => exact Par.ncase (par_rfl A) (par_rfl B) ih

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
  | nat => intro d c; exact Par.nat
  | zero => intro d c; exact Par.zero
  | succ _ ih => intro d c; exact Par.succ (ih d c)
  | nrec _ _ _ _ ih1 ih2 ih3 ih4 => intro d c; exact Par.nrec (ih1 d c) (ih2 d c) (ih3 d c) (ih4 d c)
  | iz P f _ ih => intro d c; exact Par.iz _ _ (ih d c)
  | is _ _ _ _ ih1 ih2 ih3 ih4 => intro d c; exact Par.is (ih1 d c) (ih2 d c) (ih3 d c) (ih4 d c)
  | ncase _ _ _ ih1 ih2 ih3 => intro d c; exact Par.ncase (ih1 d c) (ih2 d c) (ih3 d c)
  | cz B _ ih => intro d c; exact Par.cz _ (ih d c)
  | cs A _ _ ih1 ih2 => intro d c; exact Par.cs _ (ih1 d c) (ih2 d c)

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
  | nat => intro s s' _ j; exact Par.nat
  | zero => intro s s' _ j; exact Par.zero
  | succ _ ih => intro s s' hs j; exact Par.succ (ih hs j)
  | nrec _ _ _ _ ih1 ih2 ih3 ih4 => intro s s' hs j; exact Par.nrec (ih1 hs j) (ih2 hs j) (ih3 hs j) (ih4 hs j)
  | iz P f _ ih => intro s s' hs j; exact Par.iz _ _ (ih hs j)
  | is _ _ _ _ ih1 ih2 ih3 ih4 => intro s s' hs j; exact Par.is (ih1 hs j) (ih2 hs j) (ih3 hs j) (ih4 hs j)
  | ncase _ _ _ ih1 ih2 ih3 => intro s s' hs j; exact Par.ncase (ih1 hs j) (ih2 hs j) (ih3 hs j)
  | cz B _ ih => intro s s' hs j; exact Par.cz _ (ih hs j)
  | cs A _ _ ih1 ih2 => intro s s' hs j; exact Par.cs _ (ih1 hs j) (ih2 hs j)

/-- The complete development: contract every β- and ι-redex present in `t`. -/
def dev : Tm → Tm
  | srt s => srt s
  | var i => var i
  | pi A B => pi (dev A) (dev B)
  | lam A b => lam (dev A) (dev b)
  | app (lam _ b) a => inst 0 (dev a) (dev b)
  | app f a => app (dev f) (dev a)
  | nat => nat
  | zero => zero
  | succ n => succ (dev n)
  | nrec _ a _ zero => dev a
  | nrec P a f (succ n) => app (app (dev f) (dev n)) (nrec (dev P) (dev a) (dev f) (dev n))
  | nrec P a f n => nrec (dev P) (dev a) (dev f) (dev n)
  | ncase A _ zero => dev A
  | ncase _ B (succ n) => app (dev B) (dev n)
  | ncase A B n => ncase (dev A) (dev B) (dev n)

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
    | nat => exact Par.app ih1 ih2
    | zero => exact Par.app ih1 ih2
    | succ _ => exact Par.app ih1 ih2
    | nrec _ _ _ _ => exact Par.app ih1 ih2
    | ncase _ _ _ => exact Par.app ih1 ih2
  | beta A _ _ ih1 ih2 => exact par_inst ih1 ih2 0
  | nat => exact Par.nat
  | zero => exact Par.zero
  | succ _ ih => exact Par.succ ih
  | @nrec P P' a a' f f' n n' _ _ _ hn ih1 ih2 ih3 ih4 =>
    cases n with
    | zero => cases hn; exact Par.iz _ _ ih2
    | succ m =>
      cases hn with
      | succ _ => cases ih4 with
        | succ hm => exact Par.is ih1 ih2 ih3 hm
    | srt _ => exact Par.nrec ih1 ih2 ih3 ih4
    | var _ => exact Par.nrec ih1 ih2 ih3 ih4
    | pi _ _ => exact Par.nrec ih1 ih2 ih3 ih4
    | lam _ _ => exact Par.nrec ih1 ih2 ih3 ih4
    | app _ _ => exact Par.nrec ih1 ih2 ih3 ih4
    | nat => exact Par.nrec ih1 ih2 ih3 ih4
    | nrec _ _ _ _ => exact Par.nrec ih1 ih2 ih3 ih4
    | ncase _ _ _ => exact Par.nrec ih1 ih2 ih3 ih4
  | iz P f _ ih => exact ih
  | is _ _ _ _ ih1 ih2 ih3 ih4 => exact Par.app (Par.app ih3 ih4) (Par.nrec ih1 ih2 ih3 ih4)
  | @ncase A A' B B' n n' _ _ hn ih1 ih2 ih3 =>
    cases n with
    | zero => cases hn; exact Par.cz _ ih1
    | succ m =>
      cases hn with
      | succ _ => cases ih3 with
        | succ hm => exact Par.cs _ ih2 hm
    | srt _ => exact Par.ncase ih1 ih2 ih3
    | var _ => exact Par.ncase ih1 ih2 ih3
    | pi _ _ => exact Par.ncase ih1 ih2 ih3
    | lam _ _ => exact Par.ncase ih1 ih2 ih3
    | app _ _ => exact Par.ncase ih1 ih2 ih3
    | nat => exact Par.ncase ih1 ih2 ih3
    | nrec _ _ _ _ => exact Par.ncase ih1 ih2 ih3
    | ncase _ _ _ => exact Par.ncase ih1 ih2 ih3
  | cz B _ ih => exact ih
  | cs A _ _ ih1 ih2 => exact Par.app ih1 ih2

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

/-- **Church–Rosser** for βι: convertible terms have a common parallel reduct. -/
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

/-! ## Steps under lifting and instantiation -/

theorem step_lift {t u : Tm} (h : Step t u) : ∀ d c, Step (lift d c t) (lift d c u) := by
  induction h with
  | beta A b a =>
    intro d c
    have e := lift_inst d c 0 a b (Nat.zero_le _)
    rw [Nat.sub_zero] at e
    show Step (app (lam (lift d c A) (lift d (c + 1) b)) (lift d c a)) _
    rw [e]
    exact Step.beta _ _ _
  | iz P a f => intro d c; exact Step.iz _ _ _
  | is P a f n => intro d c; exact Step.is _ _ _ _
  | piL B _ ih => intro d c; exact Step.piL _ (ih d c)
  | piR A _ ih => intro d c; exact Step.piR _ (ih d (c + 1))
  | lamL b _ ih => intro d c; exact Step.lamL _ (ih d c)
  | lamR A _ ih => intro d c; exact Step.lamR _ (ih d (c + 1))
  | appL a _ ih => intro d c; exact Step.appL _ (ih d c)
  | appR f _ ih => intro d c; exact Step.appR _ (ih d c)
  | succ _ ih => intro d c; exact Step.succ (ih d c)
  | recP a f n _ ih => intro d c; exact Step.recP _ _ _ (ih d c)
  | recA P f n _ ih => intro d c; exact Step.recA _ _ _ (ih d c)
  | recF P a n _ ih => intro d c; exact Step.recF _ _ _ (ih d c)
  | recN P a f _ ih => intro d c; exact Step.recN _ _ _ (ih d c)
  | cz A B => intro d c; exact Step.cz _ _
  | cs A B n => intro d c; exact Step.cs _ _ _
  | caseA B n _ ih => intro d c; exact Step.caseA _ _ (ih d c)
  | caseB A n _ ih => intro d c; exact Step.caseB _ _ (ih d c)
  | caseN A B _ ih => intro d c; exact Step.caseN _ _ (ih d c)

theorem conv_lift {t u : Tm} (h : Conv t u) (d c : Nat) : Conv (lift d c t) (lift d c u) := by
  induction h with
  | refl t => exact .refl _
  | step s => exact .step (step_lift s d c)
  | symm _ ih => exact .symm ih
  | trans _ _ i1 i2 => exact .trans i1 i2

theorem step_inst {t u : Tm} (h : Step t u) : ∀ (j : Nat) (s : Tm), Step (inst j s t) (inst j s u) := by
  induction h with
  | beta A b a =>
    intro j s
    have e := inst_inst s j 0 a b (Nat.zero_le _)
    rw [Nat.sub_zero] at e
    show Step (app (lam (inst j s A) (inst (j + 1) s b)) (inst j s a)) _
    rw [e]
    exact Step.beta _ _ _
  | iz P a f => intro j s; exact Step.iz _ _ _
  | is P a f n => intro j s; exact Step.is _ _ _ _
  | piL B _ ih => intro j s; exact Step.piL _ (ih j s)
  | piR A _ ih => intro j s; exact Step.piR _ (ih (j + 1) s)
  | lamL b _ ih => intro j s; exact Step.lamL _ (ih j s)
  | lamR A _ ih => intro j s; exact Step.lamR _ (ih (j + 1) s)
  | appL a _ ih => intro j s; exact Step.appL _ (ih j s)
  | appR f _ ih => intro j s; exact Step.appR _ (ih j s)
  | succ _ ih => intro j s; exact Step.succ (ih j s)
  | recP a f n _ ih => intro j s; exact Step.recP _ _ _ (ih j s)
  | recA P f n _ ih => intro j s; exact Step.recA _ _ _ (ih j s)
  | recF P a n _ ih => intro j s; exact Step.recF _ _ _ (ih j s)
  | recN P a f _ ih => intro j s; exact Step.recN _ _ _ (ih j s)
  | cz A B => intro j s; exact Step.cz _ _
  | cs A B n => intro j s; exact Step.cs _ _ _
  | caseA B n _ ih => intro j s; exact Step.caseA _ _ (ih j s)
  | caseB A n _ ih => intro j s; exact Step.caseB _ _ (ih j s)
  | caseN A B _ ih => intro j s; exact Step.caseN _ _ (ih j s)

theorem conv_inst {t u : Tm} (h : Conv t u) (j : Nat) (s : Tm) : Conv (inst j s t) (inst j s u) := by
  induction h with
  | refl t => exact .refl _
  | step s' => exact .step (step_inst s' j s)
  | symm _ ih => exact .symm ih
  | trans _ _ i1 i2 => exact .trans i1 i2

theorem star_conv {t u : Tm} (h : Star Step t u) : Conv t u := by
  induction h with
  | refl => exact .refl _
  | tail _ s ih => exact ih.trans (.step s)

/-! ## Numerals -/

/-- The numeral `succⁿ zero`. -/
def num : Nat → Tm
  | 0 => zero
  | n + 1 => succ (num n)

theorem par_num : ∀ (n : Nat) {t : Tm}, Par (num n) t → t = num n
  | 0, _, h => by cases h; rfl
  | n + 1, _, h => by
    cases h with
    | succ h' => rw [par_num n h']; rfl

theorem star_num (n : Nat) {t : Tm} (h : Star Par (num n) t) : t = num n := by
  induction h with
  | refl => rfl
  | tail _ h ih => subst ih; exact par_num n h

theorem num_inj' : ∀ {m n : Nat}, num m = num n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | _ + 1, _ + 1, h => by rw [num_inj' (Tm.succ.inj h)]

/-- **Distinct numerals are not βι-convertible.** -/
theorem num_inj {m n : Nat} (h : Conv (num m) (num n)) : m = n := by
  obtain ⟨w, h1, h2⟩ := conv_join h
  exact num_inj' ((star_num m h1).symm.trans (star_num n h2))

end TDLean.TypeSys.PL
