/-
  TDLean.TypeSys.Numerals -- **numbers from types**: in System F nothing is a number by assumption; a term is a
  number when the checker derives `⊢ t : Nat`, `Nat = Π X : *. (X → X) → X → X`.

  * `isNf`/`isNe`, **`conv_nf`**: two β-normal terms are convertible only if they are equal (Church–Rosser,
    `conv_join`); so numerals and booleans are told apart by conversion;
  * `num n = λX f x. fⁿ x`; **`num_typed`**: every numeral has type `Nat` (a derivation for each `n`, by induction);
    `num_inj`: distinct numerals are not convertible;
  * **`num_app`**: `num n A F x` converts to `Fⁿ x` for any terms `A F x`: a numeral *is* its iterator;
  * counting: `succT`, `addT`, `mulT` (typed by the kernel-run checker, `succ_check` …), and for all `m n`
    **`succ_conv`**, **`add_conv`**, **`mul_conv`**: `succ n̄ ≅ (n+1)‾`, `add m̄ n̄ ≅ (m+n)‾`, `mul m̄ n̄ ≅ (m·n)‾`;
  * `BoolT`, `ttT`, `ffT`, `iszeroT`; **`iszero_conv`**: `iszero n̄ ≅ (n = 0 ? tt : ff)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.TypeSys.Defs

namespace TDLean.TypeSys

open Tm

set_option linter.unusedSimpArgs false

/-! ## Normal forms -/

mutual
/-- Neutral terms: a variable applied to normal forms. -/
def isNe : Tm → Bool
  | var _ => true
  | app f a => isNe f && isNf a
  | _ => false
/-- β-normal terms. -/
def isNf : Tm → Bool
  | srt _ | var _ => true
  | pi A B => isNf A && isNf B
  | lam A b => isNf A && isNf b
  | app f a => isNe f && isNf a
end

theorem par_nf {t u : Tm} (h : Par t u) : (isNf t = true → u = t) ∧ (isNe t = true → u = t) := by
  induction h with
  | srt s => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | var i => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | pi _ _ ih1 ih2 =>
    refine ⟨fun hn => ?_, fun hn => by simp only [isNe] at hn; exact nomatch hn⟩
    simp only [isNf, Bool.and_eq_true] at hn
    rw [ih1.1 hn.1, ih2.1 hn.2]
  | lam _ _ ih1 ih2 =>
    refine ⟨fun hn => ?_, fun hn => by simp only [isNe] at hn; exact nomatch hn⟩
    simp only [isNf, Bool.and_eq_true] at hn
    rw [ih1.1 hn.1, ih2.1 hn.2]
  | app _ _ ih1 ih2 =>
    refine ⟨fun hn => ?_, fun hn => ?_⟩
    · simp only [isNf, Bool.and_eq_true] at hn
      rw [ih1.2 hn.1, ih2.1 hn.2]
    · simp only [isNe, Bool.and_eq_true] at hn
      rw [ih1.2 hn.1, ih2.1 hn.2]
  | beta A _ _ _ _ =>
    refine ⟨fun hn => ?_, fun hn => ?_⟩
    · simp only [isNf, isNe, Bool.false_and] at hn; exact nomatch hn
    · simp only [isNe, Bool.false_and] at hn; exact nomatch hn

theorem star_nf {t u : Tm} (h : Star Par t u) (hn : isNf t = true) : u = t := by
  induction h with
  | refl => rfl
  | tail _ hp ih => subst ih; exact (par_nf hp).1 hn

/-- **Convertible normal forms are equal.** -/
theorem conv_nf {a b : Tm} (h : Conv a b) (ha : isNf a = true) (hb : isNf b = true) : a = b := by
  obtain ⟨w, h1, h2⟩ := conv_join h
  rw [← star_nf h1 ha, star_nf h2 hb]

/-! ## Numerals -/

/-- `Fⁿ x`. -/
def iter (F : Tm) : Nat → Tm → Tm
  | 0, x => x
  | n + 1, x => app F (iter F n x)

/-- `Nat = Π X : *. (X → X) → X → X`. -/
def NatT : Tm := pi (srt 0) (pi (pi (var 0) (var 1)) (pi (var 1) (var 2)))

/-- The numeral `n̄ = λX f x. fⁿ x`. -/
def num (n : Nat) : Tm := lam (srt 0) (lam (pi (var 0) (var 1)) (lam (var 1) (iter (var 1) n (var 0))))

theorem iter_add (F x : Tm) : ∀ a b : Nat, iter F a (iter F b x) = iter F (a + b) x
  | 0, b => by rw [Nat.zero_add]; rfl
  | a + 1, b => by rw [Nat.succ_add]; simp only [iter, iter_add F x a b]

theorem inst_iter (j : Nat) (s F x : Tm) : ∀ n, inst j s (iter F n x) = iter (inst j s F) n (inst j s x)
  | 0 => rfl
  | n + 1 => by simp only [iter, inst, inst_iter j s F x n]

theorem scoped_iter {k : Nat} {F x : Tm} (hF : scp k F) (hx : scp k x) : ∀ n, scp k (iter F n x)
  | 0 => hx
  | n + 1 => ⟨hF, scoped_iter hF hx n⟩

theorem ne_nf : ∀ {t : Tm}, isNe t = true → isNf t = true
  | var _, _ => rfl
  | app f a, h => by simp only [isNe, isNf] at h ⊢; exact h
  | srt _, h | pi _ _, h | lam _ _, h => by simp only [isNe] at h; exact nomatch h

theorem isNe_iter : ∀ n, isNe (iter (var 1) n (var 0)) = true
  | 0 => rfl
  | n + 1 => by simp only [iter, isNe, ne_nf (isNe_iter n), Bool.and_self]

theorem num_nf (n : Nat) : isNf (num n) = true := by
  simp only [num, isNf, Bool.true_and]
  exact ne_nf (isNe_iter n)

theorem iter_inj : ∀ {a b : Nat}, iter (var 1) a (var 0) = iter (var 1) b (var 0) → a = b
  | 0, 0, _ => rfl
  | a + 1, b + 1, h => by
    simp only [iter, app.injEq, true_and] at h
    rw [iter_inj h]
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h

/-- **Distinct numerals are not convertible.** -/
theorem num_inj {a b : Nat} (h : Conv (num a) (num b)) : a = b := by
  have e := conv_nf h (num_nf a) (num_nf b)
  simp only [num, lam.injEq, true_and] at e
  exact iter_inj e

theorem num_closed (n : Nat) : scp 0 (num n) :=
  ⟨trivial, ⟨⟨Nat.zero_lt_one, Nat.one_lt_two⟩, ⟨Nat.one_lt_two, scoped_iter (by simp only [scp]; omega) (by simp only [scp]; omega) n⟩⟩⟩

theorem closed_inst {t : Tm} (h : scp 0 t) (j : Nat) (s : Tm) : inst j s t = t :=
  inst_scoped s t (scoped_mono t (Nat.zero_le j) h)

theorem closed_lift {t : Tm} (h : scp 0 t) (d c : Nat) : lift d c t = t :=
  lift_scoped d t (scoped_mono t (Nat.zero_le c) h)

theorem inst_NatT (j : Nat) (s : Tm) : inst j s NatT = NatT :=
  closed_inst (by simp [scp, NatT]) j s

/-! ## Every numeral has type `Nat` -/

section Typing

theorem lam2_ax0 : lam2.ax 0 = some 1 := rfl
theorem lam2_rl00 : lam2.rl 0 0 = some 0 := rfl
theorem lam2_rl10 : lam2.rl 1 0 = some 0 := rfl

theorem d_star : Der lam2 [] (srt 0) (srt 1) := .ax lam2_ax0
theorem d_X0 : Der lam2 [srt 0] (var 0) (srt 0) := .start d_star
theorem d_Tf : Der lam2 [srt 0] (pi (var 0) (var 1)) (srt 0) := .prod d_X0 (.weak d_X0 d_X0) lam2_rl00
theorem d_fX : Der lam2 [pi (var 0) (var 1), srt 0] (var 1) (srt 0) := .weak d_X0 d_Tf
theorem d_x : Der lam2 [var 1, pi (var 0) (var 1), srt 0] (var 0) (var 2) := .start d_fX
theorem d_f : Der lam2 [var 1, pi (var 0) (var 1), srt 0] (var 1) (pi (var 2) (var 3)) := .weak (.start d_Tf) d_fX
theorem d_X2 : Der lam2 [var 1, pi (var 0) (var 1), srt 0] (var 2) (srt 0) := .weak d_fX d_fX
theorem d_P1 : Der lam2 [pi (var 0) (var 1), srt 0] (pi (var 1) (var 2)) (srt 0) := .prod d_fX d_X2 lam2_rl00
theorem d_P2 : Der lam2 [srt 0] (pi (pi (var 0) (var 1)) (pi (var 1) (var 2))) (srt 0) := .prod d_Tf d_P1 lam2_rl00

/-- **`Nat` is a type.** -/
theorem natT_type : Der lam2 [] NatT (srt 0) := .prod d_star d_P2 lam2_rl10

theorem d_iter : ∀ n, Der lam2 [var 1, pi (var 0) (var 1), srt 0] (iter (var 1) n (var 0)) (var 2)
  | 0 => d_x
  | n + 1 => .app d_f (d_iter n)

/-- **Every numeral has type `Nat`.** -/
theorem num_typed (n : Nat) : Der lam2 [] (num n) NatT :=
  .abs (.abs (.abs (d_iter n) d_P1) d_P2) natT_type

end Typing

/-! ## A numeral is its iterator -/

/-- `(λ_ λ_. fⁿ x) F x ≅ Fⁿ x`. -/
theorem beta2 (T1 T2 F x : Tm) (n : Nat) :
    Conv (app (app (lam T1 (lam T2 (iter (var 1) n (var 0)))) F) x) (iter F n x) := by
  have e1 : inst 0 F (lam T2 (iter (var 1) n (var 0))) = lam (inst 0 F T2) (iter (lift 1 0 F) n (var 0)) := by
    simp [inst, inst_iter]
  have e2 : inst 0 x (iter (lift 1 0 F) n (var 0)) = iter F n x := by
    rw [inst_iter, inst_lift_skip x 0 0 0 F (Nat.le_refl _) (Nat.le_refl _), lift_zero]
    simp only [inst, Nat.lt_irrefl, if_false, if_true, lift_zero]
  have s1 := Conv.step (Step.appL x (Step.beta T1 (lam T2 (iter (var 1) n (var 0))) F))
  rw [e1] at s1
  have s2 := Conv.step (Step.beta (inst 0 F T2) (iter (lift 1 0 F) n (var 0)) x)
  rw [e2] at s2
  exact s1.trans s2

/-- **`n̄ A F x ≅ Fⁿ x`** for any terms `A F x`. -/
theorem num_app (n : Nat) (A F x : Tm) : Conv (app (app (app (num n) A) F) x) (iter F n x) := by
  have e : inst 0 A (lam (pi (var 0) (var 1)) (lam (var 1) (iter (var 1) n (var 0)))) =
      lam (inst 0 A (pi (var 0) (var 1))) (lam (inst 1 A (var 1)) (iter (var 1) n (var 0))) := by
    simp only [inst]
    rw [inst_scoped A _ (scoped_iter (k := 2) (by simp only [scp]; omega) (by simp only [scp]; omega) n)]
  have s1 := Conv.step (Step.appL x (Step.appL F (Step.beta (srt 0)
    (lam (pi (var 0) (var 1)) (lam (var 1) (iter (var 1) n (var 0)))) A)))
  rw [e] at s1
  exact s1.trans (beta2 _ _ F x n)

/-! ## Counting -/

/-- `succ = λn X f x. f (n X f x)`. -/
def succT : Tm := lam NatT (lam (srt 0) (lam (pi (var 0) (var 1)) (lam (var 1)
  (app (var 1) (app (app (app (var 3) (var 2)) (var 1)) (var 0))))))

/-- `add = λm n X f x. m X f (n X f x)`. -/
def addT : Tm := lam NatT (lam NatT (lam (srt 0) (lam (pi (var 0) (var 1)) (lam (var 1)
  (app (app (app (var 4) (var 2)) (var 1)) (app (app (app (var 3) (var 2)) (var 1)) (var 0)))))))

/-- `mul = λm n X f x. m X (n X f) x`. -/
def mulT : Tm := lam NatT (lam NatT (lam (srt 0) (lam (pi (var 0) (var 1)) (lam (var 1)
  (app (app (app (var 4) (var 2)) (app (app (var 3) (var 2)) (var 1))) (var 0))))))

theorem succ_check : checks lam2 50 40 succT (pi NatT NatT) = true := by decide +kernel
theorem add_check : checks lam2 50 40 addT (pi NatT (pi NatT NatT)) = true := by decide +kernel
theorem mul_check : checks lam2 50 40 mulT (pi NatT (pi NatT NatT)) = true := by decide +kernel

/-- Conversion under the three binders of a numeral. -/
theorem conv_lam3 {T1 T2 T3 b b' : Tm} (h : Conv b b') :
    Conv (lam T1 (lam T2 (lam T3 b))) (lam T1 (lam T2 (lam T3 b'))) :=
  conv_lamR _ (conv_lamR _ (conv_lamR _ h))

/-- **`succ n̄ ≅ (n+1)‾`.** -/
theorem succ_conv (n : Nat) : Conv (app succT (num n)) (num (n + 1)) := by
  have s1 := Conv.step (Step.beta NatT (lam (srt 0) (lam (pi (var 0) (var 1)) (lam (var 1)
    (app (var 1) (app (app (app (var 3) (var 2)) (var 1)) (var 0)))))) (num n))
  have e : inst 0 (num n) (lam (srt 0) (lam (pi (var 0) (var 1)) (lam (var 1)
      (app (var 1) (app (app (app (var 3) (var 2)) (var 1)) (var 0)))))) =
      lam (srt 0) (lam (pi (var 0) (var 1)) (lam (var 1)
        (app (var 1) (app (app (app (num n) (var 2)) (var 1)) (var 0))))) := by
    simp [inst, closed_lift (num_closed n)]
  rw [e] at s1
  exact s1.trans (conv_lam3 (conv_appR _ (num_app n _ _ _)))

/-- **`add m̄ n̄ ≅ (m+n)‾`.** -/
theorem add_conv (m n : Nat) : Conv (app (app addT (num m)) (num n)) (num (m + n)) := by
  have s1 := Conv.step (Step.appL (num n) (Step.beta NatT (lam NatT (lam (srt 0) (lam (pi (var 0) (var 1)) (lam (var 1)
    (app (app (app (var 4) (var 2)) (var 1)) (app (app (app (var 3) (var 2)) (var 1)) (var 0))))))) (num m)))
  have e1 : inst 0 (num m) (lam NatT (lam (srt 0) (lam (pi (var 0) (var 1)) (lam (var 1)
      (app (app (app (var 4) (var 2)) (var 1)) (app (app (app (var 3) (var 2)) (var 1)) (var 0))))))) =
      lam NatT (lam (srt 0) (lam (pi (var 0) (var 1)) (lam (var 1)
        (app (app (app (num m) (var 2)) (var 1)) (app (app (app (var 3) (var 2)) (var 1)) (var 0)))))) := by
    simp [inst, inst_NatT, closed_lift (num_closed m)]
  rw [e1] at s1
  have s2 := Conv.step (Step.beta NatT (lam (srt 0) (lam (pi (var 0) (var 1)) (lam (var 1)
    (app (app (app (num m) (var 2)) (var 1)) (app (app (app (var 3) (var 2)) (var 1)) (var 0)))))) (num n))
  have e2 : inst 0 (num n) (lam (srt 0) (lam (pi (var 0) (var 1)) (lam (var 1)
      (app (app (app (num m) (var 2)) (var 1)) (app (app (app (var 3) (var 2)) (var 1)) (var 0)))))) =
      lam (srt 0) (lam (pi (var 0) (var 1)) (lam (var 1)
        (app (app (app (num m) (var 2)) (var 1)) (app (app (app (num n) (var 2)) (var 1)) (var 0))))) := by
    simp [inst, closed_lift (num_closed n), closed_inst (num_closed m)]
  rw [e2] at s2
  have s3 : Conv (app (app (app (num m) (var 2)) (var 1)) (app (app (app (num n) (var 2)) (var 1)) (var 0)))
      (iter (var 1) (m + n) (var 0)) := by
    rw [← iter_add]
    exact (conv_appR _ (num_app n _ _ _)).trans (num_app m _ _ _)
  exact (s1.trans s2).trans (conv_lam3 s3)

theorem iter_conv {G f x : Tm} {b : Nat} (hG : ∀ y, Conv (app G y) (iter f b y)) :
    ∀ a, Conv (iter G a x) (iter f (b * a) x)
  | 0 => by rw [Nat.mul_zero]; exact .refl _
  | a + 1 => by
    rw [Nat.mul_succ, Nat.add_comm (b * a) b, ← iter_add f x b (b * a)]
    exact (conv_appR G (iter_conv hG a)).trans (hG _)

/-- **`mul m̄ n̄ ≅ (m·n)‾`.** -/
theorem mul_conv (m n : Nat) : Conv (app (app mulT (num m)) (num n)) (num (m * n)) := by
  have s1 := Conv.step (Step.appL (num n) (Step.beta NatT (lam NatT (lam (srt 0) (lam (pi (var 0) (var 1)) (lam (var 1)
    (app (app (app (var 4) (var 2)) (app (app (var 3) (var 2)) (var 1))) (var 0)))))) (num m)))
  have e1 : inst 0 (num m) (lam NatT (lam (srt 0) (lam (pi (var 0) (var 1)) (lam (var 1)
      (app (app (app (var 4) (var 2)) (app (app (var 3) (var 2)) (var 1))) (var 0)))))) =
      lam NatT (lam (srt 0) (lam (pi (var 0) (var 1)) (lam (var 1)
        (app (app (app (num m) (var 2)) (app (app (var 3) (var 2)) (var 1))) (var 0))))) := by
    simp [inst, inst_NatT, closed_lift (num_closed m)]
  rw [e1] at s1
  have s2 := Conv.step (Step.beta NatT (lam (srt 0) (lam (pi (var 0) (var 1)) (lam (var 1)
    (app (app (app (num m) (var 2)) (app (app (var 3) (var 2)) (var 1))) (var 0))))) (num n))
  have e2 : inst 0 (num n) (lam (srt 0) (lam (pi (var 0) (var 1)) (lam (var 1)
      (app (app (app (num m) (var 2)) (app (app (var 3) (var 2)) (var 1))) (var 0))))) =
      lam (srt 0) (lam (pi (var 0) (var 1)) (lam (var 1)
        (app (app (app (num m) (var 2)) (app (app (num n) (var 2)) (var 1))) (var 0)))) := by
    simp [inst, closed_lift (num_closed n), closed_inst (num_closed m)]
  rw [e2] at s2
  have s3 : Conv (app (app (app (num m) (var 2)) (app (app (num n) (var 2)) (var 1))) (var 0))
      (iter (var 1) (m * n) (var 0)) := by
    rw [Nat.mul_comm]
    exact (num_app m _ _ _).trans (iter_conv (fun y => num_app n _ _ y) m)
  exact (s1.trans s2).trans (conv_lam3 s3)

/-! ## Booleans and the test for zero -/

/-- `Bool = Π X : *. X → X → X`. -/
def BoolT : Tm := pi (srt 0) (pi (var 0) (pi (var 1) (var 2)))
def ttT : Tm := lam (srt 0) (lam (var 0) (lam (var 1) (var 1)))
def ffT : Tm := lam (srt 0) (lam (var 0) (lam (var 1) (var 0)))

/-- `iszero = λn. n Bool (λ_. ff) tt`. -/
theorem inst_BoolT (j : Nat) (s : Tm) : inst j s BoolT = BoolT := closed_inst (by simp [scp, BoolT]) j s
theorem inst_ttT (j : Nat) (s : Tm) : inst j s ttT = ttT := closed_inst (by simp [scp, ttT]) j s
theorem inst_ffT (j : Nat) (s : Tm) : inst j s ffT = ffT := closed_inst (by simp [scp, ffT]) j s

def iszeroT : Tm := lam NatT (app (app (app (var 0) BoolT) (lam BoolT ffT)) ttT)

theorem iszero_check : checks lam2 50 40 iszeroT (pi NatT BoolT) = true := by decide +kernel

theorem tt_ne_ff : ¬ Conv ttT ffT := fun h => nomatch conv_nf h rfl rfl

/-- **`iszero n̄ ≅ tt` if `n = 0`, `ff` otherwise.** -/
theorem iszero_conv (n : Nat) : Conv (app iszeroT (num n)) (if n = 0 then ttT else ffT) := by
  have s1 := Conv.step (Step.beta NatT (app (app (app (var 0) BoolT) (lam BoolT ffT)) ttT) (num n))
  have e : inst 0 (num n) (app (app (app (var 0) BoolT) (lam BoolT ffT)) ttT) =
      app (app (app (num n) BoolT) (lam BoolT ffT)) ttT := by
    simp [inst, lift_zero, inst_BoolT, inst_ttT, inst_ffT]
  rw [e] at s1
  refine s1.trans ((num_app n _ _ _).trans ?_)
  cases n with
  | zero => exact .refl _
  | succ k =>
    have e2 : inst 0 (iter (lam BoolT ffT) k ttT) ffT = ffT := inst_ffT 0 _
    have s := Conv.step (Step.beta BoolT ffT (iter (lam BoolT ffT) k ttT))
    rw [e2] at s
    exact s

/-! ## Pairs, predecessor, subtraction, order -/

/-- Pairs of numbers: `Pair = Π X : *. (Nat → Nat → X) → X`. -/
def PairT : Tm := pi (srt 0) (pi (pi NatT (pi NatT (var 2))) (var 1))

/-- `⟨a, b⟩ = λX p. p a b`. -/
def mkPair (a b : Tm) : Tm :=
  lam (srt 0) (lam (pi NatT (pi NatT (var 2))) (app (app (var 0) (lift 2 0 a)) (lift 2 0 b)))

def K1 : Tm := lam NatT (lam NatT (var 1))
def K2 : Tm := lam NatT (lam NatT (var 0))
/-- `fst = λq. q Nat (λa b. a)`, `snd = λq. q Nat (λa b. b)`. -/
def fstT : Tm := lam PairT (app (app (var 0) NatT) K1)
def sndT : Tm := lam PairT (app (app (var 0) NatT) K2)
/-- `step = λq. ⟨snd q, succ (snd q)⟩`. -/
def stepT : Tm := lam PairT (mkPair (app sndT (var 0)) (app succT (app sndT (var 0))))
/-- `pred = λn. fst (n Pair step ⟨0, 0⟩)`. -/
def predT : Tm := lam NatT (app fstT (app (app (app (var 0) PairT) stepT) (mkPair (num 0) (num 0))))
/-- `sub = λm n. n Nat pred m` (truncated). -/
def subT : Tm := lam NatT (lam NatT (app (app (app (var 0) NatT) predT) (var 1)))
/-- `leq = λm n. iszero (sub m n)`. -/
def leqT : Tm := lam NatT (lam NatT (app iszeroT (app (app subT (var 1)) (var 0))))

theorem pred_check : checks lam2 100 40 predT (pi NatT NatT) = true := by decide +kernel
theorem sub_check : checks lam2 100 40 subT (pi NatT (pi NatT NatT)) = true := by decide +kernel
theorem leq_check : checks lam2 100 40 leqT (pi NatT (pi NatT BoolT)) = true := by decide +kernel

theorem cl_mono {t : Tm} (h : scp 0 t) (k : Nat) : scp k t := scoped_mono t (Nat.zero_le k) h

theorem cl_NatT : scp 0 NatT := by simp [scp, NatT]
theorem cl_K1 : scp 0 K1 := by simp [scp, K1, NatT]
theorem cl_K2 : scp 0 K2 := by simp [scp, K2, NatT]
theorem cl_fst : scp 0 fstT := by simp [scp, fstT, PairT, K1, NatT]
theorem cl_snd : scp 0 sndT := by simp [scp, sndT, PairT, K2, NatT]
theorem cl_succ : scp 0 succT := by simp [scp, succT, NatT]
theorem cl_step : scp 0 stepT := by
  simp [scp, stepT, mkPair, PairT, NatT, lift, closed_lift cl_snd, closed_lift cl_succ, cl_mono cl_snd, cl_mono cl_succ]
theorem cl_pred : scp 0 predT := by
  simp [scp, predT, mkPair, PairT, NatT, closed_lift (num_closed 0), cl_mono cl_fst, cl_mono cl_step,
    cl_mono (num_closed 0)]

theorem cl_mkPair {a b : Tm} (ha : scp 0 a) (hb : scp 0 b) : scp 0 (mkPair a b) := by
  simp only [mkPair, closed_lift ha, closed_lift hb]
  simp [scp, cl_mono cl_NatT, cl_mono ha, cl_mono hb]

theorem beta_c (A b a : Tm) : Conv (app (lam A b) a) (inst 0 a b) := .step (.beta A b a)

/-- `⟨a, b⟩ Nat F ≅ F a b` for closed `a b`. -/
theorem pair_app {a b : Tm} (F : Tm) (ha : scp 0 a) (hb : scp 0 b) :
    Conv (app (app (mkPair a b) NatT) F) (app (app F a) b) := by
  have s1 := conv_appL F (beta_c (srt 0) (lam (pi NatT (pi NatT (var 2))) (app (app (var 0) (lift 2 0 a)) (lift 2 0 b))) NatT)
  have s2 := beta_c (inst 0 NatT (pi NatT (pi NatT (var 2)))) (app (app (var 0) a) b) F
  have e : inst 0 NatT (lam (pi NatT (pi NatT (var 2))) (app (app (var 0) (lift 2 0 a)) (lift 2 0 b))) =
      lam (inst 0 NatT (pi NatT (pi NatT (var 2)))) (app (app (var 0) a) b) := by
    simp [inst, closed_lift ha, closed_lift hb, closed_inst ha, closed_inst hb]
  have e2 : inst 0 F (app (app (var 0) a) b) = app (app F a) b := by
    simp [inst, closed_inst ha, closed_inst hb, lift_zero]
  rw [e] at s1; rw [e2] at s2
  exact s1.trans s2

theorem K1_conv {a b : Tm} (ha : scp 0 a) : Conv (app (app K1 a) b) a := by
  have s1 := conv_appL b (beta_c NatT (lam NatT (var 1)) a)
  have e : inst 0 a (lam NatT (var 1)) = lam NatT a := by simp [inst, inst_NatT, closed_lift ha]
  rw [e] at s1
  have s2 := beta_c NatT a b
  rw [closed_inst ha] at s2
  exact s1.trans s2

theorem K2_conv (a b : Tm) : Conv (app (app K2 a) b) b := by
  have s1 := conv_appL b (beta_c NatT (lam NatT (var 0)) a)
  have e : inst 0 a (lam NatT (var 0)) = lam NatT (var 0) := by simp [inst, inst_NatT]
  rw [e] at s1
  have s2 := beta_c NatT (var 0) b
  have e2 : inst 0 b (var 0) = b := by simp [inst, lift_zero]
  rw [e2] at s2
  exact s1.trans s2

theorem fst_conv {a b : Tm} (ha : scp 0 a) (hb : scp 0 b) : Conv (app fstT (mkPair a b)) a := by
  have s1 := beta_c PairT (app (app (var 0) NatT) K1) (mkPair a b)
  have e : inst 0 (mkPair a b) (app (app (var 0) NatT) K1) = app (app (mkPair a b) NatT) K1 := by
    simp [inst, lift_zero, inst_NatT, closed_inst cl_K1]
  rw [e] at s1
  exact s1.trans ((pair_app K1 ha hb).trans (K1_conv ha))

theorem snd_conv {a b : Tm} (ha : scp 0 a) (hb : scp 0 b) : Conv (app sndT (mkPair a b)) b := by
  have s1 := beta_c PairT (app (app (var 0) NatT) K2) (mkPair a b)
  have e : inst 0 (mkPair a b) (app (app (var 0) NatT) K2) = app (app (mkPair a b) NatT) K2 := by
    simp [inst, lift_zero, inst_NatT, closed_inst cl_K2]
  rw [e] at s1
  exact s1.trans ((pair_app K2 ha hb).trans (K2_conv a b))

theorem mkPair_conv {a a' b b' : Tm} (ha : scp 0 a) (ha' : scp 0 a') (hb : scp 0 b) (hb' : scp 0 b')
    (h1 : Conv a a') (h2 : Conv b b') : Conv (mkPair a b) (mkPair a' b') := by
  simp only [mkPair, closed_lift ha, closed_lift ha', closed_lift hb, closed_lift hb']
  exact conv_lamR _ (conv_lamR _ ((conv_appL _ (conv_appR _ h1)).trans (conv_appR _ h2)))

theorem step_conv {P : Tm} (hP : scp 0 P) :
    Conv (app stepT P) (mkPair (app sndT P) (app succT (app sndT P))) := by
  have s1 := beta_c PairT (mkPair (app sndT (var 0)) (app succT (app sndT (var 0)))) P
  have e : inst 0 P (mkPair (app sndT (var 0)) (app succT (app sndT (var 0)))) =
      mkPair (app sndT P) (app succT (app sndT P)) := by
    simp [mkPair, inst, lift, inst_NatT, closed_lift cl_snd, closed_lift cl_succ, closed_inst cl_snd,
      closed_inst cl_succ, closed_lift hP]
  rw [e] at s1
  exact s1

/-- `step ⟨a, b̄⟩ ≅ ⟨b̄, (b+1)‾⟩`. -/
theorem step_num {a : Tm} (ha : scp 0 a) (b : Nat) :
    Conv (app stepT (mkPair a (num b))) (mkPair (num b) (num (b + 1))) := by
  have hP := cl_mkPair ha (num_closed b)
  have hs : scp 0 (app sndT (mkPair a (num b))) := ⟨cl_snd, hP⟩
  refine (step_conv hP).trans (mkPair_conv hs (num_closed b) ⟨cl_succ, hs⟩ (num_closed _)
    (snd_conv ha (num_closed b)) ((conv_appR _ (snd_conv ha (num_closed b))).trans (succ_conv b)))

theorem iter_step : ∀ k, Conv (iter stepT k (mkPair (num 0) (num 0))) (mkPair (num (k - 1)) (num k))
  | 0 => .refl _
  | k + 1 => (conv_appR _ (iter_step k)).trans (step_num (num_closed _) k)

/-- **`pred n̄ ≅ (n − 1)‾`.** -/
theorem pred_conv (n : Nat) : Conv (app predT (num n)) (num (n - 1)) := by
  have s1 := beta_c NatT (app fstT (app (app (app (var 0) PairT) stepT) (mkPair (num 0) (num 0)))) (num n)
  have e : inst 0 (num n) (app fstT (app (app (app (var 0) PairT) stepT) (mkPair (num 0) (num 0)))) =
      app fstT (app (app (app (num n) PairT) stepT) (mkPair (num 0) (num 0))) := by
    simp [inst, lift_zero, closed_inst cl_fst, closed_inst cl_step,
      closed_inst (cl_mkPair (num_closed 0) (num_closed 0)), closed_inst (show scp 0 PairT by simp [scp, PairT, NatT])]
  rw [e] at s1
  exact s1.trans ((conv_appR _ ((num_app n _ _ _).trans (iter_step n))).trans
    (fst_conv (num_closed _) (num_closed _)))

theorem iter_pred (m : Nat) : ∀ k, Conv (iter predT k (num m)) (num (m - k))
  | 0 => .refl _
  | k + 1 => by
    rw [Nat.sub_succ]
    exact (conv_appR _ (iter_pred m k)).trans (pred_conv _)

/-- **`sub m̄ n̄ ≅ (m − n)‾`** (truncated). -/
theorem sub_conv (m n : Nat) : Conv (app (app subT (num m)) (num n)) (num (m - n)) := by
  have s1 := conv_appL (num n) (beta_c NatT (lam NatT (app (app (app (var 0) NatT) predT) (var 1))) (num m))
  have e1 : inst 0 (num m) (lam NatT (app (app (app (var 0) NatT) predT) (var 1))) =
      lam NatT (app (app (app (var 0) NatT) predT) (num m)) := by
    simp [inst, inst_NatT, closed_inst cl_pred, closed_lift (num_closed m)]
  rw [e1] at s1
  have s2 := beta_c NatT (app (app (app (var 0) NatT) predT) (num m)) (num n)
  have e2 : inst 0 (num n) (app (app (app (var 0) NatT) predT) (num m)) =
      app (app (app (num n) NatT) predT) (num m) := by
    simp [inst, lift_zero, inst_NatT, closed_inst cl_pred, closed_inst (num_closed m)]
  rw [e2] at s2
  exact (s1.trans s2).trans ((num_app n _ _ _).trans (iter_pred m n))

theorem cl_sub : scp 0 subT := by simp [scp, subT, NatT, cl_mono cl_pred]
theorem cl_iszero : scp 0 iszeroT := by simp [scp, iszeroT, NatT, BoolT, ffT, ttT]

/-- **`leq m̄ n̄ ≅ tt` if `m ≤ n`, `ff` otherwise.** -/
theorem leq_conv (m n : Nat) : Conv (app (app leqT (num m)) (num n)) (if m ≤ n then ttT else ffT) := by
  have s1 := conv_appL (num n) (beta_c NatT (lam NatT (app iszeroT (app (app subT (var 1)) (var 0)))) (num m))
  have e1 : inst 0 (num m) (lam NatT (app iszeroT (app (app subT (var 1)) (var 0)))) =
      lam NatT (app iszeroT (app (app subT (num m)) (var 0))) := by
    simp [inst, inst_NatT, closed_inst cl_iszero, closed_inst cl_sub, closed_lift (num_closed m)]
  rw [e1] at s1
  have s2 := beta_c NatT (app iszeroT (app (app subT (num m)) (var 0))) (num n)
  have e2 : inst 0 (num n) (app iszeroT (app (app subT (num m)) (var 0))) =
      app iszeroT (app (app subT (num m)) (num n)) := by
    simp [inst, lift_zero, closed_inst cl_iszero, closed_inst cl_sub, closed_inst (num_closed m)]
  rw [e2] at s2
  have s3 := (conv_appR iszeroT (sub_conv m n)).trans (iszero_conv (m - n))
  have e3 : (if m - n = 0 then ttT else ffT) = (if m ≤ n then ttT else ffT) := by
    simp only [Nat.sub_eq_zero_iff_le]
  rw [e3] at s3
  exact (s1.trans s2).trans s3

/-- **Order from the types**: for all `m n`, `leq m̄ n̄` is a closed term of type `Bool`, and it converts to `tt`
exactly when `m ≤ n` (otherwise to `ff`, which is not convertible to `tt`). -/
theorem leq_decides (m n : Nat) :
    Der lam2 [] (app (app leqT (num m)) (num n)) BoolT ∧
      (m ≤ n ↔ Conv (app (app leqT (num m)) (num n)) ttT) := by
  refine ⟨.app (.app (checks_sound leq_check) (num_typed m)) (num_typed n), ⟨fun h => ?_, fun h => ?_⟩⟩
  · have c := leq_conv m n
    rw [if_pos h] at c
    exact c
  · refine Nat.le_of_not_lt fun hlt => tt_ne_ff ?_
    have c := leq_conv m n
    rw [if_neg (Nat.not_le_of_lt hlt)] at c
    exact h.symm.trans c

/-- **Counting from the types**: `add m̄ n̄` has type `Nat` and converts to `(m+n)‾`, and to no other numeral. -/
theorem add_decides (m n k : Nat) :
    Der lam2 [] (app (app addT (num m)) (num n)) NatT ∧ (Conv (app (app addT (num m)) (num n)) (num k) ↔ k = m + n) :=
  ⟨.app (.app (checks_sound add_check) (num_typed m)) (num_typed n),
    ⟨fun h => (num_inj ((add_conv m n).symm.trans h)).symm, fun h => h ▸ add_conv m n⟩⟩

end TDLean.TypeSys
