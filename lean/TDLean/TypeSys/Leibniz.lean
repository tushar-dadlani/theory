/-
  TDLean.TypeSys.Leibniz -- **subject reduction for every PTS**, and **`λP2` does not prove `0 = 1`**.

  * `pi_inj`: `Π`-injectivity of β-conversion (from Church–Rosser); `conv_srt_pi`, `conv_pi_vh`, `conv_srt_vh`:
    a sort, a product and a variable-headed spine are never convertible to one another;
  * `gen_pi`: the generation lemma for products; `der_ty`: every type is a sort or has a sort;
  * **`subred_ctx`**: for any PTS, a β-step in the subject or in one entry of the context keeps the judgement;
    `subred_pts`, `subred_pts_star`. Types of `λP2` are not normal, so unlike `subred` for System F the steps inside
    annotations need the context half;
  * `ne_head`, `head_nopi`, `head_fam`: a typed application without a step has a variable head, and its type is
    fixed by the head's type;
  * **`leibniz_neq`**: for distinct closed normal `a`, `b`, no closed term of `λP2` has type
    `a = b := Π Q : Nat → *. Q a → Q b`. Strong normalisation (`lamP2_sn`) and subject reduction give a normal
    proof `λQ x. c`, and a normal `c : Q b` with `x : Q a` can only be `x`, which needs `Q a ≅ Q b`;
  * **`zero_ne_one`**, `num_neq`: `λP2` does not prove `0 = 1`, nor `m = n` for any `m ≠ n`. `Eq_db`: this is the
    Leibniz equality `Fr.Eq` of `Frege.lean`.
  `λP2` cannot prove `0 ≠ 1` either (no large elimination); these are facts *about* `λP2`, proved in Lean.

  Nothing here uses `Classical.choice`.
-/
import TDLean.TypeSys.SnP2

namespace TDLean.TypeSys

open Tm

set_option linter.unusedSimpArgs false

/-! ## Rigid shapes under conversion -/

theorem starpar_conv {t u : Tm} (h : Star Par t u) : Conv t u := by
  induction h with
  | refl => exact .refl _
  | tail _ p ih => exact ih.trans (star_conv (par_star p))

theorem star_pi {t w : Tm} (h : Star Par t w) : ∀ {A B : Tm}, t = pi A B →
    ∃ A' B', w = pi A' B' ∧ Star Par A A' ∧ Star Par B B' := by
  induction h with
  | refl => intro A B e; exact ⟨A, B, e, .refl _, .refl _⟩
  | tail _ p ih =>
    intro A B e
    obtain ⟨A', B', rfl, h1, h2⟩ := ih e
    cases p with
    | pi pA pB => exact ⟨_, _, rfl, h1.tail pA, h2.tail pB⟩

/-- **`Π`-injectivity.** -/
theorem pi_inj {A B A' B' : Tm} (h : Conv (pi A B) (pi A' B')) : Conv A A' ∧ Conv B B' := by
  obtain ⟨w, h1, h2⟩ := conv_join h
  obtain ⟨A1, B1, rfl, a1, b1⟩ := star_pi h1 rfl
  obtain ⟨A2, B2, e, a2, b2⟩ := star_pi h2 rfl
  cases e
  exact ⟨(starpar_conv a1).trans (starpar_conv a2).symm, (starpar_conv b1).trans (starpar_conv b2).symm⟩

/-- A variable-headed spine `x a₁ … aₙ`. -/
def vh : Tm → Bool
  | var _ => true
  | app f _ => vh f
  | _ => false

theorem par_vh {t u : Tm} (h : Par t u) (hv : vh t = true) : vh u = true := by
  induction h with
  | var _ => rfl
  | app _ _ ihf _ => exact ihf hv
  | srt _ => exact absurd hv (by simp [vh])
  | pi _ _ _ _ => exact absurd hv (by simp [vh])
  | lam _ _ _ _ => exact absurd hv (by simp [vh])
  | beta _ _ _ _ _ => exact absurd hv (by simp [vh])

theorem star_vh {t u : Tm} (h : Star Par t u) (hv : vh t = true) : vh u = true := by
  induction h with
  | refl => exact hv
  | tail _ p ih => exact par_vh p ih

theorem conv_srt_pi {s : Nat} {A B : Tm} (h : Conv (srt s) (pi A B)) : False := by
  obtain ⟨w, h1, h2⟩ := conv_join h
  have e := star_fix (fun hp => srt_par hp) h1
  subst e
  obtain ⟨_, _, e, _, _⟩ := star_pi h2 rfl
  exact nomatch e

theorem conv_pi_vh {A B t : Tm} (hv : vh t = true) (h : Conv (pi A B) t) : False := by
  obtain ⟨w, h1, h2⟩ := conv_join h
  obtain ⟨_, _, rfl, _, _⟩ := star_pi h1 rfl
  exact absurd (star_vh h2 hv) (by simp [vh])

theorem conv_srt_vh {s : Nat} {t : Tm} (hv : vh t = true) (h : Conv (srt s) t) : False := by
  obtain ⟨w, h1, h2⟩ := conv_join h
  have e := star_fix (fun hp => srt_par hp) h1
  subst e
  exact absurd (star_vh h2 hv) (by simp [vh])

/-! ## Generation for products, and correctness of types -/

/-- The last rule for a product. -/
theorem gen_pi {sp : Spec} {Γ : List Tm} {A B T : Tm} (h : Der sp Γ (pi A B) T) :
    ∃ s1 s2 s3, sp.rl s1 s2 = some s3 ∧ Der sp Γ A (srt s1) ∧ Der sp (A :: Γ) B (srt s2) ∧ Conv (srt s3) T := by
  generalize e : pi A B = t at h
  induction h generalizing A B with
  | prod hA hB hr => cases e; exact ⟨_, _, _, hr, hA, hB, .refl _⟩
  | conv _ hc _ ih _ =>
    obtain ⟨s1, s2, s3, hr, h1, h2, h3⟩ := ih e
    exact ⟨s1, s2, s3, hr, h1, h2, h3.trans hc⟩
  | @weak Γ t0 T0 C s0 _ hC ih _ =>
    obtain ⟨A0, B0, rfl, rfl, rfl⟩ := lift_pi_inv e.symm
    obtain ⟨s1, s2, s3, hr, h1, h2, h3⟩ := ih rfl
    exact ⟨s1, s2, s3, hr, .weak h1 hC, thin h2 1 (by simp) hC, conv_lift h3 1 0⟩
  | ax _ => exact nomatch e
  | start _ => exact nomatch e
  | app _ _ => exact nomatch e
  | abs _ _ => exact nomatch e

/-- **Correctness of types**: a type is a sort or has a sort. -/
theorem der_ty {sp : Spec} {Γ : List Tm} {t T : Tm} (h : Der sp Γ t T) :
    (∃ s, T = srt s) ∨ ∃ s, Der sp Γ T (srt s) := by
  induction h with
  | ax _ => exact Or.inl ⟨_, rfl⟩
  | start hA => exact Or.inr ⟨_, .weak hA hA⟩
  | weak _ hC ih _ =>
    rcases ih with ⟨s, rfl⟩ | ⟨s, h⟩
    · exact Or.inl ⟨s, rfl⟩
    · exact Or.inr ⟨s, .weak h hC⟩
  | prod _ _ _ => exact Or.inl ⟨_, rfl⟩
  | @app Γ f a A B _ ha ih _ =>
    rcases ih with ⟨s, h⟩ | ⟨s, h⟩
    · exact nomatch h
    · obtain ⟨_, s2, _, _, _, hB, _⟩ := gen_pi h
      exact Or.inr ⟨s2, der_subst hB 0 rfl ha⟩
  | abs _ hP _ _ => exact Or.inr ⟨_, hP⟩
  | conv _ _ hB _ _ => exact Or.inr ⟨_, hB⟩

/-! ## Subject reduction for every PTS -/

/-- One β-step in one entry of a context. -/
inductive CStep : List Tm → List Tm → Prop where
  | head {A A' : Tm} (Γ : List Tm) : Step A A' → CStep (A :: Γ) (A' :: Γ)
  | tail (A : Tm) {Γ Γ' : List Tm} : CStep Γ Γ' → CStep (A :: Γ) (A :: Γ')

/-- **Subject reduction for every PTS**, in the subject and in the context. -/
theorem subred_ctx {sp : Spec} {Γ : List Tm} {t T : Tm} (d : Der sp Γ t T) :
    (∀ {u : Tm}, Step t u → Der sp Γ u T) ∧ (∀ {Γ' : List Tm}, CStep Γ Γ' → Der sp Γ' t T) := by
  induction d with
  | ax _ => exact ⟨fun hs => (nomatch hs), fun hc => (nomatch hc)⟩
  | @start Γ A s hA ih =>
    refine ⟨fun hs => (nomatch hs), fun hc => ?_⟩
    cases hc with
    | head _ st =>
      have hA' := ih.1 st
      exact .conv (.start hA') (conv_lift (.symm (.step st)) 1 0) (.weak hA hA')
    | tail _ hc => exact .start (ih.2 hc)
  | @weak Γ t0 T0 A s ht hA ih1 ih2 =>
    refine ⟨fun hs => ?_, fun hc => ?_⟩
    · obtain ⟨t', rfl, st⟩ := step_lift_inv hs rfl
      exact .weak (ih1.1 st) hA
    · cases hc with
      | head _ st => exact .weak ht (ih2.1 st)
      | tail _ hc => exact .weak (ih1.2 hc) (ih2.2 hc)
  | prod hA hB hr ih1 ih2 =>
    refine ⟨fun hs => ?_, fun hc => .prod (ih1.2 hc) (ih2.2 (.tail _ hc)) hr⟩
    cases hs with
    | piL _ st => exact .prod (ih1.1 st) (ih2.2 (.head _ st)) hr
    | piR _ st => exact .prod hA (ih2.1 st) hr
  | @app Γ f a A B hf ha ih1 ih2 =>
    refine ⟨fun hs => ?_, fun hc => .app (ih1.2 hc) (ih2.2 hc)⟩
    have hBs : ∃ s, Der sp Γ (inst 0 a B) (srt s) := by
      rcases der_ty hf with ⟨s, h⟩ | ⟨s, h⟩
      · exact nomatch h
      · obtain ⟨_, s2, _, _, _, hB, _⟩ := gen_pi h
        exact ⟨s2, der_subst hB 0 rfl ha⟩
    obtain ⟨sB, hBs⟩ := hBs
    cases hs with
    | beta A0 b _ =>
      obtain ⟨B0, s, hb, hP, hc⟩ := gen_lam hf
      obtain ⟨cA, cB⟩ := pi_inj hc
      obtain ⟨s1, _, _, _, hA0, _, _⟩ := gen_pi hP
      have ha0 : Der sp Γ a A0 := .conv ha cA.symm hA0
      exact .conv (der_subst hb 0 rfl ha0) (conv_inst cB 0 a) hBs
    | appL _ st => exact .app (ih1.1 st) ha
    | @appR _ _ a' st =>
      exact .conv (.app hf (ih2.1 st))
        (.symm (star_conv (par_star (par_inst (par_rfl B) (par_of_step st) 0)))) hBs
  | @abs Γ A b B s hb hP ih1 ih2 =>
    refine ⟨fun hs => ?_, fun hc => .abs (ih1.2 (.tail _ hc)) (ih2.2 hc)⟩
    cases hs with
    | lamL _ st =>
      have hP' := ih2.1 (Step.piL B st)
      exact .conv (.abs (ih1.2 (.head _ st)) hP') (.symm (.step (Step.piL B st))) hP
    | lamR _ st => exact .abs (ih1.1 st) hP
  | conv _ hc hB ih1 ih2 =>
    exact ⟨fun hs => .conv (ih1.1 hs) hc hB, fun hcs => .conv (ih1.2 hcs) hc (ih2.2 hcs)⟩

theorem subred_pts {sp : Spec} {Γ : List Tm} {t u T : Tm} (d : Der sp Γ t T) (h : Step t u) : Der sp Γ u T :=
  (subred_ctx d).1 h

theorem subred_pts_star {sp : Spec} {Γ : List Tm} {t u T : Tm} (d : Der sp Γ t T) (h : Star Step t u) :
    Der sp Γ u T := by
  induction h with
  | refl => exact d
  | tail _ s ih => exact subred_pts ih s

/-! ## Typed applications without a step -/

/-- The head of a spine. -/
def hd : Tm → Tm
  | app f _ => hd f
  | t => t

theorem ne_head {sp : Spec} {Γ : List Tm} : ∀ (f : Tm) {x T : Tm}, Der sp Γ (app f x) T →
    (∀ u, ¬ Step (app f x) u) → ∃ i A, hd f = var i ∧ nth Γ i = some A
  | var i, x, T, d, _ => by
    obtain ⟨A, B, hf, _, _⟩ := gen_app d
    obtain ⟨C, hn, _⟩ := gen_var hf
    exact ⟨i, C, by simp [hd], hn⟩
  | app f y, x, T, d, hn => by
    obtain ⟨A, B, hf, _, _⟩ := gen_app d
    obtain ⟨i, C, e, h⟩ := ne_head f hf (fun u s => hn _ (Step.appL x s))
    exact ⟨i, C, by simpa [hd] using e, h⟩
  | lam A b, x, T, _, hn => (hn _ (Step.beta A b x)).elim
  | srt s, x, T, d, _ => by
    obtain ⟨A, B, hf, _, _⟩ := gen_app d
    obtain ⟨s', c⟩ := gen_sp hf rfl
    exact (conv_srt_pi c).elim
  | pi C D, x, T, d, _ => by
    obtain ⟨A, B, hf, _, _⟩ := gen_app d
    obtain ⟨s', c⟩ := gen_sp hf rfl
    exact (conv_srt_pi c).elim

/-- A head whose type is no product takes no argument. -/
theorem head_nopi {sp : Spec} {Γ : List Tm} {i : Nat} {Ai : Tm} (hn : nth Γ i = some Ai)
    (hp : ∀ D E, ¬ Conv (lift (i + 1) 0 Ai) (pi D E)) :
    ∀ (f : Tm) {x T : Tm}, hd f = var i → ¬ Der sp Γ (app f x) T
  | var j, x, T, e, d => by
    obtain rfl : j = i := by simpa [hd] using e
    obtain ⟨A, B, hf, _, _⟩ := gen_app d
    obtain ⟨C, hn', c⟩ := gen_var hf
    rw [hn] at hn'
    cases hn'
    exact hp A B c
  | app f y, x, T, e, d => by
    obtain ⟨A, B, hf, _, _⟩ := gen_app d
    exact head_nopi hn hp f (by simpa [hd] using e) hf
  | srt _, _, _, e, _ => by simp [hd] at e
  | pi _ _, _, _, e, _ => by simp [hd] at e
  | lam _ _, _, _, e, _ => by simp [hd] at e

/-- A head of a family type `D → s` gives an application of type `s`, and takes no second argument. -/
theorem head_fam {sp : Spec} {Γ : List Tm} {i : Nat} {Ai D0 : Tm} {s0 : Nat} (hn : nth Γ i = some Ai)
    (hc : Conv (lift (i + 1) 0 Ai) (pi D0 (srt s0))) :
    ∀ (f : Tm) {x T : Tm}, hd f = var i → Der sp Γ (app f x) T → Conv T (srt s0)
  | var j, x, T, e, d => by
    obtain rfl : j = i := by simpa [hd] using e
    obtain ⟨A, B, hf, _, c1⟩ := gen_app d
    obtain ⟨C, hn', c⟩ := gen_var hf
    rw [hn] at hn'
    cases hn'
    have hB := (pi_inj (c.symm.trans hc)).2
    exact c1.symm.trans (conv_inst hB 0 x)
  | app f y, x, T, e, d => by
    obtain ⟨A, B, hf, _, _⟩ := gen_app d
    exact (conv_srt_pi (head_fam hn hc f (by simpa [hd] using e) hf).symm).elim
  | srt _, _, _, e, _ => by simp [hd] at e
  | pi _ _, _, _, e, _ => by simp [hd] at e
  | lam _ _, _, _, e, _ => by simp [hd] at e

/-! ## `λP2` does not prove `0 = 1` -/

/-- The type of predicates on `Nat`. -/
def PtyT : Tm := pi NatT (srt 0)

/-- **Leibniz equality** of closed terms: `Π Q : Nat → *. Q a → Q b`. -/
def eqT (a b : Tm) : Tm := pi PtyT (pi (app (var 0) a) (app (var 1) b))

theorem lift_Pty (d c : Nat) : lift d c PtyT = PtyT := by simp [PtyT, lift, closed_lift cl_NatT]

theorem nth_nil (i : Nat) : nth [] i = none := by cases i <;> rfl

/-- **Distinct closed normal terms are not Leibniz-equal in `λP2`.** -/
theorem leibniz_neq {a b p : Tm} (ha : scp 0 a) (na : isNf a = true) (nb : isNf b = true) (hab : a ≠ b)
    (d : Der lamP2 [] p (eqT a b)) : False := by
  obtain ⟨p', st, hn⟩ := sn_nf (lamP2_sn d)
  have d' := subred_pts_star d st
  cases p' with
  | var i =>
    obtain ⟨A, h, _⟩ := gen_var d'
    rw [nth_nil] at h; exact nomatch h
  | srt s => obtain ⟨s', c⟩ := gen_sp d' rfl; exact conv_srt_pi c
  | pi C D => obtain ⟨s', c⟩ := gen_sp d' rfl; exact conv_srt_pi c
  | app f x =>
    obtain ⟨i, A, _, h⟩ := ne_head f d' hn
    rw [nth_nil] at h; exact nomatch h
  | lam A1 b1 =>
    obtain ⟨B1, _, hb1, _, c⟩ := gen_lam d'
    obtain ⟨cA1, cB1⟩ := pi_inj c
    have hn1 : ∀ u, ¬ Step b1 u := fun u s => hn _ (Step.lamR A1 s)
    have k1 : Conv (lift 1 0 A1) PtyT := by have := conv_lift cA1 1 0; rwa [lift_Pty] at this
    have k2 : Conv (lift 2 0 A1) PtyT := by have := conv_lift cA1 2 0; rwa [lift_Pty] at this
    cases b1 with
    | var i =>
      obtain ⟨C, hC, c2⟩ := gen_var hb1
      cases i with
      | zero =>
        simp only [nth, Option.some.injEq] at hC
        subst hC
        exact conv_pi_vh rfl (pi_inj (k1.symm.trans (c2.trans cB1))).1
      | succ i => rw [nth, nth_nil] at hC; exact nomatch hC
    | srt s => obtain ⟨s', c2⟩ := gen_sp hb1 rfl; exact conv_srt_pi (c2.trans cB1)
    | pi C D => obtain ⟨s', c2⟩ := gen_sp hb1 rfl; exact conv_srt_pi (c2.trans cB1)
    | app f x =>
      obtain ⟨i, A, e, hA⟩ := ne_head f hb1 hn1
      cases i with
      | zero =>
        simp only [nth, Option.some.injEq] at hA
        subst hA
        exact conv_srt_pi ((head_fam (Γ := [A1]) rfl k1 f e hb1).symm.trans cB1)
      | succ i => rw [nth, nth_nil] at hA; exact nomatch hA
    | lam A2 c =>
      obtain ⟨C, _, hc, _, c3⟩ := gen_lam hb1
      obtain ⟨cA2, cC⟩ := pi_inj (c3.trans cB1)
      have hn2 : ∀ u, ¬ Step c u := fun u s => hn1 _ (Step.lamR A2 s)
      have l2 : Conv (lift 1 0 A2) (app (var 1) a) := by
        have := conv_lift cA2 1 0
        simpa [lift, closed_lift ha] using this
      cases c with
      | var i =>
        obtain ⟨C', hC', c4⟩ := gen_var hc
        cases i with
        | zero =>
          simp only [nth, Option.some.injEq] at hC'
          subst hC'
          have e := conv_nf (l2.symm.trans (c4.trans cC)) (by simp [isNf, isNe, na]) (by simp [isNf, isNe, nb])
          simp only [app.injEq, true_and] at e
          exact hab e
        | succ i =>
          cases i with
          | zero =>
            simp only [nth, Option.some.injEq] at hC'
            subst hC'
            exact conv_pi_vh rfl (k2.symm.trans (c4.trans cC))
          | succ i => rw [nth, nth, nth_nil] at hC'; exact nomatch hC'
      | srt s => obtain ⟨s', c4⟩ := gen_sp hc rfl; exact conv_srt_vh rfl (c4.trans cC)
      | pi C D => obtain ⟨s', c4⟩ := gen_sp hc rfl; exact conv_srt_vh rfl (c4.trans cC)
      | lam A3 e =>
        obtain ⟨_, _, _, _, c4⟩ := gen_lam hc
        exact conv_pi_vh rfl (c4.trans cC)
      | app f x =>
        obtain ⟨i, A, e, hA⟩ := ne_head f hc hn2
        cases i with
        | zero =>
          simp only [nth, Option.some.injEq] at hA
          subst hA
          exact head_nopi (Γ := [A2, A1]) rfl (fun D E h => conv_pi_vh rfl (h.symm.trans l2)) f e hc
        | succ i =>
          cases i with
          | zero =>
            simp only [nth, Option.some.injEq] at hA
            subst hA
            exact conv_srt_vh rfl ((head_fam (Γ := [A2, A1]) rfl k2 f e hc).symm.trans cC)
          | succ i => rw [nth, nth, nth_nil] at hA; exact nomatch hA

/-- **`λP2` does not prove `m = n` for distinct numerals.** -/
theorem num_neq {m n : Nat} (h : m ≠ n) (p : Tm) : ¬ Der lamP2 [] p (eqT (num m) (num n)) :=
  fun d => leibniz_neq (num_closed m) (num_nf m) (num_nf n) (fun e => h (num_inj (e ▸ .refl _))) d

/-- **`λP2` does not prove `0 = 1`.** -/
theorem zero_ne_one (p : Tm) : ¬ Der lamP2 [] p (eqT (num 0) (num 1)) := num_neq (by decide) p

/-- `eqT` is the Leibniz equality `Fr.Eq` of `Frege.lean`. -/
theorem Eq_db (a b : Tm) : (Fr.Eq (.cl a) (.cl b)).db [] = eqT a b := rfl

end TDLean.TypeSys
