/-
  TDLean.Constructive.CxDBNRoots -- **W1221: real polynomials from root lists; square roots of the model roots; the
  strip from an explicit root list** (de Bruijn plan, Part D, algebra for steps 3 and 6).

  The polynomial models of Part D are built in the variable `w = z²` and brought back to `z` by taking, for every
  root `α`, the two roots `±a` of `x² − α` (computed by `Cx.pfactor`; roots of polynomials are data, zeros of `ξ` are
  not).
  * `Cx.dbrQ α = [−α, 0, 1]`, `Cx.dbrS α` (its two roots), **`Cx.dbrS_spec`**: `Π_{r}(x − r) = x² − α`,
    `Cx.dbrS_root`: `r² = α`;
  * `Cx.dbrL` (all square roots of a list), **`Cx.dbrL_prod`**: `Π_{r ∈ dbrL L}(x − r) = Π_{α ∈ L}(x² − α)`;
  * `Cx.dbr_plin_len`, **`Cx.dbr_plin_lead`**: `plin zs` is monic of degree `|zs|`;
  * **`Cx.dbr_strip`**: if `p = Π(x − a)` and every `a` has `(Im a)² ≤ E`, then `PStrip p E` (each factor is apart
    from `0` above the strip; `Cx.prodLin_low`);
  * **`Cx.dbrL_real`**: `PReal (plin L) → PReal (plin (dbrL L))`; **`Cx.dbrL_strip`**.

  Algebra of polynomials only. Nothing here concerns `ζ`; RH is open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDBNLow
import TDLean.Constructive.CxMinModPoly
import TDLean.Constructive.CxJensen
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Square roots through `x² − α` -/

/-- `x² − α` as a coefficient list. -/
def dbrQ (α : Cx) : List Cx := [-α, ofR (R.ofQ 0), ofR (R.ofQ 1)]

/-- The two roots of `x² − α`. -/
def dbrS (α : Cx) : List Cx := (pfactor 2 (dbrQ α) rfl (eqv_refl _)).1

theorem dbrQ_eval (α x : Cx) : Eqv (peval (dbrQ α) x) (x * x + -α) :=
  CE.eqv [α, x] (e1 := .add (.neg (.var 0)) (.mul (.var 1) (.add (.const 0) (.mul (.var 1) (.add (.const 1)
    (.mul (.var 1) (.const 0)))))))
    (e2 := .add (.mul (.var 1) (.var 1)) (.neg (.var 0))) (fun v => by dbc) (fun v => by dbc)

/-- **`Π_{r}(x − r) = x² − α`.** -/
theorem dbrS_spec (α x : Cx) : Eqv (prodLin (dbrS α) x) (x * x + -α) :=
  eqv_trans (eqv_symm ((pfactor 2 (dbrQ α) rfl (eqv_refl _)).2.2 x)) (dbrQ_eval α x)

theorem dbrS_root {α r : Cx} (h : r ∈ dbrS α) : Eqv (r * r) α := by
  have h0 := eqv_trans (eqv_symm (dbrQ_eval α r)) (pfactor_root (n := 2) (p := dbrQ α) rfl (eqv_refl _) h)
  exact eqv_trans (CE.eqv [r * r, α] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    (fun v => by dbc) (fun v => by dbc)) (eqv_trans (add_respects h0 (eqv_refl _))
      (CE.eqv [α] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) (fun v => by dbc) (fun v => by dbc)))

/-- All the square roots of a list. -/
def dbrL : List Cx → List Cx
  | [] => []
  | α :: L => dbrS α ++ dbrL L

/-- **`Π_{r ∈ dbrL L}(x − r) = Π_{α ∈ L}(x² − α)`.** -/
theorem dbrL_prod : ∀ (L : List Cx) (x : Cx), Eqv (prodLin (dbrL L) x) (prodLin L (x * x))
  | [], _ => eqv_refl _
  | α :: L, x => eqv_trans (prodLin_append _ _ x) (mul_respects (dbrS_spec α x) (dbrL_prod L x))

theorem dbrL_mem : ∀ {L : List Cx} {r : Cx}, r ∈ dbrL L → ∃ α, α ∈ L ∧ r ∈ dbrS α
  | [], _, h => nomatch h
  | α :: L, r, h => by
    rcases List.mem_append.mp h with h1 | h2
    · exact ⟨α, List.mem_cons_self .., h1⟩
    · obtain ⟨β, hβ, hr⟩ := dbrL_mem h2
      exact ⟨β, List.mem_cons_of_mem _ hβ, hr⟩

/-! ## Monic polynomials from root lists -/

theorem dbr_plin_len : ∀ zs : List Cx, (plin zs).length = zs.length + 1
  | [] => rfl
  | z :: zs => by show (pmulLin _ _).length = _; rw [pmulLin_length, dbr_plin_len zs]; rfl

/-- **`plin zs` is monic of degree `|zs|`.** -/
theorem dbr_plin_lead : ∀ zs : List Cx, Eqv (pcoef (plin zs) zs.length) (ofR (R.ofQ 1))
  | [] => eqv_refl _
  | z :: zs => by
    show Eqv (pcoef (padd (pscale (-z) (plin zs)) (ofR (R.ofQ 0) :: plin zs)) (zs.length + 1)) _
    refine eqv_trans (pcoef_padd _ _ _) (eqv_trans (add_respects (pcoef_pscale _ _ _) (dbr_plin_lead zs)) ?_)
    rw [pcoef_ge (plin zs) (zs.length + 1) (by rw [dbr_plin_len])]
    exact CE.eqv [-z] (e1 := .add (.mul (.var 0) (.const 0)) (.const 1)) (e2 := .const 1)
      (fun v => by dbc) (fun v => by dbc)

/-! ## The strip from an explicit root list -/

theorem dbr_xy {x y g Y : R} (hg : R.Le (R.ofQ 0) g) (hxy : R.Le g (x * y)) (hy : R.Le (y * y) Y) :
    R.Le (g * g) ((x * x) * Y) := by
  have h1 : R.Le (g * g) ((x * y) * (x * y)) := rmul_le2 hxy hxy (R.le_trans hg hxy) hg
  refine R.le_trans h1 (R.le_of_eqv_of_le (RE.eqv [x, y] (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
    (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by dbq)
      (R.mul_le_mul_left' (R.mul_self_nonneg x) hy))

/-- **`PStrip` from an explicit root list.** -/
theorem dbr_strip {p zs : List Cx} {E : R} (hf : ∀ x, Eqv (peval p x) (prodLin zs x))
    (hz : ∀ a, a ∈ zs → R.Le (a.im * a.im) E) : PStrip p E := by
  intro z hz0
  refine R.le_of_not_lt fun hlt => ?_
  obtain ⟨c, hc⟩ := dbn_lt_gap hlt
  have hE0 : ∀ a, a ∈ zs → R.Le (R.ofQ 0) E := fun a ha => R.le_trans (R.mul_self_nonneg _) (hz a ha)
  -- a uniform bound for `(Im z + Im a)²`
  have hY : ∀ a, a ∈ zs → R.Le ((z.im + a.im) * (z.im + a.im))
      (R.ofQ (mq (R.bound (R.ofQ (mq 2) * (z.im * z.im) + R.ofQ (mq 2) * E)))) := fun a ha => by
    refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _))
    have h1 : R.Le ((z.im + a.im) * (z.im + a.im)) (R.ofQ (mq 2) * (z.im * z.im) + R.ofQ (mq 2) * (a.im * a.im)) := by
      refine R.le_of_eqv_of_le (RE.eqv [z.im, a.im] (e1 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
        (e2 := .add (.add (.mul (.const (mq 2)) (.mul (.var 0) (.var 0))) (.mul (.const (mq 2)) (.mul (.var 1) (.var 1))))
          (.neg (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1)))))) fun v => by dbq) ?_
      refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.mul_self_nonneg (z.im + -a.im))))
        (R.le_of_eqv ?_)
      exact RE.eqv [R.ofQ (mq 2) * (z.im * z.im) + R.ofQ (mq 2) * (a.im * a.im)] (e1 := .add (.var 0) (.neg (.const 0)))
        (e2 := .var 0) fun v => by dbq
    exact R.le_trans h1 (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (by decide)) (hz a ha)))
  generalize R.bound (R.ofQ (mq 2) * (z.im * z.im) + R.ofQ (mq 2) * E) = B at hY
  -- each factor is apart from `0`
  have hfac : ∀ a, a ∈ zs → R.Le (R.ofQ (invSucc ((B + 1) * ((c + 1) * (c + 1)) - 1))) (normSq (z + -a)) := by
    intro a ha
    have hxy : R.Le (R.ofQ (invSucc c)) ((z.im + -a.im) * (z.im + a.im)) := by
      have h2 : R.Le (E + R.ofQ (invSucc c) + -(a.im * a.im)) (z.im * z.im + -(a.im * a.im)) :=
        R.add_le_add hc (R.le_refl _)
      have h3 : R.Le (R.ofQ (invSucc c)) (E + R.ofQ (invSucc c) + -(a.im * a.im)) := by
        refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc c)) (e2 := .add (.const 0) (.const (invSucc c)))
          fun v => by dbq)) (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0)
            (e2 := .add (.const 0) (.neg (.const 0))) fun v => by dbq) (R.le_refl _)) (R.le_refl _)) ?_)
        have h4 : R.Le (R.ofQ 0) (E + -(a.im * a.im)) := by
          have := R.add_le_add (hz a ha) (R.le_refl (-(a.im * a.im)))
          exact R.le_trans (R.le_of_eqv (RE.eqv [a.im] (e1 := .const 0)
            (e2 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 0) (.var 0)))) fun v => by dbq)) this
        refine R.le_trans (R.add_le_add (R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0)))
          (e2 := .const 0) fun v => by dbq) h4) (R.le_refl _)) (R.le_of_eqv ?_)
        exact RE.eqv [E, a.im] (e1 := .add (.add (.var 0) (.neg (.mul (.var 1) (.var 1)))) (.const (invSucc c)))
          (e2 := .add (.add (.var 0) (.const (invSucc c))) (.neg (.mul (.var 1) (.var 1)))) fun v => by dbq
      refine R.le_trans h3 (R.le_trans h2 (R.le_of_eqv ?_))
      exact RE.eqv [z.im, a.im] (e1 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))
        (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.var 1))) fun v => by dbq
    have hb := dbr_xy (R.ofQ_le (invSucc_nonneg c)) hxy (hY a ha)
    -- `x² ≥ g²/(B+1)`
    have hx2 : R.Le (R.ofQ (invSucc ((B + 1) * ((c + 1) * (c + 1)) - 1))) ((z.im + -a.im) * (z.im + -a.im)) := by
      have h5 := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg B)) (R.le_trans hb (R.mul_le_mul_left'
        (R.mul_self_nonneg _) (mq_cast_le (Nat.le_succ B))))
      refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h5 (R.le_of_eqv ?_))
      · have hp : 1 ≤ (B + 1) * ((c + 1) * (c + 1)) := Nat.mul_pos (dbl_p1 _) (Nat.mul_pos (dbl_p1 _) (dbl_p1 _))
        refine RE.eqv [] (e1 := .const (invSucc ((B + 1) * ((c + 1) * (c + 1)) - 1)))
          (e2 := .mul (.const (invSucc B)) (.mul (.const (invSucc c)) (.const (invSucc c)))) fun v => ?_
        simp only [RE.ev]; unfold Q.Eqv invSucc
        simp only [mul_num, mul_den, Nat.sub_add_cancel hp]; push_cast; iring
      · exact RE.eqv [z.im + -a.im] (e1 := .mul (.const (invSucc B)) (.mul (.mul (.var 0) (.var 0))
          (.const (mq (B + 1))))) (e2 := .mul (.var 0) (.var 0)) fun v => by dbq
    refine R.le_trans hx2 (R.le_trans (R.le_of_eqv (RE.eqv [(z + -a).im] (e1 := .mul (.var 0) (.var 0))
      (e2 := .add (.const 0) (.mul (.var 0) (.var 0))) fun v => by dbq)) (R.add_le_add (R.mul_self_nonneg _)
        (R.le_refl _)))
  have hlow := prodLin_low zs hfac
  have h0 : R.Eqv (normSq (prodLin zs z)) (R.ofQ 0) :=
    R.eqv_trans (normSq_respects (eqv_trans (eqv_symm (hf z)) hz0)) (RE.eqv []
      (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.const 0))) (e2 := .const 0) fun v => by dbq)
  exact dbn_absurd (N := R.ofQ 0) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const 0) (.const (invSucc (kpw ((B + 1) * ((c + 1) * (c + 1)) - 1) zs.length))))
    (e2 := .const (invSucc (kpw ((B + 1) * ((c + 1) * (c + 1)) - 1) zs.length))) fun v => by dbq))
      (R.le_of_le_of_eqv hlow h0))

/-! ## Back to the `z`-plane -/

/-- **Reality passes to the square roots.** -/
theorem dbrL_real {L : List Cx} (hr : PReal (plin L)) : PReal (plin (dbrL L)) := fun x => by
  have e1 : Eqv (peval (plin (dbrL L)) (conj x)) (prodLin L (conj x * conj x)) :=
    eqv_trans (peval_plin _ _) (dbrL_prod L _)
  have e2 : Eqv (conj x * conj x) (conj (x * x)) :=
    CE.eqv [x] (e1 := .mul (.conj (.var 0)) (.conj (.var 0))) (e2 := .conj (.mul (.var 0) (.var 0)))
      (fun v => by dbc) (fun v => by dbc)
  have e3 : Eqv (prodLin L (conj x * conj x)) (conj (peval (plin L) (x * x))) :=
    eqv_trans (eqv_symm (peval_plin L _)) (eqv_trans (peval_respects_arg _ e2) (hr (x * x)))
  have e4 : Eqv (peval (plin L) (x * x)) (peval (plin (dbrL L)) x) :=
    eqv_trans (peval_plin L _) (eqv_trans (eqv_symm (dbrL_prod L x)) (eqv_symm (peval_plin _ _)))
  exact eqv_trans e1 (eqv_trans e3 (dbn_conj_resp e4))

/-- **The `z`-plane strip from the square roots.** -/
theorem dbrL_strip {L : List Cx} {E : R} (h : ∀ α r, α ∈ L → r ∈ dbrS α → R.Le (r.im * r.im) E) :
    PStrip (plin (dbrL L)) E :=
  dbr_strip (peval_plin _) fun r hr => by
    obtain ⟨α, hα, hr'⟩ := dbrL_mem hr
    exact h α r hα hr'

end Cx

end TDLean.Constructive
