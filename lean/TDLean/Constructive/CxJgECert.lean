/-
  TDLean.Constructive.CxJgECert -- **W1094: the cell checker for quadratic forms in the kernel derivatives** (move 15, P4).

  Quadratic forms `Σ c tˢ F_i F_j` (`Cx.jkQF`) are normalised (`Cx.jkNorm`: indices sorted, equal keys merged) without
  changing their value (**`Cx.jk_norm`**), so the iterated derivatives of `E_M` stay short lists (`Cx.jkNL`). The checker
  **`Cx.jkCell L μ x h`** evaluates, at the rational point `x`, balls of `Ĝ_j(x)` (`j ≤ 3`) for the normalised derivatives
  of `G = jeG L`, and a bound of `|Ĝ_4|` on `[x, x + h]` (`CxJgEVal`), and checks the third-order Taylor lower bound
  `Ĝ₀ + Σ_{j=1}^{3} min(0, Ĝ_j) hʲ/j! − e^{h/2}·sup|Ĝ₄|·h⁴/24 ≥ μ`.

  The Turán inequalities for the Taylor coefficients of `Ξ` are an unconditional family in the literature
  (Csordas–Norfolk–Varga 1986); they do not bear on RH, which is open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgEVal
import TDLean.Constructive.CxJgEDer
import TDLean.Core.Ring
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Normalised quadratic forms -/

/-- **`Σ c tˢ F_i F_j`** for a family `F`. -/
def jkQF (F : Nat → R) (t : R) : JeQ → R
  | [] => R.ofQ 0
  | (c, s, i, j) :: L => R.ofQ c * (R.pw t s * (F i * F j)) + jkQF F t L

theorem jk_QF_G (M : Nat) (t : R) : ∀ L : JeQ, jeG M t L = jkQF (fun i => jdP i M t) t L
  | [] => rfl
  | (c, s, i, j) :: L => by simp only [jeG, jkQF, jk_QF_G M t L]

theorem jk_QF_Gh (M : Nat) (t : R) : ∀ L : JeQ, jeGh M t L = jkQF (fun i => jeQh i t M) t L
  | [] => rfl
  | (c, s, i, j) :: L => by simp only [jeGh, jkQF, jk_QF_Gh M t L]

/-- Sorted indices. -/
def jkCan : Q × Nat × Nat × Nat → Q × Nat × Nat × Nat
  | (c, s, i, j) => if i ≤ j then (c, s, i, j) else (c, s, j, i)

/-- Insert, merging an equal key. -/
def jkIns (e : Q × Nat × Nat × Nat) : JeQ → JeQ
  | [] => [e]
  | e' :: L => if e.2 = e'.2 then (e.1 + e'.1, e'.2) :: L else e' :: jkIns e L

/-- **Normal form.** -/
def jkNorm : JeQ → JeQ
  | [] => []
  | e :: L => jkIns (jkCan e) (jkNorm L)

/-- One term. -/
abbrev jkT1 (F : Nat → R) (t : R) (e : Q × Nat × Nat × Nat) : R := R.ofQ e.1 * (R.pw t e.2.1 * (F e.2.2.1 * F e.2.2.2))

theorem jk_QF_cons (F : Nat → R) (t : R) (e : Q × Nat × Nat × Nat) (L : JeQ) :
    jkQF F t (e :: L) = jkT1 F t e + jkQF F t L := by
  obtain ⟨c, s, i, j⟩ := e; rfl

theorem jk_can (F : Nat → R) (t : R) (e : Q × Nat × Nat × Nat) : R.Eqv (jkT1 F t (jkCan e)) (jkT1 F t e) := by
  obtain ⟨c, s, i, j⟩ := e
  by_cases h : i ≤ j
  · have e : jkCan (c, s, i, j) = (c, s, i, j) := by
      show (if i ≤ j then (c, s, i, j) else (c, s, j, i)) = _; rw [if_pos h]
    rw [e]; exact R.eqv_refl _
  · have e : jkCan (c, s, i, j) = (c, s, j, i) := by
      show (if i ≤ j then (c, s, i, j) else (c, s, j, i)) = _; rw [if_neg h]
    rw [e]; exact R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.mul_comm _ _))

theorem jk_merge_alg (a b X : R) : R.Eqv ((a + b) * X) (a * X + b * X) :=
  RE.eqv [a, b, X] (e1 := .mul (.add (.var 0) (.var 1)) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) fun v => by joqr

theorem jk_swap_alg (a b c : R) : R.Eqv (b + (a + c)) (a + (b + c)) :=
  RE.eqv [a, b, c] (e1 := .add (.var 1) (.add (.var 0) (.var 2))) (e2 := .add (.var 0) (.add (.var 1) (.var 2)))
    fun v => by joqr

theorem jk_ins (F : Nat → R) (t : R) (e : Q × Nat × Nat × Nat) :
    ∀ L : JeQ, R.Eqv (jkQF F t (jkIns e L)) (jkT1 F t e + jkQF F t L)
  | [] => by
    rw [show jkIns e [] = [e] from rfl, jk_QF_cons]; exact R.eqv_refl _
  | e' :: L => by
    unfold jkIns
    split
    · rename_i hk
      rw [jk_QF_cons, jk_QF_cons]
      have : jkT1 F t (e.1 + e'.1, e'.2) = R.ofQ (e.1 + e'.1) * (R.pw t e'.2.1 * (F e'.2.2.1 * F e'.2.2.2)) := rfl
      rw [this]
      have ht : jkT1 F t e = R.ofQ e.1 * (R.pw t e'.2.1 * (F e'.2.2.1 * F e'.2.2.2)) := by
        show R.ofQ e.1 * (R.pw t e.2.1 * (F e.2.2.1 * F e.2.2.2)) = _
        rw [hk]
      rw [ht]
      refine R.eqv_trans (R.add_respects (R.eqv_trans (R.mul_respects (jk_ofQ_add _ _) (R.eqv_refl _))
        (jk_merge_alg _ _ _)) (R.eqv_refl _)) ?_
      exact RE.eqv [R.ofQ e.1 * (R.pw t e'.2.1 * (F e'.2.2.1 * F e'.2.2.2)),
          R.ofQ e'.1 * (R.pw t e'.2.1 * (F e'.2.2.1 * F e'.2.2.2)), jkQF F t L]
        (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun v => by joqr
    · rw [jk_QF_cons, jk_QF_cons]
      exact R.eqv_trans (R.add_respects (R.eqv_refl _) (jk_ins F t e L)) (jk_swap_alg _ _ _)

/-- **Normalisation keeps the value.** -/
theorem jk_norm (F : Nat → R) (t : R) : ∀ L : JeQ, R.Eqv (jkQF F t (jkNorm L)) (jkQF F t L)
  | [] => R.eqv_refl _
  | e :: L => by
    show R.Eqv (jkQF F t (jkIns (jkCan e) (jkNorm L))) _
    rw [jk_QF_cons]
    exact R.eqv_trans (jk_ins F t _ _) (R.add_respects (jk_can F t e) (jk_norm F t L))

/-- **Normalised derivatives** `N₀ = norm L`, `N_{j+1} = norm (D N_j)`. -/
def jkNL (L : JeQ) : Nat → JeQ
  | 0 => jkNorm L
  | j + 1 => jkNorm (jeGD (jkNL L j))

/-! ## The checker -/

abbrev jkMin0 (q : Q) : Q := if Q.Le 0 q then 0 else q

/-- The ball lower end of `Ĝ_j(x)`. -/
abbrev jkLj (L : JeQ) (x : Q) (j : Nat) : Q := (jkGB x (jkNL L j)).1 + -(jkGB x (jkNL L j)).2

/-- **The lower bound of `Ĝ` on `[x, x + h]`.** -/
def jkLo (L : JeQ) (x h : Q) : Q :=
  jkLj L x 0 + jkMin0 (jkLj L x 1) * (jkQp h 1 * jeIF 1) + jkMin0 (jkLj L x 2) * (jkQp h 2 * jeIF 2) +
    jkMin0 (jkLj L x 3) * (jkQp h 3 * jeIF 3) +
    -(expHi (h * invSucc 1) 20 * jkGS x h (jkNL L 4) * (jkQp h 4 * jeIF 4))

/-- **One cell.** -/
def jkCell (L : JeQ) (μ x h : Q) : Bool :=
  jkOK x && expOK h 20 && expOK (h * invSucc 1) 20 && decide (Q.Le 0 h) && decide (Q.Le 0 μ) &&
    decide (Q.Le μ (jkLo L x h)) && decide (Q.Le (x + h) 2)

/-! ## Soundness of one cell -/

/-- The functions `G_j = jeG (N_j)`. -/
abbrev jkGf (L : JeQ) (M : Nat) (j : Nat) (t : R) : R := jeG M t (jkNL L j)

theorem jk_Gf_der (L : JeQ) (M K j : Nat) : ∃ ω, R.HasDerivOnR (jkGf L M j) (jkGf L M (j + 1)) K ω := by
  obtain ⟨ω, h⟩ := jeG_der (jkNL L j) M K
  refine ⟨ω, R.HasDerivOnR.congr h fun t => ?_⟩
  show R.Eqv (jeG M t (jeGD (jkNL L j))) (jeG M t (jkNorm (jeGD (jkNL L j))))
  rw [jk_QF_G, jk_QF_G]; exact R.eqv_symm (jk_norm _ _ _)

theorem jk_cell_parts {L : JeQ} {μ x h : Q} (hc : jkCell L μ x h = true) :
    jkOK x = true ∧ expOK h 20 = true ∧ expOK (h * invSucc 1) 20 = true ∧ Q.Le 0 h ∧ Q.Le 0 μ ∧
      Q.Le μ (jkLo L x h) ∧ Q.Le (x + h) 2 := by
  unfold jkCell at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := hc
  exact ⟨a, b, c, d, e, f, g⟩

/-- One Taylor term: `min(0, lo)·c ≤ g·w` for `0 ≤ w ≤ c`, `lo ≤ g`. -/
theorem jk_tl {g w : R} {lo c : Q} (hw0 : R.Le (R.ofQ 0) w) (hw : R.Le w (R.ofQ c)) (hg : R.Le (R.ofQ lo) g) :
    R.Le (R.ofQ (jkMin0 lo * c)) (g * w) := by
  unfold jkMin0
  by_cases h0 : Q.Le 0 lo
  · rw [if_pos h0]
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (0 * c)) (e2 := .const 0) fun _ => by joqr))
      (R.mul_nonneg (R.le_trans (R.ofQ_le h0) hg) hw0)
  · rw [if_neg h0]
    have hl : Q.Le lo 0 := Q.le_of_lt (Q.lt_of_not_le h0)
    -- lo·c ≤ lo·w ≤ g·w
    have hneg : R.Le (R.ofQ 0) (-(R.ofQ lo)) :=
      R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun _ => by joqr) (R.neg_le_neg (R.ofQ_le hl))
    have h1 : R.Le (R.ofQ lo * R.ofQ c) (R.ofQ lo * w) := by
      have h2 : R.Le (w * -(R.ofQ lo)) (R.ofQ c * -(R.ofQ lo)) := R.mul_le_mul_nonneg hw hneg
      have e1 : R.Eqv (w * -(R.ofQ lo)) (-(R.ofQ lo * w)) :=
        RE.eqv [w] (e1 := .mul (.var 0) (.neg (.const lo))) (e2 := .neg (.mul (.const lo) (.var 0))) fun v => by joqr
      have e2 : R.Eqv (R.ofQ c * -(R.ofQ lo)) (-(R.ofQ lo * R.ofQ c)) :=
        RE.eqv [] (e1 := .mul (.const c) (.neg (.const lo))) (e2 := .neg (.mul (.const lo) (.const c))) fun v => by joqr
      have h3 := R.neg_le_neg (R.le_of_eqv_of_le (R.eqv_symm e1) (R.le_of_le_of_eqv h2 e2))
      exact R.le_of_eqv_of_le (R.eqv_symm (R.neg_neg_eqv _)) (R.le_of_le_of_eqv h3 (R.neg_neg_eqv _))
    exact R.le_trans (R.le_of_eqv (jk_ofQ_mul _ _)) (R.le_trans h1 (R.mul_le_mul_nonneg hg hw0))

theorem jk_pwIF {s : R} {h : Q} (hs0 : R.Le (R.ofQ 0) s) (hsh : R.Le s (R.ofQ h)) (j : Nat) :
    R.Le (R.ofQ 0) (R.pw s j * R.ofQ (jeIF j)) ∧ R.Le (R.pw s j * R.ofQ (jeIF j)) (R.ofQ (jkQp h j * jeIF j)) := by
  have hI : R.Le (R.ofQ 0) (R.ofQ (jeIF j)) := R.ofQ_le (by
    unfold Q.Le jeIF; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; omega)
  refine ⟨R.mul_nonneg (R.pw_nonneg hs0 j) hI, R.le_trans (R.mul_le_mul_nonneg (R.pw_mono hs0 hsh j) hI) ?_⟩
  exact R.le_of_eqv (R.eqv_trans (R.mul_respects (jk_Qp h j) (R.eqv_refl _)) (R.eqv_symm (jk_ofQ_mul _ _)))

/-- `G_j(x) = E·Ĝ_j(x)` and the ball. -/
theorem jk_term_E {L : JeQ} {M : Nat} (hM : 3 ≤ M) {x : Q} (hx : jkOK x = true) (j : Nat) {w : R} {c : Q}
    (hw0 : R.Le (R.ofQ 0) w) (hw : R.Le w (R.ofQ c)) :
    R.Le (R.exp (R.ofQ (invSucc 1) * R.ofQ x) * R.ofQ (jkMin0 (jkLj L x j) * c)) (jkGf L M j (R.ofQ x) * w) := by
  have hb := jk_lo (jk_GB M hM hx (jkNL L j))
  have t1 := jk_tl hw0 hw hb
  refine R.le_trans (jk_lmul t1 (R.exp_nonneg _)) (R.le_of_eqv ?_)
  exact R.eqv_trans (R.eqv_symm (R.mul_assoc _ _ _)) (R.mul_respects (R.eqv_symm (jeG_hat _ M _)) (R.eqv_refl _))

theorem jk_sum_alg (E m0 m1 m2 m3 m4 : R) :
    R.Eqv (E * m0 + E * m1 + E * m2 + E * m3 + -(E * m4)) (E * (m0 + m1 + m2 + m3 + -m4)) :=
  RE.eqv [E, m0, m1, m2, m3, m4] (e1 := .add (.add (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
      (.mul (.var 0) (.var 3))) (.mul (.var 0) (.var 4))) (.neg (.mul (.var 0) (.var 5))))
    (e2 := .mul (.var 0) (.add (.add (.add (.add (.var 1) (.var 2)) (.var 3)) (.var 4)) (.neg (.var 5)))) fun v => by joqr

set_option maxHeartbeats 1000000 in
/-- **A checked cell gives `μ ≤ G(t)` on `[x, x + h]`**, for every `M ≥ 3`. -/
theorem jk_cell (L : JeQ) {μ x h : Q} (hc : jkCell L μ x h = true) (M : Nat) (hM : 3 ≤ M) {t : R}
    (ht1 : R.Le (R.ofQ x) t) (ht2 : R.Le t (R.ofQ x + R.ofQ h)) : R.Le (R.ofQ μ) (jeG M t L) := by
  obtain ⟨hx, hh, hh2, h0, hμ, hlo, h2⟩ := jk_cell_parts hc
  have hx0 : Q.Le 0 x := (jk_OK_parts hx).1
  have hK : ∀ y : R, R.Le (R.ofQ 0) y → R.Le y (R.ofQ (x + h)) → R.Le (R.abs y) (R.ofQ (mq 2)) := fun y a b =>
    R.le_of_eqv_of_le (R.abs_of_nonneg a) (R.le_trans b (R.ofQ_le (Q.le_trans h2 (by decide))))
  have exh : R.Eqv (R.ofQ x + R.ofQ h) (R.ofQ (x + h)) := R.eqv_symm (jk_ofQ_add x h)
  have hxr : R.Le (R.ofQ 0) (R.ofQ x) := R.ofQ_le hx0
  have hyr : R.Le (R.ofQ x) (R.ofQ x + R.ofQ h) :=
    R.le_of_eqv_of_le (RE.eqv [] (e1 := .const x) (e2 := .add (.const x) (.const 0)) fun _ => by joqr)
      (R.add_le_add (R.le_refl _) (R.ofQ_le h0))
  -- the exponential factor
  iset E := R.exp (R.ofQ (invSucc 1) * R.ofQ x) with hE
  have hE1 : R.Le (R.ofQ 1) E := R.le_trans (R.le_of_eqv (R.eqv_symm R.exp_zero))
    (R.exp_mono (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) hxr))
  have hE0 : R.Le (R.ofQ 0) E := R.exp_nonneg _
  iset S4 := jkGS x h (jkNL L 4)
  iset eh := expHi (h * invSucc 1) 20
  -- the fourth derivative bound
  have hL4 : ∀ τ, R.Le (R.ofQ x) τ → R.Le τ (R.ofQ x + R.ofQ h) → R.Le (-(E * R.ofQ (eh * S4))) (jkGf L M 4 τ) := by
    intro τ a b
    have hg := jk_GS M hM hx hh a b (jkNL L 4)
    have hτ : R.Le (R.exp (R.ofQ (invSucc 1) * τ)) (E * R.ofQ eh) := by
      refine R.le_trans (R.exp_mono (?_ : R.Le (R.ofQ (invSucc 1) * τ) (R.ofQ (invSucc 1) * R.ofQ x +
        R.ofQ (h * invSucc 1)))) (R.le_trans (R.le_of_eqv (R.exp_add _ _)) (jk_lmul (expEnc_spec hh2).2 hE0))
      refine R.le_trans (jk_lmul b (R.ofQ_le (invSucc_nonneg 1))) (R.le_of_eqv ?_)
      exact RE.eqv [R.ofQ x] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.const h)))
        (e2 := .add (.mul (.const (invSucc 1)) (.var 0)) (.const (h * invSucc 1))) fun v => by joqr
    have hab : R.Le (R.abs (jkGf L M 4 τ)) (E * R.ofQ (eh * S4)) := by
      refine R.le_of_eqv_of_le (R.abs_respects (jeG_hat _ M τ)) (R.le_of_eqv_of_le (R.abs_mul_eqv _ _) ?_)
      refine R.le_trans (rmul_le2 (R.le_of_eqv_of_le (R.abs_of_nonneg (R.exp_nonneg _)) hτ) hg
        (R.le_trans (R.exp_nonneg _) hτ) (R.abs_nonneg _)) (R.le_of_eqv ?_)
      exact R.eqv_trans (R.mul_assoc _ _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (jk_ofQ_mul _ _)))
    exact R.le_trans (R.neg_le_neg hab) (R.neg_abs_le_self' _)
  have T := je_taylor (G := jkGf L M) (K := 2) (by decide) (fun j => jk_Gf_der L M 2 j)
    (fun j _ _ e => jeG_resp _ M e) 3 (hK _ hxr (R.ofQ_le (Q.le_trans (Q.le_of_eqv (by
      unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0:Q).den = 1 from rfl]; iring))
      (Q.add_le_add (Q.le_refl x) h0))))
    (hK _ (R.le_trans hxr hyr) (R.le_of_le_of_eqv (R.le_refl _) exh)) hyr hL4 t ht1 ht2
  -- the pieces at s = t − x
  have hs0 : R.Le (R.ofQ 0) (t + -R.ofQ x) := R.le_of_eqv_of_le (RE.eqv [R.ofQ x] (e1 := .const 0)
    (e2 := .add (.var 0) (.neg (.var 0))) fun v => by joqr) (R.add_le_add ht1 (R.le_refl _))
  have hsh : R.Le (t + -R.ofQ x) (R.ofQ h) := R.le_of_le_of_eqv (R.add_le_add ht2 (R.le_refl (-R.ofQ x)))
    (RE.eqv [R.ofQ x] (e1 := .add (.add (.var 0) (.const h)) (.neg (.var 0))) (e2 := .const h) fun v => by joqr)
  obtain ⟨w0a, w0b⟩ := jk_pwIF hs0 hsh 0
  obtain ⟨w1a, w1b⟩ := jk_pwIF hs0 hsh 1
  obtain ⟨w2a, w2b⟩ := jk_pwIF hs0 hsh 2
  obtain ⟨w3a, w3b⟩ := jk_pwIF hs0 hsh 3
  obtain ⟨w4a, w4b⟩ := jk_pwIF hs0 hsh 4
  have p1 := jk_term_E (L := L) hM hx 1 w1a w1b
  have p2 := jk_term_E (L := L) hM hx 2 w2a w2b
  have p3 := jk_term_E (L := L) hM hx 3 w3a w3b
  -- j = 0: Ĝ₀ ≥ lo₀ and w₀ = 1
  have p0 : R.Le (E * R.ofQ (jkLj L x 0)) (jkGf L M 0 (R.ofQ x) * (R.pw (t + -R.ofQ x) 0 * R.ofQ (jeIF 0))) := by
    have hb := jk_lo (jk_GB M hM hx (jkNL L 0))
    refine R.le_trans (jk_lmul hb hE0) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.eqv_symm (jeG_hat _ M _)) ?_
    exact RE.eqv [jkGf L M 0 (R.ofQ x)] (e1 := .var 0) (e2 := .mul (.var 0) (.mul (.const 1) (.const 1)))
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; iring
  have p4 : R.Le ((E * R.ofQ (eh * S4)) * (R.pw (t + -R.ofQ x) 4 * R.ofQ (jeIF 4)))
      (E * R.ofQ (eh * S4 * (jkQp h 4 * jeIF 4))) := by
    have hS : R.Le (R.ofQ 0) (R.ofQ (eh * S4)) := by
      have hg := jk_GS M hM hx hh (R.le_refl _) hyr (jkNL L 4)
      exact R.le_trans (R.mul_nonneg (R.le_trans (R.exp_nonneg _) (expEnc_spec hh2).2)
        (R.le_trans (R.abs_nonneg _) hg)) (R.le_of_eqv (R.eqv_symm (jk_ofQ_mul _ _)))
    refine R.le_trans (jk_lmul w4b (R.mul_nonneg hE0 hS)) (R.le_of_eqv ?_)
    exact R.eqv_trans (R.mul_assoc _ _ _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (jk_ofQ_mul _ _)))
  -- assemble
  have hT : R.Le (E * R.ofQ (jkLj L x 0) + E * R.ofQ (jkMin0 (jkLj L x 1) * (jkQp h 1 * jeIF 1)) +
      E * R.ofQ (jkMin0 (jkLj L x 2) * (jkQp h 2 * jeIF 2)) + E * R.ofQ (jkMin0 (jkLj L x 3) * (jkQp h 3 * jeIF 3)) +
      -(E * R.ofQ (eh * S4 * (jkQp h 4 * jeIF 4)))) (jkGf L M 0 t) :=
    R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add (R.add_le_add p0 p1) p2) p3) (R.neg_le_neg p4)) T
  have hlo' : R.Le (E * R.ofQ μ) (jkGf L M 0 t) := by
    refine R.le_trans (jk_lmul (R.ofQ_le hlo) hE0) (R.le_trans (R.le_of_eqv ?_) hT)
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) ?_) (R.eqv_symm (jk_sum_alg _ _ _ _ _ _))
    unfold jkLo
    exact R.eqv_trans (jk_ofQ_add _ _) (R.add_respects (R.eqv_trans (jk_ofQ_add _ _) (R.add_respects
      (R.eqv_trans (jk_ofQ_add _ _) (R.add_respects (jk_ofQ_add _ _) (R.eqv_refl _))) (R.eqv_refl _)))
      (RE.eqv [] (e1 := .const (-(eh * S4 * (jkQp h 4 * jeIF 4)))) (e2 := .neg (.const (eh * S4 * (jkQp h 4 * jeIF 4))))
        fun _ => Q.eqv_refl _))
  have hfin : R.Le (R.ofQ μ) (E * R.ofQ μ) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const μ) (e2 := .mul (.const 1) (.const μ)) fun _ => by joqr))
      (R.mul_le_mul_nonneg hE1 (R.ofQ_le hμ))
  refine R.le_trans hfin (R.le_trans hlo' (R.le_of_eqv ?_))
  show R.Eqv (jeG M t (jkNorm L)) (jeG M t L)
  rw [jk_QF_G, jk_QF_G]; exact jk_norm _ _ _

/-! ## Chains of cells -/

/-- **A chain of overlapping checked cells** (overlap `≥ 2/65536`). -/
def jkCov (L : JeQ) (μ : Q) : List (Q × Q) → Bool
  | [] => true
  | [(x, h)] => jkCell L μ x h
  | (x, h) :: (x', h') :: r => jkCell L μ x h && decide (Q.Le x x') &&
      decide (Q.Le (x' + invSucc 65535 + invSucc 65535) (x + h)) && jkCov L μ ((x', h') :: r)

/-- The right end of a chain. -/
def jkEnd : List (Q × Q) → Q
  | [] => 0
  | [(x, h)] => x + h
  | _ :: e :: r => jkEnd (e :: r)

theorem jk_cov (L : JeQ) (μ : Q) (M : Nat) (hM : 3 ≤ M) :
    ∀ (r : List (Q × Q)) (x h : Q), jkCov L μ ((x, h) :: r) = true → ∀ t : R, R.Le (R.ofQ x) t →
      R.Le t (R.ofQ (jkEnd ((x, h) :: r))) → R.Le (R.ofQ μ) (jeG M t L)
  | [], x, h, hc, t, h1, h2 => jk_cell L hc M hM h1 (R.le_of_le_of_eqv h2 (jk_ofQ_add x h))
  | (x', h') :: r, x, h, hc, t, h1, h2 => by
    unfold jkCov at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hc1, hxx⟩, hov⟩, hrest⟩ := hc
    rcases R.dichQ t x' 65535 with ht | ht
    · exact jk_cell L hc1 M hM h1 (R.le_trans ht (R.le_trans (R.ofQ_le hov) (R.le_of_eqv (jk_ofQ_add x h))))
    · exact jk_cov L μ M hM r x' h' hrest t ht h2

end Cx

end TDLean.Constructive
