/-
  TDLean.Constructive.CxOddFk -- **W1144: the generation-4 checker with the free atom `−sin(2au)/u`** (move 16, H2
  option A).

  The checker of W980 (`Cx.fkChkI`, fixed-point slope forms, the prime cosine of `n = 2`) extended by one channel for
  `c₀·(−sin(2au)/u)` (`Cx.ozR`, W1142), `c₀ = c/2^P` of either sign:
  * **near regime** `0 ≤ x₀ ≤ x₁ ≤ u₀` (`2au₀ ≤ 1`): the atom is `≥ −2ac₀ + c₀(2a)³u²/6 − |2ac₀|·2B₅(2ax₁)⁴`
    (`Cx.oz_near`), a quadratic slope form in the constant slot (**`Cx.fz_near`**);
  * **far regime** `x₀ ≥ u₁` (`0 < u₁`; the overlap of the cover allows `u₁ < u₀`): the atom is `−c₀·w(u)·u sin(2au)` with `w = 1/u²` (`Cx.oz_far`), an extra coefficient
    `−c₀ w` of `u sin θ` (**`Cx.fk_w0`**: the slope form of `w = 1/(u − p)²` away from `p`, no `p₂ > 0` needed);
  * **`Cx.fk_intZ`**: `ε ≤ pzR(u) − κ cos(ℓu) + ozR(u)` on `[x₀, x₁]` from one evaluation of `Cx.fkChkIZ`;
  * blocks, chains and **`Cx.fk_allZ`**: the inequality for every real `u` (near `0`: shift of `ε` by the atom's lower
    bound `σ₀`; tail `u ≥ T`: shift by `|c₀|/(T+1)`, `Cx.oz_tail`; evenness `Cx.oz_even`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddSinc
import TDLean.Constructive.CxPhiFk
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The kernel `1/(u − p)²` away from `p` -/

/-- **Reciprocal enclosure** of `w = 1/(s + p₂)` for `s ∈ [s_L, s_H]`, `s_L + p₂ > 0`. -/
theorem fk_wenc0 {P : Nat} {w s2 : R} {p2 sLo sHi : Int} (hL : 0 < sLo + p2) (hLH : sLo ≤ sHi)
    (hw : R.Eqv (w * (s2 + R.ofQ (fkq (P + P) p2))) (R.ofQ 1)) (hw0 : R.Le (R.ofQ 0) w)
    (h1 : R.Le (R.ofQ (fkq (P + P) sLo)) s2) (h2 : R.Le s2 (R.ofQ (fkq (P + P) sHi))) :
    R.Le (R.ofQ (fkq P (fkRc P (sHi + p2)))) w ∧ R.Le w (R.ofQ (fkq P (fkRc P (sLo + p2) + 1))) := by
  have rL := fk_rc P (D := sHi + p2) (by omega)
  have rH := fk_rc P (D := sLo + p2) hL
  exact px_wb hw hw0 h1 h2 (Q.le_of_le_of_eqv rH.2.1 (Q.mul_respects (Q.eqv_refl _) (fkq_add _ _ _)))
    (Q.le_of_eqv_of_le (Q.mul_respects (Q.eqv_refl _) (fkq_add _ _ _)) rL.1) (fkq_nn rL.2.2) (fkq_nn (by have := rH.2.2; omega))

theorem fk_sqL_pos {x0 x1 p : Int} (h : 0 < x0 + -p) : fkSqL x0 x1 p = (x0 + -p) * (x0 + -p) := by
  unfold fkSqL
  have : fkNn (x0 + -p) = true := by
    generalize x0 + -p = d at h ⊢
    cases d with
    | ofNat n => rfl
    | negSucc n => exact absurd h (Int.not_lt.2 (Int.le_of_lt (Int.negSucc_lt_zero n)))
  rw [this]; rfl

/-- **`Cx.fk_w0`**: the slope form of `w ≥ 0` with `w(u)((u − p)² + p₂) = 1` for `u ≥ x₀`, where `x₀ > p` (no `p₂ > 0`). -/
theorem fk_w0 (P : Nat) {w : R → R} {p p2 : Int} (hp2 : 0 ≤ p2) {x0 x1 : Int} (hx0 : 0 < x0 + -p) (h01 : x0 ≤ x1)
    (hw : ∀ u : R, R.Le (R.ofQ (fkq P x0)) u →
      R.Eqv (w u * ((u + -R.ofQ (fkq P p)) * (u + -R.ofQ (fkq P p)) + R.ofQ (fkq (P + P) p2))) (R.ofQ 1))
    (hw0 : ∀ u, R.Le (R.ofQ 0) (w u)) {u : R} (hu0 : R.Le (R.ofQ (fkq P x0)) u) (hu1 : R.Le u (R.ofQ (fkq P x1))) :
    PsAE (u + -R.ofQ (fkq P x0)) (w (R.ofQ (fkq P x0))) (w u) (fkP P (fkW P x0 x1 p p2)) := by
  have ht : R.Le (R.ofQ 0) (u + -R.ofQ (fkq P x0)) := py_dnn hu0
  have e0 := fk_subR P x0 p
  have s0 : R.Eqv (R.ofQ (fkq (P + P) ((x0 + -p) * (x0 + -p))))
      ((R.ofQ (fkq P x0) + -R.ofQ (fkq P p)) * (R.ofQ (fkq P x0) + -R.ofQ (fkq P p))) :=
    R.eqv_trans (fk_mulR P P _ _) (R.mul_respects e0 e0)
  have sq0 : 0 < (x0 + -p) * (x0 + -p) := Int.mul_pos hx0 hx0
  have mx := fk_mx x0 x1 p
  have mxp : 0 < fkMx x0 x1 p := by omega
  have sqm : 0 < fkMx x0 x1 p * fkMx x0 x1 p := Int.mul_pos mxp mxp
  have hsl := fk_sqL_pos (x1 := x1) hx0
  have W0 := fk_wenc0 (sLo := (x0 + -p) * (x0 + -p)) (sHi := (x0 + -p) * (x0 + -p)) (by omega) (Int.le_refl _)
    (hw _ (R.le_refl _)) (hw0 _) (R.le_of_eqv s0) (R.le_of_eqv (R.eqv_symm s0))
  have hLH : fkSqL x0 x1 p ≤ fkMx x0 x1 p * fkMx x0 x1 p := by
    rw [hsl]
    have a1 : x0 + -p ≤ fkMx x0 x1 p := by omega
    exact Int.mul_le_mul a1 a1 (Int.le_of_lt hx0) (Int.le_of_lt mxp)
  have Wu := fk_wenc0 (by rw [hsl]; omega) hLH (hw u hu0) (hw0 u) (fk_sqL hu0 hu1) (fk_sqH hu0 hu1)
  have r0 : 0 ≤ fkRc P ((x0 + -p) * (x0 + -p) + p2) := (fk_rc P (D := (x0 + -p) * (x0 + -p) + p2) (by omega)).2.2
  have rL : 0 ≤ fkRc P (fkMx x0 x1 p * fkMx x0 x1 p + p2) := (fk_rc P (D := fkMx x0 x1 p * fkMx x0 x1 p + p2) (by omega)).2.2
  have hq0 : 0 ≤ fkWqL P x0 x1 p p2 := fkDn_nn P (Int.mul_nonneg r0 rL)
  have qL : R.Le (R.ofQ (fkq P (fkWqL P x0 x1 p p2))) (w (R.ofQ (fkq P x0)) * w u) :=
    R.le_trans (fk_dnR P P _) (R.le_trans (R.le_of_eqv (fk_mulR P P _ _)) (rmul_le2 W0.1 Wu.1 (hw0 _) (R.ofQ_le (fkq_nn rL))))
  have qH : R.Le (w (R.ofQ (fkq P x0)) * w u) (R.ofQ (fkq P (fkWqH P x0 x1 p p2))) :=
    R.le_trans (rmul_le2 W0.2 Wu.2 (R.le_trans (hw0 _) W0.2) (hw0 u)) (R.le_trans (R.le_of_eqv (R.eqv_symm (fk_mulR P P _ _))) (fk_upR P P _))
  have gL : R.Le (R.ofQ (fkq P (x0 + (x0 + -(p + p))))) (u + R.ofQ (fkq P (x0 + -(p + p)))) :=
    R.le_trans (R.le_of_eqv (fk_addR P _ _)) (R.add_le_add hu0 (R.le_refl _))
  have gH : R.Le (u + R.ofQ (fkq P (x0 + -(p + p)))) (R.ofQ (fkq P (x1 + (x0 + -(p + p))))) :=
    R.le_trans (R.add_le_add hu1 (R.le_refl _)) (R.le_of_eqv (R.eqv_symm (fk_addR P _ _)))
  have P1 := fk_ph hq0 qL qH gH
  have P2 := fk_pl hq0 qL qH gL
  have hc : R.Eqv (R.ofQ (fkq P (x0 + -(p + p)))) (R.ofQ (fkq P x0) + -(R.ofQ (fkq P p) + R.ofQ (fkq P p))) :=
    RE.eqv [] (e1 := .const (fkq P (x0 + -(p + p)))) (e2 := .add (.const (fkq P x0)) (.neg (.add (.const (fkq P p)) (.const (fkq P p)))))
      fun v => by fkr
  have id := fk_wid hc (hw _ (R.le_refl _)) (hw u hu0)
  refine ⟨W0.1, W0.2, ?_, ?_⟩
  · refine R.le_trans (R.mul_le_mul_left' ht (R.le_trans (fk_dnR P P _) (R.le_trans (R.le_of_eqv (fk_negR _ _)) (R.neg_le_neg P1))))
      (R.le_of_eqv (R.eqv_symm id))
  · exact R.le_trans (R.le_of_eqv id) (R.mul_le_mul_left' ht (R.le_trans (R.neg_le_neg P2)
      (R.le_trans (R.le_of_eqv (R.eqv_symm (fk_negR _ _))) (fk_upR P P _))))

/-! ## The near piece -/

/-- `−2ac`. -/
abbrev fzA (a c : Q) : Q := -(a + a) * c
/-- `c(2a)³/6`. -/
abbrev fzB (a c : Q) : Q := c * (a + a) * (a + a) * (a + a) * invSucc 5
/-- `|2ac|·2B₅·(2ax₁)⁴`. -/
abbrev fzR (a c x1 : Q) : Q := Q.abs (c * (a + a)) * mq ocB * ((a + a) * x1 * ((a + a) * x1) * ((a + a) * x1) * ((a + a) * x1))

/-- The near slope form: value `−2ac + βx₀² − r`, slope `β(u + x₀)`. -/
def fzNear (a c x0 x1 : Q) : PsQ :=
  ⟨fzA a c + fzB a c * (x0 * x0) + -fzR a c x1, fzA a c + fzB a c * (x0 * x0) + -fzR a c x1,
   if Q.Le 0 (fzB a c) then fzB a c * (x0 + x0) else fzB a c * (x0 + x1),
   if Q.Le 0 (fzB a c) then fzB a c * (x0 + x1) else fzB a c * (x0 + x0)⟩

/-- **The near piece**: a slope form below the atom on `[x₀, x₁]`, `0 ≤ x₀`, `2ax₁ ≤ 1`. -/
theorem fz_near {a c x0 x1 : Q} (ha : Q.Le 0 a) (h0 : Q.Le 0 x0) (hx1 : Q.Le ((a + a) * x1) 1) {u : R}
    (hu0 : R.Le (R.ofQ x0) u) (hu1 : R.Le u (R.ofQ x1)) :
    PsAE (u + -R.ofQ x0) (R.ofQ (fzA a c + fzB a c * (x0 * x0) + -fzR a c x1))
      (R.ofQ (fzA a c) + R.ofQ (fzB a c) * (u * u) + -R.ofQ (fzR a c x1)) (fzNear a c x0 x1) ∧
    R.Le (R.ofQ (fzA a c) + R.ofQ (fzB a c) * (u * u) + -R.ofQ (fzR a c x1)) (ozR a c u) := by
  have ht : R.Le (R.ofQ 0) (u + -R.ofQ x0) := py_dnn hu0
  have hu : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le h0) hu0
  have ha2 : Q.Le 0 (a + a) := oz_hb ha
  have dif : R.Eqv (R.ofQ (fzA a c) + R.ofQ (fzB a c) * (u * u) + -R.ofQ (fzR a c x1) +
      -R.ofQ (fzA a c + fzB a c * (x0 * x0) + -fzR a c x1)) ((u + -R.ofQ x0) * (R.ofQ (fzB a c) * (u + R.ofQ x0))) :=
    RE.eqv [u] (e1 := .add (.add (.add (.const (fzA a c)) (.mul (.const (fzB a c)) (.mul (.var 0) (.var 0)))) (.neg (.const (fzR a c x1))))
        (.neg (.const (fzA a c + fzB a c * (x0 * x0) + -fzR a c x1))))
      (e2 := .mul (.add (.var 0) (.neg (.const x0))) (.mul (.const (fzB a c)) (.add (.var 0) (.const x0)))) fun v => by qrc
  have s2L : R.Le (R.ofQ (x0 + x0)) (u + R.ofQ x0) := R.le_trans (R.le_of_eqv R.ofQ_add) (R.add_le_add hu0 (R.le_refl _))
  have s2H : R.Le (u + R.ofQ x0) (R.ofQ (x0 + x1)) := R.le_trans (R.add_le_add hu1 (R.le_refl _))
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const x1) (.const x0)) (e2 := .const (x0 + x1)) fun v => by qrc)) (R.le_refl _))
  have sb : R.Le (R.ofQ (fzNear a c x0 x1).sL) (R.ofQ (fzB a c) * (u + R.ofQ x0)) ∧
      R.Le (R.ofQ (fzB a c) * (u + R.ofQ x0)) (R.ofQ (fzNear a c x0 x1).sH) := by
    unfold fzNear
    by_cases hb : Q.Le 0 (fzB a c)
    · simp only [if_pos hb]
      exact ⟨R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.mul_le_mul_left' (R.ofQ_le hb) s2L),
        R.le_trans (R.mul_le_mul_left' (R.ofQ_le hb) s2H) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))⟩
    · simp only [if_neg hb]
      have hq : Q.Le 0 (-fzB a c) := by
        have h' := Q.lt_of_not_le hb
        unfold Q.Lt at h'; unfold Q.Le
        simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at h' ⊢
        push_cast at h' ⊢; omega
      have hb' : R.Le (R.ofQ 0) (R.ofQ (-fzB a c)) := R.ofQ_le hq
      have m1 := R.mul_le_mul_left' hb' s2H
      have m2 := R.mul_le_mul_left' hb' s2L
      constructor
      · refine R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) ?_
        refine R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .mul (.const (fzB a c)) (.const (x0 + x1)))
          (e2 := .neg (.mul (.const (-fzB a c)) (.const (x0 + x1)))) fun v => by qrc)) (R.le_trans (R.neg_le_neg m1) (R.le_of_eqv ?_))
        exact RE.eqv [u] (e1 := .neg (.mul (.const (-fzB a c)) (.add (.var 0) (.const x0))))
          (e2 := .mul (.const (fzB a c)) (.add (.var 0) (.const x0))) fun v => by qrc
      · refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.neg_le_neg m2) (R.le_of_eqv ?_))
        · exact RE.eqv [u] (e1 := .mul (.const (fzB a c)) (.add (.var 0) (.const x0)))
            (e2 := .neg (.mul (.const (-fzB a c)) (.add (.var 0) (.const x0)))) fun v => by qrc
        · exact RE.eqv [] (e1 := .neg (.mul (.const (-fzB a c)) (.const (x0 + x0)))) (e2 := .const (fzB a c * (x0 + x0))) fun v => by qrc
  refine ⟨⟨R.le_refl _, R.le_refl _, R.le_trans (R.mul_le_mul_left' ht sb.1) (R.le_of_eqv (R.eqv_symm dif)),
    R.le_trans (R.le_of_eqv dif) (R.mul_le_mul_left' ht sb.2)⟩, ?_⟩
  -- the atom
  have hxu : R.Le (R.ofQ 0) (R.ofQ (a + a) * u) := R.mul_nonneg (R.ofQ_le ha2) hu
  have hxx : R.Le (R.ofQ (a + a) * u) (R.ofQ ((a + a) * x1)) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le ha2) hu1) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))
  have hx : R.Le (R.abs (R.ofQ (a + a) * u)) (R.ofQ (mq 1)) :=
    R.le_trans (R.le_of_eqv (R.abs_of_nonneg hxu)) (R.le_trans hxx (R.ofQ_le (Q.le_trans hx1 (by decide))))
  have N := oz_near a c hx
  generalize R.ofQ (a + a) * u = x at N hxu hxx
  have x4 : R.Le (x * x * x * x) (R.ofQ ((a + a) * x1 * ((a + a) * x1) * ((a + a) * x1) * ((a + a) * x1))) := by
    have hX1 := R.le_trans hxu hxx
    have h2 := rmul_le2 hxx hxx hX1 hxu
    have h4 := rmul_le2 (rmul_le2 h2 hxx (R.mul_nonneg hX1 hX1) hxu) hxx (R.mul_nonneg (R.mul_nonneg hX1 hX1) hX1) hxu
    refine R.le_trans h4 (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.mul (.mul (.const ((a + a) * x1)) (.const ((a + a) * x1))) (.const ((a + a) * x1))) (.const ((a + a) * x1)))
      (e2 := .const ((a + a) * x1 * ((a + a) * x1) * ((a + a) * x1) * ((a + a) * x1))) fun v => by qrc
  have Nr : R.Le (R.abs (ozR a c u + -(R.ofQ (fzA a c) + R.ofQ (fzB a c) * (u * u)))) (R.ofQ (fzR a c x1)) :=
    R.le_trans N (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (Q.abs_nonneg _) (ofInt_nonneg _))) x4)
      (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))
  have l2 : R.Le (-R.ofQ (fzR a c x1)) (ozR a c u + -(R.ofQ (fzA a c) + R.ofQ (fzB a c) * (u * u))) :=
    R.le_trans (R.neg_le_neg Nr) (R.le_trans (R.neg_le_neg (R.neg_le_abs _)) (R.le_of_eqv (RE.eqv [ozR a c u + -(R.ofQ (fzA a c) +
      R.ofQ (fzB a c) * (u * u))] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qrc)))
  generalize ozR a c u = Z at l2 ⊢
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.le_refl (R.ofQ (fzA a c) + R.ofQ (fzB a c) * (u * u))) l2)
    (R.le_of_eqv ?_))
  · exact R.eqv_refl _
  · exact RE.eqv [Z, u] (e1 := .add (.add (.const (fzA a c)) (.mul (.const (fzB a c)) (.mul (.var 1) (.var 1))))
      (.add (.var 0) (.neg (.add (.const (fzA a c)) (.mul (.const (fzB a c)) (.mul (.var 1) (.var 1))))))) (e2 := .var 0) fun v => by qrc

/-! ## The atom's parameters and the kernel `1/u²` -/

/-- The atom: `c₀ = c/2^P`; near regime `x₁ ≤ u₀`, far regime `x₀ ≥ u₁` (scale `2^P`; the cover's intervals overlap, so
  `u₁ < u₀` is allowed); `1 ≤ mw·u₁`; near-zero lower bound `σ₀`; tail index `T`. -/
structure FzPar where
  c : Int
  u0 : Int
  u1 : Int
  mw : Nat
  s0 : Q
  Tt : Nat

/-- The kernel `1/u²` (exact for `u ≥ 1/mw`). -/
abbrev fzw (O : FzPar) (u : R) : R := pzw 0 0 O.mw u

/-- Global side conditions of the atom: `u₁ > 0`, `2au₀ ≤ 1`, `1 ≤ mw·u₁`. -/
def fzOK (D : PxPar) (O : FzPar) : Bool :=
  fkNn (O.u1 + -1) && (decide (Q.Le ((D.a + D.a) * fkq D.P O.u0) 1) && decide (Q.Le 1 (mq O.mw * fkq D.P O.u1)))

theorem fz_w1 {P : Nat} {O : FzPar} (hu00 : 0 ≤ O.u1) (hmw : Q.Le 1 (mq O.mw * fkq P O.u1)) {v : R}
    (hv : R.Le (R.ofQ (fkq P O.u1)) v) : R.Eqv (fzw O v * (v * v)) (R.ofQ 1) := by
  have hm : R.Le (R.ofQ 1) (R.ofQ (mq O.mw) * v) :=
    R.le_trans (R.ofQ_le hmw) (R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hv))
  have h0 : R.Le (R.ofQ 0) (R.ofQ 1) := R.ofQ_le (by decide)
  have h1 : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (O.mw * O.mw)) * dsq 0 0 ⟨v, R.ofQ 0⟩) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .mul (.const 1) (.const 1)) fun v => by simp only [RE.ev]; decide))
      (R.le_trans (rmul_le2 hm hm (R.le_trans h0 hm) h0) (R.le_of_eqv ?_))
    exact RE.eqv [v] (e1 := .mul (.mul (.const (mq O.mw)) (.var 0)) (.mul (.const (mq O.mw)) (.var 0)))
      (e2 := .mul (.const (mq (O.mw * O.mw))) (.add (.mul (.add (.var 0) (.neg (.const 0))) (.add (.var 0) (.neg (.const 0))))
        (.mul (.add (.const 0) (.neg (.const 0))) (.add (.const 0) (.neg (.const 0)))))) fun v => by qrc
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) ?_) (pzw_dsq h1)
  exact RE.eqv [v] (e1 := .mul (.var 0) (.var 0))
    (e2 := .add (.mul (.add (.var 0) (.neg (.const 0))) (.add (.var 0) (.neg (.const 0)))) (.mul (.const 0) (.const 0))) fun v => by qrc

theorem fz_w2 {P : Nat} {O : FzPar} (hu00 : 0 ≤ O.u1) (hmw : Q.Le 1 (mq O.mw * fkq P O.u1)) {v : R}
    (hv : R.Le (R.ofQ (fkq P O.u1)) v) :
    R.Eqv (fzw O v * ((v + -R.ofQ (fkq P 0)) * (v + -R.ofQ (fkq P 0)) + R.ofQ (fkq (P + P) 0))) (R.ofQ 1) := by
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) ?_) (fz_w1 hu00 hmw hv)
  exact RE.eqv [v] (e1 := .add (.mul (.add (.var 0) (.neg (.const (fkq P 0)))) (.add (.var 0) (.neg (.const (fkq P 0)))))
    (.const (fkq (P + P) 0))) (e2 := .mul (.var 0) (.var 0)) fun v => by fkr

/-! ## The interval check with the atom -/

/-- The near piece (constant slot) for `x₁ ≤ u₀`, else zero. -/
def fzZs (D : PxPar) (O : FzPar) (x0 x1 : Int) : FkQ :=
  cond (fkNn (O.u0 + -x1)) (fkOf D.P (fzNear D.a (fkq D.P O.c) (fkq D.P x0) (fkq D.P x1))) fkZ

/-- The far coefficient `−c₀/u²` of `u sin θ` for `x₁ > u₀` (then `x₀ ≥ u₁` is checked), else zero. -/
def fzBx (D : PxPar) (O : FzPar) (x0 x1 : Int) : FkQ :=
  cond (fkNn (O.u0 + -x1)) fkZ (fkCm D.P (-O.c) (fkW D.P x0 x1 0 0))

/-- **The lower bound with the atom on `[x₀, x₁]`** (scale `2^{2P}`). -/
def fkLBIZ (D : PxPar) (G : PyPar) (F : FkPar) (O : FzPar) (Y : List WbY) (b : FkBlk) (xb x0 x1 : Int) : Int :=
  fkLBc D.P (x1 + -x0) F.c0 (fkFL D.P b xb x0) ((x0 + x0) * b.m) (fkAdd (fkWZ D G F b xb x0 x1) (fzZs D O x0 x1))
    (fkAc D F Y x0 x1) (fkC D G b xb x0 x1) (fkAdd (fkBc D F Y x0 x1) (fzBx D O x0 x1)) (fkVv D G b xb x0 x1)
    (fkWh D.P (fkC D G b xb x0 x1) (x1 + -x0)) (fkWh D.P (fkVv D G b xb x0 x1) (x1 + -x0)) +
  -fkDl D.P F x1

/-- **The interval check with the atom.** -/
def fkChkIZ (D : PxPar) (G : PyPar) (F : FkPar) (O : FzPar) (Y : List WbY) (b : FkBlk) (xb x0 x1 : Int) : Bool :=
  fkNn xb && (fkNn (x0 + -xb) && (fkNn (x1 + -x0) && (fkNn (b.xe + -x1) &&
  (decide (Q.Le 0 (pyR D (fkq D.P xb) (fkq D.P x0))) && (decide (Q.Le (Q.abs (pyR D (fkq D.P xb) (fkq D.P x0))) (mq G.MR)) &&
  (decide (Q.Le (Q.abs ((D.a + D.a) * fkq D.P x1)) (mq D.M')) &&
  (fkPrOK D G F xb x0 x1 && (cond (fkNn (O.u0 + -x1)) true (fkNn (x0 + -O.u1)) &&
  fkNn (fkLBIZ D G F O Y b xb x0 x1 + -F.ep)))))))))

/-- The atom's pieces on one interval, with their bound. -/
theorem fz_piece {D : PxPar} (ha : Q.Le 0 D.a) {O : FzPar} (hO : fzOK D O = true) {x0 x1 : Int} (i0 : 0 ≤ x0) (i01 : x0 ≤ x1)
    (hreg : cond (fkNn (O.u0 + -x1)) true (fkNn (x0 + -O.u1)) = true) {u : R}
    (hu0 : R.Le (R.ofQ (fkq D.P x0)) u) (hu1 : R.Le u (R.ofQ (fkq D.P x1))) :
    ∃ Zs0 Zsu Bx0 Bxu : R, PsAE (u + -R.ofQ (fkq D.P x0)) Zs0 Zsu (fkP D.P (fzZs D O x0 x1)) ∧
      PsAE (u + -R.ofQ (fkq D.P x0)) Bx0 Bxu (fkP D.P (fzBx D O x0 x1)) ∧
      R.Le (Zsu + Bxu * (u * pxs D.a u)) (ozR D.a (fkq D.P O.c) u) := by
  simp only [fzOK, Bool.and_eq_true, decide_eq_true_eq] at hO
  obtain ⟨hu00, hu0a, hmw⟩ := hO
  have iu0 : 1 ≤ O.u1 := by have := fkNn_t hu00; omega
  have ht : R.Le (R.ofQ 0) (u + -R.ofQ (fkq D.P x0)) := py_dnn hu0
  unfold fzZs fzBx
  cases hn : fkNn (O.u0 + -x1)
  · rw [hn] at hreg
    simp only [cond] at hreg ⊢
    have i0u : O.u1 ≤ x0 := by have := fkNn_t hreg; omega
    have hx0p : 0 < x0 + -0 := by omega
    have hwu : ∀ v : R, R.Le (R.ofQ (fkq D.P x0)) v →
        R.Eqv (fzw O v * ((v + -R.ofQ (fkq D.P 0)) * (v + -R.ofQ (fkq D.P 0)) + R.ofQ (fkq (D.P + D.P) 0))) (R.ofQ 1) :=
      fun v hv => fz_w2 (by omega) hmw (R.le_trans (R.ofQ_le (fkq_le i0u)) hv)
    have Wf := fk_w0 D.P (w := fzw O) (Int.le_refl 0) hx0p i01 hwu (fun v => pzw_nn 0 0 _ v) hu0 hu1
    have Bx := fk_cm (k := D.P) (-O.c) ht Wf
    refine ⟨R.ofQ 0, R.ofQ 0, _, _, fk_zero D.P _ ht, Bx, ?_⟩
    have far := oz_far D.a (fkq D.P O.c) (fz_w1 (P := D.P) (by omega) hmw (R.le_trans (R.ofQ_le (fkq_le i0u)) hu0))
    refine R.le_of_eqv (R.eqv_trans ?_ (R.eqv_symm far))
    exact RE.eqv [fzw O u, u * pxs D.a u] (e1 := .add (.const 0) (.mul (.mul (.const (fkq D.P (-O.c))) (.var 0)) (.var 1)))
      (e2 := .mul (.mul (.neg (.const (fkq D.P O.c))) (.var 0)) (.var 1)) fun v => by fkr
  · simp only [cond]
    have i1u : x1 ≤ O.u0 := by have := fkNn_t hn; omega
    have hx1 : Q.Le ((D.a + D.a) * fkq D.P x1) 1 := Q.le_trans (Q.mul_le_mul_left' (oz_hb ha) (fkq_le i1u)) hu0a
    have N := fz_near (c := fkq D.P O.c) ha (fkq_nn i0) hx1 hu0 hu1
    refine ⟨_, _, R.ofQ 0, R.ofQ 0, fk_of D.P ht N.1, fk_zero D.P _ ht, R.le_trans (R.le_of_eqv ?_) N.2⟩
    exact RE.eqv [R.ofQ (fzA D.a (fkq D.P O.c)) + R.ofQ (fzB D.a (fkq D.P O.c)) * (u * u) + -R.ofQ (fzR D.a (fkq D.P O.c) (fkq D.P x1)),
      u * pxs D.a u] (e1 := .add (.var 0) (.mul (.const 0) (.var 1))) (e2 := .var 0) fun v => by qrc

/-- The goal with the atom. -/
abbrev FkGoalZ (D : PxPar) (κ ℓ : R) (Y : List WbY) (c : Q) (u : R) : Prop :=
  R.Le (R.ofQ D.ε) (pzR D.a D.K D.L Y u + -(κ * R.cos (ℓ * u)) + ozR D.a c u)

set_option maxHeartbeats 4000000 in
/-- **The interval lemma with the atom**: one evaluation of `Cx.fkChkIZ` gives `ε ≤ pzR(u) − κ cos(ℓu) + ozR(u)` on `[x₀, x₁]`. -/
theorem fk_intZ {D : PxPar} {G : PyPar} (hG : PxGood D) (hP : pyGoodB D G = true) {F : FkPar} (hF : fkParOK D F = true)
    {O : FzPar} (hO : fzOK D O = true)
    {κ ℓ : R} (hk1 : R.Le (R.ofQ (fkq D.P F.kL)) κ) (hk2 : R.Le κ (R.ofQ (fkq D.P F.kH)))
    (hl1 : R.Le (R.ofQ (F.pa + F.pa)) ℓ) (hl2 : R.Le ℓ (R.ofQ (F.pa + F.pa) + R.ofQ (fkq D.P F.dl)))
    (Y : List WbY) (hY : fkDY D.P Y = true) (hX : fkDX D.P D.L = true) {b : FkBlk} {xb x0 x1 : Int}
    (hB : FkEnc D b.B (fkq D.P xb)) (hB2 : F.pr = true → FkEnc (fkD2 D F.pa) b.B2 (fkq D.P xb)) (hm : 0 ≤ b.m)
    (hFar : ∀ u : R, R.Le (R.ofQ (fkq D.P xb)) u → R.Le u (R.ofQ (fkq D.P b.xe)) →
      R.Le (R.ofQ (fkq D.P b.tb) + (u * u + -R.ofQ (fkq D.P xb * fkq D.P xb)) * R.ofQ (fkq D.P b.m)) (pyWt G.K0 (D.K - G.K0) u))
    (hchk : fkChkIZ D G F O Y b xb x0 x1 = true) {u : R} (hu0 : R.Le (R.ofQ (fkq D.P x0)) u) (hu1 : R.Le u (R.ofQ (fkq D.P x1))) :
    FkGoalZ D κ ℓ Y (fkq D.P O.c) u := by
  have hF' := hF
  simp only [fkParOK, Bool.and_eq_true, decide_eq_true_eq] at hF'
  obtain ⟨heL, heH, heL0, hc0, hep, _, _, _, hP1⟩ := hF'
  have hPg := hP
  simp only [pyGoodB, Bool.and_eq_true, decide_eq_true_eq] at hPg
  obtain ⟨hK0, _, _⟩ := hPg
  simp only [fkChkIZ, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hb0, hb1, h01, h1e, hr0, hrM, hM, hpr, hreg, hε⟩ := hchk
  have ib0 : 0 ≤ xb := fkNn_t hb0
  have ib1 : xb ≤ x0 := by have := fkNn_t hb1; omega
  have i01 : x0 ≤ x1 := by have := fkNn_t h01; omega
  have i1e : x1 ≤ b.xe := by have := fkNn_t h1e; omega
  have i0 : 0 ≤ x0 := Int.le_trans ib0 ib1
  have ht : R.Le (R.ofQ 0) (u + -R.ofQ (fkq D.P x0)) := py_dnn hu0
  have hth : R.Le (u + -R.ofQ (fkq D.P x0)) (R.ofQ (fkq D.P (x1 + -x0))) :=
    R.le_trans (R.add_le_add hu1 (R.le_refl _)) (R.le_of_eqv (R.eqv_symm (fk_subR D.P x1 x0)))
  have T := fk_trig hG.ha hG.hM' hP hB hr0 hrM (fkq_nn i0) (fkq_le i01) hM hu0 hu1
  have Cw := fk_wh T.1 ht hth
  have Sw := fk_wh T.2 ht hth
  have V := fk_V i0 T.2 Sw.1 Sw.2 ht
  have Vw := fk_wh V ht hth
  have he1 : R.Le (R.ofQ (fkq D.P F.eL)) (R.exp (R.ofQ D.a)) := R.le_trans (R.ofQ_le heL) hG.hE1
  have he2 : R.Le (R.exp (R.ofQ D.a)) (R.ofQ (fkq D.P F.eH)) := R.le_trans hG.hE2 (R.ofQ_le heH)
  have E := fk_pole hP1 (fkNn_t heL0) he1 he2 hu0 hu1
  have X := fk_xs D.P hu0 hu1 D.L hX
  have Ys := fk_ys D.P hu0 hu1 Y hY
  have AA := fk_add ht (fk_add ht E X.1) Ys.1
  have e2 : ∀ y : R, R.Eqv (y + y) (R.ofQ (mq 2) * y) := fun y =>
    RE.eqv [y] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qrc
  have E2 := fk_cg (e2 _) (e2 _) (fk_add ht E E)
  have BB := fk_add ht (fk_add ht E2 X.2) Ys.2
  have W := fk_ws hP1 hu0 hu1 G.K0
  obtain ⟨Z0, Zu, Zf, hZ⟩ := fk_zp hG hP hF hk1 hk2 hl1 hl2 hB2 hpr ib0 ib1 i01 hu0 hu1
  have WZ := fk_add ht W Zf
  obtain ⟨Zs0, Zsu, Bx0, Bxu, hZs, hBx, hZB⟩ := fz_piece hG.ha hO i0 i01 hreg hu0 hu1
  have WZ' := fk_add ht WZ hZs
  have BB' := fk_add ht BB hBx
  have hxb : R.Le (R.ofQ (fkq D.P xb)) u := R.le_trans (R.ofQ_le (fkq_le ib1)) hu0
  have hxe : R.Le u (R.ofQ (fkq D.P b.xe)) := R.le_trans hu1 (R.ofQ_le (fkq_le i1e))
  have FF := R.le_trans (ps_fslope (tb := fkq D.P b.tb) (xb := fkq D.P xb) (fkq_nn hm) hu0) (hFar u hxb hxe)
  have qfL : Q.Le (fkq (D.P + D.P) (fkFL D.P b xb x0))
      (fkq D.P b.tb + (fkq D.P x0 * fkq D.P x0 + -(fkq D.P xb * fkq D.P xb)) * fkq D.P b.m) := by
    refine Q.le_trans (Q.le_of_eqv (fkq_add _ _ _)) (Q.add_le_add (Q.le_of_eqv (fkq_shl D.P D.P b.tb))
      (Q.le_trans (fkq_dn (D.P + D.P) D.P _) (Q.le_of_eqv ?_)))
    fkr
  have qsF : Q.Eqv (fkq (D.P + D.P) ((x0 + x0) * b.m)) ((fkq D.P x0 + fkq D.P x0) * fkq D.P b.m) := by fkr
  have hFl : R.Le (R.ofQ (fkq (D.P + D.P) (fkFL D.P b xb x0)) +
      (u + -R.ofQ (fkq D.P x0)) * R.ofQ (fkq (D.P + D.P) ((x0 + x0) * b.m))) (pyWt G.K0 (D.K - G.K0) u) :=
    R.le_trans (R.add_le_add (R.ofQ_le qfL) (R.mul_le_mul_left' ht (R.ofQ_le (Q.le_of_eqv qsF)))) FF
  have hc0' : R.Le (R.ofQ (fkq (D.P + D.P) F.c0)) (wbc0 D.K) := R.le_trans (R.ofQ_le hc0) hG.hc0
  have cmb := fk_comb (P := D.P) ht hth hc0' hFl WZ' AA T.1 Cw.1 Cw.2 BB' V Vw.1 Vw.2
  have lbc := fk_lbc D.P (x1 + -x0) F.c0 (fkFL D.P b xb x0) ((x0 + x0) * b.m)
    (fkAdd (fkWZ D G F b xb x0 x1) (fzZs D O x0 x1)) (fkAc D F Y x0 x1) (fkC D G b xb x0 x1)
    (fkAdd (fkBc D F Y x0 x1) (fzBx D O x0 x1)) (fkVv D G b xb x0 x1) (fkWh D.P (fkC D G b xb x0 x1) (x1 + -x0))
    (fkWh D.P (fkVv D G b xb x0 x1) (x1 + -x0))
  have hle : F.ep ≤ fkLBIZ D G F O Y b xb x0 x1 := by have := fkNn_t hε; omega
  have grp := ps_grp D.a D.K D.L Y hK0 u
  have L1 := R.le_trans (R.ofQ_le (Q.le_trans hep (fkq_le hle))) (R.le_trans (R.le_of_eqv (fk_addR (D.P + D.P) _ _))
      (R.add_le_add (R.ofQ_le lbc) (R.le_of_eqv (fk_negR (D.P + D.P) (fkDl D.P F x1)))))
  refine R.le_trans L1 (R.le_trans (R.add_le_add cmb (R.le_refl _)) ?_)
  have hZ' : R.Le (Zu + -R.ofQ (fkq (D.P + D.P) (fkDl D.P F x1))) (-(κ * R.cos (ℓ * u))) :=
    R.le_trans (R.add_le_add hZ (R.le_refl _)) (R.le_of_eqv (RE.eqv [-(κ * R.cos (ℓ * u)), R.ofQ (fkq (D.P + D.P) (fkDl D.P F x1))]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by qrc))
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.add_le_add (R.le_of_eqv (R.eqv_symm grp)) hZ') hZB)
  exact RE.eqv [wbc0 D.K, pxWs G.K0 u, Zu, pyWt G.K0 (D.K - G.K0) u,
      R.exp (R.ofQ D.a) * pxw (invSucc 1) (3 + 1) u + pyXA D.L u + pzYA Y u, pxc D.a u,
      R.ofQ (mq 2) * (R.exp (R.ofQ D.a) * pxw (invSucc 1) (3 + 1) u) + pyXB D.L u + pzYB Y u, u * pxs D.a u,
      R.ofQ (fkq (D.P + D.P) (fkDl D.P F x1)), Zsu, Bxu]
    (e1 := .add (.add (.add (.var 0) (.add (.add (.add (.var 1) (.var 2)) (.var 9)) (.var 3)))
        (.add (.mul (.var 4) (.var 5)) (.mul (.add (.var 6) (.var 10)) (.var 7)))) (.neg (.var 8)))
    (e2 := .add (.add (.add (.add (.var 0) (.add (.var 1) (.var 3))) (.add (.mul (.var 4) (.var 5)) (.mul (.var 6) (.var 7))))
        (.add (.var 2) (.neg (.var 8)))) (.add (.var 9) (.mul (.var 10) (.var 7)))) fun v => by qrc

/-! ## Chains, the cover and the inequality on `ℝ` -/

/-- Intervals `[x_i, x_{i+1} + dk]` of one chunk. -/
def fkChkLZ (D : PxPar) (G : PyPar) (F : FkPar) (O : FzPar) (Y : List WbY) (b : FkBlk) (xb dk : Int) : List Int → Bool
  | [] => true
  | [_] => true
  | x :: y :: r => fkChkIZ D G F O Y b xb x (y + dk) && fkChkLZ D G F O Y b xb dk (y :: r)

/-- The hypotheses of the whole cover. -/
structure FkHypZ (D : PxPar) (G : PyPar) (F : FkPar) (O : FzPar) (κ ℓ : R) (Y : List WbY) : Prop where
  H : FkHyp D G F κ ℓ Y
  hO : fzOK D O = true

theorem fk_chkLZ {D : PxPar} {G : PyPar} {F : FkPar} {O : FzPar} {κ ℓ : R} {Y : List WbY} (H : FkHypZ D G F O κ ℓ Y)
    {b : FkBlk} {xb dk : Int} {k : Nat} (hdk : Q.Le (invSucc k + invSucc k) (fkq D.P dk)) (hB : FkEnc D b.B (fkq D.P xb))
    (hB2 : F.pr = true → FkEnc (fkD2 D F.pa) b.B2 (fkq D.P xb)) (hm : 0 ≤ b.m)
    (hFar : ∀ u : R, R.Le (R.ofQ (fkq D.P xb)) u → R.Le u (R.ofQ (fkq D.P b.xe)) →
      R.Le (R.ofQ (fkq D.P b.tb) + (u * u + -R.ofQ (fkq D.P xb * fkq D.P xb)) * R.ofQ (fkq D.P b.m)) (pyWt G.K0 (D.K - G.K0) u)) :
    ∀ (xs : List Int) (x : Int), fkChkLZ D G F O Y b xb dk (x :: xs) = true →
    ∀ u : R, R.Le (R.ofQ (fkq D.P x)) u → (R.Le (R.ofQ (fkq D.P (fkLast x xs))) u → FkGoalZ D κ ℓ Y (fkq D.P O.c) u) →
      FkGoalZ D κ ℓ Y (fkq D.P O.c) u
  | [], x, _, u, hx, ht => ht hx
  | y :: r, x, h, u, hx, ht => by
    simp only [fkChkLZ, Bool.and_eq_true] at h
    rcases shDich u (fkq D.P y) k with h1 | h1
    · have h1' : R.Le u (R.ofQ (fkq D.P (y + dk))) := R.le_trans h1 (R.ofQ_le (Q.le_trans
        (Q.le_of_eqv (show Q.Eqv (fkq D.P y + invSucc k + invSucc k) (fkq D.P y + (invSucc k + invSucc k)) by
          unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring))
        (Q.le_trans (Q.add_le_add (Q.le_refl _) hdk) (Q.le_of_eqv (Q.eqv_symm (fkq_add _ _ _))))))
      exact fk_intZ H.H.hG H.H.hP H.H.hF H.hO H.H.hk1 H.H.hk2 H.H.hl1 H.H.hl2 Y H.H.hY H.H.hX hB hB2 hm hFar h.1 hx h1'
    · exact fk_chkLZ H hdk hB hB2 hm hFar r y h.2 u h1 ht

def fkChunksZ (D : PxPar) (G : PyPar) (F : FkPar) (O : FzPar) (Y : List WbY) (b : FkBlk) (xb dk : Int) :
    Int → List (List Int) → Bool
  | _, [] => true
  | x, c :: cs => fkChkLZ D G F O Y b xb dk (x :: c) && fkChunksZ D G F O Y b xb dk (fkLast x c) cs

/-- **The block check** with the atom. -/
def fkChkBZ (D : PxPar) (G : PyPar) (F : FkPar) (O : FzPar) (Y : List WbY) (dk x : Int) (b : FkBlk) : Bool :=
  fkBlkOK D G F x b && fkChunksZ D G F O Y b x dk x b.cs

def fkChkCZ (D : PxPar) (G : PyPar) (F : FkPar) (O : FzPar) (Y : List WbY) (dk : Int) : Int → List FkBlk → Bool
  | _, [] => true
  | x, b :: bs => fkChkBZ D G F O Y dk x b && fkChkCZ D G F O Y dk (fkEndB x b.cs) bs

theorem fk_chunksZ {D : PxPar} {G : PyPar} {F : FkPar} {O : FzPar} {κ ℓ : R} {Y : List WbY} (H : FkHypZ D G F O κ ℓ Y)
    {dk : Int} {k : Nat} (hdk : Q.Le (invSucc k + invSucc k) (fkq D.P dk)) {xb : Int} {b : FkBlk} (hb : fkBlkOK D G F xb b = true) :
    ∀ (cs : List (List Int)) (x : Int), fkChunksZ D G F O Y b xb dk x cs = true →
    ∀ u : R, R.Le (R.ofQ (fkq D.P x)) u → (R.Le (R.ofQ (fkq D.P (fkEndB x cs))) u → FkGoalZ D κ ℓ Y (fkq D.P O.c) u) →
      FkGoalZ D κ ℓ Y (fkq D.P O.c) u
  | [], x, _, u, hx, ht => ht hx
  | c :: cs, x, h, u, hx, ht => by
    simp only [fkChunksZ, Bool.and_eq_true] at h
    have V := fk_blkOK hb
    exact fk_chkLZ H hdk V.1 V.2.1 V.2.2.1 V.2.2.2 c x h.1 u hx (fun h2 => fk_chunksZ H hdk hb cs (fkLast x c) h.2 u h2 ht)

theorem fk_covBZ {D : PxPar} {G : PyPar} {F : FkPar} {O : FzPar} {κ ℓ : R} {Y : List WbY} (H : FkHypZ D G F O κ ℓ Y)
    {dk : Int} {k : Nat} (hdk : Q.Le (invSucc k + invSucc k) (fkq D.P dk)) :
    ∀ (bs : List FkBlk) (x : Int), fkChkCZ D G F O Y dk x bs = true →
    ∀ u : R, R.Le (R.ofQ (fkq D.P x)) u → (R.Le (R.ofQ (fkq D.P (fkEnd x bs))) u → FkGoalZ D κ ℓ Y (fkq D.P O.c) u) →
      FkGoalZ D κ ℓ Y (fkq D.P O.c) u
  | [], x, _, u, hx, ht => ht hx
  | b :: bs, x, h, u, hx, ht => by
    simp only [fkChkCZ, fkChkBZ, Bool.and_eq_true] at h
    exact fk_chunksZ H hdk h.1.1 b.cs x h.1.2 u hx (fun h2 => fk_covBZ H hdk bs (fkEndB x b.cs) h.2 u h2 ht)

/-- `min(0, β)·d²`. -/
def fzMin (a c d : Q) : Q := if Q.Le 0 (fzB a c) then 0 else fzB a c * (d * d)

/-- The near-zero side condition: `2aδ ≤ 1` and `σ₀ ≤ −2ac₀ + min(0, β)δ² − |2ac₀|·2B₅(2aδ)⁴`. -/
def fzS0OK (D : PxPar) (O : FzPar) (k : Nat) : Bool :=
  decide (Q.Le ((D.a + D.a) * pxDel k) 1) &&
    decide (Q.Le O.s0 (fzA D.a (fkq D.P O.c) + fzMin D.a (fkq D.P O.c) (pxDel k) + -fzR D.a (fkq D.P O.c) (pxDel k)))

/-- **The atom near `0`**: `σ₀ ≤ ozR(u)` for `|u| ≤ δ`. -/
theorem fz_s0 {D : PxPar} (ha : Q.Le 0 D.a) {O : FzPar} {k : Nat} (h : fzS0OK D O k = true) {u : R}
    (hu : R.Le (R.abs u) (R.ofQ (pxDel k))) : R.Le (R.ofQ O.s0) (ozR D.a (fkq D.P O.c) u) := by
  simp only [fzS0OK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd1, hs0⟩ := h
  generalize fkq D.P O.c = c at hs0 ⊢
  generalize pxDel k = d at hd1 hs0 hu
  have ha2 : Q.Le 0 (D.a + D.a) := oz_hb ha
  have hd0 : R.Le (R.ofQ 0) (R.ofQ d) := R.le_trans (R.abs_nonneg u) hu
  have hax : R.Le (R.abs (R.ofQ (D.a + D.a) * u)) (R.ofQ ((D.a + D.a) * d)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le ha2)) (R.eqv_refl _))))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le ha2) hu) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))
  have hx : R.Le (R.abs (R.ofQ (D.a + D.a) * u)) (R.ofQ (mq 1)) := R.le_trans hax (R.ofQ_le (Q.le_trans hd1 (by decide)))
  have N := oz_near D.a c hx
  -- `x⁴ = |x|⁴ ≤ (2ad)⁴`
  generalize hX : R.ofQ (D.a + D.a) * u = x at N hax hx
  have hA0 := R.abs_nonneg x
  have hX1 : R.Le (R.ofQ 0) (R.ofQ ((D.a + D.a) * d)) := R.le_trans hA0 hax
  have x4 : R.Le (x * x * x * x) (R.ofQ ((D.a + D.a) * d * ((D.a + D.a) * d) * ((D.a + D.a) * d) * ((D.a + D.a) * d))) := by
    have e : R.Eqv (x * x * x * x) (R.abs x * R.abs x * R.abs x * R.abs x) :=
      R.eqv_trans (R.eqv_symm (R.abs_of_nonneg (R.le_trans (R.mul_nonneg (R.mul_self_nonneg x) (R.mul_self_nonneg x))
        (R.le_of_eqv (RE.eqv [x] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0)))
          (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) fun v => by qrc)))))
        (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_mul_eqv _ _)
          (R.eqv_refl _))) (R.eqv_refl _)))
    have h2 := rmul_le2 hax hax hX1 hA0
    have h4 := rmul_le2 (rmul_le2 h2 hax (R.mul_nonneg hX1 hX1) hA0) hax (R.mul_nonneg (R.mul_nonneg hX1 hX1) hX1) hA0
    refine R.le_trans (R.le_of_eqv e) (R.le_trans h4 (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.mul (.mul (.const ((D.a + D.a) * d)) (.const ((D.a + D.a) * d))) (.const ((D.a + D.a) * d)))
      (.const ((D.a + D.a) * d))) (e2 := .const ((D.a + D.a) * d * ((D.a + D.a) * d) * ((D.a + D.a) * d) * ((D.a + D.a) * d)))
      fun v => by qrc
  have Nr : R.Le (R.abs (ozR D.a c u + -(R.ofQ (fzA D.a c) + R.ofQ (fzB D.a c) * (u * u)))) (R.ofQ (fzR D.a c d)) :=
    R.le_trans N (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.mul_nonneg (Q.abs_nonneg _) (ofInt_nonneg _))) x4)
      (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))
  -- `β u² ≥ min(0, β) d²`
  have hu2 : R.Le (u * u) (R.ofQ (d * d)) := by
    have e : R.Eqv (u * u) (R.abs u * R.abs u) := R.eqv_trans (R.eqv_symm (R.abs_of_nonneg (R.mul_self_nonneg u))) (R.abs_mul_eqv _ _)
    exact R.le_trans (R.le_of_eqv e) (R.le_trans (rmul_le2 hu hu hd0 (R.abs_nonneg u)) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))
  have hb : R.Le (R.ofQ (fzMin D.a c d)) (R.ofQ (fzB D.a c) * (u * u)) := by
    unfold fzMin
    by_cases hB : Q.Le 0 (fzB D.a c)
    · simp only [if_pos hB]; exact R.mul_nonneg (R.ofQ_le hB) (R.mul_self_nonneg u)
    · simp only [if_neg hB]
      have hq : Q.Le 0 (-fzB D.a c) := by
        have h' := Q.lt_of_not_le hB
        unfold Q.Lt at h'; unfold Q.Le
        simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at h' ⊢
        push_cast at h' ⊢; omega
      have m := R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le hq) hu2)
      refine R.le_trans (R.le_of_eqv ?_) (R.le_trans m (R.le_of_eqv ?_))
      · exact RE.eqv [] (e1 := .const (fzB D.a c * (d * d))) (e2 := .neg (.mul (.const (-fzB D.a c)) (.const (d * d)))) fun v => by qrc
      · exact RE.eqv [u] (e1 := .neg (.mul (.const (-fzB D.a c)) (.mul (.var 0) (.var 0))))
          (e2 := .mul (.const (fzB D.a c)) (.mul (.var 0) (.var 0))) fun v => by qrc
  have l2 : R.Le (-R.ofQ (fzR D.a c d)) (ozR D.a c u + -(R.ofQ (fzA D.a c) + R.ofQ (fzB D.a c) * (u * u))) :=
    R.le_trans (R.neg_le_neg Nr) (R.le_trans (R.neg_le_neg (R.neg_le_abs _)) (R.le_of_eqv (RE.eqv [ozR D.a c u + -(R.ofQ (fzA D.a c) +
      R.ofQ (fzB D.a c) * (u * u))] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qrc)))
  refine R.le_trans (R.ofQ_le hs0) (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add (R.add_le_add (R.le_refl (R.ofQ (fzA D.a c)))
    hb) l2) (R.le_of_eqv ?_)))
  · exact RE.eqv [] (e1 := .const (fzA D.a c + fzMin D.a c d + -fzR D.a c d))
      (e2 := .add (.add (.const (fzA D.a c)) (.const (fzMin D.a c d))) (.neg (.const (fzR D.a c d)))) fun v => by qrc
  · generalize ozR D.a c u = Z
    exact RE.eqv [Z, R.ofQ (fzB D.a c) * (u * u)] (e1 := .add (.add (.const (fzA D.a c)) (.var 1))
      (.add (.var 0) (.neg (.add (.const (fzA D.a c)) (.var 1))))) (e2 := .var 0) fun v => by qrc

/-- The margins near `0` and in the tail. -/
abbrev fzDn (D : PxPar) (F : FkPar) (O : FzPar) : PxPar := { D with ε := D.ε + fkq D.P F.kH + -O.s0 }
abbrev fzDt (D : PxPar) (F : FkPar) (O : FzPar) : PxPar := { D with ε := D.ε + fkq D.P F.kH + Q.abs (fkq D.P O.c) * invSucc O.Tt }

theorem fz_shift {D : PxPar} {F : FkPar} {κ ℓ : R} {Y : List WbY} {c l : Q} (hk1 : R.Le (R.ofQ (fkq D.P F.kL)) κ)
    (hk2 : R.Le κ (R.ofQ (fkq D.P F.kH))) (hkL : 0 ≤ F.kL) {u : R}
    (h : R.Le (R.ofQ (D.ε + fkq D.P F.kH + -l)) (pzR D.a D.K D.L Y u)) (hl : R.Le (R.ofQ l) (ozR D.a c u)) :
    FkGoalZ D κ ℓ Y c u := by
  have hk0 : R.Le (R.ofQ 0) κ := R.le_trans (R.ofQ_le (fkq_nn hkL)) hk1
  have cs : R.Le (κ * R.cos (ℓ * u)) (R.ofQ (fkq D.P F.kH)) :=
    R.le_trans (R.mul_le_mul_left' hk0 (R.le_trans (R.le_abs_self' _) (R.abs_cos_le_one _)))
      (R.le_trans (R.le_of_eqv (RE.eqv [κ] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc)) hk2)
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.add_le_add h (R.neg_le_neg cs)) hl)
  exact RE.eqv [] (e1 := .const D.ε) (e2 := .add (.add (.const (D.ε + fkq D.P F.kH + -l)) (.neg (.const (fkq D.P F.kH)))) (.const l))
    fun v => by qrc

/-- **The certificate inequality on `ℝ` with the atom**: `ε ≤ pzR(u) − κ cos(ℓu) + c₀·(−sin(2au)/u)` for every real `u`. -/
theorem fk_allZ {D : PxPar} {G : PyPar} {F : FkPar} {O : FzPar} {κ ℓ : R} {Y : List WbY} (H : FkHypZ D G F O κ ℓ Y) {dk : Int}
    {k : Nat} (hdk : Q.Le (invSucc k + invSucc k) (fkq D.P dk)) (bs : List FkBlk) (h0 : pzChk0 (fzDn D F O) Y k = true)
    (hs0 : fzS0OK D O k = true) (hL : fkChkCZ D G F O Y dk 0 bs = true)
    (hT : pzTailOK (fzDt D F O) Y (fkq D.P (fkEnd 0 bs)) = true) (hTt : Q.Le (mq (O.Tt + 1)) (fkq D.P (fkEnd 0 bs))) (u : R) :
    FkGoalZ D κ ℓ Y (fkq D.P O.c) u := by
  have hF := H.H.hF
  simp only [fkParOK, Bool.and_eq_true, decide_eq_true_eq] at hF
  have hkL : 0 ≤ F.kL := fkNn_t hF.2.2.2.2.2.1
  have hG := H.H.hG
  have Gn : PxGood (fzDn D F O) := ⟨hG.ha, hG.hNT, hG.heT, hG.hM', hG.hE1, hG.hE2, hG.heL, hG.hc0⟩
  have Gt : PxGood (fzDt D F O) := ⟨hG.ha, hG.hNT, hG.heT, hG.hM', hG.hE1, hG.hE2, hG.heL, hG.hc0⟩
  have tail : ∀ v : R, R.Le (R.ofQ (fkq D.P (fkEnd 0 bs))) v → FkGoalZ D κ ℓ Y (fkq D.P O.c) v := by
    intro v hv
    have hv1 : R.Le (R.ofQ (mq (O.Tt + 1))) (R.abs v) := R.le_trans (R.ofQ_le hTt) (R.le_trans hv (R.le_abs_self' _))
    have t1 := oz_tail D.a (fkq D.P O.c) hv1
    have t2 : R.Le (R.ofQ (-(Q.abs (fkq D.P O.c) * invSucc O.Tt))) (ozR D.a (fkq D.P O.c) v) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(Q.abs (fkq D.P O.c) * invSucc O.Tt)))
        (e2 := .neg (.const (Q.abs (fkq D.P O.c) * invSucc O.Tt))) fun v => by qrc))
        (R.le_trans (R.neg_le_neg t1) (R.le_trans (R.neg_le_neg (R.neg_le_abs _)) (R.le_of_eqv (RE.eqv [ozR D.a (fkq D.P O.c) v]
          (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qrc))))
    refine fz_shift (l := -(Q.abs (fkq D.P O.c) * invSucc O.Tt)) H.H.hk1 H.H.hk2 hkL (R.le_trans (R.le_of_eqv ?_) (pz_tail Gt Y hT hv)) t2
    exact RE.eqv [] (e1 := .const (D.ε + fkq D.P F.kH + -(-(Q.abs (fkq D.P O.c) * invSucc O.Tt))))
      (e2 := .const (D.ε + fkq D.P F.kH + Q.abs (fkq D.P O.c) * invSucc O.Tt)) fun v => by qrc
  have main : ∀ v : R, R.Le (R.ofQ 0) v → FkGoalZ D κ ℓ Y (fkq D.P O.c) v := fun v hv =>
    fk_covBZ H hdk bs 0 hL v (R.le_trans (R.ofQ_le (Q.le_of_eqv (fkq_zero D.P))) hv) (tail v)
  have ev : ∀ v : R, FkGoalZ D κ ℓ Y (fkq D.P O.c) (-v) → FkGoalZ D κ ℓ Y (fkq D.P O.c) v := fun v m => by
    have ec : R.Eqv (R.cos (ℓ * -v)) (R.cos (ℓ * v)) :=
      R.eqv_trans (R.cos_respects (RE.eqv [ℓ, v] (e1 := .mul (.var 0) (.neg (.var 1))) (e2 := .neg (.mul (.var 0) (.var 1)))
        fun v => by qrc)) (R.cos_neg _)
    exact R.le_trans m (R.le_of_eqv (R.add_respects (R.add_respects (pz_even D.a D.K D.L Y v)
      (R.neg_respects (R.mul_respects (R.eqv_refl _) ec))) (oz_even D.a (fkq D.P O.c) v)))
  rcases shDich u 0 k with h1 | h1
  · rcases shDich (-u) 0 k with h2 | h2
    · have e1 : R.Le u (R.ofQ (pxDel k)) := R.le_trans h1 (R.le_of_eqv (RE.eqv [] (e1 := .const (0 + invSucc k + invSucc k))
        (e2 := .const (pxDel k)) fun v => by qrc))
      have e2' : R.Le (-u) (R.ofQ (pxDel k)) := R.le_trans h2 (R.le_of_eqv (RE.eqv [] (e1 := .const (0 + invSucc k + invSucc k))
        (e2 := .const (pxDel k)) fun v => by qrc))
      exact fz_shift (l := O.s0) H.H.hk1 H.H.hk2 hkL (pz_zero Gn Y h0 e1 e2') (fz_s0 hG.ha hs0 (R.abs_le_of_both e1 e2'))
    · exact ev u (main (-u) h2)
  · exact main u h1

end Cx

end TDLean.Constructive
