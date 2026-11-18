/-
  TDLean.Constructive.CxPhiCover -- **W941: the dual-certificate inequality on the whole real line** (move 11).

  From a list of breakpoints `0 = x₀ < x₁ < … < x_n = T` with passing interval checks on `[x_i, x_{i+1} + 2/(k+1)]`
  (`Cx.pxChkL`), a near-zero check on `|u| ≤ 2/(k+1)` (`Cx.pxChk0`) and a tail check for `u ≥ T` (`Cx.pxTailOK`,
  monotone bounds `w_p(u)(β + u) ≤ R_β`): **`Cx.px_all`**: `ε ≤ Re W(u)` for every real `u` (evenness `Cx.px_even`
  and the constructive dichotomy `Cx.shDich`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhiChk

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The cover of `[0, T]` -/

/-- Checks `[x_i, x_{i+1} + 2/(k+1)]` for consecutive breakpoints. -/
def pxChkL (D : PxPar) (k : Nat) : List Q → Bool
  | [] => true
  | [_] => true
  | x :: y :: r => pxChkI D x (y + invSucc k + invSucc k) && pxChkL D k (y :: r)

/-- The last breakpoint. -/
def pxLast : Q → List Q → Q
  | x, [] => x
  | _, y :: r => pxLast y r

theorem px_cover {D : PxPar} (hG : PxGood D) (k : Nat) : ∀ (xs : List Q) (x : Q), pxChkL D k (x :: xs) = true →
    ∀ u : R, R.Le (R.ofQ x) u → (R.Le (R.ofQ (pxLast x xs)) u → R.Le (R.ofQ D.ε) (pxR D.a D.K D.L u)) →
      R.Le (R.ofQ D.ε) (pxR D.a D.K D.L u)
  | [], x, _, u, hx, ht => ht hx
  | y :: r, x, h, u, hx, ht => by
    simp only [pxChkL, Bool.and_eq_true] at h
    rcases shDich u y k with h1 | h1
    · exact px_int hG h.1 hx h1
    · exact px_cover hG k r y h.2 u h1 ht

/-! ## Small helpers -/

theorem pxh_uS_abs (a : Q) (u : R) : R.Le (R.abs (u * pxs a u)) (R.abs u) :=
  R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg u) (R.abs_sin_le_one _))
    (R.le_of_eqv (RE.eqv [R.abs u] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc)))

theorem pxh_abs_le {x : R} {b : R} (h : R.Le (R.abs x) b) : R.Le (-b) x ∧ R.Le x b :=
  ⟨R.le_trans (R.neg_le_neg h) (R.neg_abs_le_self' x), R.le_trans (R.le_abs_self' x) h⟩

/-! ## Near zero -/

abbrev pxDel (k : Nat) : Q := invSucc k + invSucc k

def pxChk0 (D : PxPar) (k : Nat) : Bool :=
  pxOK D.P D.K D.L 0 (pxDel k * pxDel k) && (decide (Q.Le (Q.abs ((D.a + D.a) * pxDel k)) (mq D.M')) &&
  decide (Q.Le D.ε (pxLB D.P D.K D.L D.eL D.eH D.c0L 0 (pxDel k * pxDel k) (1 + -((D.a + D.a) * pxDel k)) 1 (-pxDel k) (pxDel k))))

theorem px_zero {D : PxPar} (hG : PxGood D) {k : Nat} (hchk : pxChk0 D k = true) {u : R} (h1 : R.Le u (R.ofQ (pxDel k)))
    (h2 : R.Le (-u) (R.ofQ (pxDel k))) : R.Le (R.ofQ D.ε) (pxR D.a D.K D.L u) := by
  simp only [pxChk0, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hok, hM, hε⟩ := hchk
  have hd0 : Q.Le 0 (pxDel k) := Q.add_nonneg (invSucc_nonneg k) (invSucc_nonneg k)
  have ha := R.abs_le_of_both h1 h2
  have ha2 : R.Le (R.ofQ 0) (R.ofQ (D.a + D.a)) := R.ofQ_le (Q.le_trans (Q.le_of_eqv (show Q.Eqv 0 (0 + 0) by decide)) (Q.add_le_add hG.ha hG.ha))
  have s1 : R.Le (R.ofQ 0) (u * u) := R.mul_self_nonneg u
  have s2 : R.Le (u * u) (R.ofQ (pxDel k * pxDel k)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (R.abs_of_nonneg (R.mul_self_nonneg u))) (R.abs_mul_eqv u u)))
      (R.le_trans (rmul_le2 ha ha (R.ofQ_le hd0) (R.abs_nonneg u)) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))
  have hy : R.Le (R.abs (R.ofQ (D.a + D.a) * u)) (R.ofQ (mq D.M')) := by
    refine R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) ha) ?_)
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.abs_ofQ_eqv _) (R.eqv_refl _)) (R.eqv_symm (ofQ_mul2 _ _)))) ?_
    refine R.ofQ_le (Q.le_trans ?_ hM)
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.le_abs_self _)
    have : Q.Eqv (Q.abs (D.a + D.a)) (D.a + D.a) := Q.abs_of_nonneg (Q.le_trans (Q.le_of_eqv (show Q.Eqv 0 (0 + 0) by decide))
      (Q.add_le_add hG.ha hG.ha))
    exact Q.mul_respects this (Q.eqv_refl _)
  have hx0 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq D.M')) := R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv 0)) (R.ofQ_le (ofInt_nonneg _))
  have lc := cos_lip1 hG.hM' hx0 hy
  have cdiff : R.Le (R.ofQ 1 * R.abs (R.ofQ (D.a + D.a) * u + -R.ofQ 0)) (R.ofQ ((D.a + D.a) * pxDel k)) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [R.abs (R.ofQ (D.a + D.a) * u + -R.ofQ 0)] (e1 := .mul (.const 1) (.var 0))
      (e2 := .var 0) fun v => by qrc) (R.abs_respects (RE.eqv [u] (e1 := .add (.mul (.const (D.a + D.a)) (.var 0)) (.neg (.const 0)))
      (e2 := .mul (.const (D.a + D.a)) (.var 0)) fun v => by qrc)))) ?_
    refine R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.le_of_eqv (R.mul_respects (R.abs_of_nonneg ha2) (R.eqv_refl _)))
      (R.le_trans (R.mul_le_mul_left' ha2 ha) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))))
  have C1 : R.Le (R.ofQ (1 + -((D.a + D.a) * pxDel k))) (pxc D.a u) := by
    have h4 := R.le_trans (R.neg_le_abs _) (R.le_trans lc cdiff)
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + -((D.a + D.a) * pxDel k)))
      (e2 := .add (.const 1) (.neg (.const ((D.a + D.a) * pxDel k)))) fun v => Q.eqv_refl _)) ?_
    refine R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_symm R.cos_zero)) (R.neg_le_neg h4)) (R.le_of_eqv ?_)
    exact RE.eqv [pxc D.a u, R.cos (R.ofQ 0)] (e1 := .add (.var 1) (.neg (.neg (.add (.var 0) (.neg (.var 1)))))) (e2 := .var 0)
      fun v => by qrc
  have C2 : R.Le (pxc D.a u) (R.ofQ 1) := R.le_trans (R.le_abs_self' _) (R.abs_cos_le_one _)
  have us := pxh_abs_le (R.le_trans (pxh_uS_abs D.a u) ha)
  have U1 : R.Le (R.ofQ (-pxDel k)) (u * pxs D.a u) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-pxDel k)) (e2 := .neg (.const (pxDel k))) fun v => Q.eqv_refl _)) us.1
  exact R.le_trans (R.ofQ_le hε) (px_core D.a D.P D.K D.L hG.hE1 hG.hE2 hG.heL hG.hc0 (R.le_trans (R.le_refl _) s1) s2 C1 C2 U1 us.2 hok)

/-! ## The tail `u ≥ T` -/

/-- **Monotone quadratic bound**: `A + Bu ≤ R₀(u² + p₂)` for `u ≥ T ≥ 0` from the values at `T`. -/
theorem pxh_mono {u : R} {T A B p2 R0 : Q} (hu : R.Le (R.ofQ T) u) (hT : Q.Le 0 T) (hR : Q.Le 0 R0)
    (h1 : Q.Le (A + B * T) (R0 * (T * T + p2))) (h2 : Q.Le B (R0 * (T + T))) :
    R.Le (R.ofQ A + R.ofQ B * u) (R.ofQ R0 * (u * u + R.ofQ p2)) := by
  have hd : R.Le (R.ofQ 0) (u + -R.ofQ T) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .add (.const T) (.neg (.const T))) fun v => by qrc)) (R.add_le_add hu (R.le_refl _))
  have hs : R.Le (R.ofQ 0) (R.ofQ R0 * (u + R.ofQ T) + -R.ofQ B) := by
    have a1 : R.Le (R.ofQ R0 * (R.ofQ T + R.ofQ T)) (R.ofQ R0 * (u + R.ofQ T)) :=
      R.mul_le_mul_left' (R.ofQ_le hR) (R.add_le_add hu (R.le_refl _))
    have a2 : R.Le (R.ofQ B) (R.ofQ R0 * (R.ofQ T + R.ofQ T)) := R.le_trans (R.ofQ_le h2) (R.le_of_eqv (RE.eqv []
      (e1 := .const (R0 * (T + T))) (e2 := .mul (.const R0) (.add (.const T) (.const T))) fun v => Q.eqv_refl _))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const B) (.neg (.const B))) fun v => by qrc))
      (R.add_le_add (R.le_trans a2 a1) (R.le_refl _))
  have prod := R.mul_nonneg hd hs
  have g1 : R.Le (R.ofQ (A + B * T)) (R.ofQ (R0 * (T * T + p2))) := R.ofQ_le h1
  have e1 : R.Eqv (R.ofQ R0 * (u * u + R.ofQ p2) + -(R.ofQ A + R.ofQ B * u))
      ((u + -R.ofQ T) * (R.ofQ R0 * (u + R.ofQ T) + -R.ofQ B) + (R.ofQ (R0 * (T * T + p2)) + -R.ofQ (A + B * T))) :=
    RE.eqv [u] (e1 := .add (.mul (.const R0) (.add (.mul (.var 0) (.var 0)) (.const p2))) (.neg (.add (.const A) (.mul (.const B) (.var 0)))))
      (e2 := .add (.mul (.add (.var 0) (.neg (.const T))) (.add (.mul (.const R0) (.add (.var 0) (.const T))) (.neg (.const B))))
        (.add (.const (R0 * (T * T + p2))) (.neg (.const (A + B * T))))) fun v => by qrc
  have hnn : R.Le (R.ofQ 0) (R.ofQ R0 * (u * u + R.ofQ p2) + -(R.ofQ A + R.ofQ B * u)) := by
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e1))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by simp only [RE.ev]; decide))
      (R.add_le_add prod (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
        (e2 := .add (.const (A + B * T)) (.neg (.const (A + B * T)))) fun v => by qrc)) (R.add_le_add g1 (R.le_refl _))))
  have := R.add_le_add hnn (R.le_refl (R.ofQ A + R.ofQ B * u))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ A + R.ofQ B * u] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qrc))
    (R.le_trans this (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ R0 * (u * u + R.ofQ p2), R.ofQ A + R.ofQ B * u] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    (e2 := .var 0) fun v => by qrc

/-- `w·(A + Bu) ≤ R₀` from `w(u² + p₂) = 1`. -/
theorem pxh_wmono {w u : R} {A B p2 R0 : Q} (hw : R.Eqv (w * (u * u + R.ofQ p2)) (R.ofQ 1)) (hw0 : R.Le (R.ofQ 0) w)
    (h : R.Le (R.ofQ A + R.ofQ B * u) (R.ofQ R0 * (u * u + R.ofQ p2))) : R.Le (w * (R.ofQ A + R.ofQ B * u)) (R.ofQ R0) := by
  refine R.le_trans (R.mul_le_mul_left' hw0 h) (R.le_trans (R.le_of_eqv (RE.eqv [w, R.ofQ R0, u * u + R.ofQ p2]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun v => by qrc))
    (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) hw)) (R.le_of_eqv ?_)))
  exact RE.eqv [R.ofQ R0] (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc

def pxRh (P : Nat) (T : Q) : Q := rup P ((1 + mq 2 * T) * qinvS (T * T + invSucc 1 * invSucc 1))
def pxRb (P : Nat) (T : Q) (e : WbX) : Q := rup P ((-e.py + 1 * T) * qinvS (T * T + e.py * e.py))

def pxXT (P : Nat) (T : Q) : List WbX → Q
  | [] => 0
  | e :: L => rdn P (-(Q.abs e.c * pxRb P T e)) + pxXT P T L

def pxXTOK (P : Nat) (T : Q) : List WbX → Bool
  | [] => true
  | e :: L => decide (Q.Le (invSucc 0) (mq ((e.E + 1) * (e.E + 1)) * (e.py * e.py))) &&
      (decide (Q.Le (-e.py + 1 * T) (pxRb P T e * (T * T + e.py * e.py))) && (decide (Q.Le 1 (pxRb P T e * (T + T))) &&
      (decide (Q.Le 0 (pxRb P T e)) && pxXTOK P T L)))

def pxTailLB (D : PxPar) (T : Q) : Q :=
  rdn D.P (-(D.eH * pxRh D.P T)) + (D.c0L + (pxWsLB D.P (T * T) D.K + pxXT D.P T D.L))

def pxTailOK (D : PxPar) (T : Q) : Bool :=
  decide (Q.Le 0 T) && (pxWsOK D.P (T * T) D.K && (decide (Q.Le (1 + mq 2 * T) (pxRh D.P T * (T * T + invSucc 1 * invSucc 1))) &&
  (decide (Q.Le (mq 2) (pxRh D.P T * (T + T))) && (decide (Q.Le 0 (pxRh D.P T)) && (pxXTOK D.P T D.L &&
  decide (Q.Le D.ε (pxTailLB D T)))))))

theorem pxh_ext_tail (a : Q) (P : Nat) {T : Q} (hT : Q.Le 0 T) {u : R} (hu : R.Le (R.ofQ T) u) (e : WbX)
    (hm : Q.Le (invSucc 0) (mq ((e.E + 1) * (e.E + 1)) * (e.py * e.py)))
    (h1 : Q.Le (-e.py + 1 * T) (pxRb P T e * (T * T + e.py * e.py))) (h2 : Q.Le 1 (pxRb P T e * (T + T)))
    (hR : Q.Le 0 (pxRb P T e)) :
    R.Le (R.ofQ (rdn P (-(Q.abs e.c * pxRb P T e))))
      (R.ofQ e.c * (pxw e.py (e.E + 1) u * (R.ofQ (-e.py) * pxc a u + -(u * pxs a u)))) := by
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le hT) hu
  have hb : R.Le (R.ofQ 0) (R.ofQ (-e.py)) := R.ofQ_le (Q.le_trans (invSucc_nonneg _) e.hpy)
  have mono := pxh_mono (A := -e.py) (B := 1) (p2 := e.py * e.py) hu hT hR h1 h2
  have wm := pxh_wmono (px_wdsq hm u) (pxw_nn _ _ u) mono
  -- `|βC − uS| ≤ β + u`
  have hY : R.Le (R.abs (R.ofQ (-e.py) * pxc a u + -(u * pxs a u))) (R.ofQ (-e.py) + R.ofQ 1 * u) := by
    refine R.le_trans (R.abs_add_le _ _) (R.add_le_add ?_ ?_)
    · exact R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) (R.abs_cos_le_one _))
        (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.abs_of_nonneg hb) (R.eqv_refl _)) (RE.eqv [R.ofQ (-e.py)]
          (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qrc))))
    · exact R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.le_trans (pxh_uS_abs a u) (R.le_of_eqv (R.eqv_trans (R.abs_of_nonneg hu0)
        (RE.eqv [u] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qrc))))
  have hW : R.Le (R.abs (pxw e.py (e.E + 1) u * (R.ofQ (-e.py) * pxc a u + -(u * pxs a u)))) (R.ofQ (pxRb P T e)) :=
    R.le_trans (R.le_of_eqv (R.abs_mul_eqv _ _)) (R.le_trans (R.le_of_eqv (R.mul_respects (R.abs_of_nonneg (pxw_nn _ _ u))
      (R.eqv_refl _))) (R.le_trans (R.mul_le_mul_left' (pxw_nn _ _ u) hY) wm))
  generalize pxw e.py (e.E + 1) u * (R.ofQ (-e.py) * pxc a u + -(u * pxs a u)) = Y at hW ⊢
  have hcY : R.Le (R.abs (R.ofQ e.c * Y)) (R.ofQ (Q.abs e.c * pxRb P T e)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_ofQ_eqv _) (R.eqv_refl _))))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.abs_nonneg _)) hW) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))
  refine R.le_trans (R.ofQ_le (rdn_le P _)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(Q.abs e.c * pxRb P T e)))
    (e2 := .neg (.const (Q.abs e.c * pxRb P T e))) fun v => Q.eqv_refl _)) (pxh_abs_le hcY).1)

theorem pxh_xt (a : Q) (P : Nat) {T : Q} (hT : Q.Le 0 T) {u : R} (hu : R.Le (R.ofQ T) u) :
    ∀ L : List WbX, pxXTOK P T L = true → R.Le (R.ofQ (pxXT P T L)) (pxXs a L u)
  | [], _ => R.le_refl _
  | e :: L, h => by
    simp only [pxXTOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hm, h1, h2, hR, hL⟩ := h
    exact R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add (pxh_ext_tail a P hT hu e hm h1 h2 hR)
      (pxh_xt a P hT hu L hL))

/-- **The tail**: `ε ≤ Re W(u)` for `u ≥ T`. -/
theorem px_tail {D : PxPar} (hG : PxGood D) {T : Q} (hchk : pxTailOK D T = true) {u : R} (hu : R.Le (R.ofQ T) u) :
    R.Le (R.ofQ D.ε) (pxR D.a D.K D.L u) := by
  simp only [pxTailOK, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hT, hws, h1, h2, hR, hxt, hε⟩ := hchk
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le hT) hu
  have s1 : R.Le (R.ofQ (T * T)) (u * u) := R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (rmul_le2 hu hu hu0 (R.ofQ_le hT))
  -- the pole term
  have mono := pxh_mono (A := 1) (B := mq 2) (p2 := invSucc 1 * invSucc 1) hu hT hR h1 h2
  have wm := pxh_wmono (px_wdsq (m := 3 + 1) (by decide) u) (pxw_nn _ _ u) mono
  have hV : R.Le (-(R.ofQ 1 + R.ofQ (mq 2) * u)) (pxc D.a u + R.ofQ (mq 2) * (u * pxs D.a u)) := by
    have c1 := (pxh_abs_le (R.abs_cos_le_one (R.ofQ (D.a + D.a) * u))).1
    have u1 := (pxh_abs_le (R.le_trans (pxh_uS_abs D.a u) (R.le_of_eqv (R.abs_of_nonneg hu0)))).1
    refine R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .neg (.add (.const 1) (.mul (.const (mq 2)) (.var 0))))
      (e2 := .add (.neg (.const 1)) (.mul (.const (mq 2)) (.neg (.var 0)))) fun v => by qrc))
      (R.add_le_add c1 (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) u1))
  have hX : R.Le (-R.ofQ (pxRh D.P T)) (pxw (invSucc 1) (3 + 1) u * (pxc D.a u + R.ofQ (mq 2) * (u * pxs D.a u))) := by
    refine R.le_trans (R.neg_le_neg wm) (R.le_trans (R.le_of_eqv (RE.eqv [pxw (invSucc 1) (3 + 1) u, u]
      (e1 := .neg (.mul (.var 0) (.add (.const 1) (.mul (.const (mq 2)) (.var 1)))))
      (e2 := .mul (.var 0) (.neg (.add (.const 1) (.mul (.const (mq 2)) (.var 1))))) fun v => by qrc))
      (R.mul_le_mul_left' (pxw_nn _ _ u) hV))
  have hE0 : R.Le (R.ofQ 0) (R.exp (R.ofQ D.a)) := R.le_trans (R.ofQ_le hG.heL) hG.hE1
  have hpole : R.Le (R.ofQ (rdn D.P (-(D.eH * pxRh D.P T)))) (pxP D.a u) := by
    refine R.le_trans (R.ofQ_le (rdn_le D.P _)) ?_
    show R.Le _ (R.exp (R.ofQ D.a) * (pxw (invSucc 1) (3 + 1) u * (pxc D.a u + R.ofQ (mq 2) * (u * pxs D.a u))))
    generalize pxw (invSucc 1) (3 + 1) u * (pxc D.a u + R.ofQ (mq 2) * (u * pxs D.a u)) = X at hX ⊢
    have a1 := R.mul_le_mul_left' hE0 hX
    have a2 : R.Le (R.ofQ (-(D.eH * pxRh D.P T))) (R.exp (R.ofQ D.a) * -R.ofQ (pxRh D.P T)) := by
      have := R.mul_le_mul_left' (R.ofQ_le hR) hG.hE2
      refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(D.eH * pxRh D.P T)))
        (e2 := .neg (.mul (.const (pxRh D.P T)) (.const D.eH))) fun v => by qrc)) (R.le_trans (R.neg_le_neg this) (R.le_of_eqv ?_))
      exact RE.eqv [R.exp (R.ofQ D.a)] (e1 := .neg (.mul (.const (pxRh D.P T)) (.var 0)))
        (e2 := .mul (.var 0) (.neg (.const (pxRh D.P T)))) fun v => by qrc
    exact R.le_trans a2 a1
  refine R.le_trans (R.ofQ_le hε) (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add hpole
    (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add hG.hc0 (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add))
      (R.add_le_add (px_ws D.P (T * T) s1 D.K hws) (pxh_xt D.a D.P hT hu D.L hxt)))))))

/-! ## The whole line -/

/-- **The certificate inequality on `ℝ`.** -/
theorem px_all {D : PxPar} (hG : PxGood D) {k : Nat} (xs : List Q) (h0 : pxChk0 D k = true)
    (hL : pxChkL D k (0 :: xs) = true) (hT : pxTailOK D (pxLast 0 xs) = true) (u : R) :
    R.Le (R.ofQ D.ε) (pxR D.a D.K D.L u) := by
  have main : ∀ v : R, R.Le (R.ofQ 0) v → R.Le (R.ofQ D.ε) (pxR D.a D.K D.L v) := fun v hv =>
    px_cover hG k xs 0 hL v hv (fun h => px_tail hG hT h)
  rcases shDich u 0 k with h1 | h1
  · rcases shDich (-u) 0 k with h2 | h2
    · refine px_zero hG h0 (R.le_trans h1 (R.le_of_eqv (RE.eqv [] (e1 := .const (0 + invSucc k + invSucc k))
        (e2 := .const (pxDel k)) fun v => by qrc))) (R.le_trans h2 (R.le_of_eqv (RE.eqv [] (e1 := .const (0 + invSucc k + invSucc k))
        (e2 := .const (pxDel k)) fun v => by qrc)))
    · exact R.le_trans (main (-u) h2) (R.le_of_eqv (px_even D.a D.K D.L u))
  · exact main u h1

end Cx

end TDLean.Constructive
