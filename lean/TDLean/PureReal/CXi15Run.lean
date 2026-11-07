/-
  TDLean.PureReal.CXi15Run -- **H117: runs of midpoint pieces, with no axioms at all** (the parts of
  `TDLean.Constructive.CxXi15Run` the RH chain uses): `qEnd j = 6j/4000`, `qMid j = (6j + 3)/4000`; a run is a list
  of pairs `(j, n)` with `n : Z`, consecutive `j` from `a`, each checked by `C.chk1` (`n/10^{15} ≤ pVal (qMid j)`, a
  Boolean for the kernel); then `Re ∫_{qEnd a}^{qEnd (a+len)} g15 ≥ (Σ n)/10^{15}` (**`C.run_lo`**).

  Guards: `TDLean/Audit/PureRealWave157.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CXi15Piece

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- The grid point `6j/4000`. -/
def qEnd (j : Nat) : Q := Q.frac (Z.ofNat (6 * j)) 3999
/-- The midpoint `(6j + 3)/4000` of the `j`-th piece. -/
def qMid (j : Nat) : Q := Q.frac (Z.ofNat (6 * j + 3)) 3999

/-- The scale `10^{15}` of the per-piece certificates. -/
abbrev pD : Nat := 10 ^ 15
/-- `n/10^{15}`. -/
def qD15 (n : Z) : Q := ⟨n, Z.ofNat pD, by decide⟩

/-- **The check of one piece** `(j, n)`: piece `j` passes `pOK` and `n/10^{15} ≤ pVal`. -/
def chk1 (p : Nat × Z) : Bool := pOK (qMid p.1) && decide (Q.Le (qD15 p.2) (pVal (qMid p.1)))

/-- **A run**: consecutive pieces `a, a+1, …`, each checked. -/
noncomputable def runL (ps : List (Nat × Z)) : Nat → Bool :=
  List.rec (fun _ => true) (fun p _ ih a => decide (p.1 = a) && chk1 p && ih (a + 1)) ps
/-- The sum of the certified numerators. -/
noncomputable def sumL (ps : List (Nat × Z)) : Z := List.rec 0 (fun p _ s => p.2 + s) ps

theorem runL_nil (a : Nat) : runL [] a = true := rfl

theorem runL_cons {p : Nat × Z} {ps : List (Nat × Z)} {a : Nat} (h1 : p.1 = a) (h2 : chk1 p = true)
    (h3 : runL ps (a + 1) = true) : runL (p :: ps) a = true := by
  show (decide (p.1 = a) && chk1 p && runL ps (a + 1)) = true
  rw [h2, h3, decide_eq_true h1]
  rfl

theorem qEnd_le {i j : Nat} (h : i ≤ j) : Q.Le (qEnd i) (qEnd j) :=
  Q.frac_le_frac (Z.ofNat_le (Nat.mul_le_mul_left 6 h)) 3999

theorem qEnd_abs {j : Nat} (hj : j ≤ 2000) : Q.Le (Q.abs (qEnd j)) (qn 3) := by
  have h0 : Q.Le 0 (qEnd j) := Q.le_trans (show Q.Le 0 (qEnd 0) by decide) (qEnd_le (Nat.zero_le j))
  exact Q.le_of_eqv_of_le (Q.eqv_symm' (Q.abs_of_nonneg h0)) (Q.le_trans (qEnd_le hj) (by decide))

theorem qMid_lo (j : Nat) : Q.Eqv (qMid j + -pW) (qEnd j) := by unfold qMid qEnd; pring

theorem qMid_hi (j : Nat) : Q.Eqv (qMid j + pW) (qEnd (j + 1)) := by unfold qMid qEnd; pring

theorem qEnd_lt {i j : Nat} (h : i < j) : Q.Lt (qEnd i) (qEnd j) :=
  Z.mul_lt_mul_pos_right (show Z.Lt (Z.ofNat (6 * i)) (Z.ofNat (6 * j)) from Nat.mul_lt_mul_of_pos_left h (by decide))
    (Z.ofNat_succ_pos 3999)

/-- **Gluing**: lower bounds of `Re ∫` over adjacent grid intervals add. -/
theorem glue15 {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c ≤ 2000) {x y : Q}
    (h1 : R.Le (R.ofQ x) (intI g15 g15_uci (qEnd_abs (Nat.le_trans (Nat.le_of_lt (Nat.lt_trans hab hbc)) hc))
      (qEnd_abs (Nat.le_trans (Nat.le_of_lt hbc) hc))).re)
    (h2 : R.Le (R.ofQ y) (intI g15 g15_uci (qEnd_abs (Nat.le_trans (Nat.le_of_lt hbc) hc)) (qEnd_abs hc)).re) :
    R.Le (R.ofQ (x + y))
      (intI g15 g15_uci (qEnd_abs (Nat.le_trans (Nat.le_of_lt (Nat.lt_trans hab hbc)) hc)) (qEnd_abs hc)).re :=
  R.le_trans (R.le_of_eqv (ofQ_add' x y)) (R.le_of_le_of_eqv (R.add_le_add h1 h2)
    (R.eqv_symm (intI_split g15_uci (fun h => g15_resp _ _ h) _ _ _ (qEnd_lt hab) (qEnd_lt hbc)).1))

theorem qD15_add_alg (n s : Z) : Q.Eqv (qD15 (n + s)) (qD15 n + qD15 s) := by unfold qD15; pring

theorem qD15_zero_alg (n : Z) : Q.Eqv (qD15 n + qD15 0) (qD15 n) := by unfold qD15; pring

theorem qD15_add (n s : Z) : R.Eqv (R.ofQ (qD15 (n + s))) (R.ofQ (qD15 n + qD15 s)) := R.ofQ_eqv (qD15_add_alg n s)

theorem intI_qEnd {i j i' j' : Nat} (hi : i = i') (hj : j = j') (ha : Q.Le (Q.abs (qEnd i)) (qn 3))
    (hb : Q.Le (Q.abs (qEnd j)) (qn 3)) (ha' : Q.Le (Q.abs (qEnd i')) (qn 3)) (hb' : Q.Le (Q.abs (qEnd j')) (qn 3)) :
    Eqv (intI g15 g15_uci ha hb) (intI g15 g15_uci ha' hb') := by
  subst hi; subst hj; exact eqv_refl _

/-- **One certified piece on the grid.** -/
theorem piece_grid {a : Nat} {n : Z} (hp : pOK (qMid a) = true) (hn : Q.Le (qD15 n) (pVal (qMid a)))
    (h : a + 1 ≤ 2000) :
    R.Le (R.ofQ (qD15 n)) (intI g15 g15_uci (qEnd_abs (Nat.le_trans (Nat.le_succ a) h)) (qEnd_abs h)).re := by
  have hp' := hp
  unfold pOK at hp'
  have a8 := xe_band hp'
  have a7 := xe_band a8.1
  have a6 := xe_band a7.1
  have ha : Q.Le (Q.abs (qMid a + -pW)) (qn 3) := of_decide_eq_true a6.2
  have hb : Q.Le (Q.abs (qMid a + pW)) (qn 3) := of_decide_eq_true a7.2
  exact R.le_trans (R.ofQ_le hn) (R.le_of_le_of_eqv (piece_lo hp ha hb) (intI_endpoints g15_uci g15_uci
    g15_resp (qMid_lo a) (qMid_hi a) ha hb (qEnd_abs (Nat.le_trans (Nat.le_succ a) h)) (qEnd_abs h)).1)

/-- **A certified run of pieces.** -/
theorem run_lo (ps : List (Nat × Z)) : ∀ (a : Nat), ps ≠ [] → (h : a + ps.length ≤ 2000) → runL ps a = true →
    R.Le (R.ofQ (qD15 (sumL ps))) (intI g15 g15_uci (qEnd_abs (Nat.le_trans (Nat.le_add_right a _) h))
      (qEnd_abs h)).re := by
  induction ps with
  | nil => intro _ h0; exact absurd rfl h0
  | cons p ps ihn =>
    intro a _ h hok
    have hok' : (decide (p.1 = a) && chk1 p && runL ps (a + 1)) = true := hok
    have b1 := xe_band hok'
    have b2 := xe_band b1.1
    have he : p.1 = a := of_decide_eq_true b2.1
    have hr := b1.2
    have hc' : (pOK (qMid p.1) && decide (Q.Le (qD15 p.2) (pVal (qMid p.1)))) = true := b2.2
    have b3 := xe_band hc'
    have hp : pOK (qMid a) = true := by rw [← he]; exact b3.1
    have hn : Q.Le (qD15 p.2) (pVal (qMid a)) := by rw [← he]; exact of_decide_eq_true b3.2
    have hs : sumL (p :: ps) = p.2 + sumL ps := rfl
    have h1 : a + 1 ≤ 2000 := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 ps.length) a) h
    have pg := piece_grid hp hn h1
    rw [hs]
    refine R.le_trans (R.le_of_eqv (qD15_add p.2 (sumL ps))) ?_
    cases ps with
    | nil =>
      have e0 : R.Eqv (R.ofQ (qD15 p.2 + qD15 0)) (R.ofQ (qD15 p.2)) := R.ofQ_eqv (qD15_zero_alg p.2)
      exact R.le_trans (R.le_of_eqv e0) (R.le_of_le_of_eqv pg (intI_qEnd rfl rfl _ _ _ _).1)
    | cons p' ps' =>
      have eL : a + 1 + (p' :: ps').length = a + (p :: p' :: ps').length := by
        rw [Nat.add_assoc, Nat.add_comm 1]; rfl
      have h2 : a + 1 + (p' :: ps').length ≤ 2000 := by rw [eL]; exact h
      have ih := ihn (a + 1) (List.cons_ne_nil _ _) h2 hr
      refine R.le_trans (R.le_of_eqv (ofQ_add' _ _)) ?_
      have hlt1 : a < a + 1 := Nat.lt_succ_self a
      have hlt2 : a + 1 < a + 1 + (p' :: ps').length := Nat.lt_succ_of_le (Nat.le_add_right (a + 1) ps'.length)
      refine R.le_of_le_of_eqv (glue15 hlt1 hlt2 h2 pg ih) (intI_qEnd (j := a + 1 + (p' :: ps').length)
        (j' := a + (p :: p' :: ps').length) rfl eL _ _ _ _).1

end C

end TDLean.PureReal
