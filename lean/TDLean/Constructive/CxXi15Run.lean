/-
  TDLean.Constructive.CxXi15Run -- **runs of midpoint pieces**: `qEnd j = 6j/4000`,
  `qMid j = (6j + 3)/4000`; a run is a list of pairs `(j, n)`, consecutive `j` from `a`, each checked
  by `chk1` (`n/10^{15} ≤ pVal (qMid j)`, a Boolean for the kernel); then
  `Re ∫_{qEnd a}^{qEnd (a+len)} g15 ≥ (Σ n)/10^{15}` (`Cx.run_lo`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXi15Piece
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- The grid point `6j/4000`. -/
def qEnd (j : Nat) : Q := ⟨((6 * j : Nat) : Int), 4000, by decide⟩
/-- The midpoint `(6j + 3)/4000` of the `j`-th piece. -/
def qMid (j : Nat) : Q := ⟨((6 * j + 3 : Nat) : Int), 4000, by decide⟩

/-- The scale `10^{15}` of the per-piece certificates. -/
abbrev pD : Nat := 10 ^ 15
/-- `n/10^{15}`. -/
def qD (n : Int) : Q := ⟨n, pD, by decide⟩

/-- **The check of one piece** `(j, n)`: piece `j` passes `pOK` and `n/10^{15} ≤ pVal`. -/
def chk1 (p : Nat × Int) : Bool := pOK (qMid p.1) && decide (Q.Le (qD p.2) (pVal (qMid p.1)))

/-- **A run**: consecutive pieces `a, a+1, …`, each checked. -/
def runL (ps : List (Nat × Int)) : Nat → Bool :=
  List.rec (fun _ => true) (fun p _ ih a => decide (p.1 = a) && chk1 p && ih (a + 1)) ps
/-- The sum of the certified numerators. -/
def sumL (ps : List (Nat × Int)) : Int := List.rec 0 (fun p _ s => p.2 + s) ps

theorem runL_nil (a : Nat) : runL [] a = true := rfl

theorem runL_cons {p : Nat × Int} {ps : List (Nat × Int)} {a : Nat} (h1 : p.1 = a) (h2 : chk1 p = true)
    (h3 : runL ps (a + 1) = true) : runL (p :: ps) a = true := by
  show (decide (p.1 = a) && chk1 p && runL ps (a + 1)) = true
  rw [h2, h3]
  simp only [h1, decide_true, Bool.and_self]

theorem qEnd_abs {j : Nat} (hj : j ≤ 2000) : Q.Le (Q.abs (qEnd j)) (mq 3) := by
  show ((6 * j : Nat) : Int) * 1 ≤ 3 * 4000
  omega

theorem qMid_lo (j : Nat) : Q.Eqv (qMid j + -pW) (qEnd j) := by
  unfold Q.Eqv qMid qEnd
  simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]
  push_cast
  iring

theorem qMid_hi (j : Nat) : Q.Eqv (qMid j + pW) (qEnd (j + 1)) := by
  unfold Q.Eqv qMid qEnd
  simp only [add_num, add_den, Int.natCast_mul]
  push_cast
  iring

theorem qEnd_lt {i j : Nat} (h : i < j) : Q.Lt (qEnd i) (qEnd j) := by
  show ((6 * i : Nat) : Int) * ((4000 : Nat) : Int) < ((6 * j : Nat) : Int) * ((4000 : Nat) : Int)
  omega

/-- **Gluing**: lower bounds of `Re ∫` over adjacent grid intervals add. -/
theorem glue15 {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c ≤ 2000) {x y : Q}
    (h1 : R.Le (R.ofQ x) (intI g15 g15_uci (qEnd_abs (Nat.le_trans (Nat.le_of_lt (Nat.lt_trans hab hbc)) hc))
      (qEnd_abs (Nat.le_trans (Nat.le_of_lt hbc) hc))).re)
    (h2 : R.Le (R.ofQ y) (intI g15 g15_uci (qEnd_abs (Nat.le_trans (Nat.le_of_lt hbc) hc)) (qEnd_abs hc)).re) :
    R.Le (R.ofQ (x + y))
      (intI g15 g15_uci (qEnd_abs (Nat.le_trans (Nat.le_of_lt (Nat.lt_trans hab hbc)) hc)) (qEnd_abs hc)).re :=
  R.le_trans (R.le_of_eqv (ofQ_add' x y)) (R.le_of_le_of_eqv (R.add_le_add h1 h2)
    (R.eqv_symm (intI_split g15_uci g15_resp _ _ _ (qEnd_lt hab) (qEnd_lt hbc)).1))

theorem zero_add_le (X : R) : R.Le (R.ofQ 0 + X) X :=
  R.le_of_eqv (RE.eqv [X] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qr2)

theorem qD_add (n s : Int) : R.Eqv (R.ofQ (qD (n + s))) (R.ofQ (qD n + qD s)) :=
  R.ofQ_eqv (by unfold Q.Eqv qD; simp only [add_num, add_den]; push_cast; iring)

theorem intI_qEnd {i j i' j' : Nat} (hi : i = i') (hj : j = j') (ha : Q.Le (Q.abs (qEnd i)) (mq 3))
    (hb : Q.Le (Q.abs (qEnd j)) (mq 3)) (ha' : Q.Le (Q.abs (qEnd i')) (mq 3)) (hb' : Q.Le (Q.abs (qEnd j')) (mq 3)) :
    Eqv (intI g15 g15_uci ha hb) (intI g15 g15_uci ha' hb') := by
  subst hi; subst hj; exact eqv_refl _

/-- **One certified piece on the grid.** -/
theorem piece_grid {a : Nat} {n : Int} (hp : pOK (qMid a) = true) (hn : Q.Le (qD n) (pVal (qMid a)))
    (h : a + 1 ≤ 2000) :
    R.Le (R.ofQ (qD n)) (intI g15 g15_uci (qEnd_abs (Nat.le_trans (Nat.le_succ a) h)) (qEnd_abs h)).re := by
  obtain ⟨ha, hb⟩ : Q.Le (Q.abs (qMid a + -pW)) (mq 3) ∧ Q.Le (Q.abs (qMid a + pW)) (mq 3) := by
    have hp' := hp
    unfold pOK at hp'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
    exact ⟨hp'.1.1.2, hp'.1.2⟩
  exact R.le_trans (R.ofQ_le hn) (R.le_of_le_of_eqv (piece_lo hp ha hb) (intI_endpoints g15_uci g15_uci
    g15_resp (qMid_lo a) (qMid_hi a) ha hb (qEnd_abs (Nat.le_trans (Nat.le_succ a) h)) (qEnd_abs h)).1)

/-- **A certified run of pieces.** -/
theorem run_lo (ps : List (Nat × Int)) : ∀ (a : Nat), ps ≠ [] → (h : a + ps.length ≤ 2000) → runL ps a = true →
    R.Le (R.ofQ (qD (sumL ps))) (intI g15 g15_uci (qEnd_abs (Nat.le_trans (Nat.le_add_right a _) h))
      (qEnd_abs h)).re := by
  induction ps with
  | nil => intro _ h0; exact absurd rfl h0
  | cons p ps ihn =>
    intro a _ h hok
    have hok' : (decide (p.1 = a) && chk1 p && runL ps (a + 1)) = true := hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
    obtain ⟨⟨he, hc⟩, hr⟩ := hok'
    have hc' : (pOK (qMid p.1) && decide (Q.Le (qD p.2) (pVal (qMid p.1)))) = true := hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, he] at hc'
    obtain ⟨hp, hn⟩ := hc'
    have hs : sumL (p :: ps) = p.2 + sumL ps := rfl
    have h1 : a + 1 ≤ 2000 := by simp only [List.length_cons] at h; omega
    have pg := piece_grid hp hn h1
    rw [hs]
    refine R.le_trans (R.le_of_eqv (qD_add p.2 (sumL ps))) ?_
    cases ps with
    | nil =>
      have e0 : R.Eqv (R.ofQ (qD p.2 + qD 0)) (R.ofQ (qD p.2)) :=
        R.ofQ_eqv (by unfold Q.Eqv qD; simp only [add_num, add_den]; push_cast; iring)
      exact R.le_trans (R.le_of_eqv e0) (R.le_of_le_of_eqv pg (intI_qEnd rfl rfl _ _ _ _).1)
    | cons p' ps' =>
      have h2 : a + 1 + (p' :: ps').length ≤ 2000 := by simp only [List.length_cons] at h ⊢; omega
      have ih := ihn (a + 1) (by simp) h2 hr
      refine R.le_trans (R.le_of_eqv (ofQ_add' _ _)) ?_
      have hlt1 : a < a + 1 := Nat.lt_succ_self a
      have hlt2 : a + 1 < a + 1 + (p' :: ps').length := by simp only [List.length_cons]; omega
      refine R.le_of_le_of_eqv (glue15 hlt1 hlt2 h2 pg ih) (intI_qEnd (j := a + 1 + (p' :: ps').length)
        (j' := a + (p :: p' :: ps').length) rfl (by simp only [List.length_cons]; omega) _ _ _ _).1

end Cx

end TDLean.Constructive
