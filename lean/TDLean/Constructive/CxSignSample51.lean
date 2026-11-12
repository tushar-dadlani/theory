/-
  TDLean.Constructive.CxSignSample51 -- **A concrete sign sample of `Ξ` below height 51.5** (W766).

  The bridge of W765 (`Cx.SSample`) is exercised on certified data. Nothing here is new about the zeros of `ζ`:
  that all zeros of `ξ` in the rectangle `r₅₁₅` lie on the line is `Cx.rh_upto_51` (W581).

  * **Signs with a margin.** `Ξ(t) = −p(t)·C·e^{Re E(t)}·phX(t)` (`Cx.xi_phase`). The certificates of W571–W574
    give `phX(t)` in a rational interval away from `0`; with `p(t) ≥ 1/8`, the Stirling constant `C ≥ 2.5064`
    (`Cx.stir_bracket`) and `Re E(t) ≥ −42` from the box of `Re log Γ` (`Cx.logGam_re_box`, `Cx.phE_re_ge`), the
    sign of `Ξ` at a certified height holds with an explicit margin (`Cx.xi_ge_of_boxes`, `Cx.xi_le_of_boxes`).
    At the twenty heights 14, 15, 21, 22, 25, 26, 30, 31, 32, 33, 37, 38, 40, 41, 43, 44, 47, 48.5, 49, 50:
    **`|Ξ(t)| ≥ 1/(10²¹ + 1)`** (`Cx.xi14_ge`, …, `Cx.xi50_ge`). The margin is a crude lower bound, not the size
    of `Ξ`.
  * **Samples from a Boolean check.** `Cx.swfB` checks the rational conditions of a sample (order, spacing, room
    inside the rectangle); with the signs (`Cx.SgAll`) it gives `Cx.SWf` (`Cx.swf_of_check`,
    `Cx.SSample.ofCheck`). `Ξ` is even, so a list of signed heights can be mirrored (`Cx.symPts`, `Cx.SgAll.sym`).
  * **Height data.** `Cx.hd51 : HData 46`: the rectangle `r₅₁₅ = [−½, 1] × [−103/4, 103/4]` (`w = s/2`), the winding
    count `20` (`Cx.count_515`, W576) and twenty zeros computed by bisection from the ten sign changes
    (`Cx.lzOf`). This is the first concrete instance of `Cx.HData`.
  * **The sample.** `Cx.sample51`: forty signed heights `±14, …, ±50`. Its sign list has `V = 20`
    (`Cx.sample51_V`), equal to the winding count (`Cx.sample51_full`): the deficit is `0`
    (`Cx.sample51_deficit`). The bridge then returns what was known: the listed zeros are on the line
    (`Cx.online51`; here true by construction), they are simple (`Cx.simple51`), and the search of box `46` halts
    (`Cx.halts51`).
  * **A proper sub-sample.** The upper half alone (`Cx.sample51_up`, twenty heights) has `V = 10` and deficit `10`
    (`Cx.sample51_up_V`, `Cx.sample51_up_deficit`): the count registers the ten zeros below the real axis that
    this sub-sample does not see.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSignVar
import TDLean.Constructive.CxStirConst1000

namespace TDLean.Constructive

open Q

open TDLean.PureReal (Sg SV.V)

set_option linter.style.longLine false

-- one kernel check at a time: the memory of the checks is then the memory of the largest one
set_option Elab.async false

namespace Cx

/-! ## Signs of `Ξ` with a margin -/

/-- **`Re E(t) ≥ −n`** from the box of `Re log Γ` and `log π ≤ 4`. -/
theorem phE_re_ge {t : Q} (D : PhaseD) (hD : phOK t D = true) {n : Nat}
    (hq : Q.Le (-(mq n)) (-(mq 1) + (phReBox t D).1)) : R.Le (-R.ofQ (mq n)) (phE (R.ofQ t)).re := by
  have p1 : R.Le (-R.ofQ (mq 1)) (-(wLine (R.ofQ t) * ofR R.lpi)).re := by
    refine R.le_trans ?_ (R.le_of_eqv (RE.eqv [R.lpi, R.ofQ t] (e1 := .neg (.mul (.const (invSucc 3)) (.var 0)))
      (e2 := .neg (.add (.mul (.const (invSucc 3)) (.var 0)) (.neg (.mul (.mul (.const (invSucc 1)) (.var 1)) (.const 0)))))
      fun _ => by qringc))
    refine R.le_trans (R.le_of_eqv ?_) (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) R.lpi_le4))
    exact RE.eqv [] (e1 := .neg (.const (mq 1))) (e2 := .neg (.mul (.const (invSucc 3)) (.const (mq 4))))
      fun _ => by simp only [RE.ev]; decide
  have p2 := (logGam_re_box D hD).1
  show R.Le _ ((-(wLine (R.ofQ t) * ofR R.lpi)).re +
    (phk (wLine (R.ofQ t)) (wLine_hd (R.ofQ t)) 0 + rhoA (wLine_hd (R.ofQ t))).re)
  refine R.le_trans ?_ (R.add_le_add p1 p2)
  exact R.le_trans (R.le_of_eqv (ofQ_neg_eqv _)) (R.le_trans (R.ofQ_le hq) (R.le_of_eqv
    (R.eqv_trans (ofQ_add' _ _) (R.add_respects (R.eqv_symm (ofQ_neg_eqv _)) (R.eqv_refl _)))))

/-- The rational lower bound of the positive factor `p(t)·C·e^{Re E(t)}` of `Cx.xi_phase`. -/
abbrev xiKq (c : Nat) : Q := invSucc 7 * (⟨25064, 10000, by decide⟩ * invSucc c)

/-- **`p(t)·C·e^{Re E(t)} ≥ ⅛·2.5064·1/(c+1)`** when `Re E(t) ≥ −n` and `eⁿ ≤ c + 1`. -/
theorem phK_ge {t : Q} (D : PhaseD) (hD : phOK t D = true) {n c : Nat}
    (hq : Q.Le (-(mq n)) (-(mq 1) + (phReBox t D).1))
    (he : R.Le (R.exp (R.ofQ (mq n))) (R.ofQ (mq (c + 1)))) :
    R.Le (R.ofQ (xiKq c)) (pT (R.ofQ t) * (cStir * R.exp (phE (R.ofQ t)).re)) := by
  have h1 : R.Le (R.ofQ (invSucc c)) (R.exp (phE (R.ofQ t)).re) :=
    R.le_trans (exp_neg_ge_inv he) (R.exp_mono (phE_re_ge D hD hq))
  have hc1 : R.Le (R.ofQ 0) (R.ofQ ⟨25064, 10000, by decide⟩) := R.ofQ_le (by decide)
  have hi : R.Le (R.ofQ 0) (R.ofQ (invSucc c)) := R.ofQ_le (invSucc_nonneg c)
  have h2 : R.Le (R.ofQ ⟨25064, 10000, by decide⟩ * R.ofQ (invSucc c)) (cStir * R.exp (phE (R.ofQ t)).re) :=
    rmul_le2 stir_bracket.1 h1 (R.le_trans hc1 stir_bracket.1) hi
  refine R.le_trans (R.le_of_eqv ?_) (rmul_le2 (pT_ge _) h2 (R.le_trans (R.ofQ_le (invSucc_nonneg 7)) (pT_ge _))
    (R.mul_nonneg hc1 hi))
  exact R.eqv_trans (ofQ_mulE' _ _) (R.mul_respects (R.eqv_refl _) (ofQ_mulE' _ _))

theorem sm_neg_neg (x : R) : R.Eqv x (-(-x)) :=
  RE.eqv [x] (e1 := .var 0) (e2 := .neg (.neg (.var 0))) fun _ => by qringc

/-- `K ≥ κ ≥ 0`, `Y ≥ ε ≥ 0` and `1/(M+1) ≤ κ ε` give `1/(M+1) ≤ K·Y`. -/
theorem sm_prod {K Y : R} {κ ε : Q} {M : Nat} (hK : R.Le (R.ofQ κ) K) (hY : R.Le (R.ofQ ε) Y)
    (hK0 : R.Le (R.ofQ 0) K) (hε : Q.Le 0 ε) (hM : Q.Le (invSucc M) (κ * ε)) : R.Le (R.ofQ (invSucc M)) (K * Y) :=
  R.le_trans (R.ofQ_le hM) (R.le_trans (R.le_of_eqv (ofQ_mulE' _ _)) (rmul_le2 hK hY hK0 (R.ofQ_le hε)))

/-- **`Ξ(t) ≥ 1/(M+1)`** when the interval of `phX` lies below `−ε`. -/
theorem xi_ge_of_boxes {t : Q} {B1 B2 : Q} {m k : Nat} {zb : ZBox}
    (hB : R.Le (R.ofQ B1) (phE (R.ofQ t)).im ∧ R.Le (phE (R.ofQ t)).im (R.ofQ B2)) (hz : InZB (zLine (R.ofQ t)) zb)
    (h : sgOK B1 B2 m k = true) (D : PhaseD) (hD : phOK t D = true) {n c : Nat}
    (hq : Q.Le (-(mq n)) (-(mq 1) + (phReBox t D).1))
    (he : R.Le (R.exp (R.ofQ (mq n))) (R.ofQ (mq (c + 1)))) {ε : Q} (hε : Q.Le 0 ε)
    (hneg : Q.Le (phXBox B1 B2 m k zb).2 (-ε)) {M : Nat} (hM : Q.Le (invSucc M) (xiKq c * ε)) :
    R.Le (R.ofQ (invSucc M)) (RXi (R.ofQ t)) := by
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm (xi_phase _))
  have hX : R.Le (R.ofQ ε) (-phX (R.ofQ t)) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (sm_neg_neg _) (R.neg_respects (ofQ_neg_eqv ε))))
      (R.neg_le_neg (R.le_trans (phX_box hB hz h).2 (R.ofQ_le hneg)))
  refine R.le_trans (sm_prod (phK_ge D hD hq he) hX (phK_nonneg _) hε hM) (R.le_of_eqv ?_)
  exact RE.eqv [pT (R.ofQ t) * (cStir * R.exp (phE (R.ofQ t)).re), phX (R.ofQ t)]
    (e1 := .mul (.var 0) (.neg (.var 1))) (e2 := .mul (.neg (.var 0)) (.var 1)) fun v => by qrh2

/-- **`Ξ(t) ≤ −1/(M+1)`** when the interval of `phX` lies above `ε`. -/
theorem xi_le_of_boxes {t : Q} {B1 B2 : Q} {m k : Nat} {zb : ZBox}
    (hB : R.Le (R.ofQ B1) (phE (R.ofQ t)).im ∧ R.Le (phE (R.ofQ t)).im (R.ofQ B2)) (hz : InZB (zLine (R.ofQ t)) zb)
    (h : sgOK B1 B2 m k = true) (D : PhaseD) (hD : phOK t D = true) {n c : Nat}
    (hq : Q.Le (-(mq n)) (-(mq 1) + (phReBox t D).1))
    (he : R.Le (R.exp (R.ofQ (mq n))) (R.ofQ (mq (c + 1)))) {ε : Q} (hε : Q.Le 0 ε)
    (hpos : Q.Le ε (phXBox B1 B2 m k zb).1) {M : Nat} (hM : Q.Le (invSucc M) (xiKq c * ε)) :
    R.Le (RXi (R.ofQ t)) (R.ofQ (-invSucc M)) := by
  refine R.le_of_eqv_of_le (xi_phase _) ?_
  have hX : R.Le (R.ofQ ε) (phX (R.ofQ t)) := R.le_trans (R.ofQ_le hpos) (phX_box hB hz h).1
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.neg_le_neg (sm_prod (phK_ge D hD hq he) hX (phK_nonneg _) hε hM))
    (R.le_of_eqv (ofQ_neg_eqv _)))
  exact RE.eqv [pT (R.ofQ t) * (cStir * R.exp (phE (R.ofQ t)).re), phX (R.ofQ t)]
    (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qrh2

/-! ## Samples from a Boolean check -/

/-- The sign conditions of a list of signed heights. -/
def SgAll (m : Nat) : List (Q × Sg) → Prop
  | [] => True
  | p :: l => SgAt m p.1 p.2 ∧ SgAll m l

/-- The rational conditions of `Cx.SOk`, as a Boolean. -/
def sokB (r : Rct) (g T μ : Nat) : Q → List (Q × Sg) → Bool
  | _, [] => true
  | u, p :: l => decide (Q.Le u p.1) && decide (Q.Le (Q.abs p.1) (mq T)) &&
      decide (Q.Le (r.y1 + invSucc μ) (p.1 * invSucc 1)) && decide (Q.Le (p.1 * invSucc 1 + invSucc μ) r.y2) &&
      sokB r g T μ (p.1 + invSucc g) l

/-- The rational conditions of `Cx.SWf`, as a Boolean. -/
def swfB (r : Rct) (g T μ : Nat) : List (Q × Sg) → Bool
  | [] => true
  | p :: l => sokB r g T μ p.1 (p :: l)

theorem sok_of_check {r : Rct} {m g T μ : Nat} : ∀ (l : List (Q × Sg)) (u : Q), sokB r g T μ u l = true →
    SgAll m l → SOk r m g T μ u l
  | [], _, _, _ => True.intro
  | p :: l, u, h, hs => by
    simp only [sokB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨h1, ⟨h2, h3, h4, hs.1⟩, sok_of_check l _ h5 hs.2⟩

theorem swf_of_check {r : Rct} {m g T μ : Nat} : ∀ (l : List (Q × Sg)), swfB r g T μ l = true →
    SgAll m l → SWf r m g T μ l
  | [], _, _ => True.intro
  | p :: l, h, hs => sok_of_check (p :: l) p.1 h hs

/-- **A sample from a Boolean check of the rational conditions and the list of signs.** -/
def SSample.ofCheck (r : Rct) (pts : List (Q × Sg)) (m g T μ : Nat) (hc : swfB r g T μ pts = true)
    (hs : SgAll m pts) : SSample r := ⟨pts, m, g, T, μ, swf_of_check pts hc hs⟩

/-- `Ξ` is even: a sign at `t` is a sign at `−t`. -/
theorem SgAt.neg {m : Nat} {t : Q} : ∀ {s : Sg}, SgAt m t s → SgAt m (-t) s
  | .neg, h => R.le_of_eqv_of_le (R.eqv_trans (RXi_respects (R.eqv_symm (ofQ_neg_eqv t))) (RXi_even _)) h
  | .zero, _ => True.intro
  | .pos, h => R.le_of_le_of_eqv h (R.eqv_symm (R.eqv_trans (RXi_respects (R.eqv_symm (ofQ_neg_eqv t))) (RXi_even _)))

/-- The mirror images of `l`, in reverse order, in front of `acc`. -/
def mirAcc : List (Q × Sg) → List (Q × Sg) → List (Q × Sg)
  | [], acc => acc
  | p :: l, acc => mirAcc l ((-p.1, p.2) :: acc)

/-- **The symmetric list** `−tₖ, …, −t₁, t₁, …, tₖ`. -/
def symPts (l : List (Q × Sg)) : List (Q × Sg) := mirAcc l l

theorem SgAll.mir {m : Nat} : ∀ (l acc : List (Q × Sg)), SgAll m l → SgAll m acc → SgAll m (mirAcc l acc)
  | [], _, _, ha => ha
  | p :: l, acc, hl, ha => SgAll.mir l ((-p.1, p.2) :: acc) hl.2 ⟨SgAt.neg hl.1, ha⟩

theorem SgAll.sym {m : Nat} {l : List (Q × Sg)} (h : SgAll m l) : SgAll m (symPts l) := SgAll.mir l l h h

theorem mirAcc_sub : ∀ (l acc : List (Q × Sg)), acc.Sublist (mirAcc l acc)
  | [], acc => List.Sublist.refl acc
  | _ :: l, acc => List.Sublist.trans (List.Sublist.cons _ (List.Sublist.refl acc)) (mirAcc_sub l _)

theorem symPts_sub (l : List (Q × Sg)) : l.Sublist (symPts l) := mirAcc_sub l l

/-! ## The margin at the twenty certified heights -/

/-- `e⁴² ≤ 2·10¹⁸`. -/
abbrev c42 : Nat := 1999999999999999999

set_option maxRecDepth 100000 in
theorem exp42_le : R.Le (R.exp (R.ofQ (mq 42))) (R.ofQ (mq (c42 + 1))) :=
  R.le_trans (R.exp_ofQ_le _ (K := 130) (by decide)) (R.ofQ_le (by decide +kernel))

/-- The margin index: `|Ξ(t)| ≥ 1/(10²¹ + 1)` at the certified heights. -/
abbrev mXi : Nat := 1000000000000000000000

/-- `|phX| ≥ 1/100` at the certified heights. -/
abbrev eps51 : Q := ⟨1, 100, by decide⟩

theorem mXi_ok : Q.Le (invSucc mXi) (xiKq c42 * eps51) := by decide +kernel

theorem ph14_phok : phOK t14p ph14 = true := by
  have h := ph14_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

set_option maxRecDepth 100000 in
/-- **`Ξ(14) ≥ 1/(10²¹ + 1)`.** -/
theorem xi14_ge : R.Le (R.ofQ (invSucc mXi)) (RXi (R.ofQ t14)) :=
  xi_ge_of_boxes (m := 1) (k := 0) phase_half14 zline14_box (by decide +kernel) ph14 ph14_phok (n := 42)
    (by decide +kernel) exp42_le (ε := eps51) (by decide) (by decide +kernel) mXi_ok

theorem ph15_phok : phOK t15p ph15 = true := by
  have h := ph15_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

set_option maxRecDepth 100000 in
/-- **`Ξ(15) ≤ −1/(10²¹ + 1)`.** -/
theorem xi15_le : R.Le (RXi (R.ofQ t15)) (R.ofQ (-invSucc mXi)) :=
  xi_le_of_boxes (m := 1) (k := 0) phase_half15 zline15_box (by decide +kernel) ph15 ph15_phok (n := 42)
    (by decide +kernel) exp42_le (ε := eps51) (by decide) (by decide +kernel) mXi_ok

theorem ph21_phok : phOK t21p ph21 = true := by
  have h := ph21_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

set_option maxRecDepth 100000 in
/-- **`Ξ(21) ≤ −1/(10²¹ + 1)`.** -/
theorem xi21_le : R.Le (RXi (R.ofQ t21)) (R.ofQ (-invSucc mXi)) :=
  xi_le_of_boxes (m := 0) (k := 0) phase_half21 zline21_box (by decide +kernel) ph21 ph21_phok (n := 42)
    (by decide +kernel) exp42_le (ε := eps51) (by decide) (by decide +kernel) mXi_ok

theorem ph22_phok : phOK t22p ph22 = true := by
  have h := ph22_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

set_option maxRecDepth 100000 in
/-- **`Ξ(22) ≥ 1/(10²¹ + 1)`.** -/
theorem xi22_ge : R.Le (R.ofQ (invSucc mXi)) (RXi (R.ofQ t22)) :=
  xi_ge_of_boxes (m := 0) (k := 0) phase_half22 zline22_box (by decide +kernel) ph22 ph22_phok (n := 42)
    (by decide +kernel) exp42_le (ε := eps51) (by decide) (by decide +kernel) mXi_ok

theorem ph25_phok : phOK t25p ph25 = true := by
  have h := ph25_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

set_option maxRecDepth 100000 in
/-- **`Ξ(25) ≥ 1/(10²¹ + 1)`.** -/
theorem xi25_ge : R.Le (R.ofQ (invSucc mXi)) (RXi (R.ofQ t25)) :=
  xi_ge_of_boxes (m := 0) (k := 0) phase_half25 zline25_box (by decide +kernel) ph25 ph25_phok (n := 42)
    (by decide +kernel) exp42_le (ε := eps51) (by decide) (by decide +kernel) mXi_ok

theorem ph26_phok : phOK t26p ph26 = true := by
  have h := ph26_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

set_option maxRecDepth 100000 in
/-- **`Ξ(26) ≤ −1/(10²¹ + 1)`.** -/
theorem xi26_le : R.Le (RXi (R.ofQ t26)) (R.ofQ (-invSucc mXi)) :=
  xi_le_of_boxes (m := 0) (k := 0) phase_half26 zline26_box (by decide +kernel) ph26 ph26_phok (n := 42)
    (by decide +kernel) exp42_le (ε := eps51) (by decide) (by decide +kernel) mXi_ok

theorem ph30_phok : phOK t30p ph30 = true := by
  have h := ph30_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

set_option maxRecDepth 100000 in
/-- **`Ξ(30) ≤ −1/(10²¹ + 1)`.** -/
theorem xi30_le : R.Le (RXi (R.ofQ t30)) (R.ofQ (-invSucc mXi)) :=
  xi_le_of_boxes (m := 0) (k := 1) phase_half30 zline30_box (by decide +kernel) ph30 ph30_phok (n := 42)
    (by decide +kernel) exp42_le (ε := eps51) (by decide) (by decide +kernel) mXi_ok

theorem ph31_phok : phOK t31p ph31 = true := by
  have h := ph31_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

set_option maxRecDepth 100000 in
/-- **`Ξ(31) ≥ 1/(10²¹ + 1)`.** -/
theorem xi31_ge : R.Le (R.ofQ (invSucc mXi)) (RXi (R.ofQ t31)) :=
  xi_ge_of_boxes (m := 0) (k := 1) phase_half31 zline31_box (by decide +kernel) ph31 ph31_phok (n := 42)
    (by decide +kernel) exp42_le (ε := eps51) (by decide) (by decide +kernel) mXi_ok

theorem ph32_phok : phOK t32p ph32 = true := by
  have h := ph32_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

set_option maxRecDepth 100000 in
/-- **`Ξ(32) ≥ 1/(10²¹ + 1)`.** -/
theorem xi32_ge : R.Le (R.ofQ (invSucc mXi)) (RXi (R.ofQ t32)) :=
  xi_ge_of_boxes (m := 0) (k := 1) phase_half32 zline32_box (by decide +kernel) ph32 ph32_phok (n := 42)
    (by decide +kernel) exp42_le (ε := eps51) (by decide) (by decide +kernel) mXi_ok

theorem ph33_phok : phOK t33p ph33 = true := by
  have h := ph33_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

set_option maxRecDepth 100000 in
/-- **`Ξ(33) ≤ −1/(10²¹ + 1)`.** -/
theorem xi33_le : R.Le (RXi (R.ofQ t33)) (R.ofQ (-invSucc mXi)) :=
  xi_le_of_boxes (m := 0) (k := 1) phase_half33 zline33_box (by decide +kernel) ph33 ph33_phok (n := 42)
    (by decide +kernel) exp42_le (ε := eps51) (by decide) (by decide +kernel) mXi_ok

theorem ph37_phok : phOK t37p ph37 = true := by
  have h := ph37_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

set_option maxRecDepth 100000 in
/-- **`Ξ(37) ≤ −1/(10²¹ + 1)`.** -/
theorem xi37_le : R.Le (RXi (R.ofQ t37)) (R.ofQ (-invSucc mXi)) :=
  xi_le_of_boxes (m := 0) (k := 2) phase_half37 zline37_box (by decide +kernel) ph37 ph37_phok (n := 42)
    (by decide +kernel) exp42_le (ε := eps51) (by decide) (by decide +kernel) mXi_ok

theorem ph38_phok : phOK t38p ph38 = true := by
  have h := ph38_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

set_option maxRecDepth 100000 in
/-- **`Ξ(38) ≥ 1/(10²¹ + 1)`.** -/
theorem xi38_ge : R.Le (R.ofQ (invSucc mXi)) (RXi (R.ofQ t38)) :=
  xi_ge_of_boxes (m := 0) (k := 2) phase_half38 zline38_box (by decide +kernel) ph38 ph38_phok (n := 42)
    (by decide +kernel) exp42_le (ε := eps51) (by decide) (by decide +kernel) mXi_ok

theorem ph40_phok : phOK t40p ph40 = true := by
  have h := ph40_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

set_option maxRecDepth 100000 in
/-- **`Ξ(40) ≥ 1/(10²¹ + 1)`.** -/
theorem xi40_ge : R.Le (R.ofQ (invSucc mXi)) (RXi (R.ofQ t40)) :=
  xi_ge_of_boxes (m := 0) (k := 2) phase_half40 zline40_box (by decide +kernel) ph40 ph40_phok (n := 42)
    (by decide +kernel) exp42_le (ε := eps51) (by decide) (by decide +kernel) mXi_ok

theorem ph41_phok : phOK t41p ph41 = true := by
  have h := ph41_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

set_option maxRecDepth 100000 in
/-- **`Ξ(41) ≤ −1/(10²¹ + 1)`.** -/
theorem xi41_le : R.Le (RXi (R.ofQ t41)) (R.ofQ (-invSucc mXi)) :=
  xi_le_of_boxes (m := 0) (k := 2) phase_half41 zline41_box (by decide +kernel) ph41 ph41_phok (n := 42)
    (by decide +kernel) exp42_le (ε := eps51) (by decide) (by decide +kernel) mXi_ok

theorem ph43_phok : phOK t43p ph43 = true := by
  have h := ph43_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

set_option maxRecDepth 100000 in
/-- **`Ξ(43) ≤ −1/(10²¹ + 1)`.** -/
theorem xi43_le : R.Le (RXi (R.ofQ t43)) (R.ofQ (-invSucc mXi)) :=
  xi_le_of_boxes (m := 0) (k := 3) phase_half43 zline43_box (by decide +kernel) ph43 ph43_phok (n := 42)
    (by decide +kernel) exp42_le (ε := eps51) (by decide) (by decide +kernel) mXi_ok

theorem ph44_phok : phOK t44p ph44 = true := by
  have h := ph44_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

set_option maxRecDepth 100000 in
/-- **`Ξ(44) ≥ 1/(10²¹ + 1)`.** -/
theorem xi44_ge : R.Le (R.ofQ (invSucc mXi)) (RXi (R.ofQ t44)) :=
  xi_ge_of_boxes (m := 0) (k := 3) phase_half44 zline44_box (by decide +kernel) ph44 ph44_phok (n := 42)
    (by decide +kernel) exp42_le (ε := eps51) (by decide) (by decide +kernel) mXi_ok

theorem ph47_phok : phOK t47p ph47 = true := by
  have h := ph47_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

set_option maxRecDepth 100000 in
/-- **`Ξ(47) ≥ 1/(10²¹ + 1)`.** -/
theorem xi47_ge : R.Le (R.ofQ (invSucc mXi)) (RXi (R.ofQ t47)) :=
  xi_ge_of_boxes (m := 0) (k := 3) phase_half47 zline47_box (by decide +kernel) ph47 ph47_phok (n := 42)
    (by decide +kernel) exp42_le (ε := eps51) (by decide) (by decide +kernel) mXi_ok

theorem ph485_phok : phOK t485p ph485 = true := by
  have h := ph485_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

set_option maxRecDepth 100000 in
/-- **`Ξ(48.5) ≤ −1/(10²¹ + 1)`.** -/
theorem xi485_le : R.Le (RXi (R.ofQ t485)) (R.ofQ (-invSucc mXi)) :=
  xi_le_of_boxes (m := 0) (k := 3) phase_half485 zline485_box (by decide +kernel) ph485 ph485_phok (n := 42)
    (by decide +kernel) exp42_le (ε := eps51) (by decide) (by decide +kernel) mXi_ok

theorem ph49_phok : phOK t49p ph49 = true := by
  have h := ph49_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

set_option maxRecDepth 100000 in
/-- **`Ξ(49) ≤ −1/(10²¹ + 1)`.** -/
theorem xi49_le : R.Le (RXi (R.ofQ t49)) (R.ofQ (-invSucc mXi)) :=
  xi_le_of_boxes (m := 0) (k := 4) phase_half49 zline49_box (by decide +kernel) ph49 ph49_phok (n := 42)
    (by decide +kernel) exp42_le (ε := eps51) (by decide) (by decide +kernel) mXi_ok

theorem ph50_phok : phOK t50p ph50 = true := by
  have h := ph50_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

set_option maxRecDepth 100000 in
/-- **`Ξ(50) ≥ 1/(10²¹ + 1)`.** -/
theorem xi50_ge : R.Le (R.ofQ (invSucc mXi)) (RXi (R.ofQ t50)) :=
  xi_ge_of_boxes (m := 0) (k := 4) phase_half50 zline50_box (by decide +kernel) ph50 ph50_phok (n := 42)
    (by decide +kernel) exp42_le (ε := eps51) (by decide) (by decide +kernel) mXi_ok

/-! ## The sample -/

/-- The twenty certified heights with their signs. -/
def pts51 : List (Q × Sg) :=
  [(t14, .pos), (t15, .neg), (t21, .neg), (t22, .pos), (t25, .pos), (t26, .neg), (t30, .neg), (t31, .pos), (t32, .pos), (t33, .neg), (t37, .neg), (t38, .pos), (t40, .pos), (t41, .neg), (t43, .neg), (t44, .pos), (t47, .pos), (t485, .neg), (t49, .neg), (t50, .pos)]

/-- The certified signs, with margin `1/(10²¹ + 1)`. -/
theorem sg51 : SgAll mXi pts51 :=
  ⟨xi14_ge, xi15_le, xi21_le, xi22_ge, xi25_ge, xi26_le, xi30_le, xi31_ge, xi32_ge, xi33_le, xi37_le, xi38_ge, xi40_ge, xi41_le, xi43_le, xi44_ge, xi47_ge, xi485_le, xi49_le, xi50_ge, True.intro⟩

/-! ## Height data for the rectangle `r₅₁₅` -/

/-- **A zero on the line from a sign change**, computed by bisection (`Cx.sgnZero`). -/
def lzOf (dn : Bool) (a b : Q) (hab : Q.Lt 0 (b + -a)) (h : SgnChg dn a b) : LZ a b :=
  ⟨sgnZero dn a b hab h, (sgnZero_spec dn a b hab h).2.1, (sgnZero_spec dn a b hab h).2.2,
    zeta_of_xi (sgnZero_spec dn a b hab h).1⟩

def lz51_1 : LZ t14 t15 := lzOf true t14 t15 (by decide) ⟨xi14_nonneg, xi15_nonpos⟩
def lz51_2 : LZ t21 t22 := lzOf false t21 t22 (by decide) ⟨xi21_nonpos, xi22_nonneg⟩
def lz51_3 : LZ t25 t26 := lzOf true t25 t26 (by decide) ⟨xi25_nonneg, xi26_nonpos⟩
def lz51_4 : LZ t30 t31 := lzOf false t30 t31 (by decide) ⟨xi30_nonpos, xi31_nonneg⟩
def lz51_5 : LZ t32 t33 := lzOf true t32 t33 (by decide) ⟨xi32_nonneg, xi33_nonpos⟩
def lz51_6 : LZ t37 t38 := lzOf false t37 t38 (by decide) ⟨xi37_nonpos, xi38_nonneg⟩
def lz51_7 : LZ t40 t41 := lzOf true t40 t41 (by decide) ⟨xi40_nonneg, xi41_nonpos⟩
def lz51_8 : LZ t43 t44 := lzOf false t43 t44 (by decide) ⟨xi43_nonpos, xi44_nonneg⟩
def lz51_9 : LZ t47 t485 := lzOf true t47 t485 (by decide) ⟨xi47_nonneg, xi485_nonpos⟩
def lz51_10 : LZ t49 t50 := lzOf false t49 t50 (by decide) ⟨xi49_nonpos, xi50_nonneg⟩

/-- **Height data for box `46`**: the rectangle `r₅₁₅`, the winding count `20` of W576 and the twenty zeros of
the ten sign changes and their conjugates. -/
def hd51 : HData 46 where
  r := r515
  M := 26
  hM := r515_bd
  hM1 := by decide
  x0 := invSucc 3
  y0 := 0
  K := 105
  hin := hin515
  B0 := 1
  hx0 := by decide
  hy0 := by decide
  A := 3
  N := 20
  zs := zs20 lz51_1 lz51_2 lz51_3 lz51_4 lz51_5 lz51_6 lz51_7 lz51_8 lz51_9 lz51_10
  h0s := h0s20 lz51_1 lz51_2 lz51_3 lz51_4 lz51_5 lz51_6 lz51_7 lz51_8 lz51_9 lz51_10
  hap := hap20 lz51_1 lz51_2 lz51_3 lz51_4 lz51_5 lz51_6 lz51_7 lz51_8 lz51_9 lz51_10
  c := 2048 * (GLA (26 + 26) + 1)
  hlow := low515
  hcount := count_515
  D := 53
  hD1 := by decide
  hW := by decide
  T := 25
  hx1 := by decide
  hx2 := by decide
  hy1 := by decide
  hy2 := by decide
  hST := by decide

/-- **The sample**: forty signed heights `±14, …, ±50` of `Ξ`, spacing `≥ 1/2`, margin `1/(10²¹ + 1)`. -/
def sample51 : SSample hd51.r :=
  SSample.ofCheck r515 (symPts pts51) mXi 1 50 1 (by decide +kernel) sg51.sym

/-- The sample has forty points. -/
theorem sample51_len : sample51.pts.length = 40 := by decide +kernel

/-- **The sample has twenty sign changes.** -/
theorem sample51_V : SV.V sample51.signs = 20 := by decide +kernel

/-- **`V = N`**: the sign changes of the sample account for the winding count of `ξ` on `r₅₁₅`. -/
theorem sample51_full : SV.V sample51.signs = hd51.N := sample51_V

/-- **The deficit of the sample is `0`.** -/
theorem sample51_deficit : sample51.deficit hd51 = 0 := by
  have h := sample51.deficit_add hd51
  rw [sample51_full] at h
  exact Nat.add_left_cancel (m := 0) h

/-- The listed zeros of `hd51` are on the line (they are so by construction; here through the bridge). -/
theorem online51 : OnLine hd51 := sample51.online hd51 sample51_full

/-- **The search of box `46` halts.** -/
theorem halts51 : ∃ k, rhTest 46 k = true := sample51.halts hd51 sample51_full

/-- **The zeros found by the sample are simple**: `Ξ'` is bounded away from `0` at each of them. -/
theorem simple51 : ∀ j (hj : j < SV.V sample51.signs),
    ∃ q : Q, Q.Lt 0 q ∧ R.Le (R.ofQ q) (norm (Xid (wLine (sample51.slist.s j hj).γ))) :=
  sample51.simple hd51 sample51_full

/-- **A proper sub-sample**: the twenty heights above the real axis. -/
def sample51_up : SSample hd51.r := sample51.sub pts51 (symPts_sub pts51)

/-- The upper half has ten sign changes. -/
theorem sample51_up_V : SV.V sample51_up.signs = 10 := by decide +kernel

/-- **The upper half has deficit `10`**: the ten zeros below the real axis are not seen by it. -/
theorem sample51_up_deficit : sample51_up.deficit hd51 = 10 := by
  have h := sample51_up.deficit_add hd51
  rw [sample51_up_V] at h
  exact Nat.add_left_cancel (m := 10) h

end Cx

end TDLean.Constructive
