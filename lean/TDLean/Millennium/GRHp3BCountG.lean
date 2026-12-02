/-
  TDLean.Millennium.GRHp3BCountG -- **GRH for `E_3 : y² = x³ − 9x` up to height 7.3: every zero of `Λ(E_3, w)` with
  `1/4 ≤ Re w ≤ 7/4`, `|Im w| ≤ 73/10` lies on the line `Re w = 1`, and there are exactly ten** (choice-free).

  The count data `cdB` of `GRHp3BTilesG` (winding number `10` on `[1/4, 7/4] × [−73/10, 73/10]`) and a sign sample of
  `Λ_3(1 + it/2)` at `t = 0, ±4.4, ±7.4, ±10.2, ±12.6, ±14.4` (the certified values `lam3V0` … `lam3V5` of
  `GRHp3CertG`, `Λ_3(1 − ib) = Λ_3(1 + ib)`), with signs `−, +, −, +, −, +, −, +, −, +, −`: ten sign changes. Ten
  equals the count, so by `Cx.LSample.full_listed` (W783):
  * **`E3_all_listedG`**: every zero is `1 + iγ/2` with `Λ_3(1 + iγ/2) = 0`;
  * **`E3_grh_uptoG`**: every zero of `Λ(E_3, w)` with `1/4 ≤ Re w ≤ 7/4`, `|Im w| ≤ 73/10` has `Re w = 1`
    (the five zeros near heights `1.62, 3.26, 4.70, 6.00, 6.63` and their conjugates; `Λ(E_3, w) = 0` in the
    critical strip `1/2 < Re w < 3/2` exactly where `L(E_3, w) = 0`);
  * **`E3_all_simpleG`**: all are simple, with one positive lower bound for `|Λ'|`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.GRHp3BTilesG
import TDLean.Millennium.GRHp3CertG

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.PureReal (Sg SV.V SV.cnt)

set_option linter.style.longLine false

/-- `F(1/4 + i(b + b)/2) = Λ_3(1 + ib)`. -/
theorem RF3_eqv (b : Q) : R.Eqv (RF3 (R.ofQ (b + b))) (LamP 3 1 (cP 3) c3S (wPG (R.ofQ b))).re := by
  have hq : Q.Eqv (invSucc 1 * (b + b)) b := by
    unfold Q.Eqv invSucc; simp only [mul_num, mul_den, add_num, add_den]; push_cast; ring
  have hi : R.Eqv (R.ofQ (invSucc 1) * R.ofQ (b + b)) (R.ofQ b) :=
    R.eqv_trans (RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const (b + b))) (e2 := .const (invSucc 1 * (b + b)))
      fun _ => Q.eqv_refl _) (R.ofQ_eqv hq)
  have hw : Eqv (wPG (R.ofQ (invSucc 1) * R.ofQ (b + b))) (wPG (R.ofQ b)) := ⟨R.eqv_refl _, hi⟩
  have h1 : Eqv (FG (wLine (R.ofQ (b + b)))) (LamP 3 1 (cP 3) c3S (wPG (R.ofQ (invSucc 1) * R.ofQ (b + b)))) :=
    FG_line _
  exact R.eqv_trans h1.1 (LamP3_resp hw).1

/-- **`Λ_3(1 − it/2) = Λ_3(1 + it/2)`.** -/
theorem RF3_neg (t : R) : R.Eqv (RF3 (-t)) (RF3 t) := by
  have e : Eqv (wLine (-t)) (conj (wLine t)) :=
    ⟨R.eqv_refl _, RE.eqv [t] (e1 := .mul (.const (invSucc 1)) (.neg (.var 0)))
      (e2 := .neg (.mul (.const (invSucc 1)) (.var 0))) fun v => by qrcG⟩
  exact R.eqv_trans (FG_resp e).1 (FG_cj (wLine t)).1

theorem RF3_negQ (x : Q) : R.Eqv (RF3 (R.ofQ (-x))) (RF3 (R.ofQ x)) := by
  have e : Eqv (wLine (R.ofQ (-x))) (wLine (-R.ofQ x)) :=
    ⟨R.eqv_refl _, RE.eqv [] (e1 := .mul (.const (invSucc 1)) (.const (-x)))
      (e2 := .mul (.const (invSucc 1)) (.neg (.const x))) fun v => by qrcG⟩
  exact R.eqv_trans (FG_resp e).1 (RF3_neg _)

/-- The precision of the signs: `1/2001`. -/
abbrev mB : Nat := 2000

theorem fposB {x lo : Q} (hlo : R.Le (R.ofQ lo) (LamP 3 1 (cP 3) c3S (wPG (R.ofQ x))).re)
    (h : Q.Le (invSucc mB) lo) : FSg RF3 mB (x + x) .pos :=
  R.le_trans (R.ofQ_le h) (R.le_of_le_of_eqv hlo (R.eqv_symm (RF3_eqv x)))

theorem fnegB {x hi : Q} (hhi : R.Le (LamP 3 1 (cP 3) c3S (wPG (R.ofQ x))).re (R.ofQ hi))
    (h : Q.Le hi (-invSucc mB)) : FSg RF3 mB (x + x) .neg :=
  R.le_trans (R.le_of_eqv_of_le (RF3_eqv x) hhi) (R.ofQ_le h)

theorem fposB' {x lo : Q} (hlo : R.Le (R.ofQ lo) (LamP 3 1 (cP 3) c3S (wPG (R.ofQ x))).re)
    (h : Q.Le (invSucc mB) lo) : FSg RF3 mB (-(x + x)) .pos :=
  R.le_trans (R.ofQ_le h) (R.le_of_le_of_eqv hlo (R.eqv_trans (R.eqv_symm (RF3_eqv x)) (R.eqv_symm (RF3_negQ _))))

theorem fnegB' {x hi : Q} (hhi : R.Le (LamP 3 1 (cP 3) c3S (wPG (R.ofQ x))).re (R.ofQ hi))
    (h : Q.Le hi (-invSucc mB)) : FSg RF3 mB (-(x + x)) .neg :=
  R.le_trans (R.le_of_eqv_of_le (R.eqv_trans (RF3_negQ _) (RF3_eqv x)) hhi) (R.ofQ_le h)

/-- The eleven sample points `t = ±2b`, `b = gb0 … gb5`. -/
def ptsB : List (Q × Sg) := [(-(gb5 + gb5), .neg), (-(gb4 + gb4), .pos), (-(gb3 + gb3), .neg), (-(gb2 + gb2), .pos), (-(gb1 + gb1), .neg), (gb0 + gb0, .pos), (gb1 + gb1, .neg), (gb2 + gb2, .pos), (gb3 + gb3, .neg), (gb4 + gb4, .pos), (gb5 + gb5, .neg)]

set_option maxRecDepth 20000 in
theorem ptsB_ok : LWf RF3 rB mB 0 15 9 ptsB :=
  ⟨Q.le_refl _, ⟨by decide, by decide, by decide, fnegB' (lam3V5).2 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fposB' (lam3V4).1 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fnegB' (lam3V3).2 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fposB' (lam3V2).1 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fnegB' (lam3V1).2 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fposB (lam3V0).1 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fnegB (lam3V1).2 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fposB (lam3V2).1 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fnegB (lam3V3).2 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fposB (lam3V4).1 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fnegB (lam3V5).2 (by decide +kernel)⟩,
   True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **The sign sample of `Λ_3(1 + it/2)` on `[−14.4, 14.4]`.** -/
def sampB : LSample RF3 rB where
  pts := ptsB
  m := mB
  g := 0
  T := 15
  μ := 9
  hok := ptsB_ok

/-- **Ten sign changes: as many as zeros.** -/
theorem sampB_V : SV.V sampB.signs = cdB.N := by decide

/-- **A starting datum**: `Λ_3(1) ≥ 1`. -/
def stB : LStart RF3 where
  p := 0
  K := 0
  hK := R.le_trans (R.ofQ_le (by unfold Ev3G Etr3G U27 sV qS; decide +kernel))
    (R.le_trans (R.le_of_le_of_eqv (lam3V0).1 (R.eqv_symm (RF3_eqv gb0))) (R.le_abs_self' _))

/-! ## All the zeros -/

/-- **Every zero of `F(z) = Λ_3(3/4 + z)` in `rB` is `1/4 + iγ/2` with `Λ_3(1 + iγ/2) = 0`.** -/
theorem E3_all_listedG {z : Cx} (hz : rB.In z) (h0 : Eqv (FG z) (ofR (R.ofQ 0))) :
    ∃ γ : R, R.Eqv (RF3 γ) (R.ofQ 0) ∧ Eqv z (wLine γ) :=
  LSample.full_listed F3Line stB cdB sampB sampB_V hz h0

theorem FG_onlineB {z : Cx} (hz : rB.In z) (h0 : Eqv (FG z) (ofR (R.ofQ 0))) : R.Eqv z.re (R.ofQ (invSucc 3)) :=
  LSample.full_online F3Line stB cdB sampB sampB_V hz h0

/-- **All these zeros are simple**, with one positive lower bound for `|F'|`. -/
theorem E3_all_simpleG :
    ∃ q : Q, Q.Lt 0 q ∧ ∀ z, rB.In z → Eqv (FG z) (ofR (R.ofQ 0)) → R.Le (R.ofQ q) (norm (FG' z)) :=
  LSample.full_simple F3Line stB cdB sampB sampB_V

/-- **GRH for `E_3 : y² = x³ − 9x` up to height 7.3**: every zero of `Λ(E_3, w)` with `1/4 ≤ Re w ≤ 7/4` and
  `|Im w| ≤ 73/10` has `Re w = 1`. `Λ(E_3, ·)` is the completed `L`-function of `L_Wp_cf` (`w = s`, functional
  equation `w ↦ 2 − w`); the rectangle contains the critical strip `1/2 < Re w < 3/2` up to height `7.3`, the real
  segment included. With `E3_zeros_lineG` (seven zeros on the line up to height 9.3), the zeros up to height 7.3
  are the five on the line near `1.62, 3.26, 4.70, 6.00, 6.63` and their conjugates. -/
theorem E3_grh_uptoG {w : Cx} (h1 : R.Le (R.ofQ ⟨1, 4, by decide⟩) w.re) (h2 : R.Le w.re (R.ofQ ⟨7, 4, by decide⟩))
    (h3 : R.Le (R.ofQ (-⟨73, 10, by decide⟩)) w.im) (h4 : R.Le w.im (R.ofQ ⟨73, 10, by decide⟩))
    (h0 : Eqv (LamP 3 (rootNP 3) (cP 3) (cP_bd (by decide)) w) (ofR (R.ofQ 0))) : R.Eqv w.re (R.ofQ 1) := by
  have hr : rootNP 3 = 1 := by decide
  rw [hr] at h0
  have e : Eqv (z34 + ofR (R.ofQ (mq 1)) * (w + -z34)) w :=
    ⟨RE.eqv [w.re, w.im] (e1 := .add (.const ⟨3, 4, by decide⟩) (.add (.mul (.const (mq 1))
        (.add (.var 0) (.neg (.const ⟨3, 4, by decide⟩)))) (.neg (.mul (.const 0) (.add (.var 1) (.neg (.const 0)))))))
        (e2 := .var 0) fun v => by qrcG,
      RE.eqv [w.re, w.im] (e1 := .add (.const 0) (.add (.mul (.const (mq 1)) (.add (.var 1) (.neg (.const 0))))
        (.mul (.const 0) (.add (.var 0) (.neg (.const ⟨3, 4, by decide⟩)))))) (e2 := .var 1) fun v => by qrcG⟩
  have hz : rB.In (w + -z34) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show R.Le (R.ofQ ⟨-1, 2, by decide⟩) (w.re + -R.ofQ ⟨3, 4, by decide⟩)
      exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ⟨-1, 2, by decide⟩)
        (e2 := .add (.const ⟨1, 4, by decide⟩) (.neg (.const ⟨3, 4, by decide⟩))) fun v => by qrcG))
        (R.add_le_add h1 (R.le_refl _))
    · show R.Le (w.re + -R.ofQ ⟨3, 4, by decide⟩) (R.ofQ ⟨1, 1, by decide⟩)
      exact R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const ⟨7, 4, by decide⟩) (.neg (.const ⟨3, 4, by decide⟩))) (e2 := .const ⟨1, 1, by decide⟩)
        fun v => by qrcG))
    · show R.Le (R.ofQ (-⟨73, 10, by decide⟩)) (w.im + -R.ofQ 0)
      exact R.le_trans h3 (R.le_of_eqv (RE.eqv [w.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0)))
        fun v => by qrcG))
    · show R.Le (w.im + -R.ofQ 0) (R.ofQ ⟨73, 10, by decide⟩)
      exact R.le_trans (R.le_of_eqv (RE.eqv [w.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
        fun v => by qrcG)) h4
  have hre := FG_onlineB hz (eqv_trans (LamP3_resp e) h0)
  show R.Eqv w.re (R.ofQ 1)
  refine R.eqv_trans (RE.eqv [w.re] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.const ⟨3, 4, by decide⟩)))
    (.const ⟨3, 4, by decide⟩)) fun v => by qrcG) (R.eqv_trans (R.add_respects hre (R.eqv_refl _)) ?_)
  exact RE.eqv [] (e1 := .add (.const (invSucc 3)) (.const ⟨3, 4, by decide⟩)) (e2 := .const 1) fun v => by qrcG

end TDLean.Millennium.BSD.MCx
