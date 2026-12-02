/-
  TDLean.Millennium.GRHp3CCountG -- **GRH for `E_3 : y² = x³ − 9x` up to height 9.4: every zero of `Λ(E_3, w)` with
  `1/4 ≤ Re w ≤ 7/4`, `|Im w| ≤ 47/5` lies on the line `Re w = 1`, and there are exactly fourteen** (choice-free).

  The count data `cdC` of `GRHp3CTilesG` (winding number `14` on `[1/4, 7/4] × [−47/5, 47/5]`) and a sign sample of
  `Λ_3(1 + it/2)` at `t = 0, ±4.4, ±7.4, ±10.2, ±12.6, ±14.4, ±16.8, ±18.6` (the certified values `lam3V0` … `lam3V7`
  of `GRHp3CertG`), with signs alternating: fourteen sign changes. Fourteen equals the count, so by
  `Cx.LSample.full_listed` (W783): **`E3_all_listed94G`**, **`E3_grh_upto94G`**: every zero of `Λ(E_3, w)` with
  `1/4 ≤ Re w ≤ 7/4`, `|Im w| ≤ 47/5` has `Re w = 1` (the seven zeros near heights `1.62, 3.26, 4.70, 6.00, 6.63,
  8.15, 8.95` and their conjugates), and **`E3_all_simple94G`**: all are simple.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.GRHp3CTilesG
import TDLean.Millennium.GRHp3BCountG

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.PureReal (Sg SV.V SV.cnt)

set_option linter.style.longLine false

/-- The precision of the signs: `1/70001`. -/
abbrev mC : Nat := 70000

theorem fposC {x lo : Q} (hlo : R.Le (R.ofQ lo) (LamP 3 1 (cP 3) c3S (wPG (R.ofQ x))).re)
    (h : Q.Le (invSucc mC) lo) : FSg RF3 mC (x + x) .pos :=
  R.le_trans (R.ofQ_le h) (R.le_of_le_of_eqv hlo (R.eqv_symm (RF3_eqv x)))

theorem fnegC {x hi : Q} (hhi : R.Le (LamP 3 1 (cP 3) c3S (wPG (R.ofQ x))).re (R.ofQ hi))
    (h : Q.Le hi (-invSucc mC)) : FSg RF3 mC (x + x) .neg :=
  R.le_trans (R.le_of_eqv_of_le (RF3_eqv x) hhi) (R.ofQ_le h)

theorem fposC' {x lo : Q} (hlo : R.Le (R.ofQ lo) (LamP 3 1 (cP 3) c3S (wPG (R.ofQ x))).re)
    (h : Q.Le (invSucc mC) lo) : FSg RF3 mC (-(x + x)) .pos :=
  R.le_trans (R.ofQ_le h) (R.le_of_le_of_eqv hlo (R.eqv_trans (R.eqv_symm (RF3_eqv x)) (R.eqv_symm (RF3_negQ _))))

theorem fnegC' {x hi : Q} (hhi : R.Le (LamP 3 1 (cP 3) c3S (wPG (R.ofQ x))).re (R.ofQ hi))
    (h : Q.Le hi (-invSucc mC)) : FSg RF3 mC (-(x + x)) .neg :=
  R.le_trans (R.le_of_eqv_of_le (R.eqv_trans (RF3_negQ _) (RF3_eqv x)) hhi) (R.ofQ_le h)

/-- The fifteen sample points `t = ±2b`, `b = gb0 … gb7`. -/
def ptsC : List (Q × Sg) := [(-(gb7 + gb7), .neg), (-(gb6 + gb6), .pos), (-(gb5 + gb5), .neg), (-(gb4 + gb4), .pos), (-(gb3 + gb3), .neg), (-(gb2 + gb2), .pos), (-(gb1 + gb1), .neg), (gb0 + gb0, .pos), (gb1 + gb1, .neg), (gb2 + gb2, .pos), (gb3 + gb3, .neg), (gb4 + gb4, .pos), (gb5 + gb5, .neg), (gb6 + gb6, .pos), (gb7 + gb7, .neg)]

set_option maxRecDepth 20000 in
theorem ptsC_ok : LWf RF3 rC mC 0 19 9 ptsC :=
  ⟨Q.le_refl _, ⟨by decide, by decide, by decide, fnegC' (lam3V7).2 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fposC' (lam3V6).1 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fnegC' (lam3V5).2 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fposC' (lam3V4).1 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fnegC' (lam3V3).2 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fposC' (lam3V2).1 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fnegC' (lam3V1).2 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fposC (lam3V0).1 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fnegC (lam3V1).2 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fposC (lam3V2).1 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fnegC (lam3V3).2 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fposC (lam3V4).1 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fnegC (lam3V5).2 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fposC (lam3V6).1 (by decide +kernel)⟩,
   ⟨by decide, ⟨by decide, by decide, by decide, fnegC (lam3V7).2 (by decide +kernel)⟩,
   True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **The sign sample of `Λ_3(1 + it/2)` on `[−18.6, 18.6]`.** -/
def sampC : LSample RF3 rC where
  pts := ptsC
  m := mC
  g := 0
  T := 19
  μ := 9
  hok := ptsC_ok

/-- **Fourteen sign changes: as many as zeros.** -/
theorem sampC_V : SV.V sampC.signs = cdC.N := by decide

/-- **Every zero of `F(z) = Λ_3(3/4 + z)` in `rC` is `1/4 + iγ/2` with `Λ_3(1 + iγ/2) = 0`.** -/
theorem E3_all_listed94G {z : Cx} (hz : rC.In z) (h0 : Eqv (FG z) (ofR (R.ofQ 0))) :
    ∃ γ : R, R.Eqv (RF3 γ) (R.ofQ 0) ∧ Eqv z (wLine γ) :=
  LSample.full_listed F3Line stB cdC sampC sampC_V hz h0

theorem FG_onlineC {z : Cx} (hz : rC.In z) (h0 : Eqv (FG z) (ofR (R.ofQ 0))) : R.Eqv z.re (R.ofQ (invSucc 3)) :=
  LSample.full_online F3Line stB cdC sampC sampC_V hz h0

/-- **All these zeros are simple**, with one positive lower bound for `|F'|`. -/
theorem E3_all_simple94G :
    ∃ q : Q, Q.Lt 0 q ∧ ∀ z, rC.In z → Eqv (FG z) (ofR (R.ofQ 0)) → R.Le (R.ofQ q) (norm (FG' z)) :=
  LSample.full_simple F3Line stB cdC sampC sampC_V

/-- **GRH for `E_3 : y² = x³ − 9x` up to height 9.4**: every zero of `Λ(E_3, w)` with `1/4 ≤ Re w ≤ 7/4` and
  `|Im w| ≤ 47/5` has `Re w = 1`. With `E3_zeros_lineG`, these are the seven zeros on the line near `1.62, 3.26, 4.70,
  6.00, 6.63, 8.15, 8.95` and their conjugates. -/
theorem E3_grh_upto94G {w : Cx} (h1 : R.Le (R.ofQ ⟨1, 4, by decide⟩) w.re) (h2 : R.Le w.re (R.ofQ ⟨7, 4, by decide⟩))
    (h3 : R.Le (R.ofQ (-⟨47, 5, by decide⟩)) w.im) (h4 : R.Le w.im (R.ofQ ⟨47, 5, by decide⟩))
    (h0 : Eqv (LamP 3 (rootNP 3) (cP 3) (cP_bd (by decide)) w) (ofR (R.ofQ 0))) : R.Eqv w.re (R.ofQ 1) := by
  have hr : rootNP 3 = 1 := by decide
  rw [hr] at h0
  have e : Eqv (z34 + ofR (R.ofQ (mq 1)) * (w + -z34)) w :=
    ⟨RE.eqv [w.re, w.im] (e1 := .add (.const ⟨3, 4, by decide⟩) (.add (.mul (.const (mq 1))
        (.add (.var 0) (.neg (.const ⟨3, 4, by decide⟩)))) (.neg (.mul (.const 0) (.add (.var 1) (.neg (.const 0)))))))
        (e2 := .var 0) fun v => by qrcG,
      RE.eqv [w.re, w.im] (e1 := .add (.const 0) (.add (.mul (.const (mq 1)) (.add (.var 1) (.neg (.const 0))))
        (.mul (.const 0) (.add (.var 0) (.neg (.const ⟨3, 4, by decide⟩)))))) (e2 := .var 1) fun v => by qrcG⟩
  have hz : rC.In (w + -z34) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show R.Le (R.ofQ ⟨-1, 2, by decide⟩) (w.re + -R.ofQ ⟨3, 4, by decide⟩)
      exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ⟨-1, 2, by decide⟩)
        (e2 := .add (.const ⟨1, 4, by decide⟩) (.neg (.const ⟨3, 4, by decide⟩))) fun v => by qrcG))
        (R.add_le_add h1 (R.le_refl _))
    · show R.Le (w.re + -R.ofQ ⟨3, 4, by decide⟩) (R.ofQ ⟨1, 1, by decide⟩)
      exact R.le_trans (R.add_le_add h2 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const ⟨7, 4, by decide⟩) (.neg (.const ⟨3, 4, by decide⟩))) (e2 := .const ⟨1, 1, by decide⟩)
        fun v => by qrcG))
    · show R.Le (R.ofQ (-⟨47, 5, by decide⟩)) (w.im + -R.ofQ 0)
      exact R.le_trans h3 (R.le_of_eqv (RE.eqv [w.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0)))
        fun v => by qrcG))
    · show R.Le (w.im + -R.ofQ 0) (R.ofQ ⟨47, 5, by decide⟩)
      exact R.le_trans (R.le_of_eqv (RE.eqv [w.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
        fun v => by qrcG)) h4
  have hre := FG_onlineC hz (eqv_trans (LamP3_resp e) h0)
  show R.Eqv w.re (R.ofQ 1)
  refine R.eqv_trans (RE.eqv [w.re] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.const ⟨3, 4, by decide⟩)))
    (.const ⟨3, 4, by decide⟩)) fun v => by qrcG) (R.eqv_trans (R.add_respects hre (R.eqv_refl _)) ?_)
  exact RE.eqv [] (e1 := .add (.const (invSucc 3)) (.const ⟨3, 4, by decide⟩)) (e2 := .const 1) fun v => by qrcG

end TDLean.Millennium.BSD.MCx
