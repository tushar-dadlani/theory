/-
  TDLean.Constructive.CxWeilPlaceS -- **W1014: semi-local Weil forms; `W_∞ + W_2` is not positive on `PWL(3/5)`**
  (move 13; the prime 3 is needed).

  * **`Cx.gwSemi A ms`** `= gwInf A − 2·Σ_{m ∈ ms} gwPrimeT A m`: the semi-local form that keeps the archimedean part
    and the prime-power terms `n = m + 1`, `m ∈ ms` (`gwPrimeT A m = Λ(n)n^{−½}·π·g(log n)`, W913/W914);
    **`Cx.gWArith_semi`**: `gWArith A = gwSemi A ms − 2·(gwLam A − Σ_{m ∈ ms} gwPrimeT A m)` (the omitted prime powers);
    `Cx.ge_final` (a certified interval below `−δ·π⁺·g(0)` gives `Re ≤ −δ·gwInt0`);
  * **`Cx.f60`** : `PWL (3/5)`, odd, nine hats of half-width `3/25`, `c = (10, 5, −2, 0, 0, 0, 2, −5, −10)`;
  * **`Cx.semi2_neg_P35`**: `Re gwSemi(f60, [1]) ≤ −(3/100)·gwInt0(f60)` — `W_∞ + W_2` (the only power of 2 below
    `e^{6/5}` is `2`) is negative at `f60` (value `−0.0359·π‖f‖²`); **`Cx.semi2_not_pos_35`**.
    In the window `[−3/5, 3/5]` the prime powers are `2` and `3`; the full form adds `n = 3` and is positive there
    numerically (move-13 plan: W_∞ + W_2 fails from `a ≈ 0.56`). So the prime 3 is necessary for positivity on `PWL(3/5)`.

  Not progress on RH; RH stays open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilPlace25

namespace TDLean.Constructive

open Q

set_option maxRecDepth 100000
set_option Elab.async false

namespace Cx

/-! ## Semi-local forms -/

/-- `Σ_{m ∈ ms} gwPrimeT A m`. -/
def gwPsum (A : AdmW) : List Nat → Cx
  | [] => ofR (R.ofQ 0)
  | m :: ms => gwPrimeT A m + gwPsum A ms

/-- **The semi-local form** `W_S = W_∞ − 2·Σ_{m ∈ ms} gwPrimeT A m`. -/
def gwSemi (A : AdmW) (ms : List Nat) : Cx := gwInf A + -(ofR (R.ofQ 2) * gwPsum A ms)

/-- **The full form is the semi-local form plus the omitted prime powers.** -/
theorem gWArith_semi (A : AdmW) (ms : List Nat) :
    Eqv (gWArith A) (gwSemi A ms + -(ofR (R.ofQ 2) * (gwLam A + -gwPsum A ms))) :=
  CE.eqv [gwInf A, gwLam A, gwPsum A ms] (e1 := .add (.var 0) (.neg (.mul (.const 2) (.var 1))))
    (e2 := .add (.add (.var 0) (.neg (.mul (.const 2) (.var 2)))) (.neg (.mul (.const 2) (.add (.var 1) (.neg (.var 2))))))
    (fun v => by cering) (fun v => by cering)

/-- A certified interval below `−δ·π⁺·g(0)` gives `Re X ≤ −δ·gwInt0`. -/
theorem ge_final (S : Spec) (hp : SpecPos S.L) {X : Cx} {r : R} {I : Q × Q} (hX : Eqv X (ofR r)) (hr : InIv r I)
    {δ : Q} (hδ : Q.Le 0 δ) (hg : Q.Le 0 (gS0q S.L)) (hI : Q.Le I.2 (-(δ * (piU * gS0q S.L)))) :
    R.Le X.re (-(R.ofQ δ * (gwInt0 S.adm).re)) :=
  R.le_trans (R.le_of_eqv hX.1) (R.le_trans hr.2 (R.le_trans (ge_neg_bd hδ hg hI)
    (R.le_of_eqv (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm (spInt0_val S hp).1))))))

theorem specPos_mem : ∀ L : List (Q × Q), SpecPos L → ∀ q, q ∈ L → Q.Le 0 q.1
  | [], _, q, hq => by simp at hq
  | p :: L, hL, q, hq => by
    rcases List.mem_cons.1 hq with rfl | hq'
    · exact hL.1
    · exact specPos_mem L hL.2 q hq'

/-! ## The test function -/

abbrev w60a : Q := ⟨3, 5, by decide⟩

/-- The knots of `f60` (slope jumps of `Σ c_i·hat_i`, hats of half-width 3/25 centred on the grid, c = [10, 5, -2, 0, 0, 0, 2, -5, -10]). -/
def f60K : List (Q × Q) := [(⟨-3, 5, by decide⟩, ⟨10, 1, by decide⟩), (⟨-12, 25, by decide⟩, ⟨-15, 1, by decide⟩), (⟨-9, 25, by decide⟩, ⟨-2, 1, by decide⟩), (⟨-6, 25, by decide⟩, ⟨9, 1, by decide⟩), (⟨-3, 25, by decide⟩, ⟨-2, 1, by decide⟩), (⟨3, 25, by decide⟩, ⟨2, 1, by decide⟩), (⟨6, 25, by decide⟩, ⟨-9, 1, by decide⟩), (⟨9, 25, by decide⟩, ⟨2, 1, by decide⟩), (⟨12, 25, by decide⟩, ⟨15, 1, by decide⟩), (⟨3, 5, by decide⟩, ⟨-10, 1, by decide⟩)]

/-- **`f60` is in the class `PWL w60a`.** -/
def f60 : PWL w60a where
  K := f60K
  s0 := CE.eqv [] (e1 := .add (.const ⟨10, 1, by decide⟩) (.add (.const ⟨-15, 1, by decide⟩) (.add (.const ⟨-2, 1, by decide⟩) (.add (.const ⟨9, 1, by decide⟩) (.add (.const ⟨-2, 1, by decide⟩) (.add (.const ⟨2, 1, by decide⟩) (.add (.const ⟨-9, 1, by decide⟩) (.add (.const ⟨2, 1, by decide⟩) (.add (.const ⟨15, 1, by decide⟩) (.add (.const ⟨-10, 1, by decide⟩) (.const 0))))))))))) (e2 := .const 0) (fun v => by pwcer) (fun v => by pwcer)
  s1 := CE.eqv [] (e1 := .add (.mul (.const ⟨10, 1, by decide⟩) (.const ⟨-3, 5, by decide⟩)) (.add (.mul (.const ⟨-15, 1, by decide⟩) (.const ⟨-12, 25, by decide⟩)) (.add (.mul (.const ⟨-2, 1, by decide⟩) (.const ⟨-9, 25, by decide⟩)) (.add (.mul (.const ⟨9, 1, by decide⟩) (.const ⟨-6, 25, by decide⟩)) (.add (.mul (.const ⟨-2, 1, by decide⟩) (.const ⟨-3, 25, by decide⟩)) (.add (.mul (.const ⟨2, 1, by decide⟩) (.const ⟨3, 25, by decide⟩)) (.add (.mul (.const ⟨-9, 1, by decide⟩) (.const ⟨6, 25, by decide⟩)) (.add (.mul (.const ⟨2, 1, by decide⟩) (.const ⟨9, 25, by decide⟩)) (.add (.mul (.const ⟨15, 1, by decide⟩) (.const ⟨12, 25, by decide⟩)) (.add (.mul (.const ⟨-10, 1, by decide⟩) (.const ⟨3, 5, by decide⟩)) (.const 0))))))))))) (e2 := .const 0) (fun v => by pwcer) (fun v => by pwcer)
  sup := by
    intro p hp
    simp only [f60K, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem f60_pos : SpecPos f60.spec.L := gePos_of _ (by decide +kernel)

theorem f60_B : Q.Le (spAbsq f60.spec.L) (mq 2474) := by decide +kernel

theorem f60_chk : (geOK f60.spec.L && geChOK f60.spec.L) = true := by decide +kernel

theorem f60_sg1 : (mnegOK (lnI2 1) && slGsOK f60.spec.L (lnI2 1)) = true := by decide +kernel

/-- `W_∞ + W_2` at `f60` in closed form. -/
theorem f60_semi : Eqv (gwSemi f60.spec.adm [1])
    (ofR ((gePolR f60.spec.L + geLogR f60.spec.L + wPsiG f60.spec.L (wGS f60_pos f60_B)) +
      -(R.ofQ 2 * (pT1r f60.spec 1 + R.ofQ 0)))) :=
  rq_add (gwInf_gen f60.spec f60_pos f60_B) (iq_rneg (iq_rr (rq_refl _)
    (rq_add (gp_sgn f60.spec 1 (lnat_in ln1c) f60_sg1) (rq_refl _))))

abbrev f60I : Q × Q :=
  iva (geInfI f60.spec.L 20) (ivNegR (ivMulR (2, 2) (iva (pT1I f60.spec (lnI2 1) (lnI2 1)) (0, 0))))

theorem f60_in : InIv ((gePolR f60.spec.L + geLogR f60.spec.L + wPsiG f60.spec.L (wGS f60_pos f60_B)) +
    -(R.ofQ 2 * (pT1r f60.spec 1 + R.ofQ 0))) f60I := by
  have hc := f60_chk
  simp only [Bool.and_eq_true] at hc
  exact iva_spec (iva_spec (iva_spec (gePol_in _ hc.2) (geLog_in _)) (gePsi_in _ (wGS_in f60_pos f60_B hc.1 20)))
    (iv_in_negR (ivMulR_spec (const_in _) (iva_spec (pT_in f60.spec 1 (vm_in vm1 (lnat_in ln1c)) (lnat_in ln1c) iq1c
      f60_sg1) (const_in 0))))

theorem f60_hi : Q.Le f60I.2 (-(⟨3, 100, by decide⟩ * (piU * gS0q f60.spec.L))) := by decide +kernel

theorem f60_g0 : Q.Le ⟨1, 4, by decide⟩ (piL * gS0q f60.spec.L) := by decide +kernel

/-- **`W_∞ + W_2 ≤ −(3/100)·gwInt0` at `f60`**, and `gwInt0(f60) ≥ 1/4`. -/
theorem semi2_neg_P35 :
    R.Le (gwSemi f60.spec.adm [1]).re (-(R.ofQ ⟨3, 100, by decide⟩ * (gwInt0 f60.spec.adm).re)) ∧
    R.Le (R.ofQ ⟨1, 4, by decide⟩) (gwInt0 f60.spec.adm).re := by
  have hg : Q.Le 0 (gS0q f60.spec.L) := by decide +kernel
  exact ⟨ge_final f60.spec f60_pos f60_semi f60_in (by decide) hg f60_hi, ge_int0_lo f60.spec f60_pos f60_g0 hg⟩

/-- **`W_∞ + W_2` is not positive on `PWL(3/5)`**: the prime 3 is needed for positivity there. -/
theorem semi2_not_pos_35 : ∃ f : PWL w60a, (∀ q, q ∈ f.spec.L → Q.Le 0 q.1) ∧
    R.Le (R.ofQ ⟨1, 4, by decide⟩) (gwInt0 f.spec.adm).re ∧
    R.Le (gwSemi f.spec.adm [1]).re (-(R.ofQ ⟨3, 100, by decide⟩ * (gwInt0 f.spec.adm).re)) :=
  ⟨f60, specPos_mem _ f60_pos, semi2_neg_P35.2, semi2_neg_P35.1⟩

end Cx

end TDLean.Constructive
