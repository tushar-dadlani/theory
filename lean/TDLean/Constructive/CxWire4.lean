/-
  TDLean.Constructive.CxWire4 -- **F7 (Selberg): the two consequences of the pointwise chain**.

  From `Cx.pt_wire`'s bound `|Re g − |M(t)|²e^{ty/2}·2H| ≤ e₁ + |M|²e^{ty/2}(e₂+e₃)`: the lower bound that `Cx.low_int` consumes
  (`Cx.low_pt'`), and the sign link `Re g ≥ θ ⇒ Ξ(t) ≥ 0`, `Re g ≤ −θ ⇒ Ξ(t) ≤ 0` (`Cx.link_xi_pos`, `Cx.link_xi_neg`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWire3
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The pointwise lower bound from the chain** (`Cx.pt_wire`'s output): `|Re F_K(t)| ≥ ¼κ₀·|G₃(t)| − (ε₁ + B_φE(ε₂+ε₃) + ½κ₀B_φE_z)`, from the kernel identity
  (`h1`–`h4`), `|Re∫H e^{itx/2}| ≥ ¼‖Γ‖‖ζ‖` (`h5`), Stirling (`h6`), the ζ-head (`h7`) and size bounds (`h8`, `h9`). -/
theorem low_pt' (β : Nat → R) (N0 N : Nat) (t : R) {FK : Cx} {Hre e1 e2 e3 κ0 Ez Bφ Em yr : R}
    (hA : R.Le (R.abs (FK.re + -(normSq (molL β N t) * R.exp (R.ofQ (invSucc 1) * t * yr) * (Hre + Hre))))
      (e1 + normSq (molL β N t) * R.exp (R.ofQ (invSucc 1) * t * yr) * (e2 + e3)))
    (h5 : R.Le (R.ofQ (invSucc 3) * (norm (zGam t) * norm (zLine t))) (R.abs Hre))
    (hκ : R.Le (R.ofQ 0) κ0) (h6 : R.Le κ0 (R.exp (R.ofQ (invSucc 1) * t * yr) * norm (zGam t)))
    (h7 : R.Le (norm (zLine t + -zsum (wLine t + wLine t) N0)) Ez)
    (h8 : R.Le (normSq (molL β N t)) Bφ) (h9 : R.Le (R.exp (R.ofQ (invSucc 1) * t * yr)) Em)
    (he2 : R.Le (R.ofQ 0) (e2 + e3)) (hEz : R.Le (R.ofQ 0) Ez) :
    R.Le (R.ofQ (invSucc 3) * κ0 * norm (G3 xH (yH β) N0 N t) + -(e1 + Bφ * Em * (e2 + e3) + R.ofQ (invSucc 1) * κ0 * (Bφ * Ez)))
      (R.abs FK.re) := by
  iset P := normSq (molL β N t) with hPdef
  iset E := R.exp (R.ofQ (invSucc 1) * t * yr) with hEdef
  have hP : R.Le (R.ofQ 0) P := normSq_nonneg _
  have hE : R.Le (R.ofQ 0) E := R.exp_nonneg _
  have hB := abs_lb hA
  -- `|2PE·H| ≥ ½κ₀·P·‖ζ‖`
  have hnZ0 : R.Le (R.ofQ 0) (norm (zLine t)) := norm_nonneg _
  have hc1 : R.Le (R.ofQ (invSucc 1) * κ0 * (P * norm (zLine t))) (R.abs (P * E * (Hre + Hre))) := by
    have e : R.Eqv (R.abs (P * E * (Hre + Hre))) (P * E * (R.abs Hre + R.abs Hre)) := by
      refine R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.mul_nonneg hP hE)) ?_)
      exact R.eqv_trans (R.abs_respects (RE.eqv [Hre] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun _ => by qfm))
        (R.eqv_trans (R.abs_mul_eqv _ _) (R.eqv_trans (R.mul_respects (R.eqv_trans (R.abs_ofQ_eqv _) (R.ofQ_eqv (by decide)))
          (R.eqv_refl _)) (RE.eqv [R.abs Hre] (e1 := .mul (.const (mq 2)) (.var 0)) (e2 := .add (.var 0) (.var 0)) fun _ => by qfm)))
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e))
    have hH2 := R.add_le_add h5 h5
    refine R.le_trans ?_ (R.mul_le_mul_left' (R.mul_nonneg hP hE) hH2)
    have hk := R.mul_le_mul_left' (R.mul_nonneg hP hnZ0) h6
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hk) (R.le_of_eqv ?_))
    · exact RE.eqv [κ0, P, norm (zLine t)] (e1 := .mul (.mul (.const (invSucc 1)) (.var 0)) (.mul (.var 1) (.var 2)))
        (e2 := .mul (.const (invSucc 1)) (.mul (.mul (.var 1) (.var 2)) (.var 0))) fun _ => by qfm
    · exact RE.eqv [P, norm (zLine t), E, norm (zGam t)]
        (e1 := .mul (.const (invSucc 1)) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))))
        (e2 := .mul (.mul (.var 0) (.var 2)) (.add (.mul (.const (invSucc 3)) (.mul (.var 3) (.var 1))) (.mul (.const (invSucc 3)) (.mul (.var 3) (.var 1)))))
        fun _ => by qfm
  -- `P‖ζ‖ ≥ ½|G₃| − P·E_z`
  have hzs : R.Le (norm (zsum (wLine t + wLine t) N0) + -Ez) (norm (zLine t)) := by
    have hq : R.Le (norm (zsum (wLine t + wLine t) N0)) (norm (zLine t) + norm (zLine t + -zsum (wLine t + wLine t) N0)) := by
      refine R.le_trans (R.le_of_eqv (norm_respects (show Eqv (zsum (wLine t + wLine t) N0)
        (zLine t + -(zLine t + -zsum (wLine t + wLine t) N0)) from ⟨RE.eqv [(zLine t).re, (zsum (wLine t + wLine t) N0).re]
          (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun _ => by qfm,
          RE.eqv [(zLine t).im, (zsum (wLine t + wLine t) N0).im]
          (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun _ => by qfm⟩)))
        (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg _))))
    refine R.le_trans (R.add_le_add hq (R.neg_le_neg h7)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_refl _))) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm (zLine t), norm (zLine t + -zsum (wLine t + wLine t) N0)]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun _ => by qfm)) (R.le_refl _)
  have hG : R.Le (norm (G3 xH (yH β) N0 N t)) (R.ofQ (mq 2) * (P * norm (zsum (wLine t + wLine t) N0))) := by
    refine R.le_trans (R.le_of_eqv (norm_respects (eqv_symm (g3_eq β N0 N t)))) (R.le_trans (norm_mul_le _ _) ?_)
    refine R.le_trans (R.mul_le_mul_left' (norm_nonneg _) (R.le_trans (norm_mul_le _ _) (nsq_ge_half _))) (R.le_of_eqv ?_)
    exact RE.eqv [norm (zsum (wLine t + wLine t) N0), P] (e1 := .mul (.var 0) (.mul (.const (mq 2)) (.var 1)))
      (e2 := .mul (.const (mq 2)) (.mul (.var 1) (.var 0))) fun _ => by qfm
  have hPz : R.Le (R.ofQ (invSucc 1) * norm (G3 xH (yH β) N0 N t) + -(Bφ * Ez)) (P * norm (zLine t)) := by
    refine R.le_trans (R.add_le_add (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hG) (R.le_of_eqv
      (RE.eqv [P * norm (zsum (wLine t + wLine t) N0)] (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0))) (e2 := .var 0)
        fun _ => by qfm))) (R.neg_le_neg (R.mul_le_mul_nonneg h8 hEz))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [P, norm (zsum (wLine t + wLine t) N0), Ez]
      (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))) (e2 := .mul (.var 0) (.add (.var 1) (.neg (.var 2))))
      fun _ => by qfm)) (R.mul_le_mul_left' hP hzs)
  -- assemble
  have hPE : R.Le (P * E * (e2 + e3)) (Bφ * Em * (e2 + e3)) :=
    R.mul_le_mul_nonneg (rmul_le2 h8 h9 (R.le_trans hP h8) hE) he2
  refine R.le_trans ?_ hB
  refine R.le_trans ?_ (R.add_le_add (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) hκ) hPz) hc1)
    (R.neg_le_neg (R.add_le_add (R.le_refl e1) hPE)))
  exact R.le_of_eqv (RE.eqv [κ0, norm (G3 xH (yH β) N0 N t), Bφ * Ez, e1, Bφ * Em * (e2 + e3)]
    (e1 := .add (.mul (.mul (.const (invSucc 3)) (.var 0)) (.var 1)) (.neg (.add (.add (.var 3) (.var 4)) (.mul (.mul (.const (invSucc 1)) (.var 0)) (.var 2)))))
    (e2 := .add (.mul (.mul (.const (invSucc 1)) (.var 0)) (.add (.mul (.const (invSucc 1)) (.var 1)) (.neg (.var 2)))) (.neg (.add (.var 3) (.var 4))))
    fun _ => by qfm)


/-- **The sign link from the chain**: `Re g ≥ θ` forces `Ξ(t) ≥ 0`. -/
theorem link_xi_pos {g : Cx} {t P E Hre η : R} {θ δ : Q} (hP : R.Le (R.ofQ 0) P) (hE : R.Le (R.ofQ 0) E)
    (hxi : R.Eqv (RXi t) ((R.ofQ (invSucc 3) + t * t) * Hre)) (h : R.Le (R.abs (g.re + -(P * E * (Hre + Hre)))) η)
    (hθ : R.Le (R.ofQ θ) g.re) (hηθ : R.Le (η + R.ofQ δ) (R.ofQ θ)) (hδ : Q.Lt 0 δ) : R.Le (R.ofQ 0) (RXi t) := by
  have e : R.Eqv (P * E * (Hre + Hre)) ((P * E * R.ofQ (mq 2)) * Hre) :=
    RE.eqv [P, E, Hre] (e1 := .mul (.mul (.var 0) (.var 1)) (.add (.var 2) (.var 2)))
      (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.const (mq 2))) (.var 2)) fun _ => by simp only [RE.ev]; qeqA
  have hX : R.Le (R.ofQ 0) (P * E * R.ofQ (mq 2)) := R.mul_nonneg (R.mul_nonneg hP hE) (R.ofQ_le (ofInt_nonneg 2))
  have hH := link_pos hX (R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm e)))) h)
    hθ hηθ hδ
  exact R.le_trans (R.mul_nonneg (R.le_trans (R.ofQ_le (invSucc_nonneg 3)) (quarterT_le t)) hH) (R.le_of_eqv (R.eqv_symm hxi))

/-- **The sign link from the chain**: `Re g ≤ −θ` forces `Ξ(t) ≤ 0`. -/
theorem link_xi_neg {g : Cx} {t P E Hre η : R} {θ δ : Q} (hP : R.Le (R.ofQ 0) P) (hE : R.Le (R.ofQ 0) E)
    (hxi : R.Eqv (RXi t) ((R.ofQ (invSucc 3) + t * t) * Hre)) (h : R.Le (R.abs (g.re + -(P * E * (Hre + Hre)))) η)
    (hθ : R.Le g.re (R.ofQ (-θ))) (hηθ : R.Le (η + R.ofQ δ) (R.ofQ θ)) (hδ : Q.Lt 0 δ) : R.Le (RXi t) (R.ofQ 0) := by
  have e : R.Eqv (P * E * (Hre + Hre)) ((P * E * R.ofQ (mq 2)) * Hre) :=
    RE.eqv [P, E, Hre] (e1 := .mul (.mul (.var 0) (.var 1)) (.add (.var 2) (.var 2)))
      (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.const (mq 2))) (.var 2)) fun _ => by simp only [RE.ev]; qeqA
  have hX : R.Le (R.ofQ 0) (P * E * R.ofQ (mq 2)) := R.mul_nonneg (R.mul_nonneg hP hE) (R.ofQ_le (ofInt_nonneg 2))
  have hH := link_neg hX (R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm e)))) h)
    hθ hηθ hδ
  have hc0 := R.le_trans (R.ofQ_le (invSucc_nonneg 3)) (quarterT_le t)
  refine R.le_trans (R.le_of_eqv hxi) (R.le_trans (R.mul_le_mul_left' hc0 hH) (R.le_of_eqv ?_))
  exact RE.eqv [R.ofQ (invSucc 3) + t * t] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun _ => by simp only [RE.ev]; qeqA

end Cx

end TDLean.Constructive
