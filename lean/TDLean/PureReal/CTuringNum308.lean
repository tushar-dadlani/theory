/-
  TDLean.PureReal.CTuringNum308 -- **H239: a near side of Turing's rectangle from a piecewise enclosure, with no axioms
  at all** (the parts of `TDLean.Constructive.CxTuringNum` the height-308 chain uses): if `t ↦ log |ζ(2t + iσ)|` has
  the piece data `L` on `[¼, 17/20]` with `−Bn ≤ Σ loⱼ Δⱼ` and `Σ hiⱼ Δⱼ ≤ Bn`, then `|∫ h| ≤ Bn` for every uniformly
  continuous `h` agreeing with it at the rationals (`C.side_num_bd`).

  Guards: `TDLean/Audit/PureRealWave279.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CQuadEnc308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

theorem R.logC_respects (c : Nat) {y y' : R} (h : R.Eqv y y') : R.Eqv (R.logC c y) (R.logC c y') :=
  R.log_respects _ _ (R.clampLo_respects _ h)

namespace C

theorem abs_le_bothN {x : R} {c : Q} (h1 : R.Le (R.ofQ (-c)) x) (h2 : R.Le x (R.ofQ c)) : R.Le (R.abs x) (R.ofQ c) :=
  R.abs_le_of_two h1 h2

/-- **A near side from a piecewise enclosure**: if `t ↦ log |ζ(2t + iσ)|` has the piece data `L` on `[¼, 17/20]` with
  `−Bn ≤ Σ loⱼ Δⱼ` and `Σ hiⱼ Δⱼ ≤ Bn`, then `|∫ h| ≤ Bn`. -/
theorem side_num_bd {σ : Q} {H c : Nat} (hh1 : Q.Le 1 σ) (hhH : Q.Le (Q.abs σ) (qn H))
    (hl : ∀ x, R.Le (R.ofQ (invSucc c)) (n1 (zseg σ H hh1 hhH x)))
    (L : List (Q × Q × Q)) (x : Q × Q × Q)
    (hP : PcOK (fun t => logAbsU (zseg σ H hh1 hhH) c (R.ofQ (qr 2 0) * t)) 1 (invSucc 3) (x :: L))
    (hend : pcEnd (invSucc 3) (x :: L) = qr 17 19) {Bn : Q}
    (hlo : Q.Le (-Bn) (pcLo (invSucc 3) (x :: L))) (hhi : Q.Le (pcHi (invSucc 3) (x :: L)) Bn) :
    ∀ {h : R → R} {M : Nat} {ωh : Nat → Nat} (hh : R.UCOn h M ωh) (h1 : Q.Le (Q.abs (invSucc 3)) (qn M))
      (h2 : Q.Le (Q.abs (qr 17 19)) (qn M)),
      (∀ q, Q.Le (invSucc 3) q → Q.Le q (qr 17 19) →
        R.Eqv (h (R.ofQ q)) (logAbsU (zseg σ H hh1 hhH) c (R.ofQ (qr 2 0) * R.ofQ q))) →
      R.Le (R.abs (R.integral hh h1 h2)) (R.ofQ Bn) := by
  intro h M ωh hh h1 h2 hagree
  have hU := logAbsU_ucOn hl (fun x => zseg_upper hh1 hhH x) (zseg_uc hh1 hhH) (2 * 1)
  have hg := R.ucOn_double hU
  have hfe : ∀ {x y : R}, R.Eqv x y → R.Eqv (logAbsU (zseg σ H hh1 hhH) c (R.ofQ (qr 2 0) * x))
      (logAbsU (zseg σ H hh1 hhH) c (R.ofQ (qr 2 0) * y)) := fun {x y} e =>
    R.mul_respects (R.eqv_refl _) (R.logC_respects _ (normSq_respects (zetaC_resp (zsp_cdom hh1 hhH _) (zsp_cdom hh1 hhH _)
      ⟨R.clampQ_respects _ _ (R.mul_respects (R.eqv_refl _) e), R.eqv_refl _⟩)))
  have q1 : Q.Le (Q.abs (invSucc 3)) (qn 1) := by decide
  obtain ⟨b1, b2⟩ := R.integral_enc hg hfe L x (invSucc 3) hP q1
  have sp := R.integral_spec hg q1 (pcEnd_abs (x :: L) (invSucc 3) hP q1)
  generalize R.integral hg q1 (pcEnd_abs (x :: L) (invSucc 3) hP q1) = I at b1 b2 sp
  rw [hend] at sp
  have hc : R.Eqv (R.integral hh h1 h2) I :=
    R.integral_unique (R.integral_spec hh h1 h2)
      (R.IsIntegralOn_congr_on (f := fun t => logAbsU (zseg σ H hh1 hhH) c (R.ofQ (qr 2 0) * t)) (g := h)
        (by decide) (fun q hq1 hq2 => R.eqv_symm (hagree q hq1 hq2)) sp)
  exact R.le_of_eqv_of_le (R.abs_respects hc) (abs_le_bothN (R.le_trans (R.ofQ_le hlo) b1) (R.le_trans b2 (R.ofQ_le hhi)))

end C

end TDLean.PureReal
