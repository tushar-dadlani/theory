/-
  TDLean.PureReal.CRT344308 -- **H296: the light shared pieces of the RH-to-308 assembly, with no axioms at all**:
  Turing's rectangle `rT344 = [−95/2, 48] × [154, 172]` (from `TDLean.Constructive.CxZeroT344`), apartness from an
  imaginary-part gap (`C.rh3_apart_of_im_gapE`, from `CxZeroT235`) and the rational zero sum `C.lqsumH` with
  `C.lsumH_ge` (from `CxZeroT100`). Kept in a module with a small import closure, so that `CZeroT344308` and
  `CRH308A308` load under the 8 GB address cap (the zero-list and segment-certificate oleans stay out of it).

  Guards: `TDLean/Audit/PureRealWave343.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRH51LZ308
import TDLean.PureReal.CTuringList308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- **Turing's rectangle** `[−95/2, 48] × [154, 172]` in `w = s/2` (`s`-heights `308`, `344`). -/
def rT344 : Rct := ⟨-(Q.frac (Z.ofNat 95) 1), qn 48, qn 154, qn 172, by decide, by decide⟩

theorem rT344_bd : rT344.Bd 173 := ⟨by decide, by decide, by decide, by decide⟩

/-- Two points whose imaginary parts are `1/(A+1)` apart are `1/(A+1)` apart. -/
theorem rh3_apart_of_im_gapE {z w : C} {hi lo : Q} {A : Nat} (hz : R.Le z.im (R.ofQ hi)) (hw : R.Le (R.ofQ lo) w.im)
    (h : Q.Le (hi + invSucc A) lo) : R.Le (R.ofQ (invSucc A)) (n1 (z + -w)) :=
  R.le_trans (R.le_of_eqv_of_le (RE.eqv [R.ofQ hi, R.ofQ lo] (e1 := .const (invSucc A)) (e2 := .add (.add (.var 0) (.const (invSucc A))) (.neg (.var 0))) fun _ => by dsimp only [RE.ev]; pring)
    (R.le_trans (R.add_le_add (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le h)) (R.le_refl _))
      (R.le_trans (R.add_le_add hw (R.neg_le_neg hz)) (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.eqv_trans (R.abs_respects
        (RE.eqvQ [w.im, z.im] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) (by decide +kernel)))
        (R.abs_neg_eqv _))))))) (abs_im_le (z + -w))

/-- `Σ_{i < n} (y − hᵢ)`. -/
def lqsumH (y : Q) (h : Nat → Q) : Nat → Q
  | 0 => 0
  | n + 1 => (y + -h 0) + lqsumH y (fun i => h (i + 1)) n

theorem lsumH_ge {r : Rct} {M : Nat} (y : Q) : ∀ (n : Nat) (zs : Nat → ZPt r M) (h : Nat → Q),
    (∀ i, i < n → R.Le (zs i).z.im (R.ofQ (h i))) → R.Le (R.ofQ (lqsumH y h n)) (sumH (R.ofQ y) zs n)
  | 0, _, _, _ => R.le_refl _
  | n + 1, zs, h, hb => by
    have ih := lsumH_ge y n (fun i => zs (i + 1)) (fun i => h (i + 1)) (fun i hi => hb (i + 1) (Nat.succ_lt_succ hi))
    change R.Le (R.ofQ ((y + -h 0) + lqsumH y (fun i => h (i + 1)) n))
      ((R.ofQ y + -(zs 0).z.im) + sumH (R.ofQ y) (fun i => zs (i + 1)) n)
    have A : R.Le (R.ofQ (y + -h 0)) (R.ofQ y + -(zs 0).z.im) :=
      R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add (R.le_refl _)
        (R.le_trans (R.le_of_eqv (R.eqv_symm (negq _)))
          (R.neg_le_neg (hb 0 (Nat.succ_pos n)))))
    exact R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add A ih)

end C

end TDLean.PureReal
