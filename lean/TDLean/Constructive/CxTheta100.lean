/-
  TDLean.Constructive.CxTheta100 -- **`∫_{50}^{100} Θ ≤ 8302`** on Turing's rectangle at heights `100`, `200` (W696).

  `theta_int_up` with `1000` pieces of width `1/20` on `t ∈ [50, 100]`, each with a certified
  `log(1/16 + q²) ≤ L` (five kernel calls, one per chunk module `CxTheta100A`–`E`, joined by `thChk_append`, check the
  list: `thChk100`; one call checked all 1000 pieces before and peaked at 7.9 GB of resident memory): `∫ Θ ≤ thSum ≈ 8301.9`, against the true
  `∫_{50}^{100} (θ(2t) + π/2) dt ≈ 8277.0` (`theta100`). This is the `∫ Θ` term of `hcrit` in `turing_certify_wideF`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTheta100A
import TDLean.Constructive.CxTheta100B
import TDLean.Constructive.CxTheta100C
import TDLean.Constructive.CxTheta100D
import TDLean.Constructive.CxTheta100E

namespace TDLean.Constructive

open Q

namespace Cx

set_option linter.style.longLine false
set_option maxRecDepth 100000

/-- The pieces `(q, L)` of `[50, 100]` after the first, `thx100`. -/
def thL100 : List (Q × Q) := thA100 ++ (thB100 ++ (thC100 ++ (thD100 ++ thE100)))

/-- `thChk` on a concatenation: the first list, then the second from its end point. -/
theorem thChk_append (M : Nat) : ∀ (l1 l2 : List (Q × Q)) (p : Q),
    thChk M p (l1 ++ l2) = (thChk M p l1 && thChk M (thEnd p l1) l2)
  | [], l2, p => by simp [thChk, thEnd]
  | (q, L) :: r, l2, p => by
    show (decide (Q.Lt p q) && decide (Q.Le (Q.abs q) (mq M)) && thPc p q L && thChk M q (r ++ l2)) =
      ((decide (Q.Lt p q) && decide (Q.Le (Q.abs q) (mq M)) && thPc p q L && thChk M q r) && thChk M (thEnd q r) l2)
    rw [thChk_append M r l2 q]; simp only [Bool.and_assoc]

theorem thChk100 : thChk 100 (50 : Q) (thx100 :: thL100) = true := by
  have e : thx100 :: thL100 = (thx100 :: thA100) ++ (thB100 ++ (thC100 ++ (thD100 ++ thE100))) := rfl
  rw [e, thChk_append, thChkA100, thEndA100, thChk_append, thChkB100, thEndB100, thChk_append, thChkC100,
    thEndC100, thChk_append, thChkD100, thEndD100, thChkE100]; rfl

theorem thSum100 : Q.Le (thSum (50 : Q) (thx100 :: thL100)) (8302 : Q) := by decide +kernel

/-- **`∫_{50}^{100} Θ ≤ 8302`** for the right half of any rectangle with `y₁ = 50`, `y₂ = 100`. -/
theorem theta100 {r : Rct} (hM : r.Bd 100) (h4M : Q.Le (Q.abs (invSucc 3)) (mq 100)) (hx2 : Q.Lt (invSucc 3) r.x2)
    {kG eG : Nat} (hkG : Q.Le (invSucc kG) r.y1) (heG : Q.Le (invSucc eG) r.y1) (hZy : Q.Le (mq Z0) r.y1)
    (hy1 : r.y1 = (50 : Q)) (hy2 : r.y2 = (100 : Q)) :
    R.Le (R.integral (lftTheta_uc (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy 100) hM.y1 hM.y2) (R.ofQ (8302 : Q)) := by
  have hc : thChk 100 (rHalf r hx2).y1 (thx100 :: thL100) = true := by
    change thChk 100 r.y1 (thx100 :: thL100) = true
    rw [hy1]; exact thChk100
  have he : thEnd (rHalf r hx2).y1 (thx100 :: thL100) = (rHalf r hx2).y2 := by
    change thEnd r.y1 (thx100 :: thL100) = r.y2
    rw [hy1, hy2]; rfl
  have b := theta_int_up (rHalf_bd hM h4M hx2) q5_le_q3 hkG heG hZy (Q.eqv_refl _) thx100 thL100 hc he
  refine R.le_trans b (R.ofQ_le ?_)
  change Q.Le (thSum r.y1 (thx100 :: thL100)) (8302 : Q)
  rw [hy1]; exact thSum100

end Cx

end TDLean.Constructive
