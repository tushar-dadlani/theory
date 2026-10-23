/-
  TDLean.Constructive.CxEFAt -- **EF6e: the residue formula for `ζ` at every height**.

  For every `T ≥ 2Z₀ + 3` there are chosen lines `y₁ = T + y_C(i₁)`, `y₂ = T + 2 + y_C(i₂)` (`Cx.zC_line` at `T` and
  `T + 2`, with `i₁, i₂ ≤ K_c`) such that on the box `[1/(X_T+1), 9/8] × [y₁, y₂]`, `X_T = 4X(T+3) + 3`, for every
  target `1/(E+1)` and every `F` holomorphic near the box (**`Cx.zeta_box_at`**):

    `‖∮_{∂r} F·G′/G − 2πi Σ_{model roots inside r} F(reading)‖ ≤ 4B·(2/(E+1))·(|Δx| + |Δy|)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFParam

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The lower-bound constant of `Cx.zC_line`. -/
abbrev clT (T : Nat) : Nat := (T + 6 + 1) * ((bpA_polyB (zK 7)).c * (T + 8) ^ (bpA_polyB (zK 7)).e) - 1
/-- A common constant for the two lines. -/
abbrev cT (T : Nat) : Nat := clT T + clT (T + 2)
/-- The left edge index. -/
abbrev XT (T : Nat) : Nat := 4 * zXT (T + 3) + 3
/-- The chosen height. -/
abbrev yT (T iy : Nat) : Q := mq T + yC y0c (2 * zKc T - 1) iy

theorem yZ_q {Z T : Nat} (h : 2 * Z + 3 ≤ T) : Q.Le (mq (2 * (Z + 1))) (mq T + -invSucc 3) := by
  have h' : ((2 * Z + 3 : Nat) : Int) ≤ (T : Int) := Int.ofNat_le.2 h
  simp only [Q.Le, mq, ofInt, invSucc, add_num, add_den, neg_num, neg_den]; push_cast at h' ⊢; omega

theorem gap_q (T : Nat) : Q.Lt (mq T + invSucc 3) (mq (T + 2) + -invSucc 3) := by
  simp only [Q.Lt, mq, ofInt, invSucc, add_num, add_den, neg_num, neg_den]; push_cast; omega

set_option maxHeartbeats 4000000 in
/-- **The residue formula for `ζ` at every height `T`**, on a box between two chosen lines. -/
theorem zeta_box_at (T : Nat) (hT : 2 * Z0 + 3 ≤ T) :
    ∃ iy1 iy2 : Nat, iy1 ≤ zKc T ∧ iy2 ≤ zKc (T + 2) ∧ ∃ hy : Q.Lt (yT T iy1) (yT (T + 2) iy2),
      ∀ {r0 : Rct} {F F' : Cx → Cx} (H : HoloR r0 F F') {M : Nat} (hM1 : 1 ≤ M)
        (sub : ∀ z, (boxT (XT T) (yT T iy1) (yT (T + 2) iy2) hy).In z → r0.In z)
        (hM : (boxT (XT T) (yT T iy1) (yT (T + 2) iy2) hy).Bd M) (E : Nat) {ω : Nat → Nat}
        (hH : UCS (boxT (XT T) (yT T iy1) (yT (T + 2) iy2) hy).In (fun s => F s * wF (GT mq2_nonneg (boxT_edom (XT T) T))
          (GTD mq2_nonneg (boxT_edom (XT T) T)) (2 * kgT (XT T) T (cT T) + 2) s) ω),
      R.Le (norm (rint (fun s => F s * wF (GT mq2_nonneg (boxT_edom (XT T) T)) (GTD mq2_nonneg (boxT_edom (XT T) T))
          (2 * kgT (XT T) T (cT T) + 2) s) (boxT (XT T) (yT T iy1) (yT (T + 2) iy2) hy) hH hM +
          -(c2pi * fSum F (((rootsT (zE (XT T) T (cT T) E) T).map (rqa (nEf (XT T) T (cT T) E M))).filter
            (inB (boxT (XT T) (yT T iy1) (yT (T + 2) iy2) hy) (4 * m0E (XT T) T (cT T) + 3))))))
        (R.ofQ 4 * ((R.ofQ (mq H.B) * R.ofQ (invSucc E + invSucc E)) *
          (R.ofQ (Q.abs ((boxT (XT T) (yT T iy1) (yT (T + 2) iy2) hy).x2 - (boxT (XT T) (yT T iy1) (yT (T + 2) iy2) hy).x1)) +
            R.ofQ (Q.abs ((boxT (XT T) (yT T iy1) (yT (T + 2) iy2) hy).y2 -
              (boxT (XT T) (yT T iy1) (yT (T + 2) iy2) hy).y1))))) := by
  have hZ8 : 8 ≤ Z0 := Nat.le_mul_of_pos_right 8 (Nat.succ_pos _)
  have h5 : 5 ≤ T :=
    Nat.le_trans (Nat.le_trans (by decide : 5 ≤ 2 * 8 + 3) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hZ8) 3)) hT
  obtain ⟨iy1, hiy1, h1⟩ := zC_line (T := T) h5
  obtain ⟨iy2, hiy2, h2⟩ := zC_line (T := T + 2) (Nat.le_trans h5 (Nat.le_add_right T 2))
  have hL1 : HLine (yT T iy1) (cT T) :=
    HLine.mono (y := yT T iy1) (c := clT T) (c' := cT T) h1 (Nat.le_add_right (clT T) (clT (T + 2)))
  have hL2 : HLine (yT (T + 2) iy2) (cT T) :=
    HLine.mono (y := yT (T + 2) iy2) (c := clT (T + 2)) (c' := cT T) h2 (Nat.le_add_left (clT (T + 2)) (clT T))
  have ya : Q.Le (mq T + -invSucc 3) (yT T iy1) := Q.add_le_add (Q.le_refl _) yC_ge
  have yb : Q.Le (yT T iy1) (mq T + invSucc 3) := Q.add_le_add (Q.le_refl _) (yC_le (zKc_pos T) hiy1)
  have ya2 : Q.Le (mq (T + 2) + -invSucc 3) (yT (T + 2) iy2) := Q.add_le_add (Q.le_refl _) yC_ge
  have yb2 : Q.Le (yT (T + 2) iy2) (mq (T + 2) + invSucc 3) := Q.add_le_add (Q.le_refl _) (yC_le (zKc_pos _) hiy2)
  have hy : Q.Lt (yT T iy1) (yT (T + 2) iy2) := Q.lt_of_le_of_lt yb (Q.lt_of_lt_of_le (gap_q T) ya2)
  refine ⟨iy1, iy2, hiy1, hiy2, hy, fun H M hM1 sub hM E ω hH => ?_⟩
  exact box_zeta_E H hM1 hy sub hM (Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_add_left 3 (4 * zXT (T + 3)))) (Nat.le_refl _) (Nat.le_trans (by decide) h5) hL1 hL2
    (Q.le_trans (yZ_q hT) ya) ya yb2 E hH

end Cx

end TDLean.Constructive
