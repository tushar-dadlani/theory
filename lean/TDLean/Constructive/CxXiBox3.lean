/-
  TDLean.Constructive.CxXiBox3 -- **W566: `ξ` has no zero in the box `0 ≤ Re s ≤ 1`, `0 ≤ Im s ≤ 29.25`
  outside three small discs**, around `1/2 + 14.1347i`, `1/2 + 21.0220i` and `1/2 + 25.0109i`.

  With `s = 2w`: for `0 ≤ Re w ≤ 1/2`, `−1/(N+1) ≤ Im w ≤ 117/8`, either `|ξ(2w)| ≥ m` for an explicit
  rational `m > 0`, or `w` is within `rH` of `w_z = 1/4 + 7.0674i`, within `rH₂` of `w_z₂ = 1/4 + 10.5110i`,
  or within `rH₃` of `w_z₃ = 1/4 + 12.5055i` (`Cx.xi_box29`). The height is split by a rational reading of
  `Im w` at `15/4`, `15/2`, `45/4` among the four certified centres `1/4 + 15i/8`, `1/4 + 45i/8`,
  `1/4 + 75i/8`, `1/4 + 101i/8`. Every zero of `ξ` in the box lies in one of the three holes
  (`Cx.zero_in_hole29`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiBox2
import TDLean.Constructive.CxXiCert3

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The hole centre of the third zero, `w_z₃ = w₀ + u_z₃`, and the hole radius `hR₃ + η`. -/
abbrev wZc3 : Cx := vB bC3 + cqc uzC3
abbrev rH3 : Q := hRC3 + etaL

/-- **The box up to height 29.25.** -/
theorem xi_box29 {w : Cx} (h1 : R.Le (R.ofQ 0) w.re) (h2 : R.Le w.re (R.ofQ (invSucc 1)))
    (h3 : R.Le (R.ofQ (-invSucc rdN)) w.im) (h4 : R.Le w.im (R.ofQ (mq 117 * invSucc 7))) :
    (∃ m : Q, Q.Lt 0 m ∧ R.Le (R.ofQ m) (norm (Xi w))) ∨
      R.Le (norm (w + -wZc)) (R.ofQ rH) ∨ R.Le (norm (w + -wZc2)) (R.ofQ rH2) ∨
        R.Le (norm (w + -wZc3)) (R.ofQ rH3) := by
  cases (inferInstance : Decidable (Q.Le (w.im.seq rdN) (mq 45 * invSucc 3))) with
  | isTrue hs =>
    -- the three lower centres: `Im w ≤ 45/4 + 1/(N+1)`, the box of W565
    have h4' : R.Le w.im (R.ofQ (mq 45 * invSucc 3 + invSucc rdN)) :=
      R.le_trans (read_hi _) (R.ofQ_le (Q.add_le_add hs (Q.le_refl _)))
    rcases xi_box22 h1 h2 h3 h4' with hm | hh | hh
    · exact Or.inl hm
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr (Or.inl hh))
  | isFalse hs =>
    have hs' := Q.le_of_lt (Q.lt_of_not_le hs)
    -- the top centre: `45/4 − 1/(N+1) ≤ Im w ≤ 117/8`
    have him : R.Le (R.abs (w + -vB bC3).im) (R.ofQ 2) := by
      show R.Le (R.abs (w.im + -R.ofQ bC3)) _
      exact abs_sub_le_of_R (R.le_trans (R.ofQ_le (Q.le_trans (by decide) (Q.add_le_add hs' (Q.le_refl _))))
        (read_lo _)) (R.le_trans h4 (R.ofQ_le (by decide)))
    rcases cover3 (re_shiftB bC3 h1 h2) him with ⟨m, hm, hle⟩ | hh
    · exact Or.inl ⟨m, hm, R.le_of_le_of_eqv hle (norm_respects (Xi_respects (vshift_alg w _)))⟩
    · exact Or.inr (Or.inr (Or.inr (R.le_of_eqv_of_le (norm_respects (eqv_symm (vsub_alg w _ _))) hh)))

/-- **Every zero of `ξ` in the box up to height 29.25 lies in one of the three holes.** -/
theorem zero_in_hole29 {w : Cx} (h1 : R.Le (R.ofQ 0) w.re) (h2 : R.Le w.re (R.ofQ (invSucc 1)))
    (h3 : R.Le (R.ofQ (-invSucc rdN)) w.im) (h4 : R.Le w.im (R.ofQ (mq 117 * invSucc 7)))
    (hz : Eqv (Xi w) (ofR (R.ofQ 0))) :
    R.Le (norm (w + -wZc)) (R.ofQ rH) ∨ R.Le (norm (w + -wZc2)) (R.ofQ rH2) ∨
      R.Le (norm (w + -wZc3)) (R.ofQ rH3) := by
  rcases xi_box29 h1 h2 h3 h4 with ⟨m, hm, hle⟩ | hh
  · have h0 : Q.Le m 0 := R.ofQ_le_reflect (R.le_trans hle (R.le_of_eqv (norm_zero_eqv hz)))
    exact absurd hm (Q.not_lt_of_le h0)
  · exact hh

end Cx

end TDLean.Constructive
