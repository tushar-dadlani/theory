/-
  TDLean.Constructive.CxXiBox2 -- **W565: `ξ` has no zero in the box `0 ≤ Re s ≤ 1`, `0 ≤ Im s ≤ 22.5`
  outside two small discs**, around `1/2 + 14.1347i` and `1/2 + 21.0220i`.

  With `s = 2w`: for `0 ≤ Re w ≤ 1/2`, `−1/(N+1) ≤ Im w ≤ 45/4 + 1/(N+1)` (the slack of one reading step
  lets W566 stack the next box on top), either `|ξ(2w)| ≥ m` for an explicit
  rational `m > 0`, or `w` is within `rH ≈ 0.0128` of `w_z = 1/4 + 7.0674i`, or within `rH₂` of
  `w_z₂ = 1/4 + 10.5110i` (`Cx.xi_box22`). The height is split by a rational reading of `Im w` among the
  three certified centres `1/4 + 15i/8`, `1/4 + 45i/8`, `1/4 + 75i/8`, whose regions `|Im w − Im w₀| ≤ 2`
  overlap. Every zero of `ξ` in the box lies in one of the two holes (`Cx.zero_in_hole22`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiLine
import TDLean.Constructive.CxXiCert2

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The hole centre of the second zero, `w_z₂ = w₀ + u_z₂`, and the hole radius `hR₂ + η`. -/
abbrev wZc2 : Cx := vB bC2 + cqc uzC2
abbrev rH2 : Q := hRC2 + etaL

/-- **The box up to height 22.5.** -/
theorem xi_box22 {w : Cx} (h1 : R.Le (R.ofQ 0) w.re) (h2 : R.Le w.re (R.ofQ (invSucc 1)))
    (h3 : R.Le (R.ofQ (-invSucc rdN)) w.im) (h4 : R.Le w.im (R.ofQ (mq 45 * invSucc 3 + invSucc rdN))) :
    (∃ m : Q, Q.Lt 0 m ∧ R.Le (R.ofQ m) (norm (Xi w))) ∨
      R.Le (norm (w + -wZc)) (R.ofQ rH) ∨ R.Le (norm (w + -wZc2)) (R.ofQ rH2) := by
  cases (inferInstance : Decidable (Q.Le (w.im.seq rdN) (mq 15 * invSucc 3))) with
  | isTrue hs =>
    -- the lowest centre: `−15/8 ≤ Im u ≤ 15/8 + 1/(N+1)`
    have him : R.Le (R.abs (w + -vB bC0).im) (R.ofQ 2) := by
      show R.Le (R.abs (w.im + -R.ofQ bC0)) _
      exact abs_sub_le_of_R (R.le_trans (R.ofQ_le (by decide)) h3)
        (R.le_trans (read_hi _) (R.ofQ_le (Q.le_trans (Q.add_le_add hs (Q.le_refl _)) (by decide))))
    rcases cover0 (re_shiftB bC0 h1 h2) him with ⟨m, hm, hle⟩ | hh
    · exact Or.inl ⟨m, hm, R.le_of_le_of_eqv hle (norm_respects (Xi_respects (vshift_alg w _)))⟩
    · exfalso
      have hn : R.Le (norm (w + -vB bC0)) (R.ofQ rhoM) :=
        R.le_trans (R.add_le_add (re_shiftB bC0 h1 h2) him) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (invSucc 3)) (.const 2)) (e2 := .const rhoM)
          fun _ => show Q.Eqv (invSucc 3 + 2) rhoM by decide))
      have t : R.Le (R.ofQ (qcNrm uzC0)) (norm (w + -vB bC0) + norm ((w + -vB bC0) + -cqc uzC0)) :=
        R.le_trans (norm_cqc_ge uzC0) (R.le_of_eqv_of_le (norm_respects (trix_alg (w + -vB bC0) (cqc uzC0)))
          (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (norm_neg _) (R.le_refl _)))))
      have t2 := R.ofQ_le_reflect (R.le_trans t (R.le_trans (R.add_le_add hn hh) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const rhoM) (.const (hRC0 + etaL))) (e2 := .const (rhoM + (hRC0 + etaL))) fun _ => Q.eqv_refl _))))
      exact absurd t2 (by decide)
  | isFalse hs =>
    have hs' := Q.le_of_lt (Q.lt_of_not_le hs)
    cases (inferInstance : Decidable (Q.Le (w.im.seq rdN) (mq 15 * invSucc 1))) with
    | isTrue ht =>
      -- the middle centre: `15/4 − 1/(N+1) ≤ Im w ≤ 15/2 + 1/(N+1)`
      have him : R.Le (R.abs (w + -vB bC1).im) (R.ofQ 2) := by
        show R.Le (R.abs (w.im + -R.ofQ bC1)) _
        exact abs_sub_le_of_R (R.le_trans (R.ofQ_le (Q.le_trans (by decide) (Q.add_le_add hs' (Q.le_refl _))))
          (read_lo _)) (R.le_trans (read_hi _) (R.ofQ_le (Q.le_trans (Q.add_le_add ht (Q.le_refl _)) (by decide))))
      rcases cover1 (re_shiftB bC1 h1 h2) him with ⟨m, hm, hle⟩ | hh
      · exact Or.inl ⟨m, hm, R.le_of_le_of_eqv hle (norm_respects (Xi_respects (vshift_alg w _)))⟩
      · exact Or.inr (Or.inl (R.le_of_eqv_of_le (norm_respects (eqv_symm (vsub_alg w _ _))) hh))
    | isFalse ht =>
      have ht' := Q.le_of_lt (Q.lt_of_not_le ht)
      -- the top centre: `15/2 − 1/(N+1) ≤ Im w ≤ 45/4 + 1/(N+1)`
      have him : R.Le (R.abs (w + -vB bC2).im) (R.ofQ 2) := by
        show R.Le (R.abs (w.im + -R.ofQ bC2)) _
        exact abs_sub_le_of_R (R.le_trans (R.ofQ_le (Q.le_trans (by decide) (Q.add_le_add ht' (Q.le_refl _))))
          (read_lo _)) (R.le_trans h4 (R.ofQ_le (by decide)))
      rcases cover2 (re_shiftB bC2 h1 h2) him with ⟨m, hm, hle⟩ | hh
      · exact Or.inl ⟨m, hm, R.le_of_le_of_eqv hle (norm_respects (Xi_respects (vshift_alg w _)))⟩
      · exact Or.inr (Or.inr (R.le_of_eqv_of_le (norm_respects (eqv_symm (vsub_alg w _ _))) hh))

/-- **Every zero of `ξ` in the box up to height 22.5 lies in one of the two holes.** -/
theorem zero_in_hole22 {w : Cx} (h1 : R.Le (R.ofQ 0) w.re) (h2 : R.Le w.re (R.ofQ (invSucc 1)))
    (h3 : R.Le (R.ofQ (-invSucc rdN)) w.im) (h4 : R.Le w.im (R.ofQ (mq 45 * invSucc 3 + invSucc rdN)))
    (hz : Eqv (Xi w) (ofR (R.ofQ 0))) :
    R.Le (norm (w + -wZc)) (R.ofQ rH) ∨ R.Le (norm (w + -wZc2)) (R.ofQ rH2) := by
  rcases xi_box22 h1 h2 h3 h4 with ⟨m, hm, hle⟩ | hh
  · have h0 : Q.Le m 0 := R.ofQ_le_reflect (R.le_trans hle (R.le_of_eqv (norm_zero_eqv hz)))
    exact absurd hm (Q.not_lt_of_le h0)
  · exact hh

end Cx

end TDLean.Constructive
