/-
  TDLean.Constructive.CxEMShift -- **`ζ_E` does not depend on the cut-off `N₀`**.

  From the finite identity `Cx.em_finite` at `(N₀, d)` and `(N₀ + d, 0)`, the head and boundary terms satisfy
  `H(N₀) + Σ_{m<d} e_{N₀+1+m} = H(N₀ + d)` (`Cx.emH_shift`), and the tail splits as
  `Σ_{m≥0} e_{N₀+1+m} = Σ_{m<d} e_{N₀+1+m} + Σ_{m≥0} e_{N₀+d+1+m}` (`Cx.dLim_shiftM`), so
  **`ζ_E^{(N₀)}(s) = ζ_E^{(N₀+d)}(s)`** (`Cx.zetaE_shift`).  Bounds for `ζ_E` may therefore use the smallest
  admissible cut-off.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaBelow

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem sh1 (H E t A B : Cx) : Eqv (H + E) ((H + (E + t) + -A + -B) + -(t + -A + -B)) :=
  ⟨RE.eqv [H.re, H.im, E.re, E.im, t.re, t.im, A.re, A.im, B.re, B.im]
    (e1 := (.add (.var 0) (.var 2)))
    (e2 := (.add (.add (.add (.add (.var 0) (.add (.var 2) (.var 4))) (.neg (.var 6))) (.neg (.var 8))) (.neg (.add (.add (.var 4) (.neg (.var 6))) (.neg (.var 8)))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [H.re, H.im, E.re, E.im, t.re, t.im, A.re, A.im, B.re, B.im]
    (e1 := (.add (.var 1) (.var 3)))
    (e2 := (.add (.add (.add (.add (.var 1) (.add (.var 3) (.var 5))) (.neg (.var 7))) (.neg (.var 9))) (.neg (.add (.add (.var 5) (.neg (.var 7))) (.neg (.var 9)))))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem sh2 (H t A B : Cx) : Eqv ((H + t + -A + -B) + -(t + -A + -B)) H :=
  ⟨RE.eqv [H.re, H.im, t.re, t.im, A.re, A.im, B.re, B.im]
    (e1 := (.add (.add (.add (.add (.var 0) (.var 2)) (.neg (.var 4))) (.neg (.var 6))) (.neg (.add (.add (.var 2) (.neg (.var 4))) (.neg (.var 6))))))
    (e2 := (.var 0)) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [H.re, H.im, t.re, t.im, A.re, A.im, B.re, B.im]
    (e1 := (.add (.add (.add (.add (.var 1) (.var 3)) (.neg (.var 5))) (.neg (.var 7))) (.neg (.add (.add (.var 3) (.neg (.var 5))) (.neg (.var 7))))))
    (e2 := (.var 1)) fun v => by first | qr2 | qrh2 | qringc⟩
theorem sh3 (H E L : Cx) : Eqv (H + (E + L)) ((H + E) + L) :=
  ⟨RE.eqv [H.re, H.im, E.re, E.im, L.re, L.im]
    (e1 := (.add (.var 0) (.add (.var 2) (.var 4))))
    (e2 := (.add (.add (.var 0) (.var 2)) (.var 4))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [H.re, H.im, E.re, E.im, L.re, L.im]
    (e1 := (.add (.var 1) (.add (.var 3) (.var 5))))
    (e2 := (.add (.add (.var 1) (.var 3)) (.var 5))) fun v => by first | qr2 | qrh2 | qringc⟩

/-- The head and boundary terms of `ζ_E` at cut-off `N₀`. -/
abbrev emH (N0 : Nat) (s : Cx) (a : Apart0 (s + -ofR (R.ofQ 1))) : Cx :=
  zsum s N0 + npow (s + -ofR (R.ofQ 1)) (N0 + 1) * inv (s + -ofR (R.ofQ 1)) a +
    ofR (R.ofQ (invSucc 1)) * npow s (N0 + 1) + (s * ofR (R.ofQ (invSucc 11))) * npow (s + ofR (R.ofQ 1)) (N0 + 1)

theorem emterm_idx {s : Cx} {a b : Nat} (h : a = b) : Eqv (emterm s a) (emterm s b) := by rw [h]; exact eqv_refl _

/-- **`H(N₀) + Σ_{m<d} e_{N₀+1+m} = H(N₀ + d)`**. -/
theorem emH_shift (s : Cx) (a : Apart0 (s + -ofR (R.ofQ 1))) (N0 d : Nat) :
    Eqv (emH N0 s a + esum (fun m => emterm s (N0 + 1 + m)) d) (emH (N0 + d) s a) := by
  have E1 := em_finite s a N0 d
  have E2 := em_finite s a (N0 + d) 0
  have e1 : N0 + 1 + d = N0 + d + 1 + 0 := by omega
  rw [e1] at E1
  have hD : Eqv (dsum (fun m => emterm s (N0 + 1 + m)) d)
      (esum (fun m => emterm s (N0 + 1 + m)) d + emterm s (N0 + 1 + d)) := dsum_esum _ d
  have h0 : Eqv (dsum (fun m => emterm s (N0 + d + 1 + m)) 0) (emterm s (N0 + 1 + d)) := emterm_idx (by omega)
  have E := eqv_trans (eqv_symm E1) E2
  refine eqv_trans (sh1 _ _ (emterm s (N0 + 1 + d)) (ofR (R.ofQ (invSucc 1)) * npow s (N0 + d + 1 + 0 + 1))
    ((s * ofR (R.ofQ (invSucc 11))) * npow (s + ofR (R.ofQ 1)) (N0 + d + 1 + 0 + 1)))
    (eqv_trans (add_respects ?_ (eqv_refl _)) (sh2 _ _ _ _))
  exact eqv_trans (add_respects (add_respects (add_respects (eqv_refl _) (eqv_symm hD)) (eqv_refl _)) (eqv_refl _))
    (eqv_trans E (add_respects (add_respects (add_respects (eqv_refl _) h0) (eqv_refl _)) (eqv_refl _)))

/-- **`ζ_E` does not depend on the cut-off.** -/
theorem zetaE_shift {N0 d K j K' j' : Nat} {s : Cx} (a : Apart0 (s + -ofR (R.ofQ 1)))
    (hD : DBound (fun m => emterm s (N0 + 1 + m)) K j) (hD' : DBound (fun m => emterm s (N0 + d + 1 + m)) K' j') :
    Eqv (zetaE N0 s a hD) (zetaE (N0 + d) s a hD') := by
  have ht := dLim_shiftM hD d
  have hc := dLim_congr (DBound_shift hD d) hD' (fun i => emterm_idx (show N0 + 1 + (d + i) = N0 + d + 1 + i by omega))
  show Eqv (emH N0 s a + dLim _ hD) (emH (N0 + d) s a + dLim _ hD')
  exact eqv_trans (add_respects (eqv_refl _) (eqv_trans ht (add_respects (eqv_refl _) hc)))
    (eqv_trans (sh3 _ _ _) (add_respects (emH_shift s a N0 d) (eqv_refl _)))

/-- `ζ_E^{(N₀)} = ζ_E^{(N₀')}` for `N₀ ≤ N₀'`. -/
theorem zetaE_indep {N0 N0' K j K' j' : Nat} {s : Cx} (h : N0 ≤ N0') (a : Apart0 (s + -ofR (R.ofQ 1)))
    (hD : DBound (fun m => emterm s (N0 + 1 + m)) K j) (hD' : DBound (fun m => emterm s (N0' + 1 + m)) K' j') :
    Eqv (zetaE N0 s a hD) (zetaE N0' s a hD') := by
  obtain ⟨d, rfl⟩ : ∃ d, N0' = N0 + d := ⟨N0' - N0, by omega⟩
  exact zetaE_shift a hD hD'

end Cx

end TDLean.Constructive
