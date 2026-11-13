/-
  TDLean.Constructive.CxSimple308 -- **every zero of `ξ` up to height `308` is simple, and is one of the `286` listed
  zeros** (W784).

  `Cx.count_exact_W308` (W739) is the exact count `286` of the zeros of `ξ` on `rW308 = [−95/2, 48] × [−154, 154]`
  (`w = s/2`: `−95 ≤ Re s ≤ 96`, `|Im s| ≤ 308`), and `Cx.zsW3` is a list of `286` zeros on the line, pairwise `1/8`
  apart. With the generic statements of W783 (`Cx.zero_listed`, `Cx.simple_all`):

  * `Cx.zeros_listed_308` — every zero of `ξ` in the rectangle is equal to one of the `286` listed zeros;
  * `Cx.zeros_window_308` — every zero of `ξ` in the rectangle has `Re w = 1/4` and its height lies in one of the
    `286` certified windows `[ivLoW j, ivHiW j]`;
  * `Cx.simple_308` — there is a positive rational `q` with `‖ξ′(w)‖ ≥ q` at **every** zero `w` of `ξ` in the
    rectangle: the zeros of `ζ` with `|Im s| ≤ 308` are simple.

  These are statements about one rectangle. They say nothing above height `308`; the Riemann hypothesis is open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRH308
import TDLean.Constructive.CxCountFull

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option linter.style.longLine false
set_option maxRecDepth 20000

local notation "cT3" => cXW 0 (4 ^ 48 - 1) (GLA (173 + 173)) 3

/-- The exact count at height `308` in the form the generic statements take. -/
theorem count_W308_mq : Eqv (windI (xiHolo rW308_bd) (2 * (2 * cT3 + 1) + 1 + 1) rW308_bd)
    (c2pi * ofR (R.ofQ (mq 286))) := count_exact_W308

/-- **Every zero of `ξ` up to height `308` is a listed zero**: a zero `w` of `ξ` in `[−95/2, 48] × [−154, 154]` is
equal to one of the `286` located zeros. -/
theorem zeros_listed_308 (Ls : (∀ i, i < 143 → LZ (azW i) (bzW i))) {w : Cx} (hw : rW308.In w)
    (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) : ∃ j, j < 286 ∧ Eqv w (zsW3 Ls j).z :=
  zero_listed rW308_bd (by decide) hinW3 286 (xiHolo rW308_bd)
    (fun H => xiHolo (bigSq_bd (B0 := 1) (by decide) (by decide) H)) (zsW3 Ls) (h0sW3 Ls) (hapW3 Ls) lowW308
    count_W308_mq hw h0

/-- **Every zero of `ξ` up to height `308` lies in a certified window on the line**: `Re w = 1/4`, and the height
`Im w` is in one of the `286` intervals `[ivLoW j, ivHiW j]`. -/
theorem zeros_window_308 {w : Cx} (hw : rW308.In w) (h0 : Eqv (Xi w) (ofR (R.ofQ 0))) :
    ∃ j, j < 286 ∧ R.Eqv w.re (R.ofQ (invSucc 3)) ∧ R.Le (R.ofQ (ivLoW j)) w.im ∧ R.Le w.im (R.ofQ (ivHiW j)) := by
  obtain ⟨Ls⟩ := lzsW3
  obtain ⟨j, hj, e⟩ := zeros_listed_308 Ls hw h0
  have hre : R.Eqv w.re (R.ofQ (invSucc 3)) := by
    have e1 := e.1
    rw [reW3 Ls hj] at e1
    exact e1
  exact ⟨j, hj, hre, R.le_of_le_of_eqv (imW3 Ls hj).1 (R.eqv_symm e.2), R.le_of_eqv_of_le e.2 (imW3 Ls hj).2⟩

/-- **Every zero of `ξ` up to height `308` is simple, with one bound**: there is a positive rational `q` with
`‖ξ′(w)‖ ≥ q` at every zero `w` of `ξ` in `[−95/2, 48] × [−154, 154]` (`s = 2w`: `−95 ≤ Re s ≤ 96`, `|Im s| ≤ 308`). -/
theorem simple_308 : ∃ q : Q, Q.Lt 0 q ∧
    ∀ w, rW308.In w → Eqv (Xi w) (ofR (R.ofQ 0)) → R.Le (R.ofQ q) (norm (Xid w)) := by
  obtain ⟨Ls⟩ := lzsW3
  exact simple_all rW308_bd (by decide) hinW3 286 (xiHolo rW308_bd)
    (fun H => xiHolo (bigSq_bd (B0 := 1) (by decide) (by decide) H)) (zsW3 Ls) (h0sW3 Ls) (hapW3 Ls) lowW308
    count_W308_mq

end Cx

end TDLean.Constructive
